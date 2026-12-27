import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s27796 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 954857684640038923) (lf 90117) (lf 90117)) (node (lf 3422904355) (lf 1116987273641525292) (lf 3422904355) (lf 3422904355)) (node (lf 14698537163) (lf 6493920523659648335884) (lf 14698537163) (lf 14698537163)) (lf 2105565)) (node (node (lf 1269899) (lf 136347898544139) (lf 1269899) (lf 1269899)) (node (lf 4228259887) (lf 8043645207327418089526) (lf 4228259887) (lf 4228259887)) (node (lf 990910679573217428) (lf 936839991890591764) (lf 990910679573217428) (lf 990910679573217428)) (lf 3178785)) (node (node (lf 1543675923) (lf 123157785346106) (lf 1543675923) (lf 1543675923)) (node (lf 135802505322647) (lf 112158642372680) (lf 135802505322647) (lf 135802505322647)) (node (lf 53332690034767) (lf 891797393312874522) (lf 53332690034767) (lf 53332690034767)) (lf 3375437)) (node (node (lf 88521223397525) (lf 9150422815860589019164) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926223028272) (lf 7969660047360073564168) (lf 175926223028272) (lf 175926223028272)) (node (lf 1654954) (lf 855780690787549232) (lf 1654954) (lf 1654954)) (lf 1105931))) (node (node (node (lf 1597573) (lf 837769590141796363) (lf 1597573) (lf 1597573)) (node (lf 88859811084653856798556166) (lf 1008906378532012084) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 7305604284502109274124) (lf 1695823) (lf 1695823)) (lf 3227907)) (node (node (lf 7526974222789667537028) (lf 426024) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040452263) (lf 981884782781349942) (lf 16040452263) (lf 16040452263)) (node (lf 14966907031) (lf 7969849205141493235732) (lf 14966907031) (lf 14966907031)) (lf 3309867)) (node (node (lf 46732801187861) (lf 15435874376) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 981901275455766612) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008928926708908190) (lf 891813892027105312) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539291)) (node (node (lf 8117414157133615939724) (lf 8486511165991677591580) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 141300197630113) (lf 7453178234893030866952) (lf 141300197630113) (lf 141300197630113)) (node (lf 24696963120) (lf 13960151108) (lf 24696963120) (lf 24696963120)) (lf 1105992))) (node (node (node (lf 4630683653) (lf 105562176553024) (lf 4630683653) (lf 4630683653)) (node (lf 10994520702001000833034) (lf 1116998268757737524) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 16040845519) (lf 7305703363693911605260) (lf 16040845519) (lf 16040845519)) (lf 3195149)) (node (node (lf 1302673) (lf 112161729380396) (lf 1302673) (lf 1302673)) (node (lf 105564995960976) (lf 8265060181606887161914) (lf 105564995960976) (lf 105564995960976)) (node (lf 16711885013) (lf 720658408315027478) (lf 16711885013) (lf 16711885013)) (lf 3522871)) (node (node (lf 12282159251) (lf 136354072559706) (lf 12282159251) (lf 12282159251)) (node (lf 855786745484361882) (lf 101165002874900) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 123709890961569) (lf 891813892429758502) (lf 123709890961569) (lf 123709890961569)) (lf 3375473)) (node (node (lf 12819112095) (lf 981886979388424232) (lf 12819112095) (lf 12819112095)) (node (lf 42336097181763) (lf 828759097586614280) (lf 42336097181763) (lf 42336097181763)) (node (lf 1728691) (lf 972891881472720958) (lf 1728691) (lf 1728691)) (lf 1032203))) (node (node (node (lf 1122313) (lf 981901276059746388) (lf 1122313) (lf 1122313)) (node (lf 1351139264859291660) (lf 1035947767908483124) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 14295916691) (lf 828744804740546580) (lf 14295916691) (lf 14295916691)) (lf 3211543)) (node (node (lf 3288473613) (lf 16643981364) (lf 3288473613) (lf 3288473613)) (node (lf 1499191) (lf 7822338327135587500096) (lf 1499191) (lf 1499191)) (node (lf 999920078253867162) (lf 7969885235038023893014) (lf 999920078253867162) (lf 999920078253867162)) (lf 3522881)) (node (node (lf 120409073901723) (lf 918820090991247388) (lf 120409073901723) (lf 120409073901723)) (node (lf 96114251527134608588390430) (lf 5682227753418909384712) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 13208400242012121219110) (lf 828759099868315690) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3539321)) (node (node (lf 87046201075363972919820304) (lf 6863008545114027376684) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 40136939708425) (lf 909801896486141960) (lf 40136939708425) (lf 40136939708425)) (lf 2023607) (lf 85770362912779)))) (node (node (node (node (lf 155655) (lf 100059182432267) (lf 155655) (lf 155655)) (node (lf 1466531) (lf 918828890439909420) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 7305577262904345001996) (lf 42336231399437) (lf 42336231399437)) (lf 69826438225983)) (node (node (lf 42334217805837) (lf 100066027552796) (lf 42334217805837) (lf 42334217805837)) (node (lf 7449468971) (lf 7822338321638029361206) (lf 7449468971) (lf 7449468971)) (node (lf 14564352199) (lf 7305703368091958116372) (lf 14564352199) (lf 14564352199)) (lf 3162407)) (node (node (lf 10403094675) (lf 12885491776) (lf 10403094675) (lf 10403094675)) (node (lf 9076626847213796245654) (lf 136347898544200) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701855) (lf 999913476821073946) (lf 69825498701855) (lf 69825498701855)) (lf 3375445)) (node (node (lf 103914386186389) (lf 7822284264148849655836) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691421857) (lf 6124994647185017716744) (lf 106115691421857) (lf 106115691421857)) (node (lf 7315497005) (lf 114361021005872) (lf 7315497005) (lf 7315497005)) (lf 1105960))) (node (node (node (lf 1204363) (lf 1116992772206690358) (lf 1204363) (lf 1204363)) (node (lf 127005875364007) (lf 918836583665713204) (lf 127005875364007) (lf 127005875364007)) (node (lf 6375989319) (lf 8191048000041778364428) (lf 6375989319) (lf 6375989319)) (lf 3449251)) (node (node (lf 253969) (lf 13690830888) (lf 253969) (lf 253969)) (node (lf 35737416605737) (lf 7527136375461634375738) (lf 35737416605737) (lf 35737416605737)) (node (lf 1108007568621060246) (lf 999880487445495828) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3457325)) (node (node (lf 85771907383428) (lf 119860458373196) (lf 85771907383428) (lf 85771907383428)) (node (lf 11585104749883086422042) (lf 1117009264277127252) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1585320401457315872) (lf 891800691847757856) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3318163)) (node (node (lf 2214846491) (lf 94561490010152) (lf 2214846491) (lf 2214846491)) (node (lf 9445602264933595480224) (lf 7305631303900850290696) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 958515) (lf 114362498351174) (lf 958515) (lf 958515)) (lf 14228185172))) (node (node (node (lf 10000375941) (lf 1008911876090232843) (lf 10000375941) (lf 10000375941)) (node (lf 12550774955) (lf 123151745351732) (lf 12550774955) (lf 12550774955)) (node (lf 1008921229322190992) (lf 114361558466572) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3326221)) (node (node (lf 1433739) (lf 126455380754476) (lf 1433739) (lf 1433739)) (node (lf 3959857203) (lf 9150539925943575281722) (lf 3959857203) (lf 3959857203)) (node (lf 1794139) (lf 7305658333195195957270) (lf 1794139) (lf 1794139)) (lf 3473723)) (node (node (lf 50031738724379) (lf 15033417824) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953559213) (lf 909815093511405600) (lf 12953559213) (lf 12953559213)) (node (lf 141302345441441) (lf 999900283486847014) (lf 141302345441441) (lf 141302345441441)) (lf 3482023)) (node (node (lf 14966579355) (lf 1008918473160097832) (lf 14966579355) (lf 14966579355)) (node (lf 97926090784102505085681668) (lf 855785093397463048) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 958517) (lf 114362765885508) (lf 958517) (lf 958517)) (lf 837755296490422283))) (node (node (node (lf 79791760605864921497911300) (lf 1117009264881107028) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 97318390292621) (lf 1117015860944044084) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698569923) (lf 693635711039127572) (lf 14698569923) (lf 14698569923)) (lf 3326231)) (node (node (lf 9731940489) (lf 12214403126) (lf 9731940489) (lf 9731940489)) (node (lf 11437512784544503578646) (lf 918839885556187200) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 6493974574551758274586) (lf 15101305051) (lf 15101305051)) (lf 3162439)) (node (node (lf 8043618172539944263818) (lf 85770363109404) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 106115691372719) (lf 630578719186059272) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577781959) (lf 972878685991010346) (lf 16577781959) (lf 16577781959)) (lf 3391869)) (node (node (lf 106113677893777) (lf 8043600165833586163756) (lf 106113677893777) (lf 106113677893777)) (node (lf 1477229061188648968) (lf 936857583271591944) (lf 1477229061188648968) (lf 1477229061188648968)) (lf 1693419988264583256) (lf 119852807553035)))) (node (node (node (node (lf 286739) (lf 105557411659787) (lf 286739) (lf 286739)) (node (lf 1417379) (lf 8265123224305089069100) (lf 1417379) (lf 1417379)) (node (lf 121510062301387) (lf 8191020978444014092300) (lf 121510062301387) (lf 121510062301387)) (lf 14093884496544365527102)) (node (node (lf 86321394720901) (lf 112160655638556) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702699) (lf 918834387998048310) (lf 11879702699) (lf 11879702699)) (node (lf 14967054487) (lf 101165002424340) (lf 14967054487) (lf 14967054487)) (lf 3309863)) (node (node (lf 12013723795) (lf 123158187999296) (lf 12013723795) (lf 12013723795)) (node (lf 12886417590) (lf 8265123241897275113548) (lf 12886417590) (lf 12886417590)) (node (lf 12913288357932668928030) (lf 747685503637438496) (lf 12913288357932668928030) (lf 12913288357932668928030)) (lf 3539285)) (node (node (lf 103914654638229) (lf 864776898818342940) (lf 103914654638229) (lf 103914654638229)) (node (lf 141300197744817) (lf 7305586267904576503816) (lf 141300197744817) (lf 141300197744817)) (node (lf 8523735087) (lf 7969885249331675054128) (lf 8523735087) (lf 8523735087)) (lf 11543085067))) (node (node (node (lf 1597587) (lf 102263641669690) (lf 1597587) (lf 1597587)) (node (lf 1035927981531652230) (lf 1035930175722176564) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 14027448519) (lf 7305631306099873546252) (lf 14027448519) (lf 14027448519)) (lf 3383707)) (node (node (lf 253963) (lf 15435874344) (lf 253963) (lf 253963)) (node (lf 3288670225) (lf 9150449853951027707962) (lf 3288670225) (lf 3288670225)) (node (lf 1777753) (lf 936859783100186644) (lf 1777753) (lf 1777753)) (lf 3391797)) (node (node (lf 954848892909928580) (lf 13691240524) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 103916399583387) (lf 9150621008329054142554) (lf 103916399583387) (lf 103916399583387)) (node (lf 123710025212113) (lf 936857584882204704) (lf 123710025212113) (lf 123710025212113)) (lf 3440993)) (node (node (lf 2080595991) (lf 116553870114856) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 747672309497905160) (lf 4765294659) (lf 4765294659)) (node (lf 1007699) (lf 118761215950936) (lf 1007699) (lf 1007699)) (lf 15033491552))) (node (node (node (lf 73735) (lf 9060728904) (lf 73735) (lf 73735)) (node (lf 6862972516324592599178) (lf 1008918473160097844) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 123159329734800) (lf 891789696731480076) (lf 123159329734800) (lf 123159329734800)) (lf 3260687)) (node (node (lf 1695879) (lf 12482723892) (lf 1695879) (lf 1695879)) (node (lf 12282388643) (lf 9150566947541339553850) (lf 12282388643) (lf 12282388643)) (node (lf 12765696389844702937114) (lf 891813891356016662) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3244351)) (node (node (lf 85232590957989897410068490) (lf 1008892084880736284) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1564735) (lf 114361021407280) (lf 1564735) (lf 1564735)) (node (lf 9445746397716005191840) (lf 972868784883269670) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3391859)) (node (node (lf 8191210140627843104918) (lf 1117012562409111592) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 98531217785703672605851654) (lf 114361558433800) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121147447) (lf 972891882009591878) (lf 8121147447) (lf 8121147447)) (lf 954848891969896476))) (node (node (node (lf 79174032212100) (lf 1117012562409111563) (lf 79174032212100) (lf 79174032212100)) (node (lf 12685025453) (lf 7527109351664846848054) (lf 12685025453) (lf 12685025453)) (node (lf 48933972254741) (lf 828750302298767380) (lf 48933972254741) (lf 48933972254741)) (lf 3277083)) (node (node (lf 10805715081) (lf 123157516910646) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957911) (lf 9150539929242110165056) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305045) (lf 828753601236353050) (lf 15101305045) (lf 15101305045)) (lf 3293511)) (node (node (lf 18143888236565) (lf 8043600157037493141532) (lf 18143888236565) (lf 18143888236565)) (node (lf 7084410014100092207262) (lf 5682263782215928414216) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 135805189808295) (lf 999913477894815786) (lf 135805189808295) (lf 135805189808295)) (lf 3506557)) (node (node (lf 1008894837821505680) (lf 7527109346167288709164) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12175256455500821782538) (lf 972891877848842248) (lf 12175256455500821782538) (lf 12175256455500821782538)) (lf 17249018041) (lf 9060728872)))) (node (node (node (node (lf 1106053) (lf 119856096297012) (lf 1106053) (lf 1106053)) (node (lf 56628003282983) (lf 837769590141796404) (lf 56628003282983) (lf 56628003282983)) (node (lf 114362968260748) (lf 6125012663782550487052) (lf 114362968260748) (lf 114362968260748)) (lf 141303889002688)) (node (node (lf 95118293049477) (lf 126454307012636) (lf 95118293049477) (lf 95118293049477)) (node (lf 11745452199) (lf 9150539923744552026166) (lf 11745452199) (lf 11745452199)) (node (lf 14967005383) (lf 999900282278887444) (lf 14967005383) (lf 14967005383)) (lf 3162411)) (node (node (lf 7748434236364146507923) (lf 13690830920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 9150593979034708475980) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321423) (lf 792721499911225376) (lf 15101321423) (lf 15101321423)) (lf 3359067)) (node (node (lf 121506572181645) (lf 9150539909450900865052) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115557105825) (lf 8191029983444245594120) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407076245678) (lf 8191327243009885143088) (lf 131407076245678) (lf 131407076245678)) (lf 12483354682))) (node (node (node (lf 1409359877) (lf 981886979388424199) (lf 1409359877) (lf 1409359877)) (node (lf 162730472685576) (lf 918839882200645684) (lf 162730472685576) (lf 162730472685576)) (node (lf 14966972619) (lf 7305658327697637818380) (lf 14966972619) (lf 14966972619)) (lf 3260681)) (node (node (lf 647215) (lf 100067101294636) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 1008908577555415098) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 66526963769417) (lf 8191327227616722354196) (lf 66526963769417) (lf 66526963769417)) (lf 3522869)) (node (node (lf 1252017190627065862) (lf 136353669906516) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 855787295844221098) (lf 666609718919331852) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 141302345490641) (lf 828755801064947750) (lf 141302345490641) (lf 141302345490641)) (lf 3539297)) (node (node (lf 6375596055) (lf 8456142888) (lf 6375596055) (lf 6375596055)) (node (lf 13624729795) (lf 828755799051681800) (lf 13624729795) (lf 13624729795)) (node (lf 679987) (lf 972881979022803006) (lf 679987) (lf 679987)) (lf 16644104312))) (node (node (node (lf 1122439) (lf 1008918473160097803) (lf 1122439) (lf 1122439)) (node (lf 1351106279510458380) (lf 1008922871206674484) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 6107586627) (lf 8191264172823892541452) (lf 6107586627) (lf 6107586627)) (lf 3195157)) (node (node (lf 7600842271574581133446) (lf 14227767348) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 837769598262853778) (lf 1116994970625966138) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 122610245066907) (lf 114359276175382) (lf 122610245066907) (lf 122610245066907)) (lf 3408193)) (node (node (lf 102814874558611) (lf 819740897712701468) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638576148527) (lf 104465953677374) (lf 34638576148527) (lf 34638576148527)) (node (lf 6913024067) (lf 8191246172719034187814) (lf 6913024067) (lf 6913024067)) (lf 3424633)) (node (node (lf 53328528777233) (lf 94562832252972) (lf 53328528777233) (lf 53328528777233)) (node (lf 13893165251) (lf 7305766411889671651336) (lf 13893165251) (lf 13893165251)) (lf 2040055) (lf 1008892087498440732))) (node (node (node (lf 221195) (lf 1117015860944044043) (lf 221195) (lf 221195)) (node (lf 846773498580123788) (lf 9150422830154240180278) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 12544308434414017740820) (lf 7969714097152671875092) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3440925)) (node (node (lf 14027071633) (lf 12482838586) (lf 14027071633) (lf 14027071633)) (node (lf 135802102669479) (lf 981890280339488832) (lf 135802102669479) (lf 135802102669479)) (node (lf 14832803997) (lf 891813891624452122) (lf 14832803997) (lf 14832803997)) (lf 3195211)) (node (node (lf 1279039888305635348) (lf 7527109337371195686940) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 864796144030826654) (lf 828743704423596040) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16040681643) (lf 891813893100847152) (lf 16040681643) (lf 16040681643)) (lf 3408255)) (node (node (lf 1008911880453062800) (lf 8043645201829859950636) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410282221763) (lf 5682263784414951669772) (lf 120410282221763) (lf 120410282221763)) (lf 1040507) (lf 837764092583575563))))) (node (node (node (node (node (lf 155653) (lf 981879282806915083) (lf 155653) (lf 155653)) (node (lf 6644129827) (lf 94566456295468) (lf 6644129827) (lf 6644129827)) (node (lf 14698504387) (lf 828743704692031500) (lf 14698504387) (lf 14698504387)) (lf 2105533)) (node (node (lf 1400971) (lf 10469310492) (lf 1400971) (lf 1400971)) (node (lf 7449485359) (lf 8265006136212335362102) (lf 7449485359) (lf 7449485359)) (node (lf 118761551708308) (lf 7969741118750436147220) (lf 118761551708308) (lf 118761551708308)) (lf 3211553)) (node (node (lf 1812111379) (lf 126456320278586) (lf 1812111379) (lf 1812111379)) (node (lf 7010591510958326464662) (lf 1008926169741606984) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 114359544610842) (lf 69825498701915) (lf 69825498701915)) (lf 3391821)) (node (node (lf 88521223397517) (lf 837755301054070812) (lf 88521223397517) (lf 88521223397517)) (node (lf 175926223028256) (lf 8191020976244990836744) (lf 175926223028256) (lf 175926223028256)) (node (lf 15973564586) (lf 7305766433879904206896) (lf 15973564586) (lf 15973564586)) (lf 10470088732))) (node (node (node (lf 1204359) (lf 100064618414134) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952419553286) (lf 1116992771199516724) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5302214727) (lf 7453178237092054122508) (lf 5302214727) (lf 5302214727)) (lf 3252619)) (node (node (lf 7527046280383705464964) (lf 12482723880) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16040583343) (lf 1035927978309894198) (lf 16040583343) (lf 16040583343)) (node (lf 16577519767) (lf 891794094777991188) (lf 16577519767) (lf 16577519767)) (lf 3375405)) (node (node (lf 10182981046450943836164) (lf 16643981384) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11585104751532957909034) (lf 8486511196778003169364) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1843297) (lf 114361558630432) (lf 1843297) (lf 1843297)) (lf 3162463)) (node (node (lf 8117414155484147122316) (lf 9150593952646429409308) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7121298999747529801888) (lf 936833394015420424) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 24696946736) (lf 118759604551748) (lf 24696946736) (lf 24696946736)) (lf 1138760))) (node (node (node (lf 9463472261) (lf 918839882200645643) (lf 9463472261) (lf 9463472261)) (node (lf 10994520702000933650442) (lf 105561572507700) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 123709085573325) (lf 855785093665898508) (lf 123709085573325) (lf 123709085573325)) (lf 3244301)) (node (node (lf 1433745) (lf 116559775957036) (lf 1433745) (lf 1433745)) (node (lf 105564995944592) (lf 918836587021303866) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711950553) (lf 7305631311597431685142) (lf 16711950553) (lf 16711950553)) (lf 3359035)) (node (node (lf 12282224791) (lf 14630764634) (lf 12282224791) (lf 12282224791)) (node (lf 12953559227) (lf 909808496441638932) (lf 12953559227) (lf 12953559227)) (node (lf 123709890896033) (lf 909828290939273254) (lf 123709890896033) (lf 123709890896033)) (lf 3408241)) (node (node (lf 14966595743) (lf 981890277923356712) (lf 14966595743) (lf 14966595743)) (node (lf 46734143692867) (lf 7305703361494888349704) (lf 46734143692867) (lf 46734143692867)) (node (lf 16510501042) (lf 114362497417284) (lf 16510501042) (lf 16510501042)) (lf 774704900767711243))) (node (node (node (lf 40134926016521) (lf 981901273039798283) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351139265060642828) (lf 1117012562409111604) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 1794259) (lf 675621312529612820) (lf 1794259) (lf 1794259)) (lf 3227927)) (node (node (lf 2214731785) (lf 1032244) (lf 2214731785) (lf 2214731785)) (node (lf 34638307581975) (lf 8043699256020504772672) (lf 34638307581975) (lf 34638307581975)) (node (lf 999920078253801626) (lf 8191246163922941165590) (lf 999920078253801626) (lf 999920078253801626)) (lf 3547567)) (node (node (lf 120409073868947) (lf 954848888547082268) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115691405495) (lf 5903588682303826657288) (lf 106115691405495) (lf 106115691405495)) (node (lf 16577847527) (lf 7305703380186586021930) (lf 16577847527) (lf 16577847527)) (lf 3187075)) (node (node (lf 10625756967207516225552) (lf 7084369473998944649260) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 48933166964745) (lf 114358336651272) (lf 48933166964745) (lf 48933166964745)) (lf 2039929) (lf 94567060045864)))) (node (node (node (node (lf 155659) (lf 102263641554996) (lf 155659) (lf 155659)) (node (lf 11476983971) (lf 8043735273822407524396) (lf 11476983971) (lf 11476983971)) (node (lf 1495254455082893380) (lf 7453151215494289850380) (lf 1495254455082893380) (lf 1495254455082893380)) (lf 14093884496544902529118)) (node (node (lf 80999653353768227677749252) (lf 102265050841116) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228243495) (lf 8043699250522946633782) (lf 4228243495) (lf 4228243495)) (node (lf 14564352151) (lf 936845489448812564) (lf 14564352151) (lf 14564352151)) (lf 3211559)) (node (node (lf 12013707411) (lf 112163071557696) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 8486457149184428113996) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825364451407) (lf 8191327230915257237530) (lf 69825364451407) (lf 69825364451407)) (lf 3391829)) (node (node (lf 103914386186381) (lf 8043645193033766928412) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691389105) (lf 6493929528659879837704) (lf 106115691389105) (lf 106115691389105)) (node (lf 1957999) (lf 972874282441408560) (lf 1957999) (lf 1957999)) (lf 327691))) (node (node (node (lf 1335435) (lf 1116992771199516683) (lf 1335435) (lf 1335435)) (node (lf 819750800901554310) (lf 954865381221548084) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 7449731143) (lf 8781343810401557757964) (lf 7449731143) (lf 7449731143)) (lf 3482023)) (node (node (lf 385041) (lf 14227767336) (lf 385041) (lf 385041)) (node (lf 3288703017) (lf 7822284280641524072506) (lf 3288703017) (lf 3288703017)) (node (lf 1108004269683425430) (lf 936857584076898324) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 3506477)) (node (node (lf 954848892909928580) (lf 123158993305676) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124557991190806554) (lf 8486511200076538052698) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 193520556818464) (lf 114359947264032) (lf 193520556818464) (lf 193520556818464)) (lf 3342687)) (node (node (lf 2214846487) (lf 94566456066088) (lf 2214846487) (lf 2214846487)) (node (lf 9445602264933327044768) (lf 936836692550352904) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1007735) (lf 972886383511928902) (lf 1007735) (lf 1007735)) (lf 14227767307))) (node (node (node (lf 1155205) (lf 1116998268757737483) (lf 1155205) (lf 1155205)) (node (lf 11745452195) (lf 136347495497780) (lf 11745452195) (lf 11745452195)) (node (lf 114912791199888) (lf 7305766414088694906892) (lf 114912791199888) (lf 114912791199888)) (lf 3162383)) (node (node (lf 1695883) (lf 136350985551916) (lf 1695883) (lf 1695883)) (node (lf 3959873587) (lf 954865384040333370) (lf 3959873587) (lf 3959873587)) (node (lf 52232909840411) (lf 792716002353086486) (lf 52232909840411) (lf 52232909840411)) (lf 3506491)) (node (node (lf 50031738740763) (lf 15436071014) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559197) (lf 101166210785318) (lf 12953559197) (lf 12953559197)) (node (lf 141302345375905) (lf 1071957877524906022) (lf 141302345375905) (lf 141302345375905)) (lf 3506545)) (node (node (lf 12819095703) (lf 112158642372648) (lf 12819095703) (lf 12819095703)) (node (lf 11953868501719538221060) (lf 101164197117960) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 2023543) (lf 118761215164484) (lf 2023543) (lf 2023543)) (lf 837755301926486044))) (node (node (node (lf 9740205152083120300038) (lf 1117009263874179083) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 12684992683) (lf 123153758814260) (lf 12684992683) (lf 12684992683)) (node (lf 14698569875) (lf 7305604288900155785236) (lf 14698569875) (lf 14698569875)) (lf 3162395)) (node (node (lf 10805715085) (lf 112162400469046) (lf 10805715085) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 8043735284817523802176) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14832853205) (lf 720660607338283034) (lf 14832853205) (lf 14832853205)) (lf 3211591)) (node (node (lf 8043618171440365453450) (lf 6863008536317934354460) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115691372703) (lf 7305541231908302716936) (lf 106115691372703) (lf 106115691372703)) (node (lf 15503777959) (lf 891806189405896746) (lf 15503777959) (lf 15503777959)) (lf 3416479)) (node (node (lf 123705863938193) (lf 8264961094718503436332) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 7969885227341442498568) (lf 1663051) (lf 1663051)) (lf 206716307144792) (lf 123151745089547)))) (node (node (node (node (lf 548883) (lf 112155286732811) (lf 548883) (lf 548883)) (node (lf 1417349) (lf 9150566939844758159404) (lf 1417349) (lf 1417349)) (node (lf 114912724082829) (lf 8781316788803793485836) (lf 114912724082829) (lf 114912724082829)) (lf 17249018081)) (node (node (lf 95118293082253) (lf 116558702215196) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879702695) (lf 8043735279319965663286) (lf 11879702695) (lf 11879702695)) (node (lf 16577667271) (lf 891813891221798932) (lf 16577667271) (lf 16577667271)) (lf 3326247)) (node (node (lf 14161207443) (lf 126456722931776) (lf 14161207443) (lf 14161207443)) (node (lf 136352328261814) (lf 8486484170782192386124) (lf 136352328261814) (lf 136352328261814)) (node (lf 12913288357382577569822) (lf 7305658338692754096160) (lf 12913288357382577569822) (lf 12913288357382577569822)) (lf 3178841)) (node (node (lf 103914654638221) (lf 1008892084880998428) (lf 103914654638221) (lf 103914654638221)) (node (lf 141300197744801) (lf 7453160220494521352200) (lf 141300197744801) (lf 141300197744801)) (node (lf 69826438291535) (lf 8191246178216592326704) (lf 69826438291535) (lf 69826438291535)) (lf 425991))) (node (node (node (lf 1597603) (lf 918836583665713163) (lf 1597603) (lf 1597603)) (node (lf 8486322024707295297670) (lf 1116994970222805044) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14966989007) (lf 7453205258689818394636) (lf 14966989007) (lf 14966989007)) (lf 3178761)) (node (node (lf 385035) (lf 16643981352) (lf 385035) (lf 385035)) (node (lf 91880723694654925561987088) (lf 864793391492759610) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 53332287332425) (lf 972891878654148628) (lf 53332287332425) (lf 53332287332425)) (lf 3424565)) (node (node (lf 116558702747780) (lf 119860995244116) (lf 116558702747780) (lf 116558702747780)) (node (lf 105015911276715) (lf 1117012562812010586) (lf 105015911276715) (lf 105015911276715)) (node (lf 123710025212065) (lf 7969885240535582031904) (lf 123710025212065) (lf 123710025212065)) (lf 3473761)) (node (node (lf 4228112411) (lf 119852807651368) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 7305658325498614562824) (lf 5033730115) (lf 5033730115)) (node (lf 1007667) (lf 122059750834270) (lf 1007667) (lf 1007667)) (lf 15033171979))) (node (node (node (lf 188423) (lf 8456306699) (lf 188423) (lf 188423)) (node (lf 1417261) (lf 1117004865827602484) (lf 1417261) (lf 1417261)) (node (lf 1728595) (lf 114358605086732) (lf 1728595) (lf 1728595)) (lf 3293455)) (node (node (lf 1433759) (lf 12885426228) (lf 1433759) (lf 1433759)) (node (lf 12282388627) (lf 981886981804605498) (lf 12282388627) (lf 12282388627)) (node (lf 12765696388194831515674) (lf 114361558548502) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3309887)) (node (node (lf 87421711769747) (lf 7084324429206577840156) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356244535) (lf 114361021456432) (lf 35738356244535) (lf 35738356244535)) (node (lf 9445746397716005126304) (lf 999890383050145830) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 3252619)) (node (node (lf 1318945) (lf 119855223881768) (lf 1318945) (lf 1318945)) (node (lf 12027736542807803314182) (lf 972878683709308936) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 8523800679) (lf 8191327255104513048646) (lf 8523800679) (lf 8523800679)) (lf 954848888546885643))) (node (node (node (lf 9195012228) (lf 1117012563684425818) (lf 9195012228) (lf 9195012228)) (node (lf 11879686285) (lf 7822257256844736544822) (lf 11879686285) (lf 11879686285)) (node (lf 12544308436063486623812) (lf 720657308803399700) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3293467)) (node (node (lf 11879456905) (lf 136351656640566) (lf 11879456905) (lf 11879456905)) (node (lf 105015777091751) (lf 954868682575216704) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101305037) (lf 828759098794573850) (lf 15101305037) (lf 15101305037)) (lf 3342663)) (node (node (lf 18143888236557) (lf 8264961085922410414108) (lf 18143888236557) (lf 18143888236557)) (node (lf 864796144299327662) (lf 5903624711100845686792) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 1108016365720617126) (lf 8781623050071129653290) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3539325)) (node (node (lf 1008911880453079196) (lf 8043618180232095678508) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12175256455500754599946) (lf 999913475613114376) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 141303956054201) (lf 8456044555)))) (node (node (node (node (lf 1138821) (lf 136348502523956) (lf 1138821) (lf 1138821)) (node (lf 56628540153895) (lf 918834384642424884) (lf 56628540153895) (lf 56628540153895)) (node (lf 990906280989769868) (lf 6272586616372495335436) (lf 990906280989769868) (lf 990906280989769868)) (lf 3162371)) (node (node (lf 112710479093893) (lf 136349911810076) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819226795) (lf 954863185017077814) (lf 12819226795) (lf 12819226795)) (node (lf 14967005335) (lf 1071957876316946452) (lf 14967005335) (lf 14967005335)) (lf 3195179)) (node (node (lf 1220629) (lf 14227767368) (lf 1220629) (lf 1220629)) (node (lf 16644571321) (lf 1008918475173527628) (lf 16644571321) (lf 16644571321)) (node (lf 15101321375) (lf 7305703374689027883040) (lf 15101321375) (lf 15101321375)) (lf 3391835)) (node (node (lf 6936696433977169445004) (lf 954848891365916700) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115288670369) (lf 5903651732698609958920) (lf 106115288670369) (lf 106115288670369)) (node (lf 7449976881) (lf 972881985465417790) (lf 7449976881) (lf 7449976881)) (lf 12482723851))) (node (node (node (lf 4630585349) (lf 981886979388424203) (lf 4630585349) (lf 4630585349)) (node (lf 1400875) (lf 954868679756480564) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 7453232280287582666764) (lf 16040714443) (lf 16040714443)) (lf 3293449)) (node (node (lf 81605370723245044590002182) (lf 102266124582956) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995961004) (lf 102263037689914) (lf 105564995961004) (lf 105564995961004)) (node (lf 1549291054346960968) (lf 8781623037976501747732) (lf 1549291054346960968) (lf 1549291054346960968)) (lf 3359031)) (node (node (lf 1252030384766599174) (lf 14228111444) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 855787295844221082) (lf 909804098395127820) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 123710025113761) (lf 828759099599880230) (lf 123710025113761) (lf 123710025113761)) (lf 3424615)) (node (node (lf 6375858207) (lf 981884780365135912) (lf 6375858207) (lf 6375858207)) (node (lf 14161600707) (lf 7305676339897124077576) (lf 14161600707) (lf 14161600707)) (node (lf 111830139851395718072385586) (lf 999903577189679166) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 16643981323))) (node (node (node (lf 1237127) (lf 1117004866834595916) (lf 1237127) (lf 1237127)) (node (lf 1351139265060642858) (lf 1035944469373550644) (lf 1351139265060642858) (lf 1351139265060642858)) (node (lf 1745107) (lf 8781559983183671934988) (lf 1745107) (lf 1745107)) (lf 3227925)) (node (node (lf 1187857) (lf 14630469684) (lf 1187857) (lf 1187857)) (node (lf 169332575739954) (lf 954868679756546112) (lf 169332575739954) (lf 169332575739954)) (node (lf 122610245001371) (lf 972859988790247446) (lf 122610245001371) (lf 122610245001371)) (lf 3440961)) (node (node (lf 120407060603027) (lf 837755296490618908) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216705591) (lf 122059750285406) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024035) (lf 972891879862108198) (lf 6913024035) (lf 6913024035)) (lf 3449251)) (node (node (lf 53330676293661) (lf 918828887084269612) (lf 53330676293661) (lf 53330676293661)) (node (lf 15503777987) (lf 936853185225015304) (lf 15503777987) (lf 15503777987)) (lf 16712130743) (lf 1008892084880637963))) (node (node (node (lf 352267) (lf 123153758814219) (lf 352267) (lf 352267)) (node (lf 1433647) (lf 837769594705231926) (lf 1433647) (lf 1433647)) (node (lf 12544308436063486509076) (lf 828753600833699860) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3473693)) (node (node (lf 14027202705) (lf 112162668904506) (lf 14027202705) (lf 14027202705)) (node (lf 105015642841239) (lf 9150593972437638709312) (lf 105015642841239) (lf 105015642841239)) (node (lf 14832738461) (lf 114361558581274) (lf 14832738461) (lf 14832738461)) (lf 3244363)) (node (node (lf 1279039888305635340) (lf 7822257242551085383708) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 860289795624386718) (lf 666607516205088776) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1949898) (lf 114361558761520) (lf 1949898) (lf 1949898)) (lf 3441023)) (node (node (lf 2886000675) (lf 8486367059599694495788) (lf 2886000675) (lf 2886000675)) (node (lf 13758980291) (lf 5903624713299868942348) (lf 13758980291) (lf 13758980291)) (lf 1007707) (lf 864785695515344940))))) (node (node (node (node (node (lf 286725) (lf 1116987273641295883) (lf 286725) (lf 286725)) (node (lf 1368227) (lf 7822338316140471222316) (lf 1368227) (lf 1368227)) (node (lf 8043708269824413548682) (lf 7010429357724455305228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 1810621)) (node (node (lf 1663115) (lf 94568469331996) (lf 1663115) (lf 1663115)) (node (lf 3154468903) (lf 9150449851752004452406) (lf 3154468903) (lf 3154468903)) (node (lf 120960574963860) (lf 828759098391920660) (lf 120960574963860) (lf 120960574963860)) (lf 3244321)) (node (node (lf 1812127763) (lf 136351925076026) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 119855223881800) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690034719) (lf 936857584479551514) (lf 53332690034719) (lf 53332690034719)) (lf 3457357)) (node (node (lf 121506840682651) (lf 864776895194464284) (lf 121506840682651) (lf 121506840682651)) (node (lf 175926222913568) (lf 5682272789415183171592) (lf 175926222913568) (lf 175926222913568)) (node (lf 893005) (lf 936853187909369904) (lf 893005) (lf 893005)) (lf 10469212171))) (node (node (node (lf 1335431) (lf 954863182198259723) (lf 1335431) (lf 1335431)) (node (lf 88859811120685952352403462) (lf 100064014286900) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989323) (lf 936833394283855884) (lf 6375989323) (lf 6375989323)) (lf 3260675)) (node (node (lf 7527046286980775231620) (lf 12885426216) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1450033) (lf 1116992771602710582) (lf 1450033) (lf 1450033)) (node (lf 1108007568621060294) (lf 114359141957652) (lf 1108007568621060294) (lf 1108007568621060294)) (lf 3391789)) (node (node (lf 117108525670547) (lf 1032264) (lf 117108525670547) (lf 117108525670547)) (node (lf 11585104751532957909018) (lf 9150593983432754987092) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 53332690018337) (lf 972878685319921696) (lf 53332690018337) (lf 53332690018337)) (lf 3211615)) (node (node (lf 8117414157133615890572) (lf 1008892086894460956) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933595545776) (lf 828750301493461000) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 974965) (lf 122058139484228) (lf 974965) (lf 974965)) (lf 13691314252))) (node (node (node (lf 10000343173) (lf 954868679756480523) (lf 10000343173) (lf 10000343173)) (node (lf 11745468587) (lf 116553870278708) (lf 11745468587) (lf 11745468587)) (node (lf 123709085556881) (lf 101164465553420) (lf 123709085556881) (lf 123709085556881)) (lf 3260685)) (node (node (lf 1695889) (lf 119858310889516) (lf 1695889) (lf 1695889)) (node (lf 1466419) (lf 8043735281518988918842) (lf 1466419) (lf 1466419)) (node (lf 136904298930389) (lf 828753600967917590) (lf 136904298930389) (lf 136904298930389)) (lf 3391803)) (node (node (lf 819742003734659206) (lf 126458870415456) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685107373) (lf 909809595953266710) (lf 12685107373) (lf 12685107373)) (node (lf 141302345441489) (lf 114361558679590) (lf 141302345441489) (lf 141302345441489)) (lf 3441009)) (node (node (lf 10671579287) (lf 105561572507688) (lf 10671579287) (lf 10671579287)) (node (lf 46734412161093) (lf 936845488643506184) (lf 46734412161093) (lf 46734412161093)) (node (lf 991349) (lf 972886377069330500) (lf 991349) (lf 991349)) (lf 819740897712504843))) (node (node (node (lf 9740061023700435124228) (lf 981901276328181844) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 11879686315) (lf 119855223881780) (lf 11879686315) (lf 11879686315)) (node (lf 1728707) (lf 7305586274501646270484) (lf 1728707) (lf 1728707)) (lf 3277079)) (node (node (lf 3288473609) (lf 102266795671606) (lf 3288473609) (lf 3288473609)) (node (lf 65425170161687) (lf 8265060184905422045248) (lf 65425170161687) (lf 65425170161687)) (node (lf 990912328639266970) (lf 972891878788366358) (lf 990912328639266970) (lf 990912328639266970)) (lf 3195205)) (node (node (lf 6862900449933387776138) (lf 981870486713958428) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691405487) (lf 6272523563778688778248) (lf 106115691405487) (lf 106115691405487)) (node (lf 16040911047) (lf 101166478819370) (lf 16040911047) (lf 16040911047)) (lf 3219847)) (node (node (lf 106113677910173) (lf 7527091331768779194412) (lf 106113677910173) (lf 106113677910173)) (node (lf 48933166948361) (lf 972852292208853000) (lf 48933166948361) (lf 48933166948361)) (lf 1693419988264583256) (lf 102258474024971)))) (node (node (node (node (lf 286731) (lf 102258474123275) (lf 286731) (lf 286731)) (node (lf 12013854883) (lf 8265096202707324796972) (lf 12013854883) (lf 12013854883)) (node (lf 1495254455082893324) (lf 936830095748923404) (lf 1495254455082893324) (lf 1495254455082893324)) (lf 14093884496544902529086)) (node (node (lf 81000833945388945089052676) (lf 105563585773596) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 8265060179407863906358) (lf 7449468967) (lf 7449468967)) (node (lf 14967054535) (lf 7969786154746709934100) (lf 14967054535) (lf 14967054535)) (lf 3227943)) (node (node (lf 14161191059) (lf 116561118134336) (lf 14161191059) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 9150539935839179931724) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451359) (lf 8781623041275036631066) (lf 69825364451359) (lf 69825364451359)) (lf 3424597)) (node (node (lf 121506572230797) (lf 8265006121918684200988) (lf 121506572230797) (lf 121506572230797)) (node (lf 106115691389089) (lf 828744803935240200) (lf 106115691389089) (lf 106115691389089)) (node (lf 8523735143) (lf 999895880608284720) (lf 8523735143) (lf 8523735143)) (lf 1138728))) (node (node (node (lf 1597579) (lf 100064014286859) (lf 1597579) (lf 1597579)) (node (lf 1035923583015338118) (lf 981886979388424244) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 6493974566855176880140) (lf 7449862223) (lf 7449862223)) (lf 3514795)) (node (node (lf 647185) (lf 14630469672) (lf 647185) (lf 647185)) (node (lf 4362477613) (lf 8043645209526441345082) (lf 4362477613) (lf 4362477613)) (node (lf 1108007568620961942) (lf 7969885233938512265236) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 3309873)) (node (node (lf 116558702747794) (lf 126457528238156) (lf 116558702747794) (lf 116558702747794)) (node (lf 105016045559979) (lf 9150593986731289870426) (lf 105016045559979) (lf 105016045559979)) (node (lf 193520556769312) (lf 972865486348386336) (lf 193520556769312) (lf 193520556769312)) (lf 3375457)) (node (node (lf 4228128799) (lf 102258474123304) (lf 4228128799) (lf 4228128799)) (node (lf 9445602263833815416992) (lf 7969714090555602108424) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 974931) (lf 999907981276201030) (lf 974931) (lf 974931)) (lf 14630838362))) (node (node (node (lf 1220741) (lf 105561572507659) (lf 1220741) (lf 1220741)) (node (lf 12550791339) (lf 8456306740) (lf 12550791339) (lf 12550791339)) (node (lf 1008921229322190992) (lf 7453340366678639755276) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3211535)) (node (node (lf 1302663) (lf 11543756844) (lf 1302663) (lf 1302663)) (node (lf 3959840803) (lf 8265123232001670463546) (lf 3959840803) (lf 3959840803)) (node (lf 12765696389844703002698) (lf 855785094336987158) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3522875)) (node (node (lf 85231410240267290920763402) (lf 16644030584) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12684992669) (lf 101166210834470) (lf 12684992669) (lf 12684992669)) (node (lf 9445746397716005191888) (lf 891803990382641190) (lf 9445746397716005191888) (lf 9445746397716005191888)) (lf 3539313)) (node (node (lf 14966579351) (lf 1008922871206674472) (lf 14966579351) (lf 14966579351)) (node (lf 56630151028807) (lf 891813890416492552) (lf 56630151028807) (lf 56630151028807)) (node (lf 8523817079) (lf 122059750096964) (lf 8523817079) (lf 8523817079)) (lf 864776894657298443))) (node (node (node (lf 79174032212100) (lf 116556688949259) (lf 79174032212100) (lf 79174032212100)) (node (lf 11611234445) (lf 126452293746740) (lf 11611234445) (lf 11611234445)) (node (lf 1744981) (lf 7969687075554907602964) (lf 1744981) (lf 1744981)) (lf 3195163)) (node (node (lf 11879456909) (lf 116560447045686) (lf 11879456909) (lf 11879456909)) (node (lf 105015777091763) (lf 8265096213702441074752) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853197) (lf 7305631313796454940698) (lf 14832853197) (lf 14832853197)) (lf 3227975)) (node (node (lf 8043618172539877081226) (lf 7084369465202851627036) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 105015911309487) (lf 7969624018563054534664) (lf 105015911309487) (lf 105015911309487)) (node (lf 135805726941383) (lf 114360618352682) (lf 135805726941383) (lf 135805726941383)) (lf 3441021)) (node (node (lf 123708011454621) (lf 819749698637578284) (lf 123708011454621) (lf 123708011454621)) (node (lf 99739700883462732043010058) (lf 936859782294880264) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17249018103) (lf 136348502523944)))) (node (node (node (node (lf 548899) (lf 116553870114827) (lf 548899) (lf 548899)) (node (lf 11544051844) (lf 981879285223211052) (lf 11544051844) (lf 11544051844)) (node (lf 121510062301325) (lf 675616914483101708) (lf 121510062301325) (lf 121510062301325)) (lf 17249018049)) (node (node (lf 112710479126669) (lf 119857237147676) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819243183) (lf 8265096208204882935862) (lf 12819243183) (lf 12819243183)) (node (lf 14564253847) (lf 114361558532116) (lf 14564253847) (lf 14564253847)) (lf 3424553)) (node (node (lf 12013756563) (lf 136352327729216) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 9150566957436944203852) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101321435) (lf 7969741125347505913888) (lf 15101321435) (lf 15101321435)) (lf 3227993)) (node (node (lf 121506840682637) (lf 9150503880653881835548) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115557171377) (lf 936831194992132104) (lf 106115557171377) (lf 106115557171377)) (node (lf 16040911055) (lf 972891880533196848) (lf 16040911055) (lf 16040911055)) (lf 1105972))) (node (node (node (lf 7158066364012550996100) (lf 954865384644313146) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786663433) (lf 102263037575220) (lf 26940786663433) (lf 26940786663433)) (node (lf 16040730831) (lf 7969714092754625363980) (lf 16040730831) (lf 16040730831)) (lf 3211529)) (node (node (lf 647179) (lf 1032232) (lf 647179) (lf 647179)) (node (lf 106114751783085) (lf 954865381221662778) (lf 106114751783085) (lf 106114751783085)) (node (lf 66526963769429) (lf 999913476418420756) (lf 66526963769429) (lf 66526963769429)) (lf 3473717)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (node (lf 105015911276699) (lf 1117015861346893920) (lf 105015911276699) (lf 105015911276699)) (node (lf 123710025179345) (lf 972891879459455008) (lf 123710025179345) (lf 123710025179345)) (lf 3490145)) (node (node (lf 6375596059) (lf 123151745187880) (lf 6375596059) (lf 6375596059)) (node (lf 6644342851) (lf 936839991085285384) (lf 6644342851) (lf 6644342851)) (node (lf 811091) (lf 891817184522174526) (lf 811091) (lf 811091)) (lf 15436144742))) (node (node (node (lf 319495) (lf 954875276826345483) (lf 319495) (lf 319495)) (node (lf 26941055131661) (lf 112158642372660) (lf 26941055131661) (lf 26941055131661)) (node (lf 6107603027) (lf 936857583540027404) (lf 6107603027) (lf 6107603027)) (lf 3326223)) (node (node (lf 1695903) (lf 589876) (lf 1695903) (lf 1695903)) (node (lf 12550824099) (lf 9150593969139103825978) (lf 12550824099) (lf 12550824099)) (node (lf 121510733439131) (lf 7305766419586253045782) (lf 121510733439131) (lf 121510733439131)) (lf 3350935)) (node (node (lf 102815008792731) (lf 7822194192156302082076) (lf 102815008792731) (lf 102815008792731)) (node (lf 69823350956091) (lf 972874284790382640) (lf 69823350956091) (lf 69823350956091)) (node (lf 9445746397715736690848) (lf 936857585284857894) (lf 9445746397715736690848) (lf 9445746397715736690848)) (lf 3375481)) (node (node (lf 35736342749213) (lf 1117015860944044072) (lf 35736342749213) (lf 35736342749213)) (node (lf 12027736546106405347334) (lf 999900281473581064) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 8523800631) (lf 8781623067663315697738) (lf 8523800631) (lf 8523800631)) (lf 981870486713761803))) (node (node (node (lf 1138699) (lf 119855223881739) (lf 1138699) (lf 1138699)) (node (lf 103915728511117) (lf 8043618185729653817398) (lf 103915728511117) (lf 103915728511117)) (node (lf 12544308436063486623764) (lf 7305631310497920057364) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3375389)) (node (node (lf 14026940553) (lf 12214845494) (lf 14026940553) (lf 14026940553)) (node (lf 105015777091735) (lf 8265123235300205346880) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101304989) (lf 936845489851465754) (lf 15101304989) (lf 15101304989)) (lf 3457353)) (node (node (lf 15944730714125) (lf 9150404801462079504412) (lf 15944730714125) (lf 15944730714125)) (node (lf 864796144299327646) (lf 6124985639985762959368) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 2040039) (lf 855785096081817648) (lf 2040039) (lf 2040039)) (lf 3359103)) (node (node (lf 8265006124671624773776) (lf 837764097147093036) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 120410416455883) (lf 1071971069651173384) (lf 120410416455883) (lf 120410416455883)) (lf 16711884985) (lf 94561490010123)))) (node (node (node (node (lf 1204357) (lf 136347495333899) (lf 1204357) (lf 1204357)) (node (lf 56628003266595) (lf 954863182198259764) (lf 56628003266595) (lf 56628003266595)) (node (lf 120960038027404) (lf 7010456379322219577356) (lf 120960038027404) (lf 120960038027404)) (lf 3187075)) (node (node (lf 112711552966797) (lf 10470015004) (lf 112711552966797) (lf 112711552966797)) (node (lf 16040452267) (lf 8265123229802647207990) (lf 16040452267) (lf 16040452267)) (node (lf 14161600663) (lf 7305766418486741418004) (lf 14161600663) (lf 14161600663)) (lf 3244331)) (node (node (lf 46731190509587) (lf 14630469704) (lf 46731190509587) (lf 46731190509587)) (node (lf 1531963) (lf 1117004866230616140) (lf 1531963) (lf 1531963)) (node (lf 14967070927) (lf 855785095008075808) (lf 14967070927) (lf 14967070927)) (lf 3440987)) (node (node (lf 8117288054694580748428) (lf 8265123215508996046876) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 141300197695665) (lf 828747002958528520) (lf 141300197695665) (lf 141300197695665)) (node (lf 24696963180) (lf 108863999754308) (lf 24696963180) (lf 24696963180)) (lf 12483387450))) (node (node (node (lf 1409392645) (lf 1116994970222805003) (lf 1409392645) (lf 1409392645)) (node (lf 90067113590792198824411146) (lf 981890277923356724) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14966972615) (lf 7453250294686092181516) (lf 14966972615) (lf 14966972615)) (lf 3326217)) (node (node (lf 1187979) (lf 105564659515436) (lf 1187979) (lf 1187979)) (node (lf 97318457409680) (lf 7822338323837052616762) (lf 97318457409680) (lf 97318457409680)) (node (lf 1549304248956297300) (lf 693636810550755350) (lf 1549304248956297300) (lf 1549304248956297300)) (lf 3408183)) (node (node (lf 1252030385236402182) (lf 123159932829786) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 855787295844155546) (lf 909804098797781004) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 141302345490593) (lf 855785095410728998) (lf 141302345490593) (lf 141302345490593)) (lf 3457383)) (node (node (lf 10805829787) (lf 1116992771199516712) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 936842190108573704) (lf 14161633475) (lf 14161633475)) (node (lf 2023635) (lf 936857586895470654) (lf 2023635) (lf 2023635)) (lf 16644137080))) (node (node (node (lf 1368199) (lf 1117004865827602443) (lf 1368199) (lf 1368199)) (node (lf 11068532859376786292748) (lf 1117009263874179124) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14698586323) (lf 8191327223218675843084) (lf 14698586323) (lf 14698586323)) (lf 3326229)) (node (node (lf 1140957193) (lf 15033172020) (lf 1140957193) (lf 1140957193)) (node (lf 1387172460461703188) (lf 1008911876090298432) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 120410684874907) (lf 999881586957123606) (lf 120410684874907) (lf 120410684874907)) (lf 3473729)) (node (node (lf 120409073885339) (lf 864776894657495068) (lf 120409073885339) (lf 120409073885339)) (node (lf 96111964126363120197550110) (lf 5460866824533992112136) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 999913477626380326) (lf 1892455) (lf 1892455)) (lf 3473785)) (node (node (lf 10625612834976808796176) (lf 981879282806980652) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 1035941177349128326) (lf 7969849198544423469064) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2023655) (lf 1116978478555529244))) (node (node (node (lf 614411) (lf 1117019160485757030) (lf 614411) (lf 614411)) (node (lf 3288719403) (lf 7527136373262611120182) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 747678906567671828) (lf 119311307530389) (lf 119311307530389)) (lf 3490077)) (node (node (lf 7674638256168252833928) (lf 116560715481146) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015642742935) (lf 1008911878103760960) (lf 105015642742935) (lf 105015642742935)) (node (lf 8265136760400524181660) (lf 972878684917268506) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3260747)) (node (node (lf 1279038238836817932) (lf 8043618171436002656284) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 1581121) (lf 7305577260705321746440) (lf 1581121) (lf 1581121)) (node (lf 1949866) (lf 972878686393663536) (lf 1949866) (lf 1949866)) (lf 3506559)) (node (node (lf 3422871587) (lf 9150449846254446313516) (lf 3422871587) (lf 3422871587)) (node (lf 14698520779) (lf 6124985642184786214924) (lf 14698520779) (lf 14698520779)) (lf 1007675) (lf 864785690750451723))))) (node (node (node (node (node (lf 548869) (lf 94566456066059) (lf 548869) (lf 548869)) (node (lf 1400995) (lf 8043699245025388494892) (lf 1400995) (lf 1400995)) (node (lf 1679437) (lf 666609715228344332) (lf 1679437) (lf 1679437)) (lf 17181671612)) (node (node (lf 1155085) (lf 10469408796) (lf 1155085) (lf 1155085)) (node (lf 4228243499) (lf 864791192469504054) (lf 4228243499) (lf 4228243499)) (node (lf 120960776315028) (lf 7010555462912068419604) (lf 120960776315028) (lf 120960776315028)) (lf 3277089)) (node (node (lf 10134659219) (lf 12483280954) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 123153758814280) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825498701903) (lf 7969885237237047148570) (lf 69825498701903) (lf 69825498701903)) (lf 3490125)) (node (node (lf 86322065875085) (lf 7527136358968959959068) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421881) (lf 5903633718300100444168) (lf 106115691421881) (lf 106115691421881)) (node (lf 892973) (lf 891809487940780080) (lf 892973) (lf 892973)) (lf 10470121500))) (node (node (node (lf 1597575) (lf 981884780365135883) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 864793387331960884) (lf 127005875298467) (lf 127005875298467)) (node (lf 7449731147) (lf 7969687071156861091852) (lf 7449731147) (lf 7449731147)) (lf 3318163)) (node (node (lf 139275) (lf 589864) (lf 139275) (lf 139275)) (node (lf 35737416622121) (lf 864793387868880954) (lf 35737416622121) (lf 35737416622121)) (node (lf 999917878626533526) (lf 972858889278619668) (lf 999917878626533526) (lf 999917878626533526)) (lf 3440941)) (node (node (lf 117108525670533) (lf 116561923440716) (lf 117108525670533) (lf 117108525670533)) (node (lf 11585104751532957843482) (lf 1008922873220038740) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 193520556818520) (lf 7305766425083811184672) (lf 193520556818520) (lf 193520556818520)) (lf 3277151)) (node (node (lf 1302559) (lf 1116978477951549468) (lf 1302559) (lf 1302559)) (node (lf 9445602264933595545760) (lf 720650711733633032) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 958547) (lf 909835988728627270) (lf 958547) (lf 958547)) (lf 13690830859))) (node (node (node (lf 1122437) (lf 981890277923356683) (lf 1122437) (lf 1122437)) (node (lf 11611234467) (lf 119852807815220) (lf 11611234467) (lf 11611234467)) (node (lf 123159329751244) (lf 891813890684928012) (lf 123159329751244) (lf 123159329751244)) (lf 3293453)) (node (node (lf 1302667) (lf 123156845821996) (lf 1302667) (lf 1302667)) (node (lf 3691421747) (lf 8265096210403906191418) (lf 3691421747) (lf 3691421747)) (node (lf 136354476007636) (lf 747680006079299606) (lf 136354476007636) (lf 136354476007636)) (lf 3440955)) (node (node (lf 1269787) (lf 136354475212896) (lf 1269787) (lf 1269787)) (node (lf 12685107357) (lf 855771897982861344) (lf 12685107357) (lf 12685107357)) (node (lf 123709622460577) (lf 972878685722574886) (lf 123709622460577) (lf 123709622460577)) (lf 3457393)) (node (node (lf 12819095707) (lf 981896874993221672) (lf 12819095707) (lf 12819095707)) (node (lf 42336097181701) (lf 7969786148149640167432) (lf 42336097181701) (lf 42336097181701)) (node (lf 958549) (lf 999907975236206660) (lf 958549) (lf 958549)) (lf 837755301658050588))) (node (node (node (lf 9740205138888510980100) (lf 1008922873824018516) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 103915728511147) (lf 1035951066443415604) (lf 103915728511147) (lf 103915728511147)) (node (lf 1728659) (lf 828747003763834900) (lf 1728659) (lf 1728659)) (lf 3293463)) (node (node (lf 3288604689) (lf 105565330604086) (lf 3288604689) (lf 3288604689)) (node (lf 11437512784544503578662) (lf 9150503900445091135552) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999919527894007962) (lf 8781623039076013375510) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342661)) (node (node (lf 8043492070650799079562) (lf 1116978477548339228) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691405471) (lf 828739306377019400) (lf 106115691405471) (lf 106115691405471)) (node (lf 16040911015) (lf 891813892698193962) (lf 16040911015) (lf 16040911015)) (lf 3375485)) (node (node (lf 123705863954589) (lf 7822239236948668891180) (lf 123705863954589) (lf 123705863954589)) (node (lf 1477229061188665412) (lf 1071931485487398920) (lf 1477229061188665412) (lf 1477229061188665412)) (lf 206716307161204) (lf 116553870016523)))) (node (node (node (node (lf 548875) (lf 102263909990452) (lf 548875) (lf 548875)) (node (lf 12013887651) (lf 954857687458938924) (lf 12013887651) (lf 12013887651)) (node (lf 1495254455082844172) (lf 7969660049559096819724) (lf 1495254455082844172) (lf 1495254455082844172)) (lf 14093884496544902398014)) (node (node (lf 81000834017446539126980612) (lf 10469572636) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 7449600047) (lf 9150503894947532996662) (lf 7449600047) (lf 7449600047)) (node (lf 16577716441) (lf 855785094202769428) (lf 16577716441) (lf 16577716441)) (lf 3260711)) (node (node (lf 10403111059) (lf 119859653066816) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 954875279644983372) (lf 136902151184567) (lf 136902151184567)) (node (lf 12913153249393756454942) (lf 828753601639006240) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 3490133)) (node (node (lf 88521223348365) (lf 9150449837458353291292) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744825) (lf 675614715459846152) (lf 141300197744825) (lf 141300197744825)) (node (lf 8523735119) (lf 936857585955946544) (lf 8523735119) (lf 8523735119)) (lf 11543830572))) (node (node (node (lf 1335443) (lf 864793387331960843) (lf 1335443) (lf 1335443)) (node (lf 1035927981061849222) (lf 1008908577555300404) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14027448523) (lf 720652910756888588) (lf 14027448523) (lf 14027448523)) (lf 3547567)) (node (node (lf 90119) (lf 15033172008) (lf 90119) (lf 90119)) (node (lf 4362477609) (lf 8265006138411358617658) (lf 4362477609) (lf 4362477609)) (node (lf 1108007568218308758) (lf 8191246162823429537812) (lf 1108007568218308758) (lf 1108007568218308758)) (lf 3375413)) (node (node (lf 116558232961156) (lf 136353133035596) (lf 116558232961156) (lf 116558232961156)) (node (lf 105016045559963) (lf 1008926171754922074) (lf 105016045559963) (lf 105016045559963)) (node (lf 123710025212121) (lf 999887084515262496) (lf 123710025212121) (lf 123710025212121)) (lf 3408225)) (node (node (lf 6375612447) (lf 112155286732840) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 828753600028393480) (lf 1597507) (lf 1597507)) (node (lf 974899) (lf 114362766786634) (lf 974899) (lf 974899)) (lf 14630469643))) (node (node (node (lf 1105927) (lf 136348502523976) (lf 1105927) (lf 1105927)) (node (lf 12550758563) (lf 981896874993221684) (lf 12550758563) (lf 12550758563)) (node (lf 123159329751184) (lf 7969849200743446724620) (lf 123159329751184) (lf 123159329751184)) (lf 3244303)) (node (node (lf 1433735) (lf 12214255668) (lf 1433735) (lf 1433735)) (node (lf 12550856883) (lf 8486484160886587736122) (lf 12550856883) (lf 12550856883)) (node (lf 12765696389844703002650) (lf 101165136642070) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3162431)) (node (node (lf 85232590831888008332066826) (lf 981870486713860124) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 864795044787617948) (lf 101166881923120) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 8302034753247350751392) (lf 114360349917222) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3359091)) (node (node (lf 14966841503) (lf 1008926169741606952) (lf 14966841503) (lf 14966841503)) (node (lf 12027628456416746422278) (lf 909828288926007304) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 8121147495) (lf 999917870841004100) (lf 8121147495) (lf 8121147495)) (lf 918820090991050763))) (node (node (node (lf 79174032212100) (lf 1008926169741606923) (lf 79174032212100) (lf 79174032212100)) (node (lf 103915460059277) (lf 136347898544180) (lf 103915460059277) (lf 103915460059277)) (node (lf 46734814781461) (lf 6493974571253223391252) (lf 46734814781461) (lf 46734814781461)) (lf 3244315)) (node (node (lf 14026940557) (lf 119858981978166) (lf 14026940557) (lf 14026940557)) (node (lf 101717107957927) (lf 8486457142587358347328) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 7969714100451206758426) (lf 14832853149) (lf 14832853149)) (lf 3260743)) (node (node (lf 1286173) (lf 7527091322972686172188) (lf 1286173) (lf 1286173)) (node (lf 105015911309471) (lf 5534689829625983565832) (lf 105015911309471) (lf 105015911309471)) (node (lf 131407143297191) (lf 936857585553293354) (lf 131407143297191) (lf 131407143297191)) (lf 3473789)) (node (node (lf 864779649745649808) (lf 7084387488397454164012) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 12175202411205714526218) (lf 7969903241739952013320) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 17249018073) (lf 136347495235595)))) (node (node (node (node (lf 77978150488493595035746308) (lf 119852807651339) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368103) (lf 1008900882987483180) (lf 1368103) (lf 1368103)) (node (lf 120960239378634) (lf 7453160222693544607756) (lf 120960239378634) (lf 120960239378634)) (lf 17248821441)) (node (node (lf 112711552868493) (lf 123155772080156) (lf 112711552868493) (lf 112711552868493)) (node (lf 16040468655) (lf 8486457137089800208438) (lf 16040468655) (lf 16040468655)) (node (lf 16577667223) (lf 972878684514615316) (lf 16577667223) (lf 16577667223)) (lf 3457321)) (node (node (lf 14161240211) (lf 12885934144) (lf 14161240211) (lf 14161240211)) (node (lf 16644513974) (lf 8486511192379956658252) (lf 16644513974) (lf 16644513974)) (node (lf 123710025195679) (lf 7305676353091263610912) (lf 123710025195679) (lf 123710025195679)) (lf 3277145)) (node (node (lf 103914386137229) (lf 918820094346887196) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115557171361) (lf 7969669054559328321544) (lf 106115557171361) (lf 106115557171361)) (node (lf 16040911023) (lf 999913478297468976) (lf 16040911023) (lf 16040911023)) (lf 1138740))) (node (node (node (lf 872488965) (lf 954865381221548043) (lf 872488965) (lf 872488965)) (node (lf 162730942472230) (lf 105557948629044) (lf 162730942472230) (lf 162730942472230)) (node (lf 13893198023) (lf 828753600296828940) (lf 13893198023) (lf 13893198023)) (lf 3227913)) (node (node (lf 647199) (lf 11543150636) (lf 647199) (lf 647199)) (node (lf 106114751766673) (lf 981886979388538938) (lf 106114751766673) (lf 106114751766673)) (node (lf 66526426865737) (lf 1071971070456479764) (lf 66526426865737) (lf 66526426865737)) (lf 3506485)) (node (node (lf 10256632915856606773254) (lf 126458065109076) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 105015911211163) (lf 666609718516678668) (lf 105015911211163) (lf 105015911211163)) (node (lf 123710025179297) (lf 999913477223727136) (lf 123710025179297) (lf 123710025179297)) (lf 3514795)) (node (node (lf 4228112407) (lf 136347495333928) (lf 4228112407) (lf 4228112407)) (node (lf 5033746499) (lf 7969741112153366380552) (lf 5033746499) (lf 5033746499)) (node (lf 811059) (lf 114361960529982) (lf 811059) (lf 811059)) (lf 15435874315))) (node (node (node (lf 581639) (lf 981896874993221643) (lf 581639) (lf 581639)) (node (lf 59926672416811) (lf 981901273039798324) (lf 59926672416811) (lf 59926672416811)) (node (lf 5704933395) (lf 936859782563315724) (lf 5704933395) (lf 5704933395)) (lf 3178773)) (node (node (lf 1695919) (lf 13690830900) (lf 1695919) (lf 1695919)) (node (lf 12550824083) (lf 1008908579568877626) (lf 12550824083) (lf 12550824083)) (node (lf 122610245066955) (lf 891795194289618966) (lf 122610245066955) (lf 122610245066955)) (lf 3375425)) (node (node (lf 120407194837147) (lf 8043555121041219354652) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956087) (lf 104465953628222) (lf 69823350956087) (lf 69823350956087)) (node (lf 9445746396616225063072) (lf 7969885243834116915238) (lf 9445746396616225063072) (lf 9445746396616225063072)) (lf 3408249)) (node (node (lf 35736342732817) (lf 136347898544168) (lf 35736342732817) (lf 35736342732817)) (node (lf 12027736546106338197510) (lf 1071957875511640072) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7986798647) (lf 999917878491463768) (lf 7986798647) (lf 7986798647)) (lf 981870490002604060))) (node (node (node (lf 106507) (lf 1117015861950873696) (lf 106507) (lf 106507)) (node (lf 12684992653) (lf 8264979114614571089974) (lf 12684992653) (lf 12684992653)) (node (lf 102762974708232082422267924) (lf 936836693355659284) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3391773)) (node (node (lf 11879587985) (lf 105565599039546) (lf 11879587985) (lf 11879587985)) (node (lf 101717107859607) (lf 9150566950839874437184) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832804045) (lf 101165405077530) (lf 14832804045) (lf 14832804045)) (lf 3162443)) (node (node (lf 18143888187405) (lf 819740902544556060) (lf 18143888187405) (lf 18143888187405)) (node (lf 864796144299262110) (lf 6493920521460625080328) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 2031846) (lf 101166881472560) (lf 2031846) (lf 2031846)) (lf 3383707)) (node (node (lf 1008911880453079184) (lf 864785691287486508) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 13893214411) (lf 5534689831825006821388) (lf 13893214411) (lf 13893214411)) (lf 1153058410315055288) (lf 819749693805658123)))) (node (node (node (node (lf 1335429) (lf 8456142859) (lf 1335429) (lf 1335429)) (node (lf 88858040197222780681601030) (lf 981884780365135924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 120960239378572) (lf 693631312992616460) (lf 120960239378572) (lf 120960239378572)) (lf 3195139)) (node (node (lf 6346382602072256233604) (lf 11543085096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12819226791) (lf 9150566945342316298294) (lf 12819226791) (lf 12819226791)) (node (lf 16577716423) (lf 936853186030321684) (lf 16577716423) (lf 16577716423)) (lf 3260715)) (node (node (lf 46731190509573) (lf 15033172040) (lf 46731190509573) (lf 46731190509573)) (node (lf 34638576050203) (lf 9150566961834990714964) (lf 34638576050203) (lf 34638576050203)) (node (lf 14967070879) (lf 101165807730720) (lf 14967070879) (lf 14967070879)) (lf 3490139)) (node (node (lf 8117414157133615939732) (lf 9150566931048665137180) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 141300197695649) (lf 7305604282303086018568) (lf 141300197695649) (lf 141300197695649)) (node (lf 202317522370608) (lf 111063023042628) (lf 202317522370608) (lf 202317522370608)) (lf 12885426187))) (node (node (node (lf 4630618117) (lf 102263037575179) (lf 4630618117) (lf 4630618117)) (node (lf 10994466657705893576714) (lf 1008911876090232884) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 16040714439) (lf 792710504794947596) (lf 16040714439) (lf 16040714439)) (lf 3178765)) (node (node (lf 1187975) (lf 11543314476) (lf 1187975) (lf 1187975)) (node (lf 864788446912544912) (lf 8043699252721969889338) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101272277) (lf 7305604289999667413014) (lf 15101272277) (lf 15101272277)) (lf 3424567)) (node (node (lf 10256632915856606773254) (lf 126458467762266) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 846779546229620890) (lf 792714906532446228) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890961617) (lf 101166210383910) (lf 123709890961617) (lf 123709890961617)) (lf 3285391)) (node (node (lf 10805829783) (lf 954865381221548072) (lf 10805829783) (lf 10805829783)) (node (lf 115462278529219) (lf 7969759126551875895304) (lf 115462278529219) (lf 115462278529219)) (node (lf 2023603) (lf 7969885257028256448574) (lf 2023603) (lf 2023603)) (lf 1106046))) (node (node (node (lf 1630343) (lf 112158642372619) (lf 1630343) (lf 1630343)) (node (lf 11068532859376786292748) (lf 116556688949300) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 14295916739) (lf 8781623033578455236620) (lf 14295916739) (lf 14295916739)) (lf 3162391)) (node (node (lf 2214731789) (lf 15435874356) (lf 2214731789) (lf 2214731789)) (node (lf 169332575739924) (lf 1116998268757803072) (lf 169332575739924) (lf 169332575739924)) (node (lf 999920078253867210) (lf 936857584211116054) (lf 999920078253867210) (lf 999920078253867210)) (lf 3506497)) (node (node (lf 120407194820755) (lf 85766739230748) (lf 120407194820755) (lf 120407194820755)) (node (lf 96114251527134608856825886) (lf 5534653800828964536328) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 61029808136231) (lf 8191327237512327004198) (lf 61029808136231) (lf 61029808136231)) (lf 3506553)) (node (node (lf 10625756950164884652048) (lf 94566456131628) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166964805) (lf 891787497708224520) (lf 48933166964805) (lf 48933166964805)) (lf 16577781943) (lf 1116978477548142603))) (node (node (node (lf 1155211) (lf 136348502573176) (lf 1155211) (lf 1155211)) (node (lf 3288719399) (lf 7822284278442500816950) (lf 3288719399) (lf 3288719399)) (node (lf 120960776315090) (lf 7305658332095684329492) (lf 120960776315090) (lf 120960776315090)) (lf 3522845)) (node (node (lf 1204243) (lf 119859250413626) (lf 1204243) (lf 1204243)) (node (lf 135802505322663) (lf 1116998269160849472) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 7969849208440028119066) (lf 1826911) (lf 1826911)) (lf 3342667)) (node (node (lf 1279039888305586188) (lf 8264979100320919928860) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 35738356162593) (lf 936830095480487944) (lf 35738356162593) (lf 35738356162593)) (node (lf 15973564586) (lf 1071957878195994672) (lf 15973564586) (lf 15973564586)) (lf 3539327)) (node (node (lf 6644097059) (lf 864785694911365164) (lf 6644097059) (lf 6644097059)) (node (lf 13893198019) (lf 6272559594774731063308) (lf 13893198019) (lf 13893198019)) (lf 208915397509228) (lf 918828887084204043))))))
set_option maxRecDepth 524288 in
private def p27796 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c205dc65101753a1e02180591d0d3cb607d843101b13cae07d8f0b8866036274dce9b011d198e14b82c08c9f014405d80510c9e1d4c3318f0b026d3ca61bf81dc9e4f01ec7614f258dd218ca3a6c74d0dc61b841c246eb8cda1baa791c40708953c861db83f28c47188c05d4f1f850a39d278ec0fb1e313c6e37586f98eca1be278cc0830522036278bc05d05260362754c1b300f23aa278ac0c501ae0af2789c2e30d213aa608282e31d851bb605d864f0ea61bb47544f11806e023a787c0c50581195632a80ba8a271824289413980a204e2786c0c101a60af2785c2e1045518c612b86308c97192c05d4e779cee08823a8c76b0ea216ea784c547089d3a96071823504fe1a42741c1a70182034c304836106fa0b02348c0511d4a1ca4348821f002200147414ea580a218ec3338ea48c47188c1114f078182034c1604f0584a60ae2781ce9f0cdd3a3e00b80bb1d1e187a350c7290d413c0606b844e8de71b543794e9b9d3602ea77fc04b04da3bf610382148c9b193405d4efb9d8e077277cc6370c8508f618f823c9def01ec11e4ee18b8a3b8277ac2a907093bce1aa83809de31de4362c76b0d893bbe02880e30356077409b8e9f0d091a7e39f869e9ddb03dc1604eb980fe03b41398eb89dd71d6436d4ee9852608aa773c5e71dcb17fc3ab876b0ed13b8e35a86978e921a5a316c62d0e1d3b862e685e69dbf1de438dc76b0e353b762e885e69db70abc1c047598eb61d62329c65301751c2e3b5870a9db3172416482dc9daf12fc2404ed585920b6a769c2cb06b60c92738c0eb1ce11dd63bb87751cc1196632c87650c693b4621a80d88c4f110429040e981d2189a760c5c91d8139ee02d81cb1cf53b061648ec08b270154328868f0176164c112469b847e02ec747869a9d9f1d8c34c4ecd808e01ca765c53509553b263a9868c9d8f1a1431bc7530c6d37ce02a82351be53b1602981389d87014c09f4ec185b6392c19246c38eee1b0a75fc0f90a8e07da75ec5c905b639742f34e13808a384a6f9c03900c919063b286408c6316ec2ff8df30e9d183e318860e9d7717143188e609d73012c04f4eb78eca1a6a311c6230d193ad60f683ac9d6701547554e9b8c961d8c31f462780fe010c04f461d8d121a4430e86270c661bc474d4eb18c9e02ea74dce9b00d13abe3a986ec9d5b14842524eab83f60882754c55f1d4f0edc1eb4ea580ca000c09b4ea3808e3832036c04500d93a86042842f01b13a7674e80ba9d3f1d4c3314e9d8cc6188e3a9864e827f02ec32786230cc604fa356c6270d593a6e00383d09ce301fc0c78e708cbf1d8c32f4e8b80a63a2a74cc0651ce702ec73986329d2f1cfc3384e95836204da749c29f06113a463b186888cdb1d9433646e98ec61ba2747c7650c991bf6338873f0df93a3634081de82d302040b44e8b820a3a2605d864f0c46198c09c4e8781d201b2742c10702891996332873f0d1d3a0e09b80650cbe1d8c3194e818d0639fe3b286589cfb189c3484e7b85ea051273cc0ed057939de34880bb0c4e194a0b6c08102d939d60fd821e82db043c0b64e738ec6192a738c049013d39be02e829f040a08aa3a3c59f0c5718ac3a34e6d9bca1792735c02100660852318c7750c621d9e3b385fe9bcf02040b643758b9a379a1b9c37501a60dca360c4b908a118be31786c09c97392c3614e69898217da733c20d0b8538de1a584fb1c6d18b6316875e9ccb025420f4e63829205e2730c5cd1c9d397e27f85269cbb1d5c358c76b0d6118a63ac86290db60e02728c5ff0a5639443b44e5b8bb6185418785f69cb3386c01a4e578baa183a72ac38305d21b5c35dc7770d75394e293870b1ca31dac3974e4f8bf2183a359c6b3070618a436d4e4d8eea392e3bb86ae9c930b7470ec5ff1c3a1aca386c75b0e191c6638c87770ce9391e38f87370d9539163848e438eee1c62720c7190eee1d5271fc1ed0aad38f631486bf05d138ee33c8e398eb61aca71bc1e9012a068271ac34b0c0d38ce14d82508e8313b41fe84168e6317e4305859d0eea1ddc3a044518bca149c3ac875b0e61111e22380c508a109ae103826b04a138c62508499023101ce02c80729c5f042c0944e078772381a716c345067d38ae06080c50a411b3e3b186ce9c530d243034e27818a03540f84e2580be17741ee4e238dde388639f86649c3f0f742b4c5690b8538763ad876c9c3708242e144a78bba129c02f843707b938662fa84c680df016407c806e9c2f110406c4e1589e6106a709c0f11c191c8e3b187229c2313cc20f41f9817e03340fa41f383f203040f949fd93fa0d145584e0f8a7603ce219844e80e3016407980709c1b01640384e0b81ee0e6c1604e09852e1662703c085086e1012256c4ad0b7a129a2a5c54b0a86181a702c5390a62181a701c433089e03042904533838607bc0f886170a66181a700c431089d37fe0e1853b086614826fec05901ea01ba6fdc5ff07021da43b586d89bf30d343034df789f6181a6fac5ff0e3237ce3bb87669be3082c1284def84b637b62ff86a90e921dba6f5c4f30c0d37a62e285cd0bf215cc2c58de78bce18346f2c7551bc71ddc3ba4de1822e059a6efc5c5097217aa2f4c5c50ba217a2230c45f08c200d26eec587055a168a6edc5fd05960d4c191440b8b0a102a6ecc2ad0b0e096a2f2c5c50bc9) (q (ReplayFast.packedGroup 6 0x3f461fd80349f9f05747e6c46309c13f2e1a286069f933bac1c141e783d6079c06c425f855a097a7e3c12102f93f161a883829f8709242be4fc18e3e134a7dfc5ff0b5617927dec76705921b0c1944fbb9c863eb27dcc24906713ede16483289f6b01f403b840c9f673b942f2417b80f201dc0ed817a9f631d642f24faf8c2e181a195c2cb06b60caa7d6c45509a51bc602a86f11d5e39f4758800d04413eae00e82149f53181420b4fa789da13927d2c3d11e4a01a27d1c1c301f23c2a711c0530ed6388c09b4fa182ee022a7cfc28106fe0d727cec28106fe194c346835c9f370384204803f011d387e0708409007e387a7ccc4f503493e5e01d83e107a23c940334d879b1636441f28d869b170f841f18d8a9f2b147423184de9f27071408781648aab136430d454f8aaa18042a74f5781163d5c0ef4f91838a05127c7c1b705c604da7c6c46309d2145426f4f8b821206f40c081649f1305940b4811709bd3e1e07d82bc8adb15b42e14f858916170a0c9c19503263bea7c1c4f90c0d3d0e309860687770eec2e14e71809239c40c78f4304ea152c1cc81f29f030a541c58f7a874306547c0839987420e643034f818326152c16082c301ae02742264f7f88620f727bec45b08fd3dee07d82c09ef30c741bd4f7780b6072c06c4f758e7a00bc0944395872a181a7b9c0671ee33be40464f6f839a0512746c65f1d193d861bb8379068e3d827b6c29705713dae14b82bc9ed3034c0f74f6785123ac27b2c0d708913d8e27b86069ec30b3c19f4f5f86ce03627aec295039e3caa70bc1cf1c2d3d6e1d883ce88b3072c02d84589eb3077c0468f578c821a0a7aac4411e5d3d4e18082fb0b85385e1518e169ea3196c3214f4f9d8e077a7a6c5d90b853d2e16483229e93197c76a4f4785b61ac436c83809e8b09dc3034f4381de066420a80a09e831b0c3b34ebb9d7618ca1c7c38f0c0d3cfe29a844e9e7b11c40914f2f85461662796cec51e06053a752cea50cad3c8601282149e3f07ec7488ecf043e090c1708f11863a0dc277dc5490c0d3ba62a581f69dab06c40828ec49da70a8c1bb4ec19c423b1275dc65f02713aae74f8ec49d5317fc37083829d4f0a8c1bc4ea58cbe3b1274dc0451c193a563b687350a4d39de07c84489caf1a3c7108136861717d42bb4303860616fc185464f80ba193a70fc0771d351dde02a8e768c470154311460f8bf2183a2c9c28d0b251dce02f8e1e8c3b015c30e44a7894e12a2338c2870ce108f603d823c8ee301f47904513885a144a3b7c28b1d511dae2128ea68ed317e475d43758bf20dd23b2c1ab1e5d1d8e02f8f2c827306ac09c475b83563a923a9c0771e211d262fe8ec08e7f17f4769473d809a085239dc5f91cad01a6028806880cb0144032406780a2019a035c05100d513462fd84d0899b17ec266421f80aa087a047c077011d08fe03d823e829f01e40a7415180f205421e9c05707a50f4602b83d0811701dc04543ef80fa0fba1e7c057079d0f5e02b83d687ab015c1ea422580aa0892110c0550441088e02a82228277014c09d413d80a604f209bc053026d0fb603e83ec87e301f41f8408d80ee023216ec5c905b90b7e2e482de88ef171c23b447b8b8e11ea23cc5c708f111d62e3847485b7172416d424380f6090a1f9c07d07e5179e2e285e68c1717e430543238bfa0c8a269c5fb09a5133e2fd84ce865717f419543298bfa0ca2193c5fd064d0c962fe83248bd717142f544738b8e11ca306c5f90c1918462fc8610848301ec120406d80b601b239bc75b0e751afe3ad86be8d2b1d6c34a47158ed61da2381c76b0e051a963b586a48cef1dac33b46218ea6188237bc7530e29196e3a9865a8c971d8c32546e38ec61bda370c6e30dc11b3637186cc8d731b8c35c467f8dc619fa39ac7370e691c7e39b871e8e1f1cdc38747078e6e1c1a33ec7370cf91cae3a4873c8e0b1d2438246f58e921bd22ddc7770b751b5636a872a8dcf1b5437347278e7e1c9a38bc73f0e2d1a1e39f86868c3f1d9430f46e58eca1b922ffc7730bfd1db63b885fe8ed31da42ff474f8ede17fa312c76d0bfd16ee3a785ba802f189400b46218c42005a30fc61f002d39d607180511df539a618f81b3050e0d72719c0551e3d38be08280531d2905360d4814c9c1f01747744df38b923b526f8c5d91cd137860418e328d330134717426b810609aa344c0f51c0119ae07c8e0e880b021420240a580fe0292051c07f014508ae02e822a84670174119422f80ba08ba116c05d045908c602e823084a3020c1284631810637c21eec05f07b9051602d8144814301fc050409f80fe027a30dc0811bc1059e040816682cb02040b2416b810205aa2acc0f51d4511661518ed0864308d407381a903f601e413f8055020605c401c8df30c661d8c30d866b0d121a6400b814d029e3aac73a823f0ab2116419085d70c613cee1df80349df73bec0324f39837e3a1602d8e84829b01e4081817102993cde35a86a98e921aa279ac0e51be5067602d81bf0289066e0ce860503353cce14080e706fe0aca338c07b03660c7c338814c9e63185c1a48dea8e53030c2cc46d3804600c41ee46718ce2090a368c5210d3f118c27246718d3e19c2346c7290da50eae34687530da10e8e1d5860307451bfe36a86fe9e5f040409b4651810207247954071808e) (ReplayFast.packedGroup 6 0x34406680bf00ba016c02c80230032113c5f98bb5172a2fc45fa904508fa04a4247816f062e15dc2ae85c30a420bb42648bdb1e362fb426d857917462ef408281fb0ce144fe89f8606a28f162c883910301a202fc02f805d00b2113c5f98bf10aee123c2b9514581a202fc02c9103089e2f428a1c5eb0f71450626d8520a27f04a41a5831aa207440c883912f098e12c429383170e5e42fc35882cf21e544e61458f12a207440c1f183e101a202fc2278dcaa207441c89f9139097212cc43e8869221e206c43f85cb0bc220a484891030d5d44fe8839139227b12e4259886922771774887513981a202fc02f844f1ba144de35882dea26b13dc7fb513387c2439c6525131819a02fc0fb512f81a202fc02f844f225b36a4895c3e11b4144a60cb809e9acf359c12a8d789ea305dc7a84ceda25233b40ba8c30a25305dc0b88c20a24f116c892c4f70909448e2e6860aa2430ff42bd427584ea0ae274ec2e305163a7288fc09d083d44761aa8e60a2370d1c1bb5119876e0fb2745c1b11d15445e06780cd070e0de288ac75717371ac416d4b7196c62dcc5ae817316e12d8e88a8b6302ea2e6a88ac17702e22d827a8c08d1ea2048a7d2c015000a3e9287cc34721f1444e31986e9079d3d1e1638f46a2230abc1c24f9787623e5a886c0d1019a017c02d910ca21f017c02d845b0955443625584630a4136667bd8d98a20f441c82480d1019a017c02d85210bb2118c255510b8c2a41da72bce57044944260118019025d441e88384b10f621efc882c5d32209441e2ba87b4a20b149c39691039bc644062c6860aa1ff0d5c39d90fd870243ee370877ea0630d3481850f989de05740cf50f7819e02fc16050f586860ea2879c7951be61e62878c4ef0c0d43be3888ed8a1db1ddc875c01507ad43a611a8788a1cf034405f844e9f3f06b47cf50e584fe1dda30ec61d044139560d881b31ca9438e08a810b033d43861d883df079d437e1468220a1bb04bc09490db89f211fa86cc43f07b9435e2b59068a1ab035406281f681c30a0c0708eb089b313646f350d3868e37da868c4cb02a1433e23285c2a19b136c70350cb850a0892864c1b7026d0fd627683f51f293cb60d8810502e23cb2863c34d03423e64862c1091bcd40ce1a19032a1871e0c3d481210f2900ae02e822d00560362860c3430c0d42fe22d90bd8bc2170a714c6171c5142ee0228072a17316b42d79086a16f118c26f901f095d40962c090250af542d61fe841ca16709142be440f8e9e1c1420750b18bc2129220dc60107ee106a857c503099942b61a6809d04f142ae1ab8382a153172470e50a7975e34fc1f08d40a14b1ac416e50a38c4a428671c82daa13f13fc295509da08614a284dc4c320ed42663588ed8a12f0b7484ac6b90ec21792849c07f010609e2848c2c705b9422e1a5807f0102422a76bc4f11dad423e2e2835b06e9407680e85fe9c3b38746f9508d8eae1ac46f94ee78b8a3b9a845c4f503da06827ebc5c5096a1db4312870f1fad422622a8474a10f11d416e87118d721c4200dc01b00560852842c03700c9420e3a7862b0b391d1e3a3874e9943032405e82c085d317441744c4f994205d46274e3d9c7a1dea840c5850ed941be35c906e85d30ba42f2862f8c5e1d8283fc0850106160283ec2c91c9141ee28184ce9df300dc0338ef90ea541e62e882cb06a6395283bc5d90bed41d6315874e9fc33f843125073a02211ca838c605075941be3b085e6986b05d461a506d8532082c116506b852641a2107c20f0b8541a6102822ca02b40541a680a09e37108c1db83d71e360fca833c0fb0899419607b839b0571418e21383b70abe0f5a830c07d084a192a82fc1c7066e059282ec5d30c19416e07b81c101b14166218844aa0af0a441329055840e09423bac7750ea9414e22a84cea093016c824504ba0960c62828c2ad1bf5413e2cf862b0eb9412e2ec81c103ee130c309904aa09b184c2ec84c320970c442fb504980be12b2823c0f901d63032822c04d025d410e39a876c9e7b010479e504181060a6c06c465987ca11c432c8066a07f04040828bf88cb31964091503d822a379a81dc6d907053a260298e88a07307ec77b50378bbe170a1d5c28703f60b8c11283ab06c1025e15b8349012e09e280fc437203d3a760d58e9d02790b0e0e3833705360dc2051c0ed01450aee16180c3057540d671c86daa0670d8c1678338a06313ec04e81a4a05f0eb47ae8556a05b1cd43be502b8c2a181a814c4f108fd04ce0848164825b04cc00e812ca04f117423f5025853a09aa811c5c70e9d4086262900ca03f0ee41ee501d8cfe05f280dc5c90e9d40662098446a02f1d3c31585a2a02b03bc0515013858e1ae416d50118e1e1db2807c5030a514036275845d0901402e2e285f90e293b5e22d8ed6a013118c7fd500788ba1212802c355064d400e2c286249f6b16147da4ffb89da17341fe84df1ff615ea800c5e1095d3ffe2f083069ffb116c2414ffb8b1613fc3054ff9858e0d5c1744ff788b612027fac3fd1f193fce28a84e09fe31b1c71c8ed89fdf09247164fed89fe13827f5c1ed074d3fa627683fd09bd3f9e39785269fcb140c2684fe380f201f47d684550e3a3f8638684749fbf16e41944fdd8b9a17927edc29b06ed3f6627686069faf1d6423a8fd58b5a17927e9c5850819))) (q (q (ReplayFast.packedGroup 6 0x59c6f3816f0246195c32d865f0c863e3c7628bd9015206ac19b808b17522eec129825520ca2f0a3cac4b100be016c80684ad09fe1454883873d90ce12e44344649807a05d409144778cb619ba22bc05900be2fa21b8c05900be016c5c881ab020201745d980cf019a013c22b81df0d0a1a0c74f866d0eca3e3c1708bd9070e0dc418e832f029a2e7a22bc05f00b205dc5b580cd017e017c02c8023003205bc0b88dbb013d0d3e0bb8f58826300f406f8f508257034405f812b089e04c2185d127098d064622d848482630c2c02c8bd1026213fc02d830b0f2a1fb4095805f0bea3642095c30b0fda04c41a7845700b204ac2a3847716e504ae09580590f2a06445d54457869e0c2c3f68059174a151c5e8434f869e0c2c3f6813100be01640d7845716f22f345e5842907622f4429f8c650c922d9c39e8bf48c93192406880bf00b2013c011807701be00fc32a828b050a112c5e48bb9080e02340b7817320be2e72632c05900be2f3421480d1019e1bcc1eb855d0abe16645eb4bf58a8a181a39ec73d195d115e3f6830b08ae04ae01180190a7e13c427a812b0f291fc602d80591729115e18587ed08ae181c2a28bf50f2b01645bf44578c0a006401285f5042a38a418d43e7872a3dea1a7c30b0fda017402c8bf516e90c2e3f6813109fe017c02e8457069e35041858c7e869f0f9c01d84570fda04c427f805f1b26366429f85470a8a36d40d7834f1926181c3f88019004a0d3410a434f81c6151429f8523019e017c02d8db918ca181c6df8c9d1ef6322411a879502de0d3a64ec395070e32246b58c9c869f017c05f8019013e302402d8c651a6a038c0678f7b069e322411a87951e2605cc64e832f18d536fe02f805b18ca34d407180cf019a38a41a28f7b191208d43ad8f1305c20dc464e4db98bea008c00c913e9b6b017c63a830b1a4136668738d9388ae1fb409884ff00be36a41858caa9ad70b8c3ad419183223bea3cacf4f00c911f62ee84ae87cf115c02f87ed1b3a12c41f385f50dea1ee43ae85ea88af35ac1f081310fda034405f805f0f2a11f4896844f0852115a23ec1310fda0f846b587950852034405f8457089e329409887ed08ef13fc185c47d0615115e0dc84b10a46130c25f87b90f5217ac3ab870b08ee115c22a8ec518c7143c36a866888fb017c02d85dd095e11f488447958962034405f805b004600646678cd918c617d43dc844f0bd613cc2a287570d6204a43ca8ed90f32362e1a386069ad70f846b580d1017e112c6524d6b826213fc1f087ed00be016c6b58da10bea362c6c8c4c708fa12bc2ee830a9b172fd43f64d6b81a202fc5fa84489abf016c02c81af03722e1a6acc6f907dd0e7687b8395873a0e5269ac05d00be31fc13f828b19123274699c38b21ed34b635c82de99cb151c8734ce18b8232a62df84ae90fb206c5e683e51b39206e1f183df179518b631684728fdb04c4338c4ff209114e62f38e5d05b90afe072823504fe000e3258e890c66000c03242399b520f8c6d84131903621f4654813104720f841f18ce10fda0f841f18ce10a72033c05f80230032181c39e8671057d33866e785311b951fb640d887d195204c411c87ed07c60f8402e805b032234b46d18cdb1aa2362c07181ab0eb608d413f8f1305c2445c6dc4cd783f61dda39ec02300321cf2628c63700c91fb629c8606847332a4098805f04721fb45bdc3e51b851fb602f8dd08fc70a147594239826232a402f87e310fa1fb429d8d3301c601746ab8dab0a6214e411c80cf1b8a00ec6288065046a2dea628c05b00be338429d8d330356038c02e8d57019e033431c868703c60df47bd8d910eb60dfc17083791b7d1f8e098805f07ca367409883e510fa206c65487ed0a7614c429c80cf00be34a43f18b7b9b0e0e547bd47e380be016c66b805d1a9a1d6c17082e31b6a1f8c1c386068fc7033c06683710c0e017c1a2832d195e1f8c6b5825518a11fc6011801902511fb602f8dd307ca371a29cc0cf00be185c3f687f116f614e47bd8d9296f7017c87b8d8e8fe3185c06783e30fe214e487b8d948fe336646eb47ed80ba1fb41f083e30fe2373c30b80cf019a016c29e85391a6a33943ad82e105c60de46e047f19abe14e46ad47ed80be01743f68d590a722dea3f6c27f046a425407287ed036e3c4a3f6c6130fe23c6c3f6509580be016c671853919bd04c6654805f00b204c45f4805917e20164814c3df17c53c6e3ba8ee08323008c00c8191025136ee5cf8d8d868a0592098c87d103632a40989048995f02fc00c91288e7b0d34094413180460064012873d1c0a0d3409887fb88b640a23f1c7fb055e1f8a656c15d059e0cea654c81b17ea21f2653d0951db1328e6e685471a5d2fd625f910897db36ec7c08d8c974713dc7be4b838b5e0b725bec2e31b792dee02f805d1aa921f611c87b09037206c02f8cab00b2017c40d8b7d195e439c29a8cad07ca328a40dc81b2266206c1f083e31952329429a8ca6903701645c1805910360f7c5bd481b80b22e0440d853516fd206e02c881a83ff0b142e141fd83fe07f42dd423980b2148c88182391037439c5bf42398a46440c06880bf00be016411c844f17d119c61a581288473440c8838671096212e4259913d10d221f4887881b0bc220a43f682df04361ad434b82388ce3440c8a29147220e) (ReplayFast.packedGroup 6 0x3cb40b887dd0fa208762f584550c5904fe0c983e100ba353c0d580e3025600e408080d1009e009c09f84ef080a372403e8423076e04e474486610cd2187c379821d07ad04fe00381f903260f842fa805d1a9e06ac07184b1025602fc02780190142314c03b81770fb21f742f5875f0e6a149c2148e9d057e36dc6998d88800f064c00383e307c2372c09f812b000e064c1f0803907c6040408d805d009e0dc43c086710c8e3b5c28a87a90f7e1eb42e384550bf211cc3848e43099a133c21183b703623b1433086690cda187c37983d70ba6156c0fe85bb1a2a0b340a6473d82ee05c4613464783260f8c1f08dce86e30dc409fc0d1017e113c003819307c20f8c6e540078326016409f83df17c604ac09f81930236001c1b880d1017e112402f805b095a44d427f91070e7a12cc25b8876800f0f7c0808059174e06ac76286610cd21904379864707be0344067805d00b22ec400387b50abe16645f3400781a202fc02c855d07ae112c00383b7080e1e545f0841316d1191e1e687b522761ea425b85750f7104fe0958101032601643238bad035604fc1e6842317e21ed47628bef227619843d4864117ca0f1402087a50f2a104c5b6413f80b204ac3238781175a01745db81f9032604fc1718bdd106a01645f848358356017402c8bb702023e045e3827f0ecb039c744413f8f0206ac02c805d176e040406780bf009e1d943308b6b027e037c0738b6d178e2f941d88041106a2efc13482bc96d7017402c8bb704fe0a2c5e38d3317b9191e02c864717e1219e1c2852d0e6a1b7a40dc5bd0b820c320fcc05903f22f4402c81f900ba2ebc0c9881b17962f4c1d888670cd2439c29a8c6517a9219e0c9805903f2206c5e98ce500b207e4095805b171a04045d281ab1d8907e602f912d025607e40c983e107c6034406780bf00ba368c69f8f351aee218615e8f7b089e14fc714478f835619260808ec4842b06e476241f98c66197c0c983e107c604ac02d8da31b42333c080912f0a8e04e468f419383f2017c0c9821519ca36a211cceeb0bd507e60fc805f03260854323823884eb06e409b4193842a07e4095811b019a02fc02f864904ea064c70c81f10a8313e40c8419383f2017c10a864904ea17d43dc85c50962033405f85410a92181c1cb81ef03260d341a38e110f1e1e642f587a50bfa1d5c2c487148ea70ab41c2464999ca191e87383718a7641221aec27110cd09d65bd8dd08327033405f9131032607ba10ac1f90256017c10a8d2104ea346c1ae8371017e0064050805f01a20e7427a84491a610dc602f839d082a34c21aec05f007230c406e835d06e2190c310c08b0783094c433437180be016c661810100ba344c74f8f8f1a4e3e04698435d80be30c402d8cc3020201746898039019e033405f802302de33b40b2831d0782349c0db828b05c63e3c333868d06ba0df415c825304ca0dc468b43c1804603340b2831d019e02fc02f838b20be345c782837180ba017c68981fb050a037403b804f1dee1a7435086210c8e1d4c1e08d2884eb07e410a805f00ba43a46894215842a09d40fc812b00be017402d8d5519be363c197c101065d09d613a821503f204ac02f805d00b636a46aa8cdf020243dc1be838b16fa3bba13ac21503f204ac07180bf00be016c00c816f02ee05c466f8c551a0a06ac04f82531d72008c0668165063a016c02f8cdf00ba35546c782751e6a08d478986331b7a3b3c82f90391add0cbe75d8f3484eb017c011827f05160a146c1905f1ac5062e06680bf004600640c58d8d013d085606780cd00be016c10a81ab035206b46688cbf19aa09d41c3832f06ed09d610a81ab00b6017c0d78ce31c0a439a10ac0d1017e113c0fc812b023602fc00c86490d0a0dc413a8861202a1e0c00c802520620852430c63700be017402d8861199221a60808eaa90c309d408d80d1017e3cd422b87830896033c05f805f20620af46c344578a7e2fd21b8c12b0236115c7cc83710f05115e0fc812b01c600e434286370d06190406880bf08ae2184791808c90cf006479048618c0a017c067805d188e30e479a83e71881115e06780cd017e017c02e802302de05dc6768c3902ca3cd41a1834508ad192629181f90256038c06780cd017e017c01181df03c605bc0bb837d04ea33b40b28371068a0cbc625837f08af0ae46204371819a05bc011805f025607e413a8ced02ce13a470286070a8a412213ac17102de033405f802300320284279841304ea0dc47c6816686e3017c6808bf507ca341a13ac0bf02de006413b809e83f3017c02c812b019e02fc5e681f917d6115c5d4864917d214fc1b880df01ce2dac5e18bf5072a09d21b8c53f0a460dc45fa464980b2017c324479582ee1e5241ac07b03f6187a3cac0df0119115e02f805908ae19268738be888af017c02c81f917d6151c22b41f980b2017c0fc847117bd07e602c805f0962046c06680230f2a19245b581f9173e059c0c68ff70f5107e602c805f02361e543248b6b096202fc00c88670142027c4348b731722017c02d84ad226a21840a48835068a181c1cf853d03f12e4602f8059082a2fa25b9d1350fa121a602c805f175205c43c148678962046c3d487ed89f23fda324c05900be016c5c881010fda2e7c0d88ea50c911fb601e805900be016c5c8810100ba2ecc06780cd0046)) (q (ReplayFast.packedGroup 6 0x1c3c2ff85b108f12eb65d684789a5317247d94ca9a02211ea5cbcca9172d349e5498357164132a60e381cb19520cfa5cbc339067a16fc5cb4d219c5a0ce40e3816698430b1c88a4c1980ee01e46158c210aea01e403b87b720da157c60c4d1f8bba170a68dc42f089d326664c85e49a3316b47274d178d8e17347d84d15869240aa689c109025134467c585509a0f001c428484f800e213a682c29b1a07071c1bb4d018e363f9a677c031004204ba672c1d30705338e2ea83570c1933762ee857299b712dc5824cd58bb21292668ce4b1e95333e2fe8ccb8b9241f25f7ced91cba3b823bdcbef0ef533260e2810f02cd2eee2f287570d621c2c5dd4cc781f2113a661d1150bd53306359909097c317e45f04b838e2a18943ab8e391706179a65fc12105bd32f68088478996f174c8804caf9c720b7a651c59b196d3276090889c99370ef401885d9095e433c1678144993344dc3ab4c7f88aa42ba61fc455215e173461f4c4b8242312a632c03505ae315623385c288e711547d68e4508e5314e090888c989f119c08c4c4b83b6424481a8384988338e438e4c3f9c82179a61cc1bd075130d606981f698633edc7258df28eeb1dd42f24c279bc62f9260acfc90bd12fd66478c9b0c1232625f7c7591dc12fb63638beb9c720b725f3c5c50b8e29725f2c58d20b92f8e0de80d897c31c543ab8ee097bf048444b474986aa1d225eec2af202d2f662ee85768e23048423d871105bd2f0e0ed8178977f04840ed8c78827f174c10d813e83eb06f40fa4bbb88ea2eb62dc82dc975317f47de4ba78b8e048480e4ba18bf217347d94b9f9dca17aa5c9cb931b9a14946954b998ba228925cbc1c5095d2e4e2388cb50a4a31da5c8c4b511c12e3e0ed8670971713d48634b8981be3d5a1a7c0df069d038603b80e0970f038c0ef43ab836e0eaa5c2c1b91c452df60da90d096f713b485a4b7381f641625b6c29520b52dae01e8fa0847b0a1c11e43f3884e0fca289c1bb0a251dae02b876a86eb17141ba47f189de1fc21f4c4eb07d107e60e481f88c8f07243234795807a1e525b4c4fb223d2d961ab873a96c7073c7534b6189de3f3a5afc10f1f2111be0e4846e90ef184c84d455583921552318c2990c6121866b78d6d07c22ef241ac55f0b6d1fc60ae84e28fbb05743ecc4e10b820cfa3dfc07900f63eda3dcc441053a03623d8c5f90e9d1eb62fc85fb10e91ea62df83388f07046c16f47818eb2179a1f4c15d07d11d96102822a8e970b3c182473d83a60a941d647378e0e1d2a37ec29304611bd6102822e8dab0eec7bf462181ca16da30ec5c1061116ee1c6904a8b6f3e9430e455b888215160e785208a7f07ec8654537989e33fa297c12111aa12dc47044dd8e7a30d467744d981f603dc2a7446f822e13621f4c45d09c104ce0e4813287831734736860a86e30dec1bc8343067d0cbe2b290d8843b045c26e8de683fb03c475141f9887245020c9c3fb0af5062e0e58378827f1634306877b0d7e1cdc17385b70ac104ae149822c819b3c0c0a8404f83e238a40f740178abe437a003c05b002e001c0c9804f07c60f8466d404f80b601645cb83df171d009627d81a4802f0094003819321ce005a012c007032604ac066802508ae0f8429a854700b6013c09f81af19b904fe02d8cc0809f0f842a3805b19820f8429a805d00b6013c071813f19ba331c60a84290b76062c6658cbd04fe3cd403c8e72827f038c01c852302ee0f047ab4025819a14d42a3805b00b2001c0c9812b170e2e646af845703f2009409f8b5e83f310a402d8059017e006480a818b171e101c2098b8507622e4c081817109960fb437e814e827f016c02c8007019a064c2a385351732357c2148b87025600f406f817700b2016c02e8b89009e16ec5c5827f0c9a190431040cd8326001c00bc05b0fe20f8466c40078326001c00b83e1019a04fc0fc8d2b0a6e328c0dc81fc83f304fc00381f90326005c1f080cd0bea01746a7812b03560cbc0fe8d891b9a14bc3b2413f800e07e400b80cd0bea04ac258811b098e450c22d875f090a1cd409f87b0819b001c67280d1017e113c09580170f02064c1f08007020207e4067805d0a46151429a853f019a06ac07181fd1aa60cbc2ad837083fb148c095801703260f8400384b10202046c21482151dae19a426187a90daa1ee410e850e819b01740278d2f1a2206e421485bb057e346200bc00703f204ac00b8e190236033405f80590046006422d848509f213dc27581f10f06059c0508b62802f001c00b84c30f71005e00384b10bd61d7437a87570d621d54095811b1dae1ea42e287810202064c02e8059009e0fa41d8804108de1efc2e68017176a1eb422b40178bf2378c0fe80171c4208547c78e4e8fa3115423947b1896214b43d847b58ebe1cd429647ad8256430c1a390f2869f00f41a747a582363b5a3b2c395063519c6821852c8c8f136c0b3462d83561d92012c07900ee01ec06780cd00b2008c012862d16c22d941988251069a0592316c07900fa02fc02c8019031640542098ba08c3f0b8416145bb81a2033c05f886086e306ac08083711d3e1a140ef81e302ee0df47bd8c3e8ab7148c0d580e3017e00641b88e9f0d0a077c0b78f45013d0dc610a8f8f17d904fe0c983e1000e12c40fc812b019a008c2fa813f09f613b427b81671a06) (ReplayFast.packedGroup 6 0x216c20283bd0e8a381c1a686071faa18642df85750bde16640698eac831709242be85810876216c20283bd0e8a00c4013818b056e02141f5858b069a13d47a18fd5058a078413982970582079c7cc81a10236051c5cc82410bf611fc26c84ff0d3a134438e871f1c721df416e860b0baa288a0f0c2b710b6062c12485810afa10ec20283bd0e8a0d3427a8f430c0e3f542df82c5004e381c04283eb04a609e404981e108ae152425f82410bf60c4c2c5869d1af613d42c589bd136e17546b480d902aa0cf40cf835102361bde81c860c8d3b2ca458e8aff13ae171c2c284bd855e1d1a120ceb315ee298c4e88a9f055e3d1a0f0c31309ea148c2c5847f1a0e0cf40a3815501b209ec2cb887f1662336c19e8187063a07846bb8d61190a0904238869d0dee12f266dc9bd0baa129427f860b1dbe13424dbca41055e26da598c5fb16522c742e38fad0b0a37d243fceb31662274454f813f1665216e15b82490b0202142be834d013a13ec10990ad07f60a5c10882c1017e03dc01a81590341062e15b82490afa160421d808507d6162c1a68405004e00c41de8745031613d47ea82c510fe09cc14b82c103ce3e640d0811b028e216c5ccc4bf2089216e152847f09b213fc3bd885b09a21c7471c875905ba2e642f3485b99b6216a3bdc77b2245336e66d8b2090ff09242be8581087610141de8745069a062c27a86070062009c703808504f2024c43f8549097e0d347674fd5869a38b419c81551d4d3b3e27a90a50bc6055406c8d698b2e15da0f0c31d1afa35a40f082411d9e1a02683c2a31c2e079c225854e90ff21fc2cb80d903ce112c28d854e90ff3cbc19c85bf227507860b7833d1b36060c692837f01ce06b40f0474584920d3416790371e5e0ce20c5c2490b0215f421d8405056e0ef40138e0707d6062c1a6809304f20a9406080c30b1644c42908339067a0b140a387a90962216c2d087430e8a1c6c3ac8fd509a5216e42d85851986293a42dc5c522523e84532418b8bc60adc124857d0b0210ec04286191f9620a471685bf0bc60d3430c8fcb10520cf41518e17031612ba414c34d02aa063406c829704f10ade124857d0b0210ec042858b069a40cc15b913f0b7e45048a1914702ba13bc3ec910d067a345427f8e17105212c4683482990fe216c41485d52289451e8a182490b0215f421d82b7069a40cc0428405004e3d7c19e815501b20ad413c818d0306345418b83a2a28b16143985143a28209242c0857d08760adc04e84fb089e107a683c2b70b160d340ae84ef0fb20cf427f8e170782341a7afc3651ebd443615b834d02ba13bc3ec833d221a385a8a0c4f51c5144fe042834d1c5a0ce40aa815d06ca0364013840521a60e4485642b7869a024c15b8278a27b230c25b88bea27712ac7b784a4a26705742725131818603041bc512f89fe2d92896c357070144a68278fdc96c314545b0511fa1f61832221c4450886036288bc2c71a52445625890e90901443e2dc84ce8eeb17343ba51098d4a1b62881c4651a3d44062818940a1ef390c829505ba0b61aba597ca9d06ae2cba879c09b004943a608d8e48a1cf13047fb50df8b5a133a868c7150db21d4a865cb65218f39346b650c38b92183c2d78e488e9b1d342d1509ba1360e0285cd03505b9158610d8560a16b12a4255843d0a4142960cf81a1009204ba6f2c5e51bca183284dc62b0db9425607c81f720fb0354226507b855e27da5d0c5c5174141ce68084cca0cb0aac2cf505d855a1d1a82dce43099d412e00f802f025d41261e284b31ca61f42821c2ad0b3d40e685287789eaf0d8c7ab4fa19f421ae416d85b30b5e3eca80ac45520f5404e25a84b7123d40462c38ea49fcf13ec04d841e9faf17543064adb8556096a536cadb15d9173e2e78a6c9f9f0aa41c04a45948a292c53484b314b929167e78b91097229127e7ca49096e296256dc4b915b53f164a38923096624e23d0c0070f413efe16a83389f7b03e47114aa38b9a17442e78aa297b32f642e14b9f8b8a2e7a7d8c33b067a020c16a4fa58102020c19e42d585aa0b5c01a4e498b9239227d0c7611f7d26f64de82af15093e4620e80ef089d3a060918e8103bd3e3e2e690969eaf17843a54f51858a0b6a7a7d0fd0c191cde39b859c9e6b413c7704f2189f23aee22d8eba9e0b04845e14d298ba234a26e0c5fb1b81335622d8cd497d72fac2d585b3212d3c0e0ed85289df712c48064ef78b9219e433f8e390bfe16cc16e4ee5842200d266ac4c119a93aee260847e9d672a7c57b835716652fae2e28bea9d57351411a8bd09d4b17147d94e9d89623df2736c2cf217d399608d817c97d734a431285af17d539760ed90aa9c9713ac22e8e45809a12126c9c5c91b2537ee1548dfa9c830d5c7a34e2389f6399270cc1211fad374e35c8dce9b8311546e04dcf8b5e0b6a6e6c1db198137260e98fc49b8f17e42e68d289b8b177c1844dc18b8e41ca610cc210bd136fe043817e9b77076c46e4db9896a34a23eec4ef068e1f726dacd2d0bfd36661a1902a857303ec15c4d93a02617fa6c8c343059e0d8c19d4d8d9bda09826c3c4b51b0704845dd4d6f809602826b6c2c705b5358e0ed8ea89abf12d45ddd0b917752e5e25890b08f5342c45cb84a506f21ea2660c3571981354e2dc84789a6b0d441c04d33828e3f32697c6b70d72)))) (q (q (q (ReplayFast.packedGroup 6 0x5647d84eb399ea1482756c5e1219d387628a8fcc9beb0b246b44de58a2a15426cbc5fd14692b4e2fd85fd15a5363e22f84849b0b16bc7274c558bba31526c0c08101060cfa6bec603034935c60e7833a93c30d5c1aa89e09ad30d541924d6186a628926aeca471a6d21fe0ad887e9a6f118c85e4d098da2138a683c291052e15f267ac0c120f933ce0e38de699b700bc7d54cb5880a10e42564ab5956a2ae425b8ac6956b12d455a4c7f877a1012359c6b305b530fe5e98d7d046a351a5f3c5c917cd309e14f822c97e710f41ee4ba98baa3fe25ccc35507052e5e7e790351be52e4e18f88a297172f146c483e11b1d2d6e082862c96a3055c2704b31898e42c24e5c5df148e170a34ec69d13952c7601c8066961b0aa412c4ab589722ad2584c3090226170a571c1cf09592ac606180c106ed2a8e17884aa94db178462a4a5d8b8a2a8c7d94a4785a2291a52bc2f10b85292e06a83dc892f125c7c24a4988c60c82013c0270af9291e1698034948b10cc2244a31854208b24ebc91b096a247a4eac5cd1bc90afe02a82be93972ac41ad8a84938f0d547278ef1064d26f62f0846705a6170a420c4ff0ef520c64208831127526e685885e10b820c124dbc585136b17245d449af896a29ca430c86115be2bc42598afa90c329b425b84b515b921065848b2909662cd2418c4b7096a2c1a2f6cce30bda1832411c353120d1cde555835b14fd1a761ab85ed86aa29e22e7c1432001152657b850315f5145e27a8f428217042c08685c289a313ec20e432189de137a17dc465077d0ade16482c714ed07ae8468ee0833312c46614195a18e338a0c6c2af21fd033e08481a0804f07ac2c0843b010a0fac2c5818b069a084406785750b2e158c2b286190c0e13bc27c84fb080a00c41de85c3058a0b640cc85c9004e14840e684ab0962330c34e851705b5009e0c5834d0c32181c27d858109de10140188211077a170c16c802705f64002013c18b069a186430384fb0b0213bc202803104220ef42e182d9004e021427c84ef09a20d3413c8093031a065406c814303a106662c58a45056e13fc0cc42b7869a134413c82b701260c82268c2730582030407b8de7208a066a15bc44704f2021c15b40cf8b0210ec067859886433ddc800419983320c843bd8a4b14ba294c8248a62864329345328a552092297a0ccca69078229aa067c213042207ac2c0843b010a162c1a680cf0186034c14b82a10546066427784030c0e00d430c85ef08d617b419782418b8604442554199869a09e4856844d0b020fac0c584050a4200c41de8de70332090215bc8231062173c42087370a0626bc1578d96833316048568e07069a09e4043821307d6062c15b85db0b863834162832109a213e40ca819910c226d439b854905b61ad4357862b1bc6390c4db8c7f138e0abc2d049b7957a26c4585454995c22b8c22a8548936b17e416289b515ca2b0458b8df306aa309c35749b58b92161485148618e6e2ba44e58ac316020abc4308d85063e33d239bc5850e6e3f4a4d8c35517c9216e15787a88643134427c81950332208c2fc88310b9e21042818bf31a12357469b8cb51ae22d6c1908d96908328bc4da8a5914a229241aa82af078a36022e7ca4f148e26cc2e78a56906328fc51b8a3d147228ec414c5032091208e5268a551372290c52f85cf855e0f146c444d18c0e17bc85842b78c323d1427c819503320adc2e484d10d3a145c6f982db15aa2b4456485b90a93140c5c990728a2f17e435786b91c8617fc2c28b19162a31fc58644d189a20b1485e44d1972e330a15bc2b70d3a28cc4db8a4106aa361215bc5cf09a2216c3ab82af0e3626d44d989b918fe26c2120cde704220b642e185cb0bb242b430c83131e8a13e415b851704821a742a48d7b055e26f44ea85032195145e2f387570d6237cc6b68a7714ea29ec61f8a72856f0c4c15b89b709a20abc4da89b3137230fc4d844d1947e290c51e8c3f147507ae2c0843b031607ac26882130422162c41185990aca145a3a2cb51202d145e1a684f51e8602143a2884f1052100c28b4829909e177c042882908091d1604289d70806145c003885110821d14418451789ea0d340f380350a2e056c04981a093af177c0428405004e20a61de882903ce03640498b8a8a2f13d406c81570a2e00d443fc46b09c1216e3ae87610c561b842cf8585070229541aa8a289053146c0a184ae90470d3427a8f431ad11f6689b87428f53161480b469d966617ec34e45cf8bce3b842e7474586aa0dd20f5c09d215a0ff414b82c1018207ac5c544d183160d3427a8f430b02084410984d08a9317245738aff1562161426cc5f91c39134621d808509a2100c26c85bd08d600d402e805f019e001c2cc884f10a2208c418835b1bd1136620184f50876021426c85970ac6170c16c90e30046079a26cc4f5087602142cc80cf006a056c7f944d18876101401883bd05b2170c2b18576856f358469d8d7519e60c7c51889ad043628620f0c5851dcd062e1a682490afa0adc0c5815d09de1f6419e82a3039e3d820c5c18b049215f42c0843b10b610141de80271c0e0adc04281e109f213642ba84c709a113661a685991e5e030c414833c89a30d342688279052e0b0406085210f5113461a68093031a38b419e85bf1c2e12920f0c18b056e09242be85810876) (ReplayFast.packedGroup 6 0x4794602520381a6159c1164ae383962b8a5c9c34117251c9e39386ee9d073a0c600520181a61d928ffc00f17fe0f5c2ae906c9f2f2d7407180d321ae41a4604855d0ace304c215864f9f2e301a082c10500f2069c069864ea3fb0b8411551fba3ee30028f2d1e517fd08960db805305c6395c7588ec31d9200441124e578016003472b50e580f607ec87282351d462d728fcc27b05260a545fe8c0503f60b8c11286651c5d0bf65fb82fd180947de07d8c0ca3eb05145fb51f3802208828f8c31d02de05928f7c1ad0502192a8f6c07b050e3ac278ec27f050a300478e8bfea3d7124460740598852016460851e98736300a8f3c2f7180547968b082f385e6300a66bc07b19ad0b0e5ff82c317f1478e2488bf6a3c308d45ae91df8ab230328eec55f08563abc76483d1002a005a02cc423181630340428058a3b72fdc2508c109e273c4c5fb510d868e0092809c1cb028a124400e8c0f07c63f166068dfd9bfa2d722ddcfc517f606740878bf90366301482385ba9f8b06a45af8bf89f57157c1d8842b07ad158e2b185c29b970d3404981a497e33f3c81a82da9507372c1f08bf093af3f144eb89f5a02612e449a49ef897244324f6c893112e12d444d49e3892612242e149e193c2278c4f7835b13fd27864f089ed06a627d2411ca771046245a53bcfab11e926be34e8a8306aa29dc1ab89ae95071cdc25a8a8306b62aba8eccaf315fa12d457f51d781c60772716c3451c59475625a8a3f096a04844c651d395e2263c0908a40a3a3470c49d44a38946170a8e7ca471ffd47362f084a8a397230c4428121116d2d462778b50882f13ec20b4cb19962102460651c980420f7277cc0dd1df1471e45088ab0242220a8e2c31b1ffd38b671681c706713eae7d588e6a38732744714a4581de10545224a7786aa0d5c53b51c1915e22940ed8882818f148406380d8a37f04540b251bd81ea3a6a8ddca9b15960d4c57951b98b1209826a9c1211aa639228dbc1db1cc545e622d8d1ea1f7048472444dd89ba45e283ec4f720f9342687d8b64818f032c0638085010234226c0c3431b0142e672384d2a0a3161c8284ce9859242e2616cc6f185a05d467451b59d5e451a6b3c08301020b3c7164ced9ace311a635cced18d546ce22d84bf095546c60b981de8ed70d0c19e46eb8ed61bac5be51af88c6139a8b2c03300620b6216bc03108d23e9c8b284de82c700c412482d71f861604716843b02c610128d6c0ed0141447e1aa911f173146ae1aa913317313cbe21d8f2ea35313fc7f451a7919e23b40908888a34b07047ff51a3820204ea8d0c5d1233f41bc6b647178e2e019a8cec15d1b21466e7929146a333104c077842f0895465e0f68550a32b092481951938c821e527e4c5d11f9146462ef830c8ac3175c2b04ee39dc608da8c7c34d1f05462e7d3813309bd443688684b72315463627b847ea31711fc49a4a6d94da00d2886c4b708b624d23f8c3fd0fe118be1ad85d1221a18bc7704d71839235c28c4c46318fd443610d910ca30f13ac30351858a06448a740c10103563a028c1c4f1097e11fa8c0c35b05960c8a8bfc5c70b9223628bec109021a138286fc4f90909431e041829d218d20d621588348c17140c6f18e4321be182a87dd0fb215533ae2a680f90aa130be2e38714983f307c0ba8171185d307e60f817719d531ae6358c08a2f700847065179981e31b40b98c78a2ef31a40b98c7298d731d40b98c6aa2eb161c80b5173846a001217cc231045a0be47335171806e022a125c597049615f28b7c34b0341083e1078250a2db042c09447178c721c5c25d516b806e019a8b4c4b11d49459e1658324a2cb07240b250c38bf2430a60dc07b00f2306a8b1c34d0a2d4586105829904550116022812ea2bf03c40fb515d8de20f443bbc00f002a1dda87ecbe5055e43f28adc9171292076c44e5159852e3c3c70442eb80a60154175458f87fa3e9a283c58f0a0e182a8abc2a10461455611d857ea2a717042df84a8a11f163484751518806137a8a7c46709552f862e28be0a29b391c267462184fe188271ec5d51c7a1cea8a5c1bd02c94526733822ea1c306e43244f0b8852438202cc0f500b2073c785514788460edc1e7414f820606a40a74f7387ca10247b94b878a4a06bc5c34659821e191a1c9c0390cb10e261c983890c0d4516077842f082602840108404a26744cc36c514381ca01a27c7c2c91f1d45067268ed8a27f0d4c88c5137868e0cea899c6c5223144a60909090a2330b24192510d85960b9a87fc1470e7d38d627c8e34a1c72ebc2af8bcc9f730d147dc4f358556161c79a44d1813a1342813c4ef22652dae06f8b6a9c3b13a470e487f89de21fa569c5f915a53e7627590269d070a3c7414edd8b8a3b7272ac1a91ca93c7e0d68f9c874303bc1d0468f850a3c7a002c68f0c72019400282209953171c65450cb82423b62863c0f91da138ee71d8ed89f933f242f350b9a1722e62852c5030e75428e2be86310ae541f603f8085083941ce040808509c9412680f8f7f082d40e60a084ab17e612a281bc42509964462536ca4714d93fce2e08ffe823316f42df8118864313bc1904fd5869607b47cc4fb389fe15427d5c35511c90c8619084e51f2a072406c4f77885e11227a3cfdb0382071c0d04c35818630d27a2c1a5034204248224ecf806a)) (q (ReplayFast.packedGroup 6 0x4142898005180214fe1c58378800b01545fb843f16ba480c2ae8f1d01fe0f5411a8ec10009144e14a829b18022ffc1ea823519ad128e2b59202887f00740394341803a0d047e243cda2c215f21a0c341240604ec02a8bf70ad62ff41718235180a30042dd8c0c868302b405b92030aba01545fb8f1d01fe3b14710800506810c0602a8bf7004600a40828f5d01f6301478b82e317f904ee09d8431181904ee00e8c0d1bfa0c0460083d500620f742ae8f1d027638848b983418ad62ff2180cc0d004600a408280fb1da23c642be413b80aa2fdc07f813a85ef199429f423d9e3a03fc0178ec3036b0b8411741b385a6313a089c6730d1a1a843378ec903f60b8c11e821f055239a202ac111022601542518c0880ab007418080c3036a304c1508bfd052e300421f829d17fe0d040fd8f1d044238345ae805507aa06cc0878bf900f20bdc31a864d079a083483042f7860206d460982a3021e0a745fc8c0517fe0c7c15082f6887f08d43b84341860206d460982a117fa043c5fc82a3180a0a745ff831f03f63c7490441b583660c040878bf900f2044c0888f1d036a3004149843f068201c45ae85130ad23022289cbfd00aa10ac32680e317250d0618081b518020a4c5fe810f17f20a54602829117fe0c7c08883410a2630242af89028a270c0406b86d2887f043c5fc8301036a300414a8c0505222ffc18f829305ef2ff40fd8f1d240d06d60da8bfd18060444089802f05ee347c11741b5a3c20f540da8c11085a06cc02a810f17f201e478e8eb11d5e194c73e843f1812157c00bd0eb002d10fe18080d7022604440188772836b38c41ea801d1f8a06cc02a810f17f201e478e8eb10942302421f91dc83670c0406b80c3021e2fe478e8023005202a40da81a9036630445fd8c051c2e07f45b6829f18262d746008bfd046a12846048835087f0f8c8f5430186023024089811109450c061808c130dfe00a40118105087e036406d913917fa043c5fc80791e3a157c215904717f606a437890ec860310fc2cc8105021e04440898513180a0c04605855d0ada188c60443018af20c042e146238dfe00a40118105087e036406d8513180a44e45fe810f17f23c7407f84231d2e304431181a91ef3411c5fd462380f2188c8ae82e120253a5e02a8079036a188c05d82e11d2e3de237fc0290046041421f80d90a26301489c8bfd23c2300460182f5071644c2180c30106e110fe21f906318261bfc5ae80e501c630045c9cb9317f51bfe60681fd17f6039c7748c008b773e04601443f8a26301421f8c0305ea16ea21fc43f085e303221fc10f17f201e478e842122722ff402a86550dfe10fc2bd47719c1a2d7221fc421087e110421d8c0918221dc46054513a2722ff402a810f17f201e478e81b30a26418c9008421087e110421d86551812304460586ff0ee3132c3b852018226044468f9200a4131a2c903ceb7048548062cc8512a0c7008c014810501b60364393c4351819144e0878bf922722ff40118029020a304c90080db01b230342188433085e30246088c0b0996418c3938512a403304c0878bf9036644e45fe805500f23c749008e311d623abc9018c09240b3eac603520380623dfc60652018bba479608991438222170a718c111021e10b42158c111c62302289cd1e7227115c62b885c29e3b26f478e827b227300bc1154f1d80462ff4606828d851a304c08284351e393de67bc8b7c9f2f0a447cb5061846a450a774c0fb1d453b4614b8ed09d17038c0334e0b84e23ba25c9c58b1806382c148857c8b2739f429f4105820a30320e5c28b0449069e03d807d1d062ffa09ec4291d163022082c10523ca2d72082c13d180a07040e581c717f62fdc81f81051c4204e2082c13d180a073c60881c703822fec071859318123a2c5fc8079020a2ff402a81a7172602ea745c42d084a304c9018c0a972704145fe80d3050a09fc9004593827a30140e38bf900f207045fd80e3039e30440e58bf7020a2ff40d380d308520afc7458c01050a3e5c5ff413d820a2ff40d380d50182034c145813d17ee07140e681bf17f230445fd807901c6164c600913920c21a045c95061820a2ff402a81a720c2192c605842d0852304c604920387720cba89cc37d1ef5164e09e8bf7037e2fec071810517fa069c06a80c1046a0dfc2c98b9383c6148c2274593827a2fdc0df8bfb01c607145fc8079039a30440828bfd051601540d386810d0e192c00284290aba2e4c60443618b0e420a09ec10517fa0b8c0d3813d020a2ff4171828b034e035406986671c421a3473e9139046a30046018f871ef6382c132837d17f62ffc1b080e300f607ec29f85930aba38246095139820a2ff417181a701a644e471980e524032ffc6008f9784ca3e1a741c57918152e4e212901f18150f5607380e517f607f45ae410581a61d948f38104841b00ec6034105a3ca0412105c56b045904165fb8b5d1f2e2fec0e08c05038630440de8bf901a6082c115920305c2304c717842d051e199c082868d01ca3a0a105cbfb038230140de8bf907aa08341058b9317fd0f561ea91e581823a8a327c42b18250f56069906916ba15742b3856b1826302421583d517ee06fc5fd80e30c9d0f562b38c130ad630242158b5d24023024609855d034e0b8409e86690de60f541eb8063001e004c761828f0512) (ReplayFast.packedGroup 6 0xac60180cd17f60f5421a812b181e17d422785770a6a15742b28c11181204f40d780588257300c0568c0100563a8c5ae80cd17f60f5408c806b0c761ab40958789086a04140a8d07f01b104ee1b082b28257162c59b8b3905460a746028bff1e66095c841402b886a04140158bfd046a15645ae40cd886a04140fe80f916ba033411a811397fa00ae15085670055033609d8c0f07aa03340958bff0c66044c5fe80bf854202fa09dc0f9086a3c22095c1fd16ba0464034c20d00d104661f28c06822700140828e911c660b840ce8bf705c63014151838d0d1d03360fe8b5d020a431c02f8007181201ac79291471d0502fe2b39068815b10d407d829700aa0f9c6014055889613cc22740239bce2fe200bcbfb16ba008c00b8c0100be30242118c0b180602fc210835d073a3814208844c804741fc0828055052e3caa00bc017015a02dc002810500ba017c5fe8c090eb635ac11a8423000e0b846028c0b00d62d8c31c837d00460dec343903f17f20c740f18523019901565fd8b5d1802005c210805517fa02e62b3859880ab005c05680b7017204143ad8d6b05c230145b1837b06fa0c7402a903f17f2033429181e31eaa1a1c2ae9172819b02dc2ad84c9019a04e202ac005066a008c60584231812126424f85c2804707e47ea8646802f0a841518bfd1ad63012002c1050052008c018805517ee0014604801717f2044c210842b0852108c6098c111816303426d84051bfe07e45fd844305420a5c1518bfd180230142ac8d6b16b9044e00b8bf900aa2fdc78e80ff004600a40828113182204ec08c8c13034e110406c8c0d208e19445fd862d180104660898c110276005c5fc8023023230043288c0c82330014604812b17fa157c0898c110276046402a8bf71e3a008c01491e100b206ac5fd8fa3181904ee0958bfd000a302402a8bf71e3a054409d8c130abe08946028295053630045ff91e10fc61a4c379920482a3035c0958bfd022630440028c0900aa2fdc07f80a907aa30346008301052e0a4409b8c1317fe199c2af8592827704ac5fe805517ee3c7407f82a3053a30145ff81b705c63c9a095c12b002e2fe408b81151a3d04ae095829318020f5402a8bf7053e30140db829917fe01ec11e412b802e2fe408b8031003a008c014802f0456272c1164119804600a408280db01b210cc6064113805e044c5fe8119053e47f40898bfd02320a7c02a8bf703720014604801717f2045c08a8f1d01fe00bc13a86690de604ac761800f07ae157411982ff0b8504ae017813a8233044c5fe802f023204ac1ea8c01052604ee09d855d045904ae602812b000a302407f805517ee046413a86690de63a7c0898bfd0372005c5fc811500a63c740178ec323da003c5ff83d7053215747ff82328257001460480ff00aa2fdc08c82750cd21bcc74f811317fa06e40298f1d02563b0c8f691fe8257005c5fc811707aa300414982f90aba04ea08cc11317fa0b8402a800509fe005c5fc8117005e11f4117411380aa2fdc08982e302a23012089c1191802001460481131826157c095805517ee06e478e80ff0276395c7614151823230040028c090226304c2af812b020a0b8429f8c02825701545fb80ff05220a545ff8c0505c60bdc13a4113834e0464600829720c6044a08cc01d1f8a0f5402a8bf7037200146048f1d046a01642af8c13034e044e02a8bf71e3a06e407f8e8880b31bc43bb83d6802f04646028029036a30040898023020a06cc06c8017182604ac5fe8055028e00146048bf7006200740d8842300b2302c8238b5d17f61d6c170857902a106c608c8c05005206d460081130046041402a8147006200740d882e106f60b5462741b180f201545fb81b1036a30041ea8340823306d408c8c00836b005c60980230052041414b81b323ee03620d9c0170e4e304a0a8c37b05aa0dc208cc11307aa04ac5fe805517ee1dbc02a8bf7004600a4082842101b2303407a904716ba35ac5fd411387aa005c609812b17fa01540a3811917ee06c40028c091e3a03fc08282a3053a30145ff82e3063e044c1e68151085213246088c0d0c4e119c765401782562ff402a8bf7036200146048f1d0abe10ac00b81b318020f548ef81b516ba0b8c2898c048367005c0028c0902562ff42af805517ee0a448fc8bfe802f0014604812b17fa157c02a8bf701fe008c01481050366005c06d83d5027603646068c0105c610cc2178c0518063044605838b1e221baa00bc005181210ac0958bfd0abe01545fb81b100f2014c78e86530caa39f4379843d1802478400b443d80aa2fdc0958bfd036a300c1718c050366041429f41b5800a10f460441b3800a3024215812b17fa157c02a8bf7036201e478e80ff05c23b0c09dc005181201545fb80ff004600a408280db01b23034219842f18222e14605412b805e04ec0d983d5025630020d9c147027606cc01781b5079906ce0028c0900aa00bc2158c13054206cc119413b805e04ec14f82f3045504ee02a8147023200bc09d83d5181a300470782931dd23dec169830716ba0e6c0718bfa8277159c09d80051812304c21ec42b079b01545fb807903620d0607f8f1d1d8504ee17083cc800b01545fb8031000a06e40d88c1117f210f408a81170ee5001602a8bf70276128c5fe8c0305c6301421f8b5d0682480c2ae82e11e3a))) (q (q (ReplayFast.packedGroup 6 0x8cc2cc400587ee15ea001d1df001a000c0118015180203f4141802a8007008c00290470005001600a8c0123be2d7411a800517f9000e00191df002a008c07e801118162fec00b8c09001e2fdc5ae800517fa002c319865f1d22407c2ae91f3027100460078bf723be109c21280108017002c6034005800a000a00bc00f17ee008c8ef842b0852303482380119826005c6084005840a008c061822d21ae159c3278c08800700140018bfd05e639ba006d0470045000e0068005001e2fdc01180db23be2d740288b371672000c600801106fa015431986390c76016434386ad17f60acc0d591d70b0e192c03c901c80ab003401180db23be2d74032805d0002015202cc38d180500460068005001e2fdc011801100b2015202ec023001e2fdc02cc1ab1ef101560018c01001e2fdc8ef82bf16b900460078bf70046036c8ef8b5d00f601e40588bff17f2187c3484003801a00140078bf70046036c8ef8b5d01ee2fec0d5869118060b841c5800300f601e41614003801e2fdc01180f717f606ac06d91df16ba0144001400d8046477c02a8b5c800b008c8fd800523be2d74006823500b208145fe400d8046036c8ef8b5d00a2003c5fb8c05036e00347588ec91d3e01a45fe82e300ba00448644069800a081401180c30455002e8ef8b5d0076002a006c005180a003c5fb8023018601ec000800d17fe081c02c800b0c663a4402e876517f90176171821e80b3008c06191df16ba08d41158bfc8017008c06d91df00ca2d72002cc05004647ec02c807917f2002c170800f17ee06dc01191df16ba0014082904717f60dfc09b8eef0cce05bc346811280b30b840078bf7036e008c06d91df16ba01443258eb10d023a7c0078bf7036e008c06d91df16ba01440028105181a411c07d8bfb180238bc1bf8f1f17f247c48eb4055846a47ea00ad1f70045003e01191f7001e302424a8c0f23be2d7408c91df16ba300402a8bfd00d61a14606800f181212846088495181e300401180db01f22fec0d7852503c6300c1be837f180a0bd4898400f980201545fe827f23be2d7411a80590c661ba4748800f181a0344110801507a5003e02c8633180201545fe827f23be2d741f18c0d181e0344248800f182101668ef8b5d180201545fe82350046036c02c8c110922303c1f1806880b309fc8ef8b5d046a008c2148059035e3de202cc02301b601640688c0c80ab001408291e70289003e21486e90046036c8ef8b5d00a20f5c00790470276192a011cc0d23be2d7402a805d17fa08d41ea8c070076008c62886fa804702e46048431004615741ee83af0256302c0668f2307dd008e0958c0b01723024218810500be054409e904117fe01745fe81fb019a015413f91df16ba08d400287e30d163adc37c8243063a112c20383f10992052c011415180aa01745fe827f07aa04ac605807d23be2d7402880cd046a301c01d8e98827b30140db81bb23b504ae05c8c09203e15740958c0501723024066805507aa01745fe827f044a2fdc24e83b908621dcc0028105028a0bc4601412b8172302421880cd00be477c5ae805500ba2ff411a83d5020a41045ff901f0aba1f8c8728c071d2200ec319906107ca303c24a848d17ee06e460840cd820a02e4604805f027a108402a805d17fa09fc1ea91df16ba08d409580cd180a41042be413d827a304402a805d17fa09fc1ea91df16ba08d409580cd180a02e4604805f20fe385a09ec05500ba2ff413f83d523be2d7411a812b019a301405c8c0900be04142168425181a304c60582a31d4104ae05c8c09094204f460840d18abe00aa05cd1df16ba069c606805500ba2ff413f91df16ba08d41ea8835005700ac609405d80ba0a64150857c815b0fac2c1405d80ba04146068ea1181602e40568c088173303402e810508620542056cc0d00ba04140568c1108660542056cc0d00aa0014082802b182602b414183b7084601f41ea91df16ba01447588eaf07ae157483440ad825606e48fa4055981a300408280550862017c78c802b0af9015605c8c0d015a015410640cb80aa38a422740ad9812477c5ae8c0707c230246068c07076200ac609842b036a477c5ae805107a23abc2dd80cb058230145fd829101c602b2065cc0d020a382c15d40b99812035c16080b917fa30348ef8b5d23d22fec071842101ae03440658051020a00ac795842f051a304c6088c0b035e01f437640b9a0d6159c05c8c0c841b0e5460141b5836a2ff42ae820d0cc6304c2af8c09203e30345b9843100aa1072106c1b517fa15741068f6b057a304c148855f1812407c2c0420d836a2ff415a820d181908ce21d85808447162c2bd420d8aba04140158c130abe30242188763005a0f720dac55d20d506ce733822c83630a0c75841138226059209dc1af17f504ae0dc81bb05f9044e18e8f9e80d708d41ea863700d503365fb81b71e2502e6217857a815b2ffc0d691ec805700ac07a8b5d015a300421a8c03019a02e45fe823504fe0f54089855d0aca30240958c0f027616dc0d3c3e1180d04ee09e8c11002e478a095c5651812157401580f516ba02b460084351806033405c8bfd046a09fc5fd83d50b162cdc59c811900d61884319863b027a3a44356813b1822088c1be837f05c22d8c6024113805610d439440b9818602e2015c435020a044c0568c0104fe) (ReplayFast.packedGroup 6 0x1d541e886c51bc60d6c39f86730e750a2e302868f11ee0a2c25388d08ab7260c5658d8715b1129e483813511ca24046e6888a85170dcc25884c3062a0a2c50c8a7314f20b9609a8bba8517234409682c7026a318464782e506ae19a456c41359116048447e406b891e16141a6834506921814301869100d604d43a6872914522af44bc81211b9a33042b88ac0826b118c55483f507fa3fa42c783950a3e46fc68f406b8d220d141a48605069a123c2c2828b0e8204d41ad8ae11472261c2ad812109fe01ac76c4135891e0d141a48605069a0dcc14586910b0a1d041ad84a70ea20fd416b82cb08c60f743a385d9094a12ac27f81351c791d461a485750e8f0c4c4308d9a8e831d34574428b868a0d342c2848f0c0a1a4414584c90ab613fc02d874d0e51016e1a982cb00b62d922adc4631f9a137c7c9853f895212b41dc84371c490a2e34883530c0a0d141a6858506920a2c3a08a5512c214fc0ed84ff21563f3436c81470ab51d061a48345069a1614348828b08c646a41a984630e821d1c8b347418d961b3439a877f16ca25a40ed852a851718142318741094e29ac2ea8fe90b1e016427f814705151d06302860314a2387428a8ceb0aa206f40f7469186920d141a68585091e1d04348874d87fa40923a3c1470b1d1a465488a7d1512286c4b7869114e11d06302860300aa2a4453e8a89143625bc5388a8d024214542a881d319d1129e16b8f8d0a2a129a348c1210d211ce67c984a88e532c3c4cb8a5515862a4409082c706a60b7435786b10d861b6489f8383028e076c70e8b1a8e4f13fc699453f96ca14fc3bc8a510d8a43fc70e457183a63792184c57106111bb61a4831a851708ec4e3428785160a1c69c448f88c60d343028f9d090a1c9c24786ec8e4f181423184850dff0d34109916c8ddb084c8be8128894f118c7e68f93094d16fe2df84aa85db0bb41b946eba282447235ec17117311ab61aa87748d43071c8df469b945e28fc88e8a6a8d27456c638469183b633a2347c4911f263f32346c34d0b6d1a2e70e85151a2119ce0a38fec8cd3425c51a427584ea13922ddc1a90b750fe62c3904283630b4c0d8422b807608aa16bc3f905ad199e0d591d6890313c4240447d8c2e11f2298c5311489199607d8f6c8cc703748b5414f82e2053a10fc181043d195603b8c1a838b116c8c1416d838a05b2329c5f91b2519461a38ece8643118c190464f85a62c22323c5c91f4118ee1dc8c9a8c53171c697462389de362a0fbc43103ed188663186488c3f17142e48a628c3b013472c45bb81be46c22dbcf9d0259164e12a91708b07071c82045738b7a18722b6c56d15060f8c814456d9ba2370c1f28be884630a7c118456983b6219a097c12f0e71158e8168f028abf1634841455b8d8a459a131c6a904c514fe0ed8d08898b16142ce4113861e044a240c4c50901144e30b84f5069640bc089450fa09e179a251c4f51c7d127e31485e6887f17342f3843f0ec112662c38be088fb13d48cb443f8dc244b221ec59b070110862c3862487e33bac5cc43e78b0e2b6a0bcc12102f10f5e5998149134d0f5621a844e87a70b3c08a914a87a32bcc0908990879b0c8420080d90a3e2d421cec5d92312170a1cac581072715ec1c8c29d0b310e3603d869a83ef151c73b40f781ee07da1b8d1650775041e255810722750d8669c831f1a790d762608e5a8683161433843078b8e3f82180c5d11dcd0bfe0ed874c85fb081c6f042f98bfa0b2c3a842f388c63fa2171c5a30c561ad2161c5c90bf21c543b48dc70db214941c142bf859217e43029114825f1b845cc405b9c7a1de43bf86b10d8a1b8402d8ed881fb17541ab82c70b9217e438a85ff0c1e392435e86d90d9a140c7fc805b97323cb46b44019a11a3f72003c2a3039e0b0c1718019000e0dec0ae823d0ab5001e15181cf05860b8c00c834b034a04241b18cf30a2a136c2378007057e02047aa85650ac60b4402d804516f6111c07e83910c0d016e0938f3a800f00641a8858b000e0d2c161902a80330a8c0e782c305c62d8c1bb834702ba05640d2855b0bc20bcc00c805b00be46cc0974007800e213c1ba885085e70a8c0e782c305c60ddc0ae855b16c611041a381a5066e0b3c04090bf0b020bcc221841e85ef06ac0ef42f399de1012171c1a122de446a161c4ef09ea156a15fc1cf0546110470b904101023d848b7908b09de189a159c1ab1ce90a6622e83fd23161212149c2131ab9015602c8b7b009609b402a42918ace455a146ce610ef209fe362871b221e0c9213ac16502d6072426f425781863da2121c899126e048446f423d8c2e4302119c4250a4a143a115c3e5170e3b1c745422582060e4a0cfc1a10092067a110c3450492058c0c58d20843f04240de8166841b15cc2c583c0840b1a7455241b7894229220dac5fd1d4906c66c8903306c6043c836830c834f17344a141518a3612b20a5c2ab046d04f684d859e827700c40108128825715ac80f41198392379a089c61706963faa082c5db1cb63e1418340d181f603ca044c58901123632066c25901733cdc16d409b8b1615f2035ce4d0e7501a62c385fe80bb09242c0405987fa160202ac09f01de1d02015c0ef013d008e27c809b0839005e1a38f82802b17e42c687468023039c0d8400f94ee208c1ab835b11ed00363008d7c8017)) (q (ReplayFast.packedGroup 6 0x432c4d1412f80b62f82095c349068a0d3402d8147025613fc099812f0b8a0f4c2fc87150e5e1de434782d70d22371c258900d15691a4634d895b1e0612c425a900d14551a3e02d812f0b8a0d241a2834d07a617e409584ff02661c543bc86910d1e1a6c5d084b1096a403451d4691931a2e8425884b5201a2622347c3d3025e016c2fc85cd22d20d241a2805b069a04ac099812f07a6051c27f84db0d1e17142fc87150ef2448c2e6900d1d4a162c25a8aab22aa26d2347c5f9155e0b2487d8ba11df62bb2338d11d1de237d21e9c345120e04bc2e28345069a04ac09984ff03fe0d2402d85fd07a62bf433884b122b64272338cafd0b8a1c54397900d23b2149a1e9c05b025e17141a2834d0bfa1c54397812b026613fc1e98a6b12d23c0c25884b5201a297a1e9c5fd00b642a2097c34d068a04ac09984ff028e07fc1a4805b025e269c59a8a6f15fe2b640ed85c90bfa42743b684b10cfa40340bc8b28825f0d141a6812b026613fc0a381ff0692016c129812e85af0d542fc87670c1e1b0c2d78d68825f17e41e9900d09620d3c0978691148104be16b8a6912ce3c0c0ed812e85af0d542fc85c905ad0d3e56a89fd130228cc0ed834e87a717e45f387150c4a1d9c3b687791c721b0c33e83d315aa27f44c08a331e0a2b221e9c27105db0d546c28d6884e3474c76c8a4082bf269c5378ad9165217f4138412b82be118c30284df069a0d147c984af077210dc254805b02560bb45f084b1068a241c02d868e85db0d241a284630ee60d3417683d3028e07fc02d867114d2259c5208a6f1466076c1aa85f9168e3aa2338c4b10b9219c4348c5c90bf21d9c36189151bea2412338c9a7166a2bfc56c81db0bfa19c2347c5fd173d16a606f808e8527259c5d0896882570ee421b8f9302561dcc350830282bf118c1a683451f2612bc254829302be278c70d82d8840b16a453c8205223116a62d4873f227e2bfa2d4cad913fa39744c0440f974234a453d429388c60d341a2829285af3d0488c41ff869a0d140ff85d908c6387428a84c30e7107fe3028345069a0b5c75d805b069216a40ff8a2712b628d45158a2f0bf230bc0ed86d9070a0abc4d641ff86920d141a6805b05ae16a43028ebb081e2b2c1a683450c0a3aec02d85f90bb2118c09a81ff1c91103e2d4888b0d1e2aa45598aaf0bf2103c553468f8c0a16a444585c908c61a3c3b6870f1aa61a4456083c515711a462e485ff0dc2076c88888a28d1f048477b85f90b662b5c16e81db17861adc0a38735213e13822d4c6050b5119a657283c515b916a675d8553110e17f433485a9185e1b643478a55149a103c535468f9b762e622d4c5fd14be29641aa81db17323aa436c86d70b4a16a43628de31c9e1c9c6b44669947228fc51d8a37081f30bc39785c7078a12cc654852d02ee103a2b8c985096626322a9c5fd2151129e61786d9110e237447188d3091f076c5cc434f8b92427216bc5d908c60d341a28fe90b1e147c149d1bf0b8509c60908cca80d70d5487e405b869e147c02d834d068a01ac138834f0a2a13fc1a2834d00b61784247858508c60d2430286030d3e0a4c25390770aea34dc80f8aa2852718141a6834500b61e84231907305ae0a4a294c927123212cc49544a783e604b418d89d7094e33f46928171192d129e4bc898712c2265c4ca82c90b9a1ab484b8abd024225e2138c34f0a2a123c2638605068a0d341a785150b0a0d2425382d70bea111c13888a912160abc6bd44a7869e145427f91070c0a016c231907305250d3e02d84630c0a41cc1a683451f9a137c7c9900100be0ee485e8213148d0a2e68b8df480d746fc69b405b80d612c4247834d068a0d2414584a70ae2016c1a9835512ee46ec0908bbb040a130c09681f322b60c44638405b86920d141a68585091e01ac1458571094e0dcc302868f0962180c29481d300b6148c70e8f8d0a2a130c2a98147062a04b488c8ccd191e1b1c8e881ab069e1d646218fdd0d22104c547405b8a520d241a6915b0a5215c42538349068a0d34247806b0516118c26486050cd2076c3a09119028e138427f805b11111d061a684a711121a4636286d90d9a1dfc21e8ce28cd30b2426488f100b613fc0d78fcd028e44fc36386cd1c721afc3bf82dd1752338c310c42d0c4114a61a48345069a123c035828b0ae20b2425384b108c6132430283830db21b7c35886c50e6a0b7488c81471c3a138427f85290cd204844d2805b12e519a6593805b152915c62b888ce87e30fc47ee457186920d141a6848f00d60a2c25886690ae2238a334c06b0cd2130c4704669869a0d240f988dd069a221c03584a703b60d241a2834d091e0a2c1a9837306223472253c349094e234a2b8c5d506b618143ba85e509fe1d5c7e686c521fd129e1a48345069a123c035828b0962118c30284a70692239c1a48345069a123c035828b0cd21a442618aff0d3a15c2348c6050cd23f340a3834d091e0d241a2806b05160dcc3488af3132232748ad87299c7605e2348c34d06920d6c2ea873f0d9a1dfc306858b0d211a4e090890c8d2304b4188867317e919a61a6848f025a0d241a2806b05160dcc28a83110cd20d6c647867398a62432334c1f315e6327434945718692123c1a691d3150a0b243028fcd028e2fb48b344a7894e25b46c18a7e894f17442f28ca70eae) (ReplayFast.packedGroup 6 0xc7e2ec887707763dfc2b5919106210c260a481210e510b9602d834d068a0d2427f890f121a223447b84550292133c38e8e392196234a166c98f096e2612161c14908aa416c76c42bf829211548a69166851b0524146429f9c0e31fc25541d79fe60a7c2b940c98192291c0eb42b782422b22145ca1912d60484539426f946a260c0908aca840b28944bb8121153507be57c8a4315e60f4409741d78bc23a4c8e7404f81ba421200cc0190ff6013a095c9330242236a027c34500b60d34102851b02d204b4095801906921814301804f15620ddc7ed81ef0546155c26e91450afd013e1a2805b069a081428d8169025a075c095801906921814301826f0aae013c0758537196609c41aa869311a509c609a88d084df0d1402d834d02d204b46ff827709b908161a6812d025600641a486050c06057c2a881ff0382081413b8536840b0d241a2801903ae057c30186050a9a0d342a8825703fe03540df81c100b604ac1389153095a04b400782e10bc20c34102826f197205d462e91450af509be02d834d0c1232ec67381750202468c62f8661228a09bc3368dd51ae60c7c5be4271a2a612b46858cff0c12003c68685e1061a08162b7859883af04ac00c805b069a0d141a486050c06238c102815f0aa207fc0df81c122a6250c483814919fe208c85f81d712750816095801900b60d341a2851b02d208144a181490ff604b48e88c6c840b0d14483412b869a04ac44341ff99d607bc2a8412b8032016c1a6834506921814301812a83af470c097412b912a222c44e888d02563df41aa82c903ae074c5cc86d71bc615d45f2889883af0d542a884ff03ae1b6477982af1105075e44984550d8a1c6c19184cd036b08ec1f585808257223444d83f10d5a03f60e98fb28033016c1a68345098612fc07e812b036a075c0ff8019111507fe4cf8133133204bc4c041d78bf2259c4ad85cd1d4a17941aa876113aa1b842cd8ef2836b04ac07e84c3097e016c1a6834504a606d446d88d111c20d540a4828d0a1a142c2e683550f260fc42f289d503ae1d5c3628d69064e0b34144838c836b06d40998121026a0a2c0a48932836b06d449c8f8f11f906d65dd8941120a422416481490e121b0c6b4412b897e130c09588e3127604845dd894c82570d344b484c3069a12fc02d83451336225409582e5130104ae097812b026504be8779088825732745dd40fd897e016c1a4834d068a234c446890f121a23dc22a812121de11d202dc34d068a0d24129805b03fe03f470e8515025e057c25886030c0a04ac48b85f917ce189471c8ba104e1057e1a686050c0633ac2a881bd009d04be07e812f0962180c3028345025638740a3834d00b6057c10281b523a20a2c09a420582be04bc258805b17d606d65d088e282bf0d340ff86030c0a0d1407e812b1c3a3e4c28a834900b6118c0af81b50bc2400485b831b025a3e4c18491bf038e0c0c2b7813317e906d60968373062a1a7464781339272226c09088e0825f0d1407e834d1c3a3e4c28a8f8d08c614fa095c4bf0d163b5a07ec13306920d141a6805b03fe04ac2f0812f01fa2e84258868d201904ce1a48345069a016c0ff812b0bc204bc07e85cb036a29ac0998ad6836b04ac2f08349068a0d34302846300b607fc09780fd10460812099c5fd059204cc0da42939ac228d2102c5c506e60a4c4b4820514850a4e15b8ab305262a1a15bc5c506e608144c18977052717f488b42059ac60c545ac40fd81fa269c59a8a6f15fe2b6455281db0b920d3a07ec9470d3a17e41b98205052624542fc8d6301f90a4e4b38d631481081618a8b56825f04ac2f085dd0b9607fc1a48345069a016c12982b7025e2f9c149820505860f4c15f42c3931e03f64c080fd12e90afe2fc82bf096a297215fc2c3131108162fc86050e2a1d9c36c86c3057e0f4c30784ff1f9a051c102911914ba12d455543d38bf21a744d78a5c857f17e438a86d91ac6123c34e89af081d0a4e2fc8be7057e0a4c6b1869d135e2e82149c967052612d44b142bf94822e8425a8a3a856f0d241a2834d00b607fc09585cb0bba178409782b714d2299c517908f14410ade09585e1069207fc1a2834d00b6172c2ee812f0bf20adc15f897f21f62b1a15fc12b0bc20d1415b834903fe0d3402d85cb0bba04bc2fc82bf21f6268c4d089730c5e254215fc12b0bc20d240ff8345069a016c2e585dd025e2c945918a950c5e2732097c12f14d6269456b8b27056e17f487d412f82be2f9c09785fd0ab628d2097c12f1322290c70c8af2825f04bc4b48db9133504be0ed8a5d1d5212d48dd412b86920d141a6805b025e04ac15f91d107a50afe51a8a5f0bfa129a095c12f0c0a118c09584e109fe07fc1a48345069a016c15f85630962456c4a485c5213a17f44834563a01a046c47183d3999e241a1a7c5fd06a63aa215fc4ff134e2cd45378aff15b2076c2e482c90bfa4274099c4b121d24032097c12b03fe0d241a2805b025e04cc48a834f08c6241415f88e0869f17e4302846309c213fc0ff8349068a0d3402d8253069e0d541e985a50b92393c534856312cd0f4e2fc89470e2a1cbc781889a826717e4302846309c207fc1a4834d00b6094c5f386251c7204cc138c27113f904ce1a2834d00b607fc27f81330bf2226c5f381db1ca104ce5f385f90c4a38e45928a6915aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d6302811b0321047e52390be823b08ec2c040fd83b64442056c5030d59017e89983828033046c2f180150c0a00642588ff713ad006600782c91985003e302811b0322016c1a2805f145a17ec1a6895b002a28bc007828b00320d2447b85c5171e0d14407880b0b0a02b4514405f868a0d34007828b0032016c02f812112fa1f1c3e585fb173e16144bc80ad937a084c1088fd12049017e1a2834911ee00641a2834d12f6005456381db137e08e48884019868a0d3408d860509623fdc00a8019026a28aa00cc4b512fe0484517400f868a0d3400c888b0c0a0d241a2834d003223dc170811b002a09c44808ff703b612c40078c1480330d241a680150032017c8ea805b059617442e285e50eae1d543af86c50e161aec39a82eb015a0474090811f147e28f44088a37029211543e886c122ce0ca417c83b50a02141429683590406076474740ad869a0d24610895c80bf005402d8349069a006408d83450c0a057c07e845b015a017a07ec2e115da2bac4c480fd03dd057e30283490bc600542588ff710c103f639b8503051902b62e885e50eae1b1417080ad001e459a056c149121d017e242898880330b2c2e8825306a600642f48c1505d21d5c3aa878f0d8a1aec330805f1bb500661a982cb0ba2046c00a834d0c0a094c2588ff705121b146ed916700320e0c83c86db1daa1afc330805f85ce3adc14281fb047d00661a982890d8a459c2f1817113d9005602d834d0032057c19180ad040a005402f80fd09620d4c302860303fe074c161855083ff0d4c7e440fd82363b5c02f80fd2386266a07ec11b1dae03f41a981ff05131d5c76e40fd86a612c4302860301fa25a45328a5f02920afc8b384ff0d8a154436c8ce481fb0d4c2588523056e1b148b380fd12c612dc4af426f8876101207ec2cb0ba239540a48171223e3424310907880bf046c76b8132802b02b40af820506a60b2c3018605068a006425880150646016c1a6826f00be0b7435786b11bc61aec36186d91bb6459c3df83d70baa33a42f68b6517523bcc216828916b5017e5378a6312ce052439f86cb0d9a19f43bf805f01fa2d92137c0ad02be081402d86030c0a0064258834d04de0a4a15bc6050c061b643bc838301fa4472149c5d106a63f242f381d30eae1d542a886c51bc613fc8b3911d12d20524532426f8ba20b2c29c4205803212c43fd815f015a180c3028345069a00642588323002a081415b8293025a09ba15bcad91466330484881d30d5e15446f1912e852717441ab8293058e14e2137c323068a08141a4801506e60c4c6474205868a057c00c8323015a0d3408d8ed704de0adc1ab8205058713fc78d42b794660adc4c0420589621814301855103a63f22056c323002a057c00c805b069a0d141a480ad040a046c76b828a840b016c1a2801506920d3400c815f064602b41a28a7914f608143b08ee0840b0d146968a18815b08141aa80ad09fe0d3c19286eb12ea2a7c0a482c31be90c961aa834f02363b5c192434f943e25641468a22864b0d3c0908325153205c4338434f859225d488e8b9b0ef102b61aa86030c0a12c42a881d3015a046c76b88cf064a099c4ba432582422a4c0a491aa815b0d546748a1f12b2288c0a48e630b9a19d46f18e430d86183419290050b1616e411d80ad09a508165508977144a08140a482c91db21abc361800f0649081608d8ed7040907fe16586b10d8a0b748b3811b02923b5c0ff4323802a0d2482642c38d961b3438f877f1a32133a133c3831dd63b820ffcb210242299202fca631cc6259a00ac015003212c402d834d06921814301805f038a099c19181ff09fe22744a1893b0586238a191c34d23a1099e1a6815f002a017c0e2826702660c8c27f83551e350c8e1a6801909620d24302860303fd099e00a815f069a0d2402d801900be12c4302860304ce13fc0ffc55103fe050c0e091532389099e1aa832304ce2382191c3551db21abc3588de30db21844779859b2185099e443828d11b5017e00c84b10c0a3df402d834d0c0618141a480190962099c27f801500be238c8e8889d12860b0c49d405f869a180c3028349003212c413384ff002a017c0af42e5847615f202fc57506aa017c14f8883114222c48658e4d196d0a7e1aa82af21fa3bcc12188df04ef426436c405f926e43f44554015868a241c1a288d1068a0d3430182770c0a00642588f7d04e20d241338519002a017c30186050962099c28c85750729099e172854c80bf016c2bc82670bf20d3413b8605003212c483f8f7d025a21dc2f0851b069e0f442e082c50956392402f829f06450f4613b8877069e0d241a2851b1fb61784186857520d90d3e2f0834e802b00542c0434f8936295a00ac15f04ee41fc1a288a3055e0d143cc85c90aea240c00a858511f60fec4de82131dc90a7e2bd90b308860a7a191cca319150c7e13782de84ef1bb400c84b10c0a180c13b851b028615448a991a484ef0714301860506920d3400c84b103fe0d1402d8169025a09c46338c95068a0d344458271025a14ec638817304ee000a18ac1a70a71057e302801909623df40af42e58bb20b342569153077615d47bf42cd8aa206fc0ff415f8692243400c84b105ca181430185510a9a016c1a683450692243c096815f03fe06fc0e084ad22a623dc18f82cd029214bc8e2831518cd) (ReplayFast.packedGroup 6 0x41618781048cd3014474c4651896227ba31fc03f1ee50f3623183cc846706bc119429989da0a62317c0e723dd18a660c865489af3e9426b4621921a12dc484461d87b60bea308c4b71275183e0f684f51faa04248b740a384e6028a306c11b064505860b0860d09c617046b8460d82c21392305c03108ca44ea2f6c34b03ca2b8c1d445e98042027a2e5c14702f916fe2e6860c8b5b012c02681a48b53119c2d4400b801615f21c7c0c31ec90e1e1c3838e8b53178481c45a5838e3b4a2c1cd6f04f1154608d8551062515fe27486068ae33fcc0d9456383ca0e9a2adca491f2646ba1b7c45d0b850db61b6836f01b1155e25b88d488a3173428184508aa3372487c42b782820ada2a6cdf3206a3bca2a4c2d522f114fe04e84fb034114460f6908b0a2211f229ec5950b2e036229cc3bb0ee514de6248daf08123682297cde722dd1216242888e85271e8414941d58f420752174c7a105d10ade3d082b685131e84144428d8f420a3208fc7a1023d146e3d0861c81931e8406443cd8f420f32289c7a10b0514463d085128a1b1e8475045058f42272a063c7a1018d14063d08c6489af1e847df44cf8f421942190c7a1064113363d08d5c894f1e847af44438f42110a24fc7a1148d0b563d082d489371e8478c448f8f4241020f3c7a103cd121e3d08e1681b31e8406c40358f4200d2230c7a108c1121609088d488f33e24271446b870208ec15290ac881f0d2c27d902a87e31b0c00c42f9868a0be20cfc45d0f4213a41a3815d204e188c201853d033e3ec21ebc4410da10f4e2748f4287a317e449242858f420a148a8803487970abc24f43b587c2353a1c2c3b107910e0e2e085be86b3185c1a58eb4869f13d41a58fae864b0f84698432389d6401a189c34719590c2628a90b6815b0b1c05640a98152019a17cc2491fde0cf416781cf1d4e3f0a107c57b0b020a7410742eb8c520b742d985b919790ba60408be285cf185c2a842cd886e4622165c5fd0b0a42a2161c07700fa308a15fc4d7087231fa15bc5e109561704146429f89e2121a149c46109090a367568a6c851711c402083ca8513170c142c46b08d200d213fcf7b01ae016a11fc4e90c26118c2ec8515059a12a20ffc05d08763f0a0f7c2470af907662e481211b69075604187b8826b030406a844e825f118c25440658072038c032405f857635ea02dc0fb089d00662c28766802b051c02f400f869a003c09a889b002a003c09a8947001e04d41a28905026a003c02d8941003204bc0a481db001e07bc09ac12f003200541a683450692181475d81d503b204d40ff88fd06920d141a68015003204bc3028ebb03aa076409a81ff03b605248d5893a83ff076c184812103b607cc0968c7111f212cc2fa8bbe826b04bc1a2834d0c0a04d475d888311160a7c44e41d980b60d3444a86051d76016c49981d5025e016c00a834d068a00641a4812103b6181475d81f3025a31c40ec84b30bea31e20ecc12103b62adc6748b0483ab016c00a834d068a04bc00c8253127a181475d8901112e24d40a4845502420c2486581d50d5e1adc72186c30cfa1c3c7d684cf1bea3f1c23c8425081200fc2d485110e4618fa097c019001e005402d834d068a0d24302812f155e2bd44c68afb02923aec57690cb0242115435786b71c8619f43878fad1f8e11e41f58087083a19a2097c12f00b60d24487412f826a04bc2bb409b8476026a097c6050692076400a8349069a00641a2812f11ee15c40a483092196149487b86ae825f0d241a2834d003223dc629812e80330d244698345026a005400c81ff114108e646a88dd096623620ffc2af11a2237446f81db070a1b5c6f189b111c505ae0b581691992045c01880d507ba12ba0fdc4c1174504d6007801500b615d40fd8a6914c604d42818a6e826b003c2ba834503f628cc09a805b14c605241a48a41002a29a40ed81ff04fe40ea102c1c902d107fe5198a4106aa29ba0fdc015001e0d3402d8575026a0d2412981fb13fa2bdc0a481ff23a62bc410290530e3a1c344309088840b152457f41798d8e1b2c386867d0e3e42240bc852520a507fe1a4800f0aea094c0fd89fd026a016c57b8149002a2bec2ee8aff03fe161457386ff224d080e7238fe483ff0d2412989fd0bfa17244da87670476026c30541fb826a016c007857512820d144828149002a251c0ed81efa35625320eccebb121904d61a6800f0aea226a056c5d10a71003e05681350592003c02d8ed90d5e390c36181d90a7216b40d381491f6e06d426941d9815a003c09a8015069a07645f789a483b302b400781351db21ae43b08ddf015a04d4007805b069a07640f7888f1db21ac436c86b70cfa123c8db8b0483df0d2448441d9802a0d2456e8015026a016c0ec81ef02922c0a0f7c015069a264a0ecc0ad001e04d476c86af0d8637d400a8b06826b076422d80ad068a005409a805b159a17ec1a6800f0bc607bc2c28ac1224e1a645ec41ef8b8a2e0a0ecc0ad068a005409a800f158e2ad45dd413586920d1447b8345069a222c09a81db0f6a17aa09ac345097223e2056c019002a016c1a4800f068a234446d88dd11a605245e1867d0dbe123c4714019869a221a007c1350032016c1a680ad001e04ac4b240ad803204d446c400f802a006446e800f0bc60d245c888d3015a238a0afc5af0bcd)) (q (ReplayFast.packedGroup 6 0x1e644ee8d5f1415052e50a814b13a5133e77085eb22f220c2202d17902662504269871d1c720b7c47041b19b220b3c819824d036206141a1810502aa143485f86171dfe3d141cf89d7057b131c6d841b1930e177c0c282cf1b0236441b183430182170c867861b099e07a42d64185830a364426a82cf217906161a183631b2246543009033049a04140d890d3069e38d40c283a9054a0af478a90670a0a39ac202857b0b16275c2f5875d0c561682282c9d7098e38ac6eb8947220225320d8c34306c636448ca860113b60b3c6c081670c36007401885050bc206c24edcf0d1871135e2e284d689eb13d47a249d58b0e419226bc5ff1ba63b9a0e3ccd11db1025e109834503fe09247e1805d0f12135c16a8f2f1fde025c71681c70c361412173c4c305cd259e155821b1dc635b2287c5870a1e259c8324951855e39022dec5c10b7a2542348c6e10d721b3434849cb949a37cc55d49c79c0a3aca43fc213042200d23f8c5f923a22d0235dc6bb00cd153602b807d08463ac228acbcf17aa132c5ce416182c20f5a194c98502f3026c6f7411d8592052428a817907d6047419443fd855e15320b0c34709de0ff43f881611c0a21fa28ac12102923b646208fac896b22ac25a88ae85cf145427482e684471d5c3aa871b1bc6088a085c10b208926fe15582af1179096e154825a935f035c78747658eca22224c6c1a5131a068a07bc0f701a63bb24d6d0cf0809269e86a8cc6934b118424145f78bb617da2cccc4716ce0f8462240cf99262de41f08c90808b3a1c0228e13019d00363018601001a068c0de915e886b10d42cc49a38c0241c2214cd41085235224d0d1d10b1a090a452c89f055a22924cdc89b03d622724ccc46505f612bc21cc4390a41265e1a68f44932b000c26e83df18d5193e8368c27067105062c2855e8193050432780c90459264e10984609323140c7299088931f13b468a498d837a03da327c5e10c9d12fe25f8ba29313161c5d0420f88c6083a13ac4ed07fa09d23a2cb530e89261e1678d368fc7161c2c687e2930b161c3f1d07520c91cc6281910489d71634398436f88ba13ac1b787a11c8a127a3ccc587239518c6318879886d30da473c474d8fc6111a2b8c5db0ae20c0a2b1c74d16fd117e0a181c31fe64002082c2cf06c604121fdc13b08bd0dae1a5836b0ac50efe1ed83fb077d260e1fd84d093030b3c7dc455f8bf2157a107c3fd041d25fe7438ea301ea107a4bdc1930069107627b878907f609b420e49798b820a3243fce150af6160404a81d490830fec01a43d7868e0f5a142c4ef10fe0a1220bc46310810fde1fb857b07ee10d420b49778862331a4bac3fb0c390f563e383d492df049c87943d789f60ff489087f102ba05841eb44cf92de133a4b9c149202925be12784d68447461411190ae83ff0ff402e409784923ee40ff8097094d21068908fe90b1621020e3c2491f86165c0e3496d897e16da3c0c7570ec21ac436286e10d211b6e2e286d90db61e0438a496b8992381a2abc5f90c490fa62ab88d8833f067c1f447a188ba1e822d4c0310b51257e2c28e94850b257c1424179824205e22dbc5b72019259e2d78b9b0e85258625c852692bf020404284e292bb0d2c878495b8b0a28224acc12b11292546113830c8c1f1d8c01a85c107b612ba297c1ed09ea183c297430989d20c22467c53d0af91dbe3b78de688171d7431587570e06102a44bc5870b0a27922d1c5850b4521f62c58fc284c7098c35a48678b0a161c4ed44798bba45b2220c58514e10e561fe912109da01741ca844101aa11e23c0c5ab0f01102e20584c504470fac11148618aca381c2bd48518c222492427c6170afd18162c3858513e103a6074860484b7096c8848fce84bb0aac12e450f8b0e143a051c04b014520d619481b51f590bfe15782fe8a1f0aac28748238b0e1614460480f8b0e4172001cc1f22ee000a405c4b912911fee5978af48a6b118c8d443f58bf217ec599432597560c94695437987ea0ff41ca41c786720de419c81c7067d074629a854703a2110a3dcc7b911351816302841f083a04d407a850c8fc7346c20e47cb87b20e52234c15d09de11a420184e48f8f030c06285988e6f1cdc1aa835714e51ee64a381db122917de30985f68f6b2fcc8a947a1806213ac20182748f33159c2be479388023e523c4c3fb0b011de683f87628eef3c5402d47398e7212a23bac8eb043624b2376c6ed1ab51dc66ca8bc507ca36223b7c1c909591da66db8bdb07c236f23b3c3e516e11d9610d88988e8331ac5b883e1183e000c3a0817318d11d8e62a910300691d4680f90d90af51d3665283e119551d1e6588ca48e8331cc1f08c748e7f44f4465473981aa3a12394c8b3097222ba148d161052215f2356ccd90d5a2e52393c4f11c511a7643e869c8e132ecc1ef8bb08ddb2ed41f28d4e853b0a7412846eb88223dda35fc6bf176d1b466bc8d7707c22f021dac3b517691afe6a883e11aad1af6218805a876b0ed46aa46bb807200dc00146ad87c2337a350cda922562f4234ecda317a60f846d5469b9c4e331a349c5cd11c51a466fa86bd1db11a3e2c38ee68527084410982928d1b3a1c5d7459b8b362f82345c23b230119c611a8d748cdb36ec443463f81ba18fa11fc4c3047d164e06e85928947185c25142c380f20b0a22fc45f2249) (ReplayFast.packedGroup 6 0x10bc0098c7b0cde05340c78d3b09360a541b0418f8352013c286818f00da34f414d857c831f0a5c1518d3b00da34f20c4c2251a7d03860098cc518f6040c69f8f3d1e92195a036c0e71e5100fe8708cc4802700fc00981c5025900ee01d8e8a807f351469f803f186e063c687818719e206a40cb801302de148c8de8baf0076038c0ef86850c6e019c1f284571a8d00fe69f803f01ba037c24c8bae807f004c02780e11a8e01b46628e9b007e05bc291804f175e35142a38d0f05ee1a1434186370c82198c04690a70303101c82c406d81c2351c009816f0a46013c2488d4900da2ebc6a285471a1e06bc0ef86850c6e0ccc33140e182de013c0708cc503020ec467884b1007e004c29183e5070a18fc33184071a8a350c31c842f0d0e16ec687853b1e7217848c48e1d1c0e12920c0c0e1198a05bc009804f030206246878d4500da2ebc1158e051a910ec60368bae81c3004c2588511007e05bc1d886ef0c8a03840468d411a8a101c21883cf809e112a1d8c16f0026148c71086871daa0bdc67881811a1d03861d883df007e148c78583cf228e35146a480b70856350c29d8d4b1a1e2e24129866501c234ea1c2c66301ba3dc2009cd45070a004c6878d3f009e3a6c5d7803b1c02350426a86330dd23d6c3358428870b013c74d838480271214009812c890b351402791bd175e038c2828cf1090a14fc31986e301e6111c22790191a9210c46a18d41080e40da29fcd3f237a2ebc01d838500cd121669f91bd175e00ec0b784848a0b34fc8de8baf007605bc0c38485986e121404686430c6e0e143314485809e101c2048cf509090e1602790a71c023512009cd45088e2e8c203846d237a2ebc69f803b002625dc6a090a7070a1b9c31e84d58cc6019c61b80e51ce234ea009cd3f237a2ebc02780131a1d04e61db84232226198a009c0131c02429a009c0e30076019c31986350cbe1b941c283c91a82004c24a8139198912667098d0e821b04b4094810d08fd12166a1838f0a190fbe7438c36875f013c751433380c21254853410b8942331205ec493091214e2027c04f1a89023e0bb8e8d0f1d013e06d80ef01ea30dc5d78037017a019c853808f1a9603ec07a8baf01de30dc05e804f006e036c033837f187e03e46878333090a15941978d491a7e1254249901f0aee0ebc6628d4309821024212810b07de31ec43486fa817b023c6a580f501de30dc31986e3017a12646a490a71a7e1594197901f075e350c20484cf884a0fba24ccbaf214e12161bf848d1a8d0dfe1f28d3e866706bc0d584851a9233146a383e30942350205ec0fb1a7603bc61b80f5175e023c6a580bd02e62d2c5a682bf8b0a420a0b9cef901c309542bc8d38817b350c31a864101de30dc07d8d3b114e038469f408f81ea2ebc0778c37006e036c0b990a700ce05cc6a0842b017a352407d8d3b050603d45d7805101de30dc03b80f91a1e036c319808f0c9606a4678417382e6351c05e80ff891a3522070c2ab1f3502f607d8d3b050603d45d7805101de30dc01b807701f2343c06d842d035e193432586410d0219a405e8c7b02ee2dac15481dc817b03e468781af01de30dc03b80f5175e10b407d8d3b050605cc6a38d3f00a2038431b82bf214e02f40268495198a1224249862d1c3603fc01a83b91a86387c1298e6a857f198c5d741739a7e03ec69d828301ea2ebc02880ef186e00dc03b80f91a1e036c1f28e8b0c6605cc6a4842d035e192a0b9c0db01f603d40778c3701f2343c69f8baf006e0f9474586390d0e18d4320863700a234ec06280c3011e33c40b981a90c7e164c046808b03ba03846a18d39080e094c1bf842b057e415469e8d4106660ee43b9408f8c6a19043198d3f01f634ec14180f5175e01440778c37006e01dc07c8d0f01b61264317864b1a7a06ac662810f011e10246a184db0cb205b40b78593066e34e2047c08f011a09540b7905f1a71126606080c3017a10ac2138d411a86433426d84431c5512160d781ab1a9211ae2488cc488c324d40ed88928877175c1ab858d1e9d0be60ae824905f1106e1a98014880b0ab472041e7890a246a013c34d0876118483f84fb069a181c202809d0a96009c20d824503cd118604e84fb16d23ef43a64405869a101421dd0310a7e042483f898310fd101627d839903d20794856824509a214345b4439f8316025a0dad0cb0d5e390c3618fad036a3eda1b1cd070b050be617c87dc802b005408d8ed90d5e1ac436186d908d63d2a00ac4fb013a0d3481881a303a60052175c5c705d50c3627b829285430d241248fc300ba10ec3e38e090b05098e2c382ab04c635b2127c5c90c49047e27b8e45023d087e1ba8ee10ec21b842cd8380836312942568467033906161509068829701ec7b34007890e01fc0034091868640cc12782cf0122193c7ab81850c0e0e7c6c883630bc20c344c38cc91b0216b41464091930e177c0c29033049e0b3c6c08d910686170c048821f0296061c7a2812708c1052e85f812c8123364416785df029615ec4c38363012233242b3830c81233644167814b0af60614819824f1b020d0c0aa853d03d20694048828c829706141a1860707d6261c2ef8d91028e0b3c8ca8363020a185c2e184530362332440d8217080a133c3ab875d0e361a5c26984d50296126450844d589a6052c5f091790b0e))) (q (q (ReplayFast.packedGroup 6 0x2964021804f8b0e364a01fc9cd007e010e2fc8b26807f0ab452c803d8b0e1724194403b8b0e154c52c403986ae3d3a014c029005e0ada009c27105bd00261d78baf00720024687804f1a7e004c1f2803b1a8d004e01c80091a1e013c009803b9a8a10c478440139a7e004c63d8d471ffa121201ccd450ab22ebc853801318f6351401c803d1a8635040048d0f0272451c61b86f30c7a2c7407283a11a7500e66a280390012343c01d85470a76150c6a4803f007a350c0098c7b16be3fdc7c68cf10996256201fc0091a1e00ec29d80130a8e17dc2a18c7b1fee26e42f091d102660d441ba8de9134100ee0048d0f007206fc02781f08073004c63d8039198a040401e8d431a820edc2118d450076352410a8d590cc100ee004866b1a1d00e60098c7b198a00f46a18d410846351469f8409186e00e45d790a700823d6c37786f31c4218f4054864880730024687804300dd00266a2803b1a7e002401e8d43002631ec01c8c3708121e5432186411d3e015c01f8d40807300e46a080651d0e429a01cc03b007200f46a18009084a06bc03e8495007e3314710805300c202ea032c039001206bc01e8d43011a46d42a64057807200f46a18009084a06bc03e8057011a1932030c0e30d1900ee01c803d1a8634fc0048425035e01f40098c7b1a8e11c401d8baf00c233c403284c900fe33243f6891b07be35043448d471a7e00f46a1801318f600240308cf100fa10940d7803900762ebc03f8065099233240b6834703a63a1c7cc40659a8e0194389801318f600f46a180091a7e109423885250766013c11984bb0e4a0f7c37c8d4103020fb2032c03d1a860024391823280c3040c0b884cb1e7a11dc0a740398156004c63d8d3f008200f46a18039198a01845d78065092a350485383b080cb2ebc69f8009002631ec6a3852508e20f9448f829f1235018601c8cc500c201c469d4061809e0a0413e82831a7a34e46a5808308b100e601e8d43002631ec3c78039175e0a5c1f740399c4218e474f8685015609ec0098c7b1a7e010400481af009e01840338065214e10c4227852303c60df41538f7b1a75002601e8d43002631ec6a4808f0012108c2138d411a9601b405b8baf00723a2c319865f094208aa05bcd49011e00f46a180090846350469f84a100ff004c63d8d4708e200f46a18cc50202037a036cd47009e0dfc5d7917b065d002669f808f1a8e00241bf8baf1a9200f46a183df1a823a1c61b84a1054500260048d4b00fe34f40d6808f1a8e352401e8d4300fa004c63d804f00da2ebc01c80e301ba0a1c0ea81c919e205c40c4406d8012352c03f8d3d011e351c6a4803d1a86004c63d804f016e0384036828703aa0724678810302e234fc1d98f3d05161b9c32e40e19a92015c6a08053021501b60048d4b00fe34f40d6803d1a8601f4027864d0c961904340806d186e010c706406d835a004c63d81771a8a2dac03681dd04a634ec1be86648013002469f40dd80a239cc745400980fe34f414781ad011e351c01e8d4300fa004c63d847100762ebc06e800901bf0fbc204813081bb00f46a1807d011e351c03f8d3d035a0a3c01d8baf002631ec7438c3701be10248c9864c816f037c1f7403b80a20f940718e73007501fe0478d471a9200f46a1801318f6013c0e78d450866123c69c8d3f008211c41d983af175e01441f280e3007618cc31a86370dc61b941e48409186e01fc2438d4b02960fcc0d481ab099233c4662816d021e0db47b7408f9a8a352402784331e7d023606f80e30d1a30da01ec03d011a023c07f408d866630dc0468d0f002631ec0bb8d451a7e010411284070ab22ebc8538384811f023468781af066630dc0098c7b1a8a10bc06f803d009e125401f8cc50cc2023c3208523031e1122046c03d009e023461b8d45085e104c2a3844c811b0ebc0438077007a004c63d804f175e0374046817519e202dc21b83b9091a12541748d49198a09ec08081b91d1210b41978d4a816f2ebc69f803d002631ec6a090a70d7618cc374865f1eb602dc214864908d502365d780dd002631ec69f8041007a013c6a2842f0a8e02348538385080e1132046cd45002631ec69f8041007a07dc24684071a920d84046403d807a0ccc61b403d9a8e004c63d804f010e00f40b98d0f01be05dc0dd8d451a92038467881c90a1a34fc238814d198a3a0429181f8829b136c32c82f702da0d1c7cc838e81c305cc68781bb1a92004c63d81771a8a351c07081cd029a196c0cb414d8d0a05320b9c3eb075e05cc6a48baf1a8e077c6788d450a7607e20efc0dd002631ec0ba81888377004c63d803d1a8e013c06f81af02ee14947ac8d4503be101c3428d3f1d5e3c2c0dd8d4082e72ebc06e8172837710dc22541739a8635146a38baf009e10bc1e7844d085e004c63d8039009e101c2098411186e34fc1f28067070a18cc0b7817702ea1b3c32f8d0f19e2438417481f5198a09ec1be839907123e4c69d8d3d063a05cc0dd835f0c12352a242c47112350f3e5d785231a8e004c63d80391a7e0f9423887168763466c03343618c863a7c01fc01318f6125401f4333a332351217bccc9221a05b2151ccc5052f004c63d878f0cc219043ca84091a7d08ae3c78cc4844b10bc1e74197802631ec0b881031a8e3cf469f418f802631ec20384130f2a30da0a6c04f0a1a) (ReplayFast.packedGroup 6 0x140c47f8147825e118c252855b0aea407a037c039047201bc483818d11ca087c0a3406f82622404483801311fa12cc882806e828f04c422d8147231a111a0a3c2af002635ec2f8814702e622ea0a3c013231e051a10fc907031a23940988901002617641be82bb1e0e26bc13f821f096623f413e845b0a4242d48588db305e214e213ec131120212cc7ce88fc843f0abc03085c90262240448385f912be15a447d8b69111506ae2ba8378826304c448385f9002606ac45d85870e9e18ac2ba8903047216344ea41ab835613cc009861301c106ae47d8131120e004c2c2855f00df15d44814013802623ec2c2806f0eae2414805890680df241c77089048027087c47e8907120a3b84009890100de105c47f4013843e241c48280611dc21d5c3588013120a241c2e68027069e22ec0d588f6843f241448384bf08b613dc10f89011fba1d543af8de30e6a3fec47f85030a4d06661e28038821b38e46b6403980c200e449187a3050216142c38919117e0e7c47c82c9004e223c086891b1b0e037413e891e821b084c013822509ee066408642818072248c1e884d684fb3fd448e415f9c721d640af82da807300e413e88e9020a23e4140855300c10a0603085850b0e246445f8027131e345427b8281111d09f6492806107a209f402788be84fb00e43d1827d06b623e42ba818b073e0a8213ec239027e15d449040399212018413e82c7124a0d5c11c82af17e222fc1ab85d500720e042c586d91f8615f4362868b11f109f6484827d117e0ab403083d1007a08e2140c91b01ba247213ec8e90472018448489250f460ff447c827b873e07d2138c35b1fad097e87386011be108e60fd81c5115608e4459825f17c222d212fc1fb0f1a16142c382711152227c4418ff5115a018406e839f114508e645585c703f6184c11c85850b0e22a4071889e847315d414041fb847207ec45585c70aea22c412f88a90b0a09ea12fc23904be07ec13e88af0bde15d425888ab0b8e0a042c3889f001e3f6445691c7132222d2140c27b116109f613882390aea22c40fd88ab0b8e09ee2af88b484bf22d44578239114e07ec45584b30b8e15d412f42718b0a161c4548027113d097e2ec88b1220a13fc28188ad08c6129480f84df09da050445441fb916a08e40fd88a90b0a01842ba85c90abe22c211cc2390e52229a11cc8b300c208e445485850c8d08e6459823900c217ac3ab86b10f060c2c89a4239916612d411c88a90b0a22cc3238060847322d445984b5115e3f743aa8de308a240244564233a0fe01fa014c01d005108ae22d83be8383070422f4225a0fa0c32002c595000908162ee860e82d708140b542238b0e097a10fce9d13ad08562c38b9e84030d2c28b41f78b0a135a0fac2cf00fe08820efc5cd035507762e48caf08410736303853104f106ee0a490b9200906de43e8ce2836b3b3436841ab8bce065e3ab875d0d4a18ac04dcdd901360fe20cac51b224d063e22e832316f60a640c3858e831317ec2ff86cd05ae35a4802850b04020e320c0c09d16322b542c2855314d105de2e485870ed905d611a800882e7161c3a2405980b23bfc5bd417185560ab44e241638a8e269a0a7c9bf1149053664a85f5196504e62fa8bc08263172403040659ec613dc37f829280c3023447080610093023447188e100ca13dc09c81310092053446d8451038a23720a6c45d09c20c8c7258d1280930234470813900ca13dc47184ff0782162c2be80491dfe107c0e28e02811b023446e81c500c902362ec80650982116c471808d11ae16142ba88df0ba613ac27f850319aa12a446d901f036e16da046c1fb00cb02341f4806511c10236046806580ca15d446f406580ca235c2c2917f0abe238a046c8e311c2173403288d70b0a17e47524065811a01948bf88e3047213cc309857511be22842c6860711c617e40078985116d0196046917f11c617e43cb8065073e0532032c08d11b2238c468814f004e003c443805711ba058c46d898f00ca234a0b1c9730a0634020a7c08d22fe238c2fc814d916e15d446f858d130a2282046c8e10272238c2e685e50eb245fc2fc8797011a1194233887f084222da046c8e10272238c2e685e511b205347fa88db0eb245fc2fc87970aee04c468f8887058a108445b839f11a20524046414d91aa238c2e688dd0d8213fc28182f311b501265bd845d064601242c7414b89e63f2a0a3c45b217e130434c84828113420c04d808880c3235c2c28060827312c45d183e88263009c45b858700c3018447185cd1dcd043e25691530aca1b52085c12105d5042617883168207242c49888d7032a23aa07fc04d1ee903962e98f4e81c713cc070c00f0c0d037e2c4862481bb05240da40b786ce43d2055c671179102a629e8fc2811f171c2e48a1c811b1c74363883480ff0174108821302c6100c01a406f88aa088a036c4451c4501260248109030e04a2033c21b001101967fa88e308c6163c0a38fe909fe0194365877d0dbe0bb446883d703fe19b43a988b680cb3fd42318fe909fe237439a82390a4d01862fc88e280af184c6f5403fa1c62f5a01dcb25007e2bb4593803b158e0d5410f404386ea3b843b086e1087900ee01d8a0d13022c9c1a8887d06e900fe01d8a0d007e4654563403f964a2c9c0f58a588077010c01f8aed012200ec5634043952a)) (q (ReplayFast.packedGroup 6 0x2e17880a4800f032c85f82d105a6020c0408085006a0ee40948f21231e13e422d8403013e071400781a104da09cc049857d000e002c27f808719c1001e2f08f53000e12ba005d0bf08b6020c06582d105a6021401a83b90806027c0408129001e13e40d082731e42463c0e2800b010f0bc41d18618801742fc22d808301960b441698085006a0ee4201809f010204a400784f9034209b42be80eb038a0ffc04984491d0e43742588f2102360b3c16285e1095e189c069800b05de0292005c26d0afa162c743827305c20c0c18d800b06fa021c0c085270e5e1ccc358862b05ba131452940878aba08340438325076a1da43568b8b0eb60eac5de4083819642fc16882d30b02020c01a82fb07b20f6c1c940eb81b61604041803509a204ea06dc0851081032e02680818426020205bc57d04de160204fc2d3059e04642e78de6810341fc85f82d105a602042a08ed7059e178401a841d013e1e844d284c1091a124476689991c56070c6b780390e8201844cd8012813f42fc04f82f105a20b4c01a841d1dae269424a8ecd088e02963508038813f42fc16882d3006a178422d84af040a0ee43e54081a17e0b4c16882cf0bc2116c040809f0392050c102832321be05aa04fd0bf05a20b4c0408035059e059427c8d8e810f17ac3bd87570d62272a039c4f312fd00b60618f008007000c11c402b810e09f2001c575020e396c2ec800302360a5c7668ffd0486079c8d3821b0dda0a2c80f8f7f06e2017473540039cb61bd42ec81071cb60a44016827d00e6000c0158241227500ae0258eb91cb6176413e8467014a0d24015809e814b396c8858615205602940ce8e7b0751029672d85d904fa12b4298809f8ac600e2001ce5b0bb209f4039809f1cb6442c83f839b0bb209f430580a5227621fc2318f0d0c36000a052c4670481027e72d85d904fa01cc04f80b7019612b425285c10149032e2ec8e5b04fa032c66d913b0aaa000a065c6150bb2396c305800f2126084410982790752140414d81cf06f502de2ec910b1cb602dc0d840038072000c3b240b7872e14ca052c5d90c2a396c88585c308ce05140ce8e7b01a602dc1d480a184d6002a04fc27d0182027c8f28144813f030425584630c3600e43b2856301f21d02039ce871d4601cc06080f1003a44ec231861b007226543b2402d8bb2041c72d8087053e00b2043c13b025a0f745f9845b0e7100b608385d91cb63ff4016849d0942028400780871cb6028404f8b5f203e139c8a186151cb605140ce80d50196181c20c854f09f9028630a8cdb028a067406a83dd02220dc204fc0c1018a1b4c0a240879cb6442c075849d203e18542ec808701b6027c052802b01da3ea405040eb803a0084525814481b7396c8858087093a18542ec800f01420ad4134800a81430ea48a18e7a810f06fc0ce80eb03e2007466d8f31014100b6083901f0522396c0308765005a0b7c35b867d010e0adc7bf843101f2032c735408783a636fa016d10b00c2396c08382910eca00e480f86150bb20df41518343025e00b4018802108ca0f641dd84a9058a0b7435b867d02ce021c2e582cd02fa05fc0d482a707520b5c7358eff094e148c0e680db03c61dc434282351d3e3b545b742a786860e2c15342d7868615141d442cd895200e42728fa70a6246b43b8823516fd059e72d87650072176430a82b700060cd40e490f502ce03ec184844e8007000c3b384dc825f396c88585d90eca0a8c1a180391efe0f745f987b501aa12a4097861b067e0cec1c587711dfe08d45b842a3a03e0a8c04383711efe0ade3a384190ee90a9e076833b0ed61ed413485e8854701840378ed90d6e19f41b88bf3025e05f40a4893f043623ba150c3e300710a46083829105420a2c01c427d84fa04b2150d0bb0ab23202148c291053f3a8c03980c523910a4601c86ed1efe04ec63e8b7507ca320a083c575020d080623182cd1969044678680b6820f041c30a8f21081e0d2c088894521e2248449b892d129620a449f4111869607b4251840f08fa146417389c6820f157472d85d91e420444148840f040233bc08382a117e63a1425442018c2a0d2c87882011cb615742ec91491e420a8c14f84ab095239ac5f9429f9cb62d7c0cd8e87053d0a8e72d81e50546336c0a242a383ca176485a42a18c2a035478683dd0bd90a4630a834b1bee118c72d8f2105220d3c1508073053d0a86023829e8223157408882b50316415c00541118aba176472d82110696424c150818b0b86459416c87510222453a150c46508ce21fa14fc039088e0a7c10d88ed11d623bc478882911e90a7e3768038853317e43f142979cb61bd2149c23100cd0a3e3ec89d485171afc38483e507c63532118c2310dfa0e92143ced912010a0645382ab20f509f622d8106843f221445e81db118d0636230890c82e737cc48041478afa002c3e38362828315ac37a406f80de15d4009406f920601944838013098223f42e3806f028223ea037c1311202241c03785030a6a23fa037c90700ca12c409891051201019648380130f3a018403788f70c2a396c47285d5028e05cc47e818d047215d448184eb12ce161445d806511f506362ec801282e7051c0988901120e004c2ba8039120612cc8824147802604c4480890709fe140c47f85d9028d01be00985d902622404483806f09fe) (ReplayFast.packedGroup 6 0x402e818b10090266013885c812701e403e8fe51101020e042800100ba201404182f91079020e000881d00f201ec618405d80022074000805d10e217ec042884b0b9204ba02ec00100f201ec40e80eb000220742e480851096017441583d70626217444083510b1217e46fd87ee80bb000440e800110f2020c4028001012620f4042884b05f221c402e888081270004042884b0b9201e42fe841b06a6459c1f8885c81070004042884b00ee01ec6b681070d6900060428119000101761ab807900fa3f9476f90a48003000404187ad0f22023402e803d0f15020e041800102c2024c05388070fea1ffc2fc85c90131029e03e807700f6029c2c382230d561c1c7e9885f102617243d840a780ee01ec08340938002020c3fe80a7108e058442185891022172442680931f69029e4248001014e1ff2057c5fb02ed029e40885fb00f201f442681770e3e3f92041c001014e020c3c840a7905e01e403d80ae8107020c053879a816301ec3528222815f30c440840a786aa01e403d83270d921aa403b8222810720fc03c807b1862207a02ec791055a1e7a000c0af00020174161807700fa01ec61e818b010631345588512810701f402e80770002029c62d80270106062c0588c5916762cf4304887b10be056400c40a7804e02bc041818b00020174161816d016201f403b85a5189a176405384af08ce379c67a8c56814f01f403b82c302da305c03d8c3d0722029c05a807d00ee15742b781cb187502be041818b0002017416180d51bce045c81e8f4c80bb017400080b10caa062c0418027027501762ec818b010615e40578fdb00ba40f410e85c280bb02c40c58083000201e403e8077185230ac60e86091e420172057c0b1031615e4000834d00f201dc05984fb1e8e03046148c2b03463074304811b015d03061a6819303de000403a81bd02a600940268034816702c40c580831c0e04ec0008628816300041a6807900ee02c406081c903860b0c0d086eb184902c6041818b000210e42ec82c3207a11bc2e1408385f2020a057c83f013b027c40f4083804e13bc000834d01060684161807900ee100473b8c24810701f4058800100ee02bc6198f8b013a020a057c1d31e42000405740b183f2020a057c4ef132d027626d807500ee01f403d8001187a091419084ef1b96425462b408382b63c84277800100ea020c1e682450139020e52484ef0f26118c0008df902b63c8403b809d048e0e740418dcb212a0b6405782f11891020e7c58082815f47342f98c48813b0d3413c9045131902660788fb481271c143d8405d907e21d44368fad0e421b34005c7bf103d000604e8253014e02bc05880b300f201f403d80010016062c02e884910b221bc4808585200a062436585a71f81017603c807d00ee01ec0ac87011fa60594421400b80f201f443a885f1f6a3c843808fbb10d9000600084ef00160d3403c90f10be233ea005d0190d3d0006005800102ae024c04c857b0b02091c0ea82848003002c0c18187013a094c0b7807900fa01dc03d805d02da00040ac87011fa6210c42f81659066215c101900482b301e403d86c302b2211c43a9005107505663618e4300f201f403d8fe509a63f7c41f4001814e000405780b1016601e403e884910b221ec43789010b0a06242e38b49168a3a045a1405d80ba002e0fc8099013a002c142840104120e72005c1f9013a002c0fc813b82da381c2ec8ce1095e26b406a821c80170274005809900ea05540ac863b006904668b18085023220443fa8517068e203409d81c51029046608c8516828b01dc03d822282330d1c08c413b8bfa171c097c07700f6088c2c38dec823301dc03d879f0f221e6c3df86c9020f1aa41114085810a041c088c4c30005041e40e8111100a01dc03d8107068620f43df86c90d52161c1304107820e1f7c042861700f201f403b8607109e13c4438886b1f5a1c647e34111820e021430b83490e4e21ac2bf87df00f201f403b88711f5a1c8433f8fc71039041e1a7808481db1efc40e4085810a03b444080850f6603b440e887100f201f47f2871d0e4238e436687bf107a02446b6882a81db000c3d780ed09821eaa076c06100fa01e47d687210d9a000c25884731fc6185409087bf0f361e1486980ec813f3fc43df4085813e021430a810712ba1e12083c3430c2a36648c384ed00c21eac00184b100f201dc0908fc70cf21c3423d80ed83321e9a042c0030c2a021441f85f901da041c2608836820f203403c8077174e25743e440ed8b0e16143fc898f1065021630a80ed12ba018403c807700f61efc36486cb0e0a19f47e38fb5136a161c04240ed800603b43df86c90e0a3ed426081ab10a903b600184c11029027e40e809f0fbe01e403d80ed004e062c42e89b7107903b604f87df103a201407687ee81e31c1c84040ed80f201dc03d826310564674075cc311079027e40e88810bf201e403b85c9013e03ac2ff8ba70cfe21ac306817c81d7161c402409f81da21ac04f80eb0e0103b603c80771f8e19d4075c6c30f7e20f4065c1ff0465027e03e80771fa621740ff818e810f159c51840858f9e263c3e14083869a13bc2d6828481031cf480b4033850e0182005c033048e02da003c5e108b642fc16882d30102032c0758083010a00d40e2840307720ffc0038e131cee002c25781c31331)))) (q (q (q (ReplayFast.packedGroup 6 0x4c4658061113617e400c807712da076449c407780c20df42e487b921a101d645983fd00c100663de85870b0a232c1cf892e801709545dc40018032000400587570bce16bc2f58ee10132217c04e80b9103d0066000800b0eae00642f58ee100ea01e403d8077103e02640fa809280ef000400587571dc2201a00cc01900161d5c0008edd1059006600587571dc20002005c00b0d62000477085e71b9e207a005c0610d8a1a94005807700f61efc03e801904461fe200cc07f00fa006420386c50f7e11b435882df0236025a03fc07d0d8a1efc00c86b1106601fc3fc8d6d000e208203fc6a5013901f600c86b100160b7c08d82db0b7201fc352807700f60c8c03e8803161a1fa203ec71b00f201f4269408589ee012c7f3896f01f2115c3a640238b02008c77e407f8d620064035c2df05b6046c162822500bb08cc11040198d8a01d400c806b00ba2154042839f106d017600c807d00f21c6c7d6806b0d8a017440988570f7e029a02ec02700ea0e7c02a805c80d7027c035807e813f1a94005807700f6200412c82a90fcd01fe3ff87f500fa01e438d8fad10061b1433b80770f7e3f1c3fc81610f8501ae03b80b1001500663b086e1013e006403e80790e363eb436286b10d4a19dc0058077013a200c3fa8d6d0f7e3f1c16f87f70ff215443e14019880e1b143588677016600646b687bf00d6062c41040198e361b14005807500f6202400c8ddb00fe2032059c40701661b14005807500f201ec0fa880d200a207a059c0010d620b6c2d981f6813f101c36286b10d4a01d404e8801102a35b43df882503ea20da04ec07700f646e204cc4b100022e8c42984b710d900a60b680290edd002e000800b0bce00042e687c0812730c441f40858f7e205202ec71b0d8a01e403e8019010a1efc02e40858e361b1441b87bf003101ae03c80770f8a3f1c412405d9f5a20ea00cc07900fa0062005c00b00d61d5c3aa8de30e0601d402e858b010a202440f8271101a0e7c7da8812810b01ac3ab80850d6201d41cf807f1ea20882042c6c50f7e1ac46b68820810709241cf814680bb01ac3ab86c501261d5c04286c50f7e1c0c33b807900ee161402e80831f8e05f408d8fc3012f20cc1128836812701e403d8809103e3f0c195880c810b1d6400085c50aae1f0202ecfc300b9020e7e187c880d701ac3fb87570d6235b43fa406b8b0e1d5c352807700f6098200cc8151f5a205a005c79f00c21d5c36287bf0032024436287bf0d4a1f9403587f90b0e002a035c06b0b1a1edc2ef86c50f7e1c6c381867700ea01e403e807700ba1f247e388370e4e0dbc4808fe5107501ae36287bf0fca0004381867700f201dc79a87f900ba1f247e38007106d01760138fb510650066048883e801701dc03d825c800302143cf800b00021e42005c0610b920ab403b807b019a16cc09740018016000403c807d00ee006443a87e100ba21b47d687210cfe026202ec7bb00ba006443d8613012d006602e87b30106002c042807900fa01dc00c884701263eb4390867f1f8e204200cc7bb0106002c3d6807900fa01dc03d806b003202741aa900503761b2c36284530cfa1b640be811b09023b6c3f3409d8f76184c000800f0c0e37ac2788837049215d40a3401980d601e403e85c71f5a1c84721867f001e006404e406b8f76184c005807900ee1fa40358863013e13cc42b8585174e205a04fc00b1f9620ec40b8121013d01ae00587bb0c2613c47e58575107601ac3db409d8f7601e403b8057013a3f1c409409d8f76184c303805709e22152049c7bb0c26021404b88448107000402e87db013a1c7c0498082813b1eec309800b00021f5403c807d1f5a1f4c04bc4f101c1020e00087c5010a1f34365877d036e020a049c00b00021f5404b871f0125025e03c807d1f5a001c3e940938f76002c3658083068a0b3c02b822080bb00043c287c1001601e403e808500ba05ec33a8e431fca205c0ac86791c72002c0008075012e01d46b681f5104d0176042879e8017017440f809300ba1eec042884d0016184c43d817b03b619f436f91110fe5002e02e800b107e0d14042884d0126027443d817b230e19e44368fcb1c721c3409084ed175a217c1e28852813b002c02e883f068a0f4c3dd409380ba00043f0400b80ba00043f0805d0f76024c005887b2042046c04e400b80ba01e403b886d00161b2c33e80999f8e207a005c05d0015024e02e809302f619d4361800a81270214426405d8f7600040598093010a17e44218fb50b0a1c1402e409380f201ec049809902f619d436190050cf61c143dd800100fa01dc7e980a7016715d41ca40a7846620ca04cc0010f09024e3dd8001010a01e403b80930f9a212430984e91f9620bc40887bf0d9619f47e388451cca4082049c0cb0f7600040428093047e2402049c07900f6401436286d906aa1eec0008085047e3b6c3f540838002021403c807b0f9240143e6405da0362042000c00100ba21c4042884b0106201404986a31c8617ec03c807d025e169c269405d81261aa436e86a30d860214000884b0106201402e807900f622042fc9005107a0ab42c3902310d634d40cf40938002020c4028085028a212a041c18b000220f404c800100ba03b436185fd038a21ac2e3801880bb000443c881d010621c404987210d9a01743df883c80bb) (ReplayFast.packedGroup 6 0x468407e8a3c80ff01f4019807915ee298c59681db055e03f40658c4b0db2284c58f86b100d501f603c803b006601f451e8af723422a0203ec943137627444e7835703b6099a03cc033131600ec4b88965129e01de4a889428077250c2fc803b00ee26044ab894f012e259203bc351007625942e480331316250c2fc807720a2255a03bc7d704f500ee01d82cf118a359c02e403b928601842fc85870b921c5436c803300fe1d4c487403380ee023430f80150162250c3ac85f9019e00cc01d8421142100ee01d8033011a00544a185f900ee02c43ac861f00f207ac0488abf01be27ca03cc4f3047a071401d8033011a005403b80bb0b0e27cc164807c807700cc03b808d002a02c44a185f90eb2187c21089dc806701dc0488033011a00544a185f900ee02c43ac861f1e6200ec8018a4e8077023400a80331286173439380788067033c03b808d002a02c43ab86b1128617e43ac861f00c226748018b11023e240401990cb0236089401d411f812201da08bd07f08b6047a067c061011a00544a185f900ee00e425c8215019e05146c3811712ad051608b8a0a819f01dc00388c4811b02340968061000612c403b830f007224cc44a8121029a1564067857500e902361ae8076811307bc06d4077811a02245318a9f0c3e01dc50985871ada38e42ab894280ef250c0468089028a2c542c28a63153e0b1c30f8076828b02340448a9f133e298c0a389430baa05120a3c11b0242089458f4145811a02245318a9f058e21cc1cf8ad106b6051411d857d0b161bda0a2c35b038e298a044c061128617342fc8145028e02244a185cd20fe0e7c03c41478112250c2e685f9028a41f427b82250422264c08d847f0962326403041459dce161452791a11515022646285870112250c2e685f9011a187c38a87570072179425b8301152504ae2c38585140d02264a18089007217342fc806123422a744f484b9202102260448965234225c2044c943011a187c09589e9097e161c2fc8089151504ae4a185f9011a187c8d089dd0b0e12fc0448a4e811b250c00184c10962023444a893311de04ac11c91290d6a1adc395870f0aea11d449f85b50b1a158209ec575010504ee49a8bdf00c104e62ae8292810741fc1a2818b010504be83f8054823b26c4348877e814f029c4ea4117842602c43ab86b120fe084408b411988d20b54144411785b60b14146411581621d5c35880eb002101761cf805c820f308444b864681f308e4078ceab1af503b677e80b6812b068486281a4804b0d2c0f48e37012a431401240eb90ce37cc30240e18b0a004206ac17300c103366f9831e810302041a040cb9ada40d477a40c184220b3c6b38213051902fe0608aef0bc602fa060ca3b0aea2bc48d08a7e817f15742bb40b59c9216e4183409d8d0e02d204cc5e3013a026205dc0b10eae171438a8be10bf6250a05cc0b10ec21b844d982af1de6260451640b1817602e425f80bb000e3b8405889df12b60042058c5e70d26179c2d580b0817302ec0038ee10172285c2c3801100c102e62f584b90176001c2f584b10bce16ac77085c517462c0450180b9149902ee2f58ee110a102e60af80de80f7143c0af858b0d4e01ea008c4d70b5616cc75e40018002004205ac001017502ce000864c813302642ef809105760b3c18283511b8a42f424e8de9036a027e0b889ff055e26aa04ec0910ad60aec04c81b50122053a04cc0991402161c2ef8091114e0aec140857515be027c2c582e50b0e376412d86a706a21a5404e409f827a35fc1a880bf0e95026604c809107a2229c140809f140602c62c384d6813f024477087570eba1d8435286970dc2027c1a88edb06ea27dc053c58b00f701ec2be409f8bbe02763a58217046d02661e88a4d13b21734347400b8b321a8413582b9013233b436883e10015026635082b920aa1b4412a8d64812f1724049c2ab22e901fe48781db127901f6505895702420c5203cc5e70eae1ac46f9897d00f22b1203dc23b07cd01e609082df034e41ba03ad01f0f961d42034c139178d0156007808280330cc419681d0802b018403a806f00f200540998ed90d7200644a3807b00d10066030807500de01e400a81331db238e444d89390bfa172408e8625084225042c288cb08c624bc10982110b1e09d41bc81150ef10056030807500de0b248508015125e1614030807500de17f4127401580f2226c03a806f002a245403080551282052400c86af0d72390c3618fb7047601a42c0872707d6251c7f2894c80d301d403780610bfa172403488ca8033018403a801880f7005448a861700f2226c03a806f00c20d24393857f127203744a0407980c201d40378079125e009c46585870b9213644a6407980c201d4165806e80eb253403a892f0b0a018400a89150122194c4794077a142155a03ac015122a0244479894d0bf21ef41cf88cb0b0e00f66c98060803337cc03740159166006400a80610b9225042fd892f0b0a1c543a1807500260abc01e859f10fa232a03ac015125e0b2c030401580ea01bc4a6806106aa01e400a807680f300644a08061113605243a4407791962e5c4594075803225042fd80610b921ef41cf88cb0b0e0ab40bc880e8033253403a801306fa006403b86190c4501de00c807516c2004a00cc07500261ef400c839f00ea004c119801980ea)) (q (ReplayFast.packedGroup 6 0x131c048802f0bbe170c31880330aca12742be82fd232100be2ef820f00b6131c2e08109070642d42b2857d01a64152012c00b00b600c44de8005089e00bc06185e3004a15942be90550053024418d40258016016c002844f01de01640188cc7026a004401c89f501621d5c35889bd0bc60c6c82284c70122009401480d5132a1144066896880b708ac08b4031801626f4002805b005e178c2ac8039047227d404c8631098e30fa017d07f12ea21fa009c5e3002637cc030401d805e007401880c88037006c73584cc80db0bcc008406b92ba0042032c01f0042094405b405d8b8a1c545f08d96809f08fc008403b9b4a367c2658cf6806715b401c402386da378200bc5e11546170a005c5e3001608e401c83170066008c0308ecd002e00ec2638db10d3a1af40a08c3e8077360c1a791a11111008e030800b0045005e00b80338072002c25b83e9004746844764017802e41fc2f185eb0eae1d74358862b00c237cc009839f1f86162c2628102802f005c01188bd0066262452140339842239a011c0170bd61d7431587570d4a026c46680170bd61d5c352875d0c56026c3b086e1117246841ab8edb1351005e2f1800b0072184431081df0e7d002e76681c50072002c25c8061234223c2005c017001617ac3ab86b100c230843238df300d6110200bc00b0066041c030400b8016178c2bb8017042611e41124017800a0fec66d804f097e00ea005c00b002e0d3c223907f09f2178c01c81910ca20c5c093812521761a846d88495091212344f1849304120b6408c851b040a381c3e54017801613e42f180390632071422381910ca2049485d86a11b62278c10482d90c32005a005c4f90bc615dc4bf8317097e41f41fb802709f200e466d8059004639ac008804f0d421a7409a8cc72032002c04285490129002e1a583470015013e83e8e2508b60652005c2bb00721a8434e86d1089e4064258809f08a2030c0058061234227aa021c4ed002100ee01c83170d3a03fc18540338b8a00e425c880b00c223c4463892b0bf2043406f40118076243c0198011047100ce02188ee802300cc00185f500661854008834b008604e42ba893e808700440198043069618546fb892900c21724027858500b9013e008803300860c3c30a836b000612c4082834b1bee15d45898a61159e16142e485fd01022cac1ac81130a5e458c1b44043921e00ee030803b118a010c01991630021010e01d88c51286004401385f90b9224a442d81fa8077161c15685c9128617e480b40338066010c01d89bb0ba2467c4d9403b8066010c01d804f15023b743ab86b1007635b451e404f92860abc019804300223b843ab875d0ec21a9431586e11de6013c53a818b013627a2027c2af087e00ca021c011008600cc05887570d62062c027803b147a37cc556404f806602c43ab86b100ca0abc0274065936637cc4e0404f806602c43b086e107020d440088027009e02e44a1404f806602c43ab86b105b637cc2d985af03c22afa021c8c50066010c01d8033147a01ec4e14043832e02c201dc04f007600cc030804313e602448d089e88087010c019404f80c200cc0f58942807700cc008802704a6250c2e6816f03160d3c77087570eba1d543af87030c56378c39a803b00c207ac41c8abf1202161426285a30816141c2c58591056215ec1f58039081a25841e3808b0a121904059403b8066250c4d981eb138100ce01d80110316298c568803305962c5201dca130c3e0fd404989d0806700440138a13128621cc1fb803b15a200cc0278af70c3201b40328a9f080a298a032c347059e0db419c9137049a055406c404f802200ec56880271426161c0488a9f14c6274415582e31ad900ee00880271426298c2c389d105560b8c6f94033a1a60046008803b002a184c03288c5006616140718928806700cc030890f0076004400a8065118a17243098239009e24cc2788fcb15a62f72027c0610076004400a8065118a00e430988950242042c66783c5009d0196008801500c217242c38575127e01762af8942809f01bc0a589288023019400880790162250c0218957009e0d441aa898112f9010e4a185f9034e1a3a008c07901621d640218011128617e42e2878100ee219456282cf00ba1084505407780ee010a03cc043002200cc4c58077121901960218011006601944c580bf150204840564065808600444a181a700ca0d5c693897100ef360c25b803880cb179c027c5f90b8a1d5c3aa87610e2a378c370843d0b7d010e4a181a7006628f40218a1f06ae0f2c4d94043806628f440c89430176161c021858513ba0d54527839f14590046030803b034e0044027907d044a08444c9811b231a12c4653839f0261013e07089288023013c0958010809f12fc01dc033121e018401d893d112a250c0ed804f05920d54359404f93820abc2b484b100c900ee01d807d009e273c0308d6d00662bd435886d90ff63b6a027c9430bf201e403e8077006601fc046804f13f215d4097408d858e076c1ab86b280ff00cc51e89b306ae04fc2ba8a6080fb01e401d8033143e2a0454e89bb01fa1b6436e86b10c5601f465f8a9280fb01ac6ee89e880ef01e401d803300fa01dc50f8a81153a2a7c6c380fd15261b6436d86b10b0e01ac4f4407780fa01e403f8033011a2bd403b8060811b3b743b086e10066) (ReplayFast.packedGroup 6 0x8406b80c504160b04078402187ba00ac677401fa176029200dc003029e017a00cc5850045005e12b8eec801708e400d8003000a24342ba800b002a17ec00b917f1276024c1aa88c3010601ba005c003121a0abc49a818d05fe15a488885850a521b5c49d89371bc6002c65b40178006007c4868edb0dba18ac157812d0b42162c4d0857b0afa407c00c8017031a07cc63b827f203230b200bc003000a0a6c2618877002e2b8c17a802106ee0cb402b401f8006243476d86dd0c560014001890d055e15d409685a10b1626842be8c871f2e327a00dc003000a08e448682af1276006c21d801f0aea296a00fc00312a2243200dc005000617e4486808f003624d43098575152e0a6487e858d13ce1cdc25e814b0b0a2a2200dc0030bf2243415781db01fa1ea436f8a890e6a002c2954015800a013c001c005002a17d40014015800a185400a8037003e00ac0968031000612c411c8937029a00a41a18105027223b200ac005006e00ac00f8015006201842e480030962185400d91c70276090c8e889a1130a4414461855f0a060d2430385850086249a01bc239006e0184090804d000a007c01591d10006130c09d80310486005403084b1012e441444285031a2a010c2238da0809b001400f802b006e474400184c3027600c412180610242005425881991122025c88288850a06019201bc0050c2a000c261801f005604b40188061096200d45bc814d00520d0c0828231001208d43b28c850e221af402e40358ab23252019c877000900a601480050006151c00f869a8053001443b8005088e007c30a802901ea113c06b803500660eb201ac34901d100ce07a8e0d04261dda014c029006315d40024029805210c435e901f134600ea014c005006200a430a874d018603ec05083ac806304d4223801f0822010c4d1803501a200ba014c135088e007c20a901901de00ec07984311f1200bc019401f800a00dc0e980030962185402890d3005200c402d900f0a061cbc882870b003e01342ba892c803f001401b81e503d200ac028861521a6000c014803100b6140c258910503a6403c399862b00c21cd4057872d1bc604141a5801f0b460a941d283510e7615d454b401f940a007c585405b80b6001401b81ed005624d430a8051020a434c1a58199151a15d458b81391391016e002803703da00ac49a8051000600a42fd806109621f443878177027a231a018c03703da2524002803700a200ac00180290bf6185486981d300c212c4296872f0e661cd4385862b02ee016c5878a0f0b0a00c202dc04d126100a60f481ed06960094014801106ca093419e405180b6014400285f9006e074c03085c9000612c41a0806d00d615d428191051259016e01b81ed12022524002803703da016c2c685751289016e01b81ed0bfa01842e4806d057e24aa028c005006e07b40e980610b92000c258806f129217f41a0840f126100de002834b0c2a0eb403680a300a2111c01b4051869600ac27a4037800a0d2c30a83ad00da028c038816f06fa01445e88d23189200dc1598cd3000a01dc0014051800a0d2c30a83ad00da028c03883a7052a05bc001802b06fa2f44691805100b63d1401280a5091a12544b590d70aea36cc66985371b5e002449681af084a199c10c809c80ef1254052406d881e0012035c0050c2a01aa01ed1a70f3200f201dcf91088d00be017803a80cb010c68a402f8a2a00e4017406397a6368c01c8daa809b066402387d0805f36b467c84cb1b4d00ae00285750bb21304017845b009a436c015404d8982000c017831104bd00be00284c10aea16a47908ffd009a04a2011c199008e3702008c023005e0042018c87d0b3900be0178031018d01765bc80391925006e3d2834f0222006a01cc3e10071016e031803880b30f9401c404b878600e2024c3df0071011e2598038806b13240b4401189c20042019c4e3002100c628e8010805f147c008402982ba0042012c4ef0021008e231801080430ef4100401fa0fe02a200ac12d0fe1002e27f800a800b001400a401b800a04ca00cc3371a09004e16785c28017140c03640058bc600142bb400785560abc4fd40058bc641fc00589bd000a001c7568d3710fe02dc4308efd005e01940148098800f002c16780b10eae1ac400940058016001c2f1801b003e084c0258e11000a0b1405887570d620b6c0244005800a13cc2ef907f0b86009401180bd005e006404385730042464200cc45720fe15f400c90a2805f165c1148cdc804b11142ef8143093a110c467853d049a428a011c445000a41fc2ef8023232208a42b581510885008e83f80230afa121c087401b8bc6002c00389bd20fe006c168849f01b6187200dd07f09e625fc4de802f0bbe170c3b18207049615f42b2801b092e15cc2de8021870e0c6a00dc0330886050c57185bc800f002c01280070426006c69b82cf01621d5c35880eb022a017200dc025000e011c1098021003e002c2ef8861016e006c736829d2145006e22380330bc6131a003c0250016001c735801b01d9001e83f803901621d7c39a87570d6226f42f180c1000e084443f80d513ea25e41ed8e5f1661009600589bd004a084c0188565042226f483f803501b60bea018c0890af500be2b3822712f50096012800b00b600bc01c89f50bc60af2017c0250016016c2f1831b1d9a))) (q (q (ReplayFast.packedGroup 5 0x762e4885a803703040374013816a16c42d99086802301dc0a5400180f20002006c043000100260058954800f2e0464682351905001600f800080070184129800304720014154812d008a2cfc0ee40058006018402685f903b9000e01891c70486001c14c91d0800300cc0188ecd002600ac00e8b790072004c002801d16f2006c1708003092a123480f8b8d17aa2f3c0298101037204dc2128e9f001a1af404a802d086a2f045d2800117ad000e05280131796004c01a8ba5003600b400e844720623e1c5e080e7086a2f5c1418bcd08560044014906921a6002401f807f1f56000c5e481ad0de1004600e80a5006a111c0cd84fb01de4064079802f005a004200ec00500560074822403993422f5c1ea800c8027003411c802d026a0234009801b000a01b424a848b0366002411a8038806b006c00281c100f9004e002806d006a022c009805e806b00140eb90690ae500160188033000a111c0064005847200d400d80050052434a002c0351d9a1bd427d80270012017400d84b1008a02ac0438e6b20920aac00280399af200e46bb4035805600cc01d801b096200d48d3813b001a02340308089055e15a45a78031113200f40338211045d00d60968031006a2de4006808d190a1bd40ba403b806604b402d91c7010a31c200dc07b0c0200cc766800d006200ec00d8062807710c480f803a8037006c5e680591b39006e02482a11795001e2e385c90035000e0018006800b01a400240998006328204ac00302c5024e001821e8123000c4df408f80063c1a046c00304fd022e2b880048113000c339408780062782042c00323810206001915880ff000c681407d80063afa03dd077000901e62f8800480ef184c002406d8bb60012035c00312190196001895280bf000c1bb405d80060dca02dc00303e5015e001890a80a3000c446404f80062442026c003122d012e0018912808b000c15d40438bea0012020c00313fd00de00188bc805317bc0024023800a053402c8ca4802f000c00b4021a2c6001200fc0030621006e0058962801b0014001801f003600ac0108bd11d0e21dc83b86010c0601140064021803636c402c8da0803f000c00f8d23003636c40308033005604b40c68c95008e2f7a00fc003000a21dc0f9401b800a000c00f8575006607f400d8c3501ee084411680f8803f001443b80050006348c015801f192a0184010818d0ce604846d08199112215d400d8239055e35ec03889af014a0f741328788804305bc691801f192a36840208ecd014a12542468cd31b6604043c786610df239fc0918199009600c480f84cf1b5d007e001801f217608e4015904b0062) (ReplayFast.packedGroup 4 0x18411c85c900020abc2b4800b129622642fc802710b624b2005c003006200340308239000201145aa8009812e2322001c0310002011c001400784ee3bca002c02b0485000e0158936800300040018007000a00240108df9004a0134398804e801300ac03580470042013a003c00900560184002806b024208e400680030aba04b400580070b1a0132005c02b000201ac023800f009e37ac02b85850332042a003ccbb01021f1c0c28ea3000d002602880058472000c0028009005600040058013113a252449d80271bf224c400c8024802743f41aa801a80171574010889d0f0e43f41aa805500dd002601580610472000c2ae816f00160484006812d055e00540098c8d0b0a023c04c8081002e01c465d8bbf170216340048931004642cc2214015805605bc005855d008e0024041801501ba01ba004c55d129204740418900800708e40158029000600ac0148061001200b40328121003e1634020402d8052221401580290012003402280610aba1724090812d005a024459f8c8d10b6230403a807319120a845bb402d80b6024c0488c6e805300a446682390b0e00b403086b505b616cc80d402d8d5218ac0534029847200042c685f900c21724014809101ca0d5403790d3104612f2014c58d0bf201842e48985006d007e030828f006d)) (q (ReplayFast.packedGroup 1 0x2c4968011004e01bc002800680170004018894b0bf20184025801d04710026000894b0bf201840048238800700c400089450062000402580030062) (ReplayFast.packedGroup 0 0x600c403082390002012c4a582af0012))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27796 : (runProg 6 (evenMask 217) (s27796,get4 s27796 0) p27796).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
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
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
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
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2882 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 23] [60] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6145 := (m.poolC false [9, 36] [57] 0 0 (by decide))
  have Z6209 := (m.poolC false [10, 36] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h28 h30 h40 h46 h56 h64 h76 h84 h90 h98 h100 h107 h114 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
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
  have u116 := (R (R (R u114 (R (R Z2607 u98 98) u113 113) 114) u118 118) u122 122)
  have u82 := (R (R (R u114 (R (R Z2611 u98 98) u113 113) 114) u118 118) u122 122)
  have u52 := (R u116 Z2666 116)
  have u18 := (R u82 Z864 82)
  have good : Claims4 f s27796 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4215,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z828 1),(R Z5256 u100 100),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u117 Z1911 117),Z6890,(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u126 Z3202 126)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4731 u127 127),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1137 7),Z5435,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u122 122),(R Z7102 u40 40),(R Z2185 u122 122),(R Z2185 u122 122)⟩,Z3469⟩,⟨⟨(R u1 Z389 1),(R (R Z4819 u12 12) u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1386,(R (R Z5662 u100 100) u127 127),Z1386,Z1386⟩,⟨Z2403,(R Z7370 u98 98),Z2403,Z2403⟩,Z3671⟩,⟨⟨Z679,Z4977,Z679,Z679⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6744,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R Z7697 u98 98),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2770 u113 113) 117) u118 118) u125 125)⟩,(R (R Z3895 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4315,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z940,(R Z5320 u90 90),Z940,Z940⟩,⟨Z1977,Z6925,Z1977,Z1977⟩,Z3321⟩,⟨⟨Z295,(R (R (R (R Z4752 u12 12) u76 76) u84 84) u90 90),Z295,Z295⟩,⟨(R u71 Z1174 71),(R Z5487 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u107 Z2233 107),Z7141,(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3524⟩,⟨⟨Z459,(R (R (R Z4844 u12 12) u76 76) u100 100),Z459,Z459⟩,⟨Z1464,(R Z5767 u127 127),Z1464,Z1464⟩,⟨(R Z2451 u127 127),(R Z7446 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3741⟩,⟨⟨Z702,Z5037,Z702,Z702⟩,⟨Z1652,Z6773,Z1652,Z1652⟩,⟨(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R (R Z7743 u28 28) u40 40) u98 98),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2903 u40 40) u52 52) 56) u64 64)⟩,(R (R (R Z4002 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4422 u100 100),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1047 u53 53),(R Z5350 u90 90),(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨(R u71 Z2023 71),Z6985,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3373⟩,⟨⟨(R u71 Z320 71),(R (R Z4773 u12 12) u76 76),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5535,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u107 Z2271 107),(R Z7194 u98 98),(R u107 Z2271 107),(R u107 Z2271 107)⟩,Z3579⟩,⟨⟨(R u107 Z535 107),(R (R Z4881 u12 12) u76 76),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨(R Z1499 u125 125),(R Z6131 u28 28),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2493,(R Z7590 u28 28),Z2493,Z2493⟩,Z3826⟩,⟨⟨(R u71 Z739 71),(R Z5107 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1713,(R Z6829 u28 28),Z1713,Z1713⟩,⟨(R u121 Z2963 121),(R Z7787 u40 40),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R (R Z4047 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨Z141,Z4558,Z141,Z141⟩,⟨(R (R Z1101 u18 18) u30 30),(R Z5392 u90 90),(R (R Z1101 u18 18) u30 30),(R (R Z1101 u18 18) u30 30)⟩,⟨(R u121 Z2119 121),(R Z7043 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3424⟩,⟨⟨(R u7 Z337 7),(R (R (R Z4797 u12 12) u76 76) u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1341,Z5598,Z1341,Z1341⟩,⟨(R Z2344 u125 125),Z7274,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3619⟩,⟨⟨Z641,(R Z4941 u90 90),Z641,Z641⟩,⟨Z1578,Z6715,Z1578,Z1578⟩,⟨(R Z2635 u52 52),(R Z7633 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3864⟩,⟨⟨Z782,Z5208,Z782,Z782⟩,⟨Z1822,(R Z6857 u98 98),Z1822,Z1822⟩,(R u121 (R u107 Z3060 107) 121),(R Z4119 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4255 u90 90),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u82 (R u65 Z845 65) 82),(R Z5267 u127 127),(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1931,Z6894,Z1931,Z1931⟩,Z3231⟩,⟨⟨Z267,(R (R Z4736 u12 12) u76 76),Z267,Z267⟩,⟨(R u7 Z1145 7),Z5454,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2217 107),Z7121,(R u107 Z2217 107),(R u107 Z2217 107)⟩,Z3498⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4826 u12 12) u76 76) u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1391,(R (R Z5707 u100 100) u127 127),Z1391,Z1391⟩,⟨Z2411,(R Z7389 u40 40),Z2411,Z2411⟩,Z3707⟩,⟨⟨Z684,Z4981,Z684,Z684⟩,⟨Z1635,Z6751,Z1635,Z1635⟩,⟨(R u62 Z2792 62),(R (R Z7707 u40 40) u98 98),(R u62 Z2792 62),(R u62 Z2792 62)⟩,(R (R (R Z3978 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4362,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z961,(R Z5329 u90 90),Z961,Z961⟩,⟨(R u7 Z1995 7),Z6929,(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3333⟩,⟨⟨(R u7 Z304 7),(R (R (R Z4757 u12 12) u76 76) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1193,Z5510,Z1193,Z1193⟩,⟨(R u107 Z2238 107),(R Z7149 u98 98),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3531⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z4851 u12 12) u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R Z1472 u30 30),(R Z5788 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7461 u98 98),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3756⟩,⟨⟨(R u7 Z707 7),(R (R Z5057 u84 84) u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1656,Z6786,Z1656,Z1656⟩,⟨(R u57 Z2937 57),(R (R Z7749 u28 28) u40 40),(R u57 Z2937 57),(R u57 Z2937 57)⟩,(R (R Z4010 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4443,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u117 Z1058 117),(R (R Z5356 u90 90) u100 100),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R Z2078 u100 100),(R (R Z6996 u28 28) u40 40),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3380⟩,⟨⟨(R u71 Z325 71),(R (R Z4779 u12 12) u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1242 57),Z5549,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2295,Z7220,Z2295,Z2295⟩,Z3594⟩,⟨⟨Z609,(R (R (R Z4888 u12 12) u76 76) u127 127),Z609,Z609⟩,⟨(R u126 Z1541 126),Z6325,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2499,(R Z7594 u28 28),Z2499,Z2499⟩,Z3830⟩,⟨⟨(R u71 Z746 71),(R Z5141 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1734,(R Z6839 u28 28),Z1734,Z1734⟩,⟨(R u62 (R u57 Z2972 57) 62),(R (R Z7803 u40 40) u98 98),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4067⟩⟩,⟨⟨⟨Z164,Z4582,Z164,Z164⟩,⟨Z1105,(R Z5401 u90 90),Z1105,Z1105⟩,⟨(R u121 Z2126 121),(R Z7060 u98 98),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3430⟩,⟨⟨(R u71 Z361 71),(R (R (R Z4801 u12 12) u76 76) u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R Z1364 u28 28),(R Z5607 u127 127),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z7296,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3642⟩,⟨⟨Z649,(R (R Z4951 u90 90) u127 127),Z649,Z649⟩,⟨Z1584,(R Z6723 u98 98),Z1584,Z1584⟩,⟨(R u116 Z2647 116),(R Z7648 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3874⟩,⟨⟨Z798,Z5214,Z798,Z798⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z6864 u40 40),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,(R (R Z3094 u28 28) u64 64),(R Z4159 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4263 u90 90),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u114 (R u82 Z897 82) 114),Z5285,(R u114 (R u82 Z897 82) 114),(R u114 (R u82 Z897 82) 114)⟩,⟨Z1952,Z6898,Z1952,Z1952⟩,(R Z3235 u64 64)⟩,⟨⟨Z284,(R (R Z4740 u12 12) u76 76),Z284,Z284⟩,⟨(R u71 Z1158 71),(R Z5463 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u107 Z2222 107),(R (R Z7129 u28 28) u98 98),(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3505⟩,⟨⟨(R u65 Z427 65),(R (R Z4831 u12 12) u76 76),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5725,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2426 u43 43),(R Z7415 u98 98),(R Z2426 u43 43),(R Z2426 u43 43)⟩,Z3715⟩,⟨⟨Z690,(R Z4990 u127 127),Z690,Z690⟩,⟨Z1641,Z6757,Z1641,Z1641⟩,⟨(R u56 Z2834 56),Z7714,(R u56 Z2834 56),(R u56 Z2834 56)⟩,(R (R Z3983 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4374 u100 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z968 u84 84),(R Z5335 u90 90),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2010 71),Z6939,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3341⟩,⟨⟨(R u7 Z308 7),(R (R (R Z4763 u12 12) u76 76) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u56 Z1201 56),Z5519,(R u56 Z1201 56),(R u56 Z1201 56)⟩,⟨Z2242,(R Z7158 u40 40),Z2242,Z2242⟩,Z3564⟩,⟨⟨(R Z491 u90 90),(R (R (R Z4858 u12 12) u76 76) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1481,Z5830,Z1481,Z1481⟩,⟨Z2482,(R Z7469 u40 40),Z2482,Z2482⟩,Z3760⟩,⟨⟨(R u7 Z716 7),(R (R Z5078 u84 84) u90 90),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z6810 u98 98),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 Z2943 57),(R (R Z7759 u28 28) u40 40),(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R (R Z4022 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4510 u100 100) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1070,(R Z5366 u90 90),Z1070,Z1070⟩,⟨(R (R Z2082 u100 100) u120 120),(R Z7009 u98 98),(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,Z3386⟩,⟨⟨(R u71 Z329 71),(R (R (R Z4785 u12 12) u76 76) u90 90),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1276 121),Z5564,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2319 u46 46),(R Z7250 u28 28),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3609⟩,⟨⟨Z625,(R Z4914 u84 84),Z625,Z625⟩,⟨Z1553,(R Z6513 u40 40),Z1553,Z1553⟩,⟨Z2503,(R Z7608 u98 98),Z2503,Z2503⟩,Z3835⟩,⟨⟨Z754,(R Z5170 u84 84),Z754,Z754⟩,⟨Z1788,(R (R Z6843 u28 28) u40 40),Z1788,Z1788⟩,⟨(R u57 Z3022 57),(R Z7823 u40 40),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4082⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z4643,(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u82 Z1113 82),Z5420,(R u82 Z1113 82),(R u82 Z1113 82)⟩,⟨Z2151,(R Z7072 u28 28),Z2151,Z2151⟩,Z3446⟩,⟨⟨(R u71 Z365 71),(R (R Z4806 u12 12) u76 76),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1370,Z5615,Z1370,Z1370⟩,⟨(R u126 Z2386 126),(R Z7322 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3649⟩,⟨⟨Z653,Z4958,Z653,Z653⟩,⟨Z1600,Z6732,Z1600,Z1600⟩,⟨Z2659,(R Z7679 u40 40),Z2659,Z2659⟩,Z3878⟩,⟨⟨(R Z806 u76 76),Z5224,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1895 u53 53),(R Z6874 u40 40),(R Z1895 u53 53),(R Z1895 u53 53)⟩,(R u116 Z3115 116),(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4284 u90 90),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z924,(R Z5313 u90 90),Z924,Z924⟩,⟨(R (R Z1973 u98 98) u118 118),Z6919,(R (R Z1973 u98 98) u118 118),(R (R Z1973 u98 98) u118 118)⟩,(R (R Z3315 u120 120) u127 127)⟩,⟨⟨Z290,(R (R Z4746 u12 12) u76 76),Z290,Z290⟩,⟨(R u71 Z1167 71),Z5471,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u107 Z2226 107),(R Z7134 u28 28),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3517⟩,⟨⟨Z436,(R (R (R Z4838 u12 12) u76 76) u100 100),Z436,Z436⟩,⟨(R (R Z1445 u76 76) u84 84),Z5736,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u107 Z2432 107),(R Z7436 u98 98),(R u107 Z2432 107),(R u107 Z2432 107)⟩,Z3733⟩,⟨⟨Z696,Z5019,Z696,Z696⟩,⟨Z1646,Z6761,Z1646,Z1646⟩,⟨(R (R Z2876 u120 120) u127 127),Z7727,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,(R (R Z3994 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4389,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z994 u18 18) u28 28) u52 52),(R Z5341 u90 90),(R (R (R Z994 u18 18) u28 28) u52 52),(R (R (R Z994 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2018 71),Z6964,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3355⟩,⟨⟨(R u7 Z316 7),(R (R Z4769 u12 12) u76 76),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1229 u84 84),(R Z5525 u100 100),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2259,Z7167,Z2259,Z2259⟩,Z3570⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z4866 u12 12) u76 76),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨(R Z1495 u125 125),Z6031,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2488,(R Z7568 u28 28),Z2488,Z2488⟩,Z3764⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1698 65),(R Z6819 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2947 57),(R Z7772 u98 98),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R Z4042 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4527,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1097 u18 18) u30 30),(R Z5375 u90 90),(R (R Z1097 u18 18) u30 30),(R (R Z1097 u18 18) u30 30)⟩,⟨(R u57 Z2100 57),Z7024,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3413⟩,⟨⟨(R u71 Z333 71),(R (R (R Z4789 u12 12) u76 76) u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R Z1282 u90 90),(R Z5586 u127 127),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2334,(R (R Z7267 u40 40) u98 98),Z2334,Z2334⟩,Z3615⟩,⟨⟨Z631,(R Z4937 u90 90),Z631,Z631⟩,⟨Z1564,(R Z6535 u28 28),Z1564,Z1564⟩,⟨(R u57 Z2521 57),Z7615,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3860⟩,⟨⟨Z773,(R (R Z5196 u90 90) u100 100),Z773,Z773⟩,⟨(R u107 Z1802 107),Z6849,(R u107 Z1802 107),(R u107 Z1802 107)⟩,(R u121 (R u107 Z3047 107) 121),Z4094⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4667,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1126 u118 118),Z5429,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2161 u46 46),Z7078,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3454⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4814 u12 12) u76 76) u100 100),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1376,(R Z5631 u127 127),Z1376,Z1376⟩,⟨(R u126 Z2393 126),(R Z7355 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3663⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4968,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R Z1604 u127 127),(R Z6738 u28 28),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u117 Z2761 117),(R Z7690 u28 28),(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z3882⟩,⟨⟨(R Z810 u76 76),Z5239,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1902,Z6885,Z1902,Z1902⟩,(R u62 (R u57 Z3125 57) 62),Z4199⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4223,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z830 1),(R (R Z5257 u100 100) u127 127),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u117 Z1914 117),(R Z6891 u28 28),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u126 Z3203 126)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1139 7),Z5436,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2186 u98 98) u122 122),Z7103,(R (R Z2186 u98 98) u122 122),(R (R Z2186 u98 98) u122 122)⟩,Z3470⟩,⟨⟨(R u1 Z392 1),(R (R Z4821 u12 12) u76 76),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1388,(R Z5680 u100 100),Z1388,Z1388⟩,⟨Z2404,(R (R Z7372 u40 40) u98 98),Z2404,Z2404⟩,Z3672⟩,⟨⟨Z680,(R Z4978 u127 127),Z680,Z680⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6745,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R u117 (R Z2771 u113 113) 117) u125 125),Z7698,(R (R u117 (R Z2771 u113 113) 117) u125 125),(R (R u117 (R Z2771 u113 113) 117) u125 125)⟩,(R (R Z3974 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4322 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z942,(R Z5325 u90 90),Z942,Z942⟩,⟨(R u7 Z1990 7),Z6926,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3322⟩,⟨⟨Z296,(R (R (R Z4754 u12 12) u76 76) u84 84),Z296,Z296⟩,⟨(R u71 Z1175 71),(R Z5502 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u107 Z2235 107),(R Z7145 u98 98),(R u107 Z2235 107),(R u107 Z2235 107)⟩,Z3527⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4847 u12 12) u76 76) u100 100),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1469 u30 30),Z5769,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2454,(R (R Z7448 u28 28) u40 40),Z2454,Z2454⟩,Z3750⟩,⟨⟨Z703,Z5040,Z703,Z703⟩,⟨Z1653,(R Z6774 u40 40),Z1653,Z1653⟩,⟨(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R Z7744 u28 28) u98 98),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2904 u40 40) u52 52) 56) u64 64)⟩,(R (R (R Z4004 u12 12) u76 76) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4427,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1049 u53 53),(R (R Z5351 u90 90) u127 127),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z2058,(R Z6992 u28 28),Z2058,Z2058⟩,Z3375⟩,⟨⟨(R u71 Z321 71),(R (R Z4774 u12 12) u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5541 u127 127),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u107 Z2274 107),Z7195,(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3589⟩,⟨⟨(R u107 Z538 107),(R (R (R Z4882 u12 12) u76 76) u127 127),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u126 Z1530 126),Z6145,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2495,(R Z7591 u28 28),Z2495,Z2495⟩,Z3827⟩,⟨⟨(R u71 Z740 71),(R Z5119 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1714,Z6832,Z1714,Z1714⟩,⟨(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R Z7798 u40 40) u98 98),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125),(R (R (R u121 (R Z2964 u113 113) 121) u122 122) u125 125)⟩,Z4055⟩⟩,⟨⟨⟨Z160,Z4559,Z160,Z160⟩,⟨(R (R Z1102 u18 18) u30 30),(R Z5395 u90 90),(R (R Z1102 u18 18) u30 30),(R (R Z1102 u18 18) u30 30)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z7045 u98 98),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3425⟩,⟨⟨(R u7 Z339 7),(R (R (R (R Z4798 u12 12) u76 76) u90 90) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1358,Z5600,Z1358,Z1358⟩,⟨(R Z2345 u125 125),Z7275,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3620⟩,⟨⟨Z644,(R Z4942 u90 90),Z644,Z644⟩,⟨Z1580,Z6716,Z1580,Z1580⟩,⟨(R u116 Z2644 116),Z7636,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3866⟩,⟨⟨(R Z783 u12 12),Z5209,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1827,(R (R Z6858 u40 40) u98 98),Z1827,Z1827⟩,Z3071,(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4258 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z849 65),Z5269,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1945 u40 40) u46 46),Z6895,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,(R Z3232 u64 64)⟩,⟨⟨Z268,(R (R Z4737 u12 12) u76 76),Z268,Z268⟩,⟨(R u7 Z1146 7),Z5456,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 Z2219 107),(R Z7123 u40 40),(R u107 Z2219 107),(R u107 Z2219 107)⟩,Z3500⟩,⟨⟨(R u65 Z421 65),(R (R Z4827 u12 12) u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1392,Z5712,Z1392,Z1392⟩,⟨Z2415,Z7392,Z2415,Z2415⟩,Z3708⟩,⟨⟨Z686,Z4983,Z686,Z686⟩,⟨Z1637,Z6753,Z1637,Z1637⟩,⟨Z2825,(R Z7708 u98 98),Z2825,Z2825⟩,(R (R (R Z3979 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4363,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z964 u84 84),(R Z5330 u90 90),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u7 Z1996 7),Z6931,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3335⟩,⟨⟨(R u7 Z305 7),(R (R (R Z4758 u12 12) u76 76) u84 84),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u56 Z1195 56),Z5511,(R u56 Z1195 56),(R u56 Z1195 56)⟩,⟨(R u107 Z2239 107),(R Z7153 u40 40),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3533⟩,⟨⟨(R Z488 u76 76),(R (R Z4852 u12 12) u76 76),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1473,Z5818,Z1473,Z1473⟩,⟨(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R Z7463 u40 40) u98 98),(R (R (R Z2478 u40 40) u46 46) u64 64),(R (R (R Z2478 u40 40) u46 46) u64 64)⟩,Z3757⟩,⟨⟨(R u7 Z710 7),(R (R Z5072 u84 84) u127 127),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1657,(R Z6788 u40 40),Z1657,Z1657⟩,⟨(R u57 Z2938 57),(R Z7750 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R Z4011 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4463,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u117 Z1062 117),(R (R Z5361 u90 90) u100 100),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R (R Z2079 u100 100) u120 120),Z7002,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,Z3382⟩,⟨⟨(R u71 Z326 71),(R (R Z4782 u12 12) u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u57 Z1248 57),(R Z5550 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2310,(R Z7240 u98 98),Z2310,Z2310⟩,Z3595⟩,⟨⟨Z615,(R (R (R Z4897 u12 12) u76 76) u127 127),Z615,Z615⟩,⟨(R u126 Z1542 126),(R Z6409 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2500,(R Z7596 u28 28),Z2500,Z2500⟩,Z3831⟩,⟨⟨(R u71 Z748 71),(R (R Z5147 u84 84) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1736 u50 50),(R (R Z6840 u28 28) u98 98),(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨Z3018,(R (R Z7808 u40 40) u98 98),Z3018,Z3018⟩,Z4068⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4583,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u82 Z1107 82),(R (R Z5402 u90 90) u127 127),(R u82 Z1107 82),(R u82 Z1107 82)⟩,⟨(R u121 Z2128 121),Z7061,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3441⟩,⟨⟨(R u71 Z362 71),(R (R Z4802 u12 12) u76 76),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R Z1365 u28 28),Z5609,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u126 Z2380 126),(R Z7299 u98 98),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3644⟩,⟨⟨Z650,Z4952,Z650,Z650⟩,⟨Z1585,Z6724,Z1585,Z1585⟩,⟨(R u116 Z2649 116),(R Z7660 u98 98),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3875⟩,⟨⟨Z799,Z5215,Z799,Z799⟩,⟨Z1871,Z6865,Z1871,Z1871⟩,(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z4163 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4271 u90 90),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u114 (R u82 Z909 82) 114),Z5290,(R u114 (R u82 Z909 82) 114),(R u114 (R u82 Z909 82) 114)⟩,⟨Z1954,Z6900,Z1954,Z1954⟩,(R u126 Z3302 126)⟩,⟨⟨Z287,(R (R Z4741 u12 12) u76 76),Z287,Z287⟩,⟨(R u71 Z1161 71),Z5465,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u107 Z2223 107),(R Z7130 u28 28),(R u107 Z2223 107),(R u107 Z2223 107)⟩,Z3506⟩,⟨⟨(R u65 Z428 65),(R (R Z4833 u12 12) u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5727,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2427 u43 43),Z7416,(R Z2427 u43 43),(R Z2427 u43 43)⟩,Z3725⟩,⟨⟨Z692,(R Z4995 u100 100),Z692,Z692⟩,⟨Z1642,Z6758,Z1642,Z1642⟩,⟨Z2842,Z7715,Z2842,Z2842⟩,(R (R (R Z3985 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4379,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z969,(R Z5338 u90 90),Z969,Z969⟩,⟨(R u71 Z2012 71),Z6940,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3351⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4766 u12 12) u76 76) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1203,(R Z5520 u127 127),Z1203,Z1203⟩,⟨Z2253,(R Z7163 u40 40),Z2253,Z2253⟩,Z3566⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z4860 u12 12) u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨Z1484,(R Z5837 u127 127),Z1484,Z1484⟩,⟨Z2484,Z7470,Z2484,Z2484⟩,Z3761⟩,⟨⟨(R u7 Z719 7),(R (R Z5080 u84 84) u90 90),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),Z6811,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u57 Z2944 57),(R (R Z7760 u28 28) u40 40),(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R (R Z4023 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4511 u100 100) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1076,(R Z5371 u90 90),Z1076,Z1076⟩,⟨Z2083,(R (R Z7011 u40 40) u98 98),Z2083,Z2083⟩,Z3388⟩,⟨⟨(R u71 Z330 71),(R (R (R Z4786 u12 12) u76 76) u90 90),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1277 121),(R Z5565 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2320 u46 46),(R (R Z7252 u28 28) u40 40),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3611⟩,⟨⟨Z626,Z4924,Z626,Z626⟩,⟨Z1554,(R Z6515 u40 40),Z1554,Z1554⟩,⟨Z2504,(R Z7609 u98 98),Z2504,Z2504⟩,Z3854⟩,⟨⟨Z758,(R (R Z5171 u84 84) u127 127),Z758,Z758⟩,⟨(R Z1789 u43 43),(R Z6844 u28 28),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u57 Z3029 57),Z7827,(R u57 Z3029 57),(R u57 Z3029 57)⟩,Z4083⟩⟩,⟨⟨⟨(R (R (R Z191 u76 76) u84 84) u100 100),Z4644,(R (R (R Z191 u76 76) u84 84) u100 100),(R (R (R Z191 u76 76) u84 84) u100 100)⟩,⟨(R u82 Z1114 82),Z5421,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R Z2157 u46 46),(R Z7074 u98 98),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3447⟩,⟨⟨(R u71 Z366 71),(R (R Z4811 u12 12) u76 76),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1372,(R Z5616 u127 127),Z1372,Z1372⟩,⟨(R u126 Z2388 126),(R Z7343 u28 28),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3651⟩,⟨⟨Z654,Z4959,Z654,Z654⟩,⟨(R Z1601 u127 127),Z6733,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R Z2665 u113 113),Z7684,(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3879⟩,⟨⟨(R Z807 u76 76),Z5227,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1897 u53 53),(R Z6875 u40 40),(R Z1897 u53 53),(R Z1897 u53 53)⟩,Z3116,(R (R Z4187 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4306 u90 90),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z926,(R Z5316 u90 90),Z926,Z926⟩,⟨(R Z1974 u118 118),Z6920,(R Z1974 u118 118),(R Z1974 u118 118)⟩,Z3317⟩,⟨⟨Z291,(R (R Z4749 u12 12) u76 76),Z291,Z291⟩,⟨(R u71 Z1169 71),(R Z5472 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u107 Z2228 107),(R Z7136 u28 28),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3519⟩,⟨⟨Z440,(R (R (R Z4839 u12 12) u76 76) u100 100),Z440,Z440⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5737 u127 127),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R u107 Z2434 107),Z7437,(R u107 Z2434 107),(R u107 Z2434 107)⟩,Z3735⟩,⟨⟨Z699,(R Z5020 u127 127),Z699,Z699⟩,⟨Z1649,Z6764,Z1649,Z1649⟩,⟨(R u56 Z2882 56),(R Z7737 u28 28),(R u56 Z2882 56),(R u56 Z2882 56)⟩,(R (R Z3995 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4391,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1023,(R Z5342 u90 90),Z1023,Z1023⟩,⟨(R u71 Z2019 71),Z6965,(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3357⟩,⟨⟨(R u7 Z317 7),(R (R Z4770 u12 12) u76 76),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R (R Z5531 u100 100) u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R (R Z2264 u12 12) u43 43),Z7169,(R (R Z2264 u12 12) u43 43),(R (R Z2264 u12 12) u43 43)⟩,Z3572⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R (R Z4867 u12 12) u76 76) u127 127),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨(R Z1496 u125 125),Z6077,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2489,(R Z7578 u28 28),Z2489,Z2489⟩,Z3787⟩,⟨⟨(R u7 Z725 7),(R Z5094 u84 84),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1700 65),Z6822,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2948 57),(R Z7773 u98 98),(R u57 Z2948 57),(R u57 Z2948 57)⟩,(R (R Z4043 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4546,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1098 u18 18) u30 30),(R Z5377 u90 90),(R (R Z1098 u18 18) u30 30),(R (R Z1098 u18 18) u30 30)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z7026,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3415⟩,⟨⟨Z334,(R (R (R Z4791 u12 12) u76 76) u90 90),Z334,Z334⟩,⟨(R (R (R Z1310 u18 18) u28 28) u30 30),(R Z5588 u100 100),(R (R (R Z1310 u18 18) u28 28) u30 30),(R (R (R Z1310 u18 18) u28 28) u30 30)⟩,⟨Z2336,(R Z7268 u98 98),Z2336,Z2336⟩,Z3616⟩,⟨⟨Z632,(R Z4938 u90 90),Z632,Z632⟩,⟨Z1566,(R Z6677 u40 40),Z1566,Z1566⟩,⟨(R u57 Z2522 57),(R Z7623 u40 40),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3861⟩,⟨⟨Z774,(R Z5197 u90 90),Z774,Z774⟩,⟨(R u107 Z1805 107),(R Z6851 u40 40),(R u107 Z1805 107),(R u107 Z1805 107)⟩,(R u121 Z3048 121),Z4095⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4671 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1129,(R Z5430 u127 127),Z1129,Z1129⟩,⟨(R Z2162 u46 46),(R Z7097 u28 28),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3455⟩,⟨⟨(R u71 Z370 71),(R (R Z4815 u12 12) u76 76),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1379,Z5636,Z1379,Z1379⟩,⟨(R u126 Z2394 126),(R (R Z7357 u28 28) u40 40),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3665⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4969,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R Z1605 u127 127),(R Z6740 u98 98),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R Z7692 u28 28) u40 40),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2766 u113 113) 117) u118 118) u125 125)⟩,Z3883⟩,⟨⟨(R u1 Z823 1),Z5242,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u117 Z1903 117),Z6886,(R u117 Z1903 117),(R u117 Z1903 117)⟩,(R u62 (R u57 Z3130 57) 62),Z4202⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4247,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5258,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1919,Z6892,Z1919,Z1919⟩,(R u126 Z3209 126)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4734 u12 12) u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1141 7),Z5441,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2187 u98 98) u122 122),(R Z7118 u28 28),(R (R Z2187 u98 98) u122 122),(R (R Z2187 u98 98) u122 122)⟩,Z3471⟩,⟨⟨(R u1 Z398 1),(R (R Z4824 u12 12) u76 76),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R (R Z5686 u100 100) u127 127),Z1389,Z1389⟩,⟨Z2405,(R Z7378 u40 40),Z2405,Z2405⟩,Z3675⟩,⟨⟨Z682,(R Z4979 u100 100),Z682,Z682⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6748,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u62 (R u56 Z2786 56) 62),(R Z7700 u40 40),(R u62 (R u56 Z2786 56) 62),(R u62 (R u56 Z2786 56) 62)⟩,(R (R Z3975 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4331,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z943,(R (R Z5326 u90 90) u127 127),Z943,Z943⟩,⟨(R u7 Z1992 7),(R Z6927 u40 40),(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3323⟩,⟨⟨Z298,(R (R (R Z4755 u12 12) u76 76) u84 84),Z298,Z298⟩,⟨Z1182,(R Z5508 u127 127),Z1182,Z1182⟩,⟨(R u107 Z2236 107),(R (R Z7147 u40 40) u98 98),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3528⟩,⟨⟨Z473,(R (R (R (R Z4848 u12 12) u76 76) u100 100) u127 127),Z473,Z473⟩,⟨(R Z1470 u30 30),Z5772,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2461,(R Z7449 u28 28),Z2461,Z2461⟩,Z3752⟩,⟨⟨Z704,(R Z5041 u127 127),Z704,Z704⟩,⟨Z1654,(R Z6783 u28 28),Z1654,Z1654⟩,⟨(R u57 Z2933 57),(R (R Z7745 u28 28) u98 98),(R u57 Z2933 57),(R u57 Z2933 57)⟩,(R (R Z4006 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4431,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u117 Z1053 117),(R (R Z5353 u90 90) u100 100),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z2071,(R (R Z6993 u28 28) u98 98),Z2071,Z2071⟩,Z3376⟩,⟨⟨(R u71 Z322 71),(R (R Z4776 u12 12) u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1235,Z5543,Z1235,Z1235⟩,⟨Z2280,(R Z7217 u28 28),Z2280,Z2280⟩,Z3591⟩,⟨⟨(R Z540 u76 76),(R (R Z4884 u12 12) u76 76),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u126 Z1535 126),Z6209,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2497,(R (R Z7592 u28 28) u40 40),Z2497,Z2497⟩,Z3828⟩,⟨⟨(R u71 Z742 71),(R (R Z5126 u84 84) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1723,(R Z6834 u40 40),Z1723,Z1723⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7799 u98 98),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4063⟩⟩,⟨⟨⟨(R Z162 u12 12),Z4560,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨(R u82 Z1103 82),(R (R Z5396 u90 90) u127 127),(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z7046,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3427⟩,⟨⟨(R u7 Z340 7),(R (R Z4799 u12 12) u76 76),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1360,Z5601,Z1360,Z1360⟩,⟨(R Z2346 u125 125),(R Z7283 u40 40),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3633⟩,⟨⟨Z646,(R Z4944 u90 90),Z646,Z646⟩,⟨Z1581,Z6719,Z1581,Z1581⟩,⟨(R u116 Z2645 116),(R (R Z7644 u28 28) u98 98),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3868⟩,⟨⟨Z787,Z5211,Z787,Z787⟩,⟨Z1833,(R Z6859 u98 98),Z1833,Z1833⟩,(R (R Z3092 u52 52) u64 64),(R Z4135 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4259 u90 90),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z851 65),Z5270,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z6896 u40 40),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,(R Z3233 u64 64)⟩,⟨⟨Z269,(R (R Z4738 u12 12) u76 76),Z269,Z269⟩,⟨(R u7 Z1148 7),Z5457,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 Z2220 107),Z7124,(R u107 Z2220 107),(R u107 Z2220 107)⟩,Z3501⟩,⟨⟨(R u65 Z422 65),(R (R Z4828 u12 12) u76 76),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1393,Z5715,Z1393,Z1393⟩,⟨Z2417,Z7394,Z2417,Z2417⟩,Z3710⟩,⟨⟨Z687,Z4984,Z687,Z687⟩,⟨Z1638,(R Z6754 u28 28),Z1638,Z1638⟩,⟨(R u56 Z2830 56),(R Z7709 u98 98),(R u56 Z2830 56),(R u56 Z2830 56)⟩,(R (R (R Z3980 u12 12) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4367 u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z966 u84 84),(R Z5332 u90 90),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1997 7),Z6935,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3337⟩,⟨⟨(R u7 Z306 7),(R (R (R Z4760 u12 12) u76 76) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u56 Z1197 56),Z5513,(R u56 Z1197 56),(R u56 Z1197 56)⟩,⟨(R u107 Z2240 107),Z7154,(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3550⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z4854 u12 12) u76 76),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1475,Z5821,Z1475,Z1475⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),(R Z7464 u98 98),(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,Z3758⟩,⟨⟨(R u7 Z713 7),(R (R Z5074 u84 84) u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1658,Z6789,Z1658,Z1658⟩,⟨(R u57 Z2940 57),(R Z7751 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4018 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),(R Z4467 u127 127),(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u117 Z1064 117),(R (R (R Z5362 u90 90) u100 100) u127 127),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z2080 u120 120),Z7003,(R Z2080 u120 120),(R Z2080 u120 120)⟩,Z3384⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4783 u12 12) u76 76) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1253 57),Z5559,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2316 u46 46),(R Z7248 u28 28),(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3596⟩,⟨⟨Z620,(R (R (R Z4903 u12 12) u76 76) u127 127),Z620,Z620⟩,⟨(R u126 Z1546 126),(R Z6411 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2501,(R Z7605 u98 98),Z2501,Z2501⟩,Z3832⟩,⟨⟨(R u71 Z749 71),(R Z5150 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1771,(R Z6841 u28 28),Z1771,Z1771⟩,⟨(R u57 Z3019 57),(R (R Z7809 u40 40) u98 98),(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4071⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R Z4587 u127 127),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u82 Z1108 82),(R (R Z5411 u90 90) u127 127),(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨Z2136,Z7064,Z2136,Z2136⟩,Z3443⟩,⟨⟨(R u71 Z363 71),(R (R Z4803 u12 12) u76 76),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1368,Z5610,Z1368,Z1368⟩,⟨(R u126 Z2382 126),Z7300,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3645⟩,⟨⟨Z651,Z4953,Z651,Z651⟩,⟨Z1590,Z6727,Z1590,Z1590⟩,⟨Z2656,(R (R Z7662 u40 40) u98 98),Z2656,Z2656⟩,Z3876⟩,⟨⟨Z800,(R Z5221 u127 127),Z800,Z800⟩,⟨Z1893,(R Z6869 u40 40),Z1893,Z1893⟩,(R u116 Z3102 116),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4275 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R (R u82 Z911 82) u84 84) u90 90),(R Z5291 u127 127),(R (R (R u82 Z911 82) u84 84) u90 90),(R (R (R u82 Z911 82) u84 84) u90 90)⟩,⟨Z1965,(R Z6909 u98 98),Z1965,Z1965⟩,(R u126 Z3303 126)⟩,⟨⟨Z288,(R (R Z4743 u12 12) u76 76),Z288,Z288⟩,⟨(R u71 Z1163 71),Z5466,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u107 Z2224 107),(R (R Z7132 u28 28) u40 40),(R u107 Z2224 107),(R u107 Z2224 107)⟩,Z3510⟩,⟨⟨(R u65 Z430 65),(R (R Z4836 u12 12) u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5730,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u107 Z2428 107),Z7419,(R u107 Z2428 107),(R u107 Z2428 107)⟩,Z3727⟩,⟨⟨Z693,Z5010,Z693,Z693⟩,⟨Z1643,(R Z6759 u40 40),Z1643,Z1643⟩,⟨(R u117 Z2863 117),(R Z7723 u40 40),(R u117 Z2863 117),(R u117 Z2863 117)⟩,(R (R (R Z3986 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4382,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z976,(R (R Z5339 u90 90) u127 127),Z976,Z976⟩,⟨(R u71 Z2013 71),Z6942,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3352⟩,⟨⟨(R u7 Z310 7),(R (R (R (R Z4767 u12 12) u76 76) u84 84) u127 127),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1210,(R Z5522 u100 100),Z1210,Z1210⟩,⟨Z2254,(R Z7164 u40 40),Z2254,Z2254⟩,Z3568⟩,⟨⟨Z493,(R (R Z4861 u12 12) u76 76),Z493,Z493⟩,⟨Z1485,(R Z5852 u127 127),Z1485,Z1485⟩,⟨Z2485,(R Z7479 u40 40),Z2485,Z2485⟩,Z3762⟩,⟨⟨(R u7 Z720 7),(R (R Z5081 u84 84) u90 90),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1669 1),(R Z6813 u40 40),(R u1 Z1669 1),(R u1 Z1669 1)⟩,⟨(R u57 Z2945 57),(R Z7769 u98 98),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4030 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4515,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1079,(R (R Z5372 u90 90) u127 127),Z1079,Z1079⟩,⟨(R u57 Z2089 57),(R Z7017 u40 40),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3390⟩,⟨⟨(R u71 Z331 71),(R (R (R (R Z4787 u12 12) u76 76) u90 90) u100 100),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 Z1279 121),Z5570,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2328,Z7258,Z2328,Z2328⟩,Z3613⟩,⟨⟨Z628,Z4927,Z628,Z628⟩,⟨Z1557,Z6519,Z1557,Z1557⟩,⟨Z2505,(R Z7613 u40 40),Z2505,Z2505⟩,Z3858⟩,⟨⟨Z761,(R Z5176 u84 84),Z761,Z761⟩,⟨(R Z1790 u43 43),(R Z6845 u28 28),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u57 Z3031 57),Z7839,(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4091⟩⟩,⟨⟨⟨Z194,(R Z4647 u127 127),Z194,Z194⟩,⟨Z1116,Z5423,Z1116,Z1116⟩,⟨(R Z2159 u46 46),Z7075,(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3451⟩,⟨⟨(R u71 Z367 71),(R (R (R Z4812 u12 12) u76 76) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1373,Z5625,Z1373,Z1373⟩,⟨(R u126 Z2390 126),(R Z7348 u40 40),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3656⟩,⟨⟨Z657,Z4964,Z657,Z657⟩,⟨(R Z1602 u127 127),Z6735,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u116 (R u114 Z2694 114) 116),(R Z7688 u28 28),(R u116 (R u114 Z2694 114) 116),(R u116 (R u114 Z2694 114) 116)⟩,Z3880⟩,⟨⟨Z808,(R Z5234 u127 127),Z808,Z808⟩,⟨Z1899,(R Z6877 u40 40),Z1899,Z1899⟩,(R u116 Z3117 116),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4307 u90 90),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z930,(R Z5317 u90 90),Z930,Z930⟩,⟨(R (R Z1975 u98 98) u118 118),Z6923,(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,Z3318⟩,⟨⟨Z293,(R (R (R Z4750 u12 12) u76 76) u127 127),Z293,Z293⟩,⟨(R u71 Z1171 71),Z5481,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u107 Z2230 107),Z7138,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3521⟩,⟨⟨Z447,(R (R (R Z4841 u12 12) u76 76) u100 100),Z447,Z447⟩,⟨Z1447,(R Z5752 u127 127),Z1447,Z1447⟩,⟨(R u107 Z2438 107),(R Z7444 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,Z3737⟩,⟨⟨Z700,Z5029,Z700,Z700⟩,⟨Z1650,(R Z6769 u28 28),Z1650,Z1650⟩,⟨(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R Z7741 u28 28) u98 98),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64),(R (R u56 (R (R Z2899 u40 40) u52 52) 56) u64 64)⟩,(R (R Z3996 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4415,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1044,(R Z5344 u90 90),Z1044,Z1044⟩,⟨(R u71 Z2021 71),Z6976,(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3359⟩,⟨⟨(R u71 Z318 71),(R (R Z4771 u12 12) u76 76),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5532,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R (R Z2265 u12 12) u43 43),(R Z7180 u98 98),(R (R Z2265 u12 12) u43 43),(R (R Z2265 u12 12) u43 43)⟩,Z3574⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R (R Z4876 u12 12) u76 76),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1497 u125 125),Z6079,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2490,(R Z7588 u28 28),Z2490,Z2490⟩,Z3789⟩,⟨⟨(R u71 Z733 71),(R Z5100 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R Z6824 u40 40),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2956 121),(R Z7777 u40 40),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4044 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4547,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1099 u18 18),(R Z5380 u90 90),(R Z1099 u18 18),(R Z1099 u18 18)⟩,⟨(R u121 Z2115 121),Z7031,(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3420⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4792 u12 12) u76 76) u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5591 u100 100),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2339,(R Z7269 u98 98),Z2339,Z2339⟩,Z3617⟩,⟨⟨Z635,(R Z4939 u90 90),Z635,Z635⟩,⟨Z1574,Z6713,Z1574,Z1574⟩,⟨Z2613,(R Z7624 u40 40),Z2613,Z2613⟩,Z3862⟩,⟨⟨(R Z779 u12 12),(R Z5200 u90 90),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R Z1814 u100 100),Z6852,(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R u121 (R u107 Z3058 107) 121),Z4114⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4702,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1132 7),Z5432,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,(R Z7099 u98 98),Z2166,Z2166⟩,Z3456⟩,⟨⟨Z386,(R (R Z4816 u12 12) u76 76),Z386,Z386⟩,⟨Z1384,(R Z5637 u127 127),Z1384,Z1384⟩,⟨Z2396,(R Z7358 u28 28),Z2396,Z2396⟩,Z3666⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4971,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1606,Z6741,Z1606,Z1606⟩,⟨(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R Z7693 u28 28),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125),(R (R (R u117 (R Z2767 u113 113) 117) u118 118) u125 125)⟩,Z3885⟩,⟨⟨(R u1 Z825 1),Z5245,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u117 Z1905 117),Z6888,(R u117 Z1905 117),(R u117 Z1905 117)⟩,(R u62 (R u57 Z3131 57) 62),Z4203⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4251 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u82 (R u65 Z843 65) 82),Z5260,(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1924,(R Z6893 u98 98),Z1924,Z1924⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126)⟩,⟨⟨Z247,(R (R (R Z4735 u12 12) u76 76) u90 90),Z247,Z247⟩,⟨(R u7 Z1143 7),(R Z5442 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R Z2188 u98 98) u122 122),Z7119,(R (R Z2188 u98 98) u122 122),(R (R Z2188 u98 98) u122 122)⟩,Z3472⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4825 u12 12) u76 76) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1390,(R (R Z5692 u100 100) u127 127),Z1390,Z1390⟩,⟨Z2409,Z7379,Z2409,Z2409⟩,Z3677⟩,⟨⟨Z683,Z4980,Z683,Z683⟩,⟨Z1633,Z6749,Z1633,Z1633⟩,⟨(R u62 (R u56 Z2787 56) 62),(R Z7705 u98 98),(R u62 (R u56 Z2787 56) 62),(R u62 (R u56 Z2787 56) 62)⟩,(R (R Z3976 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4339,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R Z5327 u90 90),Z958,Z958⟩,⟨(R u7 Z1993 7),Z6928,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3326⟩,⟨⟨(R u7 Z302 7),(R (R (R (R Z4756 u12 12) u76 76) u84 84) u100 100),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1187,(R Z5509 u100 100),Z1187,Z1187⟩,⟨(R u107 Z2237 107),(R Z7148 u98 98),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3530⟩,⟨⟨Z484,(R (R Z4849 u12 12) u76 76),Z484,Z484⟩,⟨(R Z1471 u30 30),(R Z5773 u127 127),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z7454,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,Z3754⟩,⟨⟨Z705,(R Z5056 u127 127),Z705,Z705⟩,⟨Z1655,(R Z6785 u98 98),Z1655,Z1655⟩,⟨(R u57 Z2936 57),(R Z7748 u28 28),(R u57 Z2936 57),(R u57 Z2936 57)⟩,(R (R Z4007 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z4439,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u117 Z1056 117),(R (R Z5355 u90 90) u100 100),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R (R Z2077 u100 100) u120 120),(R Z6994 u28 28),(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,Z3378⟩,⟨⟨(R u71 Z324 71),(R (R Z4777 u12 12) u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1239 57),Z5544,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z7219 u98 98),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,Z3593⟩,⟨⟨Z599,(R (R Z4887 u12 12) u76 76),Z599,Z599⟩,⟨(R u126 Z1536 126),Z6313,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2498,(R Z7593 u28 28),Z2498,Z2498⟩,Z3829⟩,⟨⟨(R u71 Z745 71),(R Z5140 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1725,Z6835,Z1725,Z1725⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z7800 u98 98),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,Z4066⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4562,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1104,(R Z5398 u90 90),Z1104,Z1104⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z7058 u28 28),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3428⟩,⟨⟨(R u7 Z342 7),(R (R Z4800 u12 12) u76 76),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1363 u28 28),Z5606,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2347 u125 125),Z7289,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3641⟩,⟨⟨Z647,(R Z4950 u90 90),Z647,Z647⟩,⟨Z1582,(R Z6721 u28 28),Z1582,Z1582⟩,⟨(R u116 Z2646 116),(R Z7645 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3873⟩,⟨⟨Z788,Z5212,Z788,Z788⟩,⟨(R (R Z1839 u40 40) u52 52),(R Z6862 u98 98),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z4151 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4260 u90 90),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z854 65),(R Z5276 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1950 u40 40) u46 46),Z6897,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,(R Z3234 u64 64)⟩,⟨⟨Z270,(R (R (R Z4739 u12 12) u76 76) u100 100),Z270,Z270⟩,⟨(R u7 Z1149 7),Z5462,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2221 107),(R Z7128 u28 28),(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3503⟩,⟨⟨(R u65 Z424 65),(R (R Z4830 u12 12) u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,(R Z5716 u127 127),Z1427,Z1427⟩,⟨(R Z2423 u43 43),(R Z7413 u28 28),(R Z2423 u43 43),(R Z2423 u43 43)⟩,Z3713⟩,⟨⟨Z689,Z4989,Z689,Z689⟩,⟨Z1639,(R Z6756 u98 98),Z1639,Z1639⟩,⟨(R u56 Z2833 56),(R Z7713 u40 40),(R u56 Z2833 56),(R u56 Z2833 56)⟩,(R (R Z3982 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4371,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z967 u84 84),(R Z5333 u90 90),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2007 71),(R Z6938 u98 98),(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3339⟩,⟨⟨(R u7 Z307 7),(R (R (R Z4761 u12 12) u76 76) u84 84),(R u7 Z307 7),(R u7 Z307 7)⟩,⟨(R u56 Z1200 56),Z5514,(R u56 Z1200 56),(R u56 Z1200 56)⟩,⟨(R u107 Z2241 107),Z7155,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3563⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z4857 u12 12) u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1476,(R Z5822 u127 127),Z1476,Z1476⟩,⟨Z2481,(R Z7465 u98 98),Z2481,Z2481⟩,Z3759⟩,⟨⟨(R u7 Z714 7),(R (R Z5077 u84 84) u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z6808 u28 28),Z1659,Z1659⟩,⟨(R u57 Z2941 57),(R (R Z7754 u28 28) u40 40),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4019 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R Z4506 u100 100),Z88,Z88⟩,⟨(R u117 Z1067 117),(R Z5365 u90 90),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R (R Z2081 u100 100) u120 120),Z7005,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,Z3385⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4784 u12 12) u76 76) u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1274 121),Z5561,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2318 u46 46),(R (R Z7249 u28 28) u98 98),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3606⟩,⟨⟨Z621,(R Z4913 u84 84),Z621,Z621⟩,⟨(R Z1547 u90 90),(R Z6495 u28 28),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2502,(R (R Z7607 u40 40) u98 98),Z2502,Z2502⟩,Z3833⟩,⟨⟨(R u71 Z751 71),(R Z5165 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1787 u43 43),(R Z6842 u28 28),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u57 Z3020 57),(R Z7812 u98 98),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4079⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z4623,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1110,(R (R Z5417 u90 90) u127 127),Z1110,Z1110⟩,⟨Z2145,Z7071,Z2145,Z2145⟩,Z3445⟩,⟨⟨(R u71 Z364 71),(R (R Z4805 u12 12) u76 76),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1369,Z5612,Z1369,Z1369⟩,⟨(R u126 Z2384 126),Z7303,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3647⟩,⟨⟨Z652,Z4955,Z652,Z652⟩,⟨Z1591,Z6731,Z1591,Z1591⟩,⟨Z2658,(R Z7668 u40 40),Z2658,Z2658⟩,Z3877⟩,⟨⟨(R Z805 u76 76),Z5222,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1894 u53 53),Z6870,(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u116 Z3114 116),(R Z4183 u84 84)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4283 u90 90),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z917,(R Z5297 u127 127),Z917,Z917⟩,⟨(R (R Z1971 u98 98) u118 118),Z6911,(R (R Z1971 u98 98) u118 118),(R (R Z1971 u98 98) u118 118)⟩,(R u126 Z3306 126)⟩,⟨⟨Z289,(R (R Z4744 u12 12) u76 76),Z289,Z289⟩,⟨(R u71 Z1165 71),Z5468,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u107 Z2225 107),(R Z7133 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3512⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4837 u12 12) u76 76) u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5733,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2431,Z7427,Z2431,Z2431⟩,Z3729⟩,⟨⟨Z695,(R Z5011 u127 127),Z695,Z695⟩,⟨Z1644,Z6760,Z1644,Z1644⟩,⟨(R u117 Z2864 117),(R Z7724 u40 40),(R u117 Z2864 117),(R u117 Z2864 117)⟩,(R (R (R Z3988 u12 12) u76 76) u90 90)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4383,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z992 u18 18) u28 28) u52 52),(R (R Z5340 u90 90) u100 100),(R (R (R Z992 u18 18) u28 28) u52 52),(R (R (R Z992 u18 18) u28 28) u52 52)⟩,⟨(R u71 Z2016 71),(R Z6961 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3353⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4768 u12 12) u76 76) u90 90),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1222,(R Z5524 u100 100),Z1222,Z1222⟩,⟨Z2256,(R Z7166 u40 40),Z2256,Z2256⟩,Z3569⟩,⟨⟨(R Z514 u12 12),(R (R Z4863 u12 12) u76 76),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1487,Z6029,Z1487,Z1487⟩,⟨Z2487,(R Z7480 u40 40),Z2487,Z2487⟩,Z3763⟩,⟨⟨(R u7 Z722 7),(R (R Z5086 u84 84) u90 90),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1672 1),Z6814,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2946 57),(R (R Z7771 u40 40) u98 98),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4031 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4523,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1080,(R Z5374 u90 90),Z1080,Z1080⟩,⟨(R u57 Z2093 57),(R Z7022 u40 40),(R u57 Z2093 57),(R u57 Z2093 57)⟩,Z3412⟩,⟨⟨(R u71 Z332 71),(R (R (R Z4788 u12 12) u76 76) u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 Z1280 121),(R Z5571 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2332,(R Z7265 u98 98),Z2332,Z2332⟩,Z3614⟩,⟨⟨Z629,Z4929,Z629,Z629⟩,⟨Z1560,(R Z6533 u28 28),Z1560,Z1560⟩,⟨Z2506,Z7614,Z2506,Z2506⟩,Z3859⟩,⟨⟨Z772,(R (R Z5192 u84 84) u127 127),Z772,Z772⟩,⟨(R Z1791 u43 43),(R Z6847 u28 28),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u57 Z3033 57),(R Z7843 u40 40),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4092⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4666,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u82 Z1119 82),Z5424,(R u82 Z1119 82),(R u82 Z1119 82)⟩,⟨Z2160,(R Z7077 u40 40),Z2160,Z2160⟩,Z3452⟩,⟨⟨(R u71 Z368 71),(R (R Z4813 u12 12) u76 76),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1375,Z5630,Z1375,Z1375⟩,⟨(R u126 Z2391 126),(R (R Z7354 u28 28) u98 98),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3661⟩,⟨⟨Z663,(R Z4965 u127 127),Z663,Z663⟩,⟨(R Z1603 u127 127),Z6737,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R Z7689 u28 28) u98 98),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120),(R (R u116 (R (R Z2717 u84 84) u100 100) 116) u120 120)⟩,Z3881⟩,⟨⟨(R Z809 u76 76),(R Z5235 u100 100),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R u117 Z1900 117),Z6884,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z3120 u122 122),Z4195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4311 u90 90) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z938,(R Z5319 u90 90),Z938,Z938⟩,⟨(R (R Z1976 u98 98) u118 118),(R Z6924 u98 98),(R (R Z1976 u98 98) u118 118),(R (R Z1976 u98 98) u118 118)⟩,Z3319⟩,⟨⟨Z294,(R (R (R Z4751 u12 12) u76 76) u84 84),Z294,Z294⟩,⟨(R u71 Z1172 71),Z5486,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u107 Z2232 107),(R Z7140 u40 40),(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3522⟩,⟨⟨Z458,(R (R (R Z4842 u12 12) u76 76) u100 100),Z458,Z458⟩,⟨Z1461,Z5766,Z1461,Z1461⟩,⟨(R u107 Z2440 107),(R (R Z7445 u28 28) u98 98),(R u107 Z2440 107),(R u107 Z2440 107)⟩,Z3739⟩,⟨⟨Z701,Z5034,Z701,Z701⟩,⟨Z1651,Z6772,Z1651,Z1651⟩,⟨(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R Z7742 u28 28) u98 98),(R (R u56 (R Z2900 u52 52) 56) u64 64),(R (R u56 (R Z2900 u52 52) 56) u64 64)⟩,(R (R Z3999 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4419 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1046 u53 53),(R Z5345 u90 90),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R u71 Z2022 71),(R Z6984 u98 98),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3372⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4772 u12 12) u76 76) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1232 u120 120),Z5534,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u107 Z2269 107),Z7181,(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3575⟩,⟨⟨(R Z519 u43 43),(R (R Z4878 u12 12) u76 76),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R Z1498 u125 125),Z6127,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2491,(R (R Z7589 u28 28) u98 98),Z2491,Z2491⟩,Z3823⟩,⟨⟨(R u71 Z736 71),(R Z5105 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1706 u98 98) u113 113),Z6825,(R (R Z1706 u98 98) u113 113),(R (R Z1706 u98 98) u113 113)⟩,⟨(R u121 Z2957 121),Z7778,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4046 u12 12) u76 76) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4551 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1100 u30 30),(R (R Z5381 u90 90) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u121 Z2117 121),Z7033,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3422⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4794 u12 12) u76 76) u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1314 u18 18) u28 28) u30 30),(R Z5596 u100 100),(R (R (R Z1314 u18 18) u28 28) u30 30),(R (R (R Z1314 u18 18) u28 28) u30 30)⟩,⟨(R Z2342 u125 125),(R Z7273 u40 40),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3618⟩,⟨⟨Z638,(R (R Z4940 u90 90) u100 100),Z638,Z638⟩,⟨Z1577,Z6714,Z1577,Z1577⟩,⟨Z2632,Z7627,Z2632,Z2632⟩,Z3863⟩,⟨⟨(R Z780 u12 12),(R (R Z5207 u90 90) u127 127),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1820,(R Z6856 u98 98),Z1820,Z1820⟩,(R u121 Z3059 121),Z4115⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4730 u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1135 7),Z5433,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2183 u98 98) u122 122),Z7100,(R (R Z2183 u98 98) u122 122),(R (R Z2183 u98 98) u122 122)⟩,Z3458⟩,⟨⟨Z387,(R (R Z4818 u12 12) u76 76),Z387,Z387⟩,⟨Z1385,(R Z5652 u127 127),Z1385,Z1385⟩,⟨Z2401,Z7366,Z2401,Z2401⟩,Z3670⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4972,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1614,(R Z6743 u40 40),Z1614,Z1614⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7696 u28 28),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z3886⟩,⟨⟨(R u1 Z827 1),(R Z5246 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u117 Z1909 117),Z6889,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),Z4211⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27796 ok27796)
