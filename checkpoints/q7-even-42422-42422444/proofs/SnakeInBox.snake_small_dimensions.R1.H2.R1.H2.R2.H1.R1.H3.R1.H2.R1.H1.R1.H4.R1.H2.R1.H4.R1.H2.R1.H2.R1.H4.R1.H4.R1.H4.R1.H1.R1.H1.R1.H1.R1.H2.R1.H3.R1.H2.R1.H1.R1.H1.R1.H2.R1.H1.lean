import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s41267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277119) (lf 7010501413119470108680) (lf 57349)) (node (lf 864779649745617040) (lf 102266124582956) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 13356277955) (lf 981890277923356724) (lf 13356277955) (lf 13356277955)) (node (lf 16040911047) (lf 9371981940512506298464) (lf 16040911047) (lf 16040911047))) (node (node (lf 79791760605869320014209030) (lf 3539307) (lf 6125012668180596998164) (lf 79791760605869320014209030)) (node (lf 58827831894059) (lf 13422641224) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829040083011) (lf 1144019866924613686) (lf 58829040083011) (lf 58829040083011)) (node (lf 2105521) (lf 1103512759985618956) (lf 2105521) (lf 2105521))) (node (node (lf 3288473609) (lf 14630871130) (lf 855785095008075808) (lf 3288473609)) (node (lf 26941189365801) (lf 119852807667752) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916739) (lf 9371954898024021098554) (lf 14295916739) (lf 14295916739)) (node (lf 893021) (lf 101165808181280) (lf 893021) (lf 893021))) (node (node (lf 88520954929301) (lf 10200989720) (lf 88520954929301) (lf 88520954929301)) (node (lf 9224227824150620029082) (lf 1035922479140749356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6510321741) (lf 8486457149184428113996) (lf 6510321741) (lf 6510321741)) (node (lf 3260687) (lf 134703463465030) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335429) (lf 3342663) (lf 882806691161735176) (lf 1335429)) (node (lf 15235080355) (lf 13690830900) (lf 15235080355) (lf 15235080355)) (node (lf 55531042086981) (lf 954875276826345524) (lf 55531042086981) (lf 55531042086981)) (node (lf 2040009) (lf 138001997799494) (lf 2040009) (lf 2040009))) (node (node (lf 1155085) (lf 3424633) (lf 828753600833699860) (lf 1155085)) (node (lf 59926672416811) (lf 136353669906516) (lf 59926672416811) (lf 59926672416811)) (node (lf 1679437) (lf 1117004865827602486) (lf 1679437) (lf 1679437)) (node (lf 2007219) (lf 1130512368053829652) (lf 2007219) (lf 2007219))) (node (node (lf 1812127763) (lf 17046757502) (lf 828759099465662500) (lf 1812127763)) (node (lf 11879686289) (lf 981894675969933352) (lf 11879686289) (lf 11879686289)) (node (lf 102762974726246480931749908) (lf 8043735284817523802176) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 69826438225983) (lf 1103486373316771876) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1269787) (lf 954846689523728408) (lf 1269787) (lf 1269787)) (node (lf 96111964126363120197550110) (lf 900814490588217388) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332690018337) (lf 1026932872340865100) (lf 53332690018337) (lf 53332690018337)) (node (lf 3277083) (lf 1103490773510832196) (lf 3277083) (lf 3277083)))) (node (node (node (lf 2483101701) (lf 3539285) (lf 6493920523659648335884) (lf 2483101701)) (node (lf 125905692565637) (lf 15301640246) (lf 125905692565637) (lf 125905692565637)) (node (lf 7822338331541218279556) (lf 1035947767908483124) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1941613) (lf 1130500272620437512) (lf 1941613) (lf 1941613))) (node (node (lf 139271) (lf 3408255) (lf 6272586621870053474326) (lf 139271)) (node (lf 97318390243469) (lf 139653278580836) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1117015860944044086) (lf 1695823) (lf 1695823)) (node (lf 958517) (lf 1130512368188047382) (lf 958517) (lf 958517))) (node (node (lf 46732801122309) (lf 125351036878859) (lf 792724799788285990) (lf 46732801122309)) (node (lf 1387172460461588500) (lf 1035947767908483112) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 53332287332377) (lf 9371972915721065496640) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018049) (lf 138001058676774) (lf 17249018049) (lf 17249018049))) (node (node (lf 2214846491) (lf 7822320290746845429784) (lf 2214846491) (lf 2214846491)) (node (lf 1144019321196232862) (lf 9371900847131911159852) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 6913024035) (lf 8486511196778003169364) (lf 6913024035) (lf 6913024035)) (node (lf 3522857) (lf 138004682096728) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221666949) (lf 3375461) (lf 7010501415318493364236) (lf 13221666949)) (node (lf 88859811120685952352403462) (lf 109964048269376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964805) (lf 1144050653250650164) (lf 48933166964805) (lf 48933166964805)) (node (lf 61030076833871) (lf 1130491476795719692) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1302667) (lf 1138740) (lf 6272631660065350516762) (lf 1302667)) (node (lf 4228243499) (lf 1035922479140667432) (lf 4228243499) (lf 4228243499)) (node (lf 6510207049) (lf 9371810782835944980538) (lf 6510207049) (lf 6510207049)) (node (lf 2023655) (lf 1130507970409906202) (lf 2023655) (lf 2023655))) (node (node (lf 10256632915856606773254) (lf 1026937272333533268) (lf 909834889216999492) (lf 10256632915856606773254)) (node (lf 34638576115739) (lf 900814488306352172) (lf 34638576115739) (lf 34638576115739)) (node (lf 52232909905947) (lf 8412724213885960978504) (lf 52232909905947) (lf 52232909905947)) (node (lf 3547567) (lf 1130512369530224682) (lf 3547567) (lf 3547567))) (node (node (lf 855771900802187414) (lf 426024) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 141300197695665) (lf 1116987273641803820) (lf 141300197695665) (lf 141300197695665)) (node (lf 13134604257418382180388) (lf 1008926170412744794) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3391797) (lf 5903633718300100444168) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 548869) (lf 3440961) (lf 828753600028393480) (lf 548869)) (node (lf 1008911880453030032) (lf 116559775957036) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 13624729795) (lf 105560230330420) (lf 13624729795) (lf 13624729795)) (node (lf 127008828350631) (lf 9150621013826612281444) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 900799099506311300) (lf 3260783) (lf 720657310145576980) (lf 900799099506311300)) (node (lf 90068884532267569981440010) (lf 119860458373196) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99739700883462732043010058) (lf 1008916274136809526) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 1103469879568367636) (lf 974931) (lf 974931))) (node (node (lf 401425) (lf 15033524320) (lf 882793494203629600) (lf 401425)) (node (lf 26941055115281) (lf 136347495350312) (lf 26941055115281) (lf 26941055115281)) (node (lf 1728659) (lf 1035930175990972474) (lf 1728659) (lf 1728659)) (node (lf 2056381) (lf 1130512368859136032) (lf 2056381) (lf 2056381))) (node (node (lf 101715631349911) (lf 112160387203096) (lf 101715631349911) (lf 101715631349911)) (node (lf 12953559227) (lf 7527109346167288709164) (lf 12953559227) (lf 12953559227)) (node (lf 69825498701903) (lf 8265123241897275113548) (lf 69825498701903) (lf 69825498701903)) (node (lf 3227925) (lf 12349038680) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1335431) (lf 3457357) (lf 7231979435594699227144) (lf 1335431)) (node (lf 1351717) (lf 15301640244) (lf 1351717) (lf 1351717)) (node (lf 125907840311491) (lf 112157300195380) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030211084331) (lf 1130480481410842632) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 9887652990688889487364) (lf 3539321) (lf 7453232284685629177876) (lf 9887652990688889487364)) (node (lf 59926403915789) (lf 126458467762266) (lf 59926403915789) (lf 59926403915789)) (node (lf 5167996941) (lf 1026937269984591926) (lf 5167996941) (lf 5167996941)) (node (lf 2023603) (lf 134700107284500) (lf 2023603) (lf 2023603))) (node (node (lf 10403094675) (lf 3624206347) (lf 855785095276511268) (lf 10403094675)) (node (lf 3691421747) (lf 954875276826345512) (lf 3691421747) (lf 3691421747)) (node (lf 1098995421161226388) (lf 9150539929242110165056) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 140204310388927) (lf 1130512369127571492) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10404368998033136959498) (lf 6862963498122637312024) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 106115691405487) (lf 8265060173910305767468) (lf 106115691405487) (lf 106115691405487)) (node (lf 6510288929) (lf 9150621000632472748108) (lf 6510288929) (lf 6510288929)) (node (lf 3211553) (lf 134703328460868) (lf 3211553) (lf 3211553)))) (node (node (node (lf 4630618117) (lf 3359067) (lf 7305577262904345001996) (lf 4630618117)) (node (lf 125355399856260) (lf 17046683702) (lf 125355399856260) (lf 125355399856260)) (node (lf 8412670172896167501956) (lf 1035951066443415604) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 7315693645) (lf 1103489669972656136) (lf 7315693645) (lf 7315693645))) (node (node (lf 385035) (lf 3539327) (lf 6272631657866327261206) (lf 385035)) (node (lf 6936768500368374268044) (lf 16643981418) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 909391) (lf 1144039658134208566) (lf 909391) (lf 909391)) (node (lf 2023543) (lf 137998776385558) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235077) (lf 105557411676171) (lf 909828290939273254) (lf 117108257235077)) (node (lf 11437260579116744491030) (lf 1026943867054456872) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 66526963769417) (lf 9372062987713613070400) (lf 66526963769417) (lf 66526963769417)) (node (lf 3187075) (lf 1130512369261789222) (lf 3187075) (lf 3187075))) (node (node (lf 2080595991) (lf 9371846792941266337816) (lf 2080595991) (lf 2080595991)) (node (lf 175926223028256) (lf 981879283881033772) (lf 175926223028256) (lf 175926223028256)) (node (lf 15504007363) (lf 8486529211176512684116) (lf 15504007363) (lf 15504007363)) (node (lf 3260715) (lf 6272523563778688778248) (lf 3260715) (lf 3260715)))) (node (node (node (lf 319495) (lf 3506533) (lf 828755799320117260) (lf 319495)) (node (lf 126455515504774) (lf 123158187999296) (lf 126455515504774) (lf 126455515504774)) (node (lf 48933166964745) (lf 1026922976333217846) (lf 48933166964745) (lf 48933166964745)) (node (lf 69826438291503) (lf 1130494775330652172) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433735) (lf 12482723847) (lf 6494019610548032061466) (lf 1433735)) (node (lf 7449600047) (lf 102258474123304) (lf 7449600047) (lf 7449600047)) (node (lf 1513252360850833424) (lf 9371846811632964010042) (lf 1513252360850833424) (lf 1513252360850833424)) (node (lf 1693419988264583256) (lf 1130512368456482842) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 1253401) (lf 1144034161180262490) (lf 1071961172301561918) (lf 1253401)) (node (lf 11585104751532957909018) (lf 1008900880973856812) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 104576584825608357357961242) (lf 9371954905720602493000) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227913) (lf 1130534359763107882) (lf 3227913) (lf 3227913))) (node (node (lf 53330676293649) (lf 13422362664) (lf 53330676293649) (lf 53330676293649)) (node (lf 9445602264933595545760) (lf 116553870131252) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892455) (lf 9150612001129799385178) (lf 1892455) (lf 1892455)) (node (lf 3522869) (lf 828744803935240200) (lf 3522869) (lf 3522869))))) (node (node (node (node (lf 548875) (lf 3195205) (lf 7453232278088559411208) (lf 548875)) (node (lf 6644080675) (lf 126455380754476) (lf 6644080675) (lf 6644080675)) (node (lf 15235375299) (lf 954873077803057204) (lf 15235375299) (lf 15235375299)) (node (lf 1892581) (lf 9372063007504822370404) (lf 1892581) (lf 1892581))) (node (node (lf 106507) (lf 3482023) (lf 6493992585651732906004) (lf 106507)) (node (lf 6862972516324592599178) (lf 13691076684) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 113813212455107) (lf 1117002666804314166) (lf 113813212455107) (lf 113813212455107)) (node (lf 811091) (lf 1130496974890811412) (lf 811091) (lf 811091))) (node (node (lf 10805715081) (lf 15301959780) (lf 7305658340891777351716) (lf 10805715081)) (node (lf 11215841098488869093392) (lf 102261695397928) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972369477) (lf 9372062984415078187066) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007277) (lf 137999447474208) (lf 2007277) (lf 2007277))) (node (node (lf 101715094446217) (lf 125354526933016) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564735) (lf 9150422824656682041388) (lf 1564735) (lf 1564735)) (node (lf 12913153249393756454942) (lf 9150566957436944203852) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3227927) (lf 134706147819630) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597579) (lf 3244369) (lf 882780299661443080) (lf 1597579)) (node (lf 55528357437477) (lf 17046683700) (lf 55528357437477) (lf 55528357437477)) (node (lf 112713432342661) (lf 1008922871206674484) (lf 112713432342661) (lf 112713432342661)) (node (lf 61030076801067) (lf 1130485978969063432) (lf 61030076801067) (lf 61030076801067))) (node (node (lf 112711552868493) (lf 3391869) (lf 828759098391920660) (lf 112711552868493)) (node (lf 11068532859376786243596) (lf 125359358771296) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939107644646129676) (lf 1144030862041055286) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1859795) (lf 1130491477466808342) (lf 1859795) (lf 1859795))) (node (node (lf 12013723795) (lf 125353654517800) (lf 7305793448880598712356) (lf 12013723795)) (node (lf 3959873587) (lf 1117004865827602472) (lf 3959873587) (lf 3959873587)) (node (lf 16510501062) (lf 9150566950839874437184) (lf 16510501062) (lf 16510501062)) (node (lf 1153061709118554302) (lf 134701181026340) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 120409073901723) (lf 954846689523826712) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200686117023) (lf 9150503889449974857772) (lf 140200686117023) (lf 140200686117023)) (node (lf 17181712544) (lf 9372062994310682837068) (lf 17181712544) (lf 17181712544)) (node (lf 3195173) (lf 1130514570432561222) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3490139) (lf 8781316788803793485836) (lf 9463472261)) (node (lf 30239724216359) (lf 116560715481146) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736546106405347334) (lf 1035953265466703924) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 1941733) (lf 134699301978120) (lf 1941733) (lf 1941733))) (node (node (lf 385055) (lf 327687) (lf 6494019608349008805910) (lf 385055)) (node (lf 8707709974640019669132) (lf 94561624227880) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 139646433312822) (lf 6375989319) (lf 6375989319)) (node (lf 8523800679) (lf 1130493676758532122) (lf 8523800679) (lf 8523800679))) (node (node (lf 954846693886673028) (lf 981886982677020730) (lf 8781505954281794551846) (lf 954846693886673028)) (node (lf 11437512784544503480342) (lf 1035953265466703912) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 12691792317210304249880) (lf 8412670170690432434248) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3260675) (lf 137999850127398) (lf 3260675) (lf 3260675))) (node (node (lf 6375596055) (lf 954846691000483864) (lf 6375596055) (lf 6375596055)) (node (lf 106115691389105) (lf 8486511174787770613804) (lf 106115691389105) (lf 106115691389105)) (node (lf 59930162520101) (lf 1035944469642133588) (lf 59930162520101) (lf 59930162520101)) (node (lf 3457325) (lf 6051198663690790535176) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1368199) (lf 3424615) (lf 882806691430170636) (lf 1368199)) (node (lf 26940786663433) (lf 136352327729216) (lf 26940786663433) (lf 26940786663433)) (node (lf 5973286921) (lf 1144016568389681206) (lf 5973286921) (lf 5973286921)) (node (lf 17114718439) (lf 1130507969470382092) (lf 17114718439) (lf 17114718439))) (node (node (lf 1695919) (lf 12886040640) (lf 6272631663363885400096) (lf 1695919)) (node (lf 16040468655) (lf 116553870114856) (lf 16040468655) (lf 16040468655)) (node (lf 6107603027) (lf 9150503897146556252218) (lf 6107603027) (lf 6107603027)) (node (lf 1040507) (lf 1103472079396962336) (lf 1040507) (lf 1040507))) (node (node (lf 18143619768329) (lf 1117018061242564708) (lf 18143619768329) (lf 18143619768329)) (node (lf 105016045559979) (lf 1116987273641361452) (lf 105016045559979) (lf 105016045559979)) (node (lf 137453652033738) (lf 1035937872572366920) (lf 137453652033738) (lf 137453652033738)) (node (lf 3178765) (lf 1130512369932877872) (lf 3178765) (lf 3178765))) (node (node (lf 87046201075363972919787536) (lf 15033172008) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 1597507) (lf 7113982004) (lf 1597507) (lf 1597507)) (node (lf 13208400242012121219142) (lf 1117012562409242714) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473719) (lf 6125039683181291503624) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211591) (lf 7010555456314998652936) (lf 77978150488493595035746308)) (node (lf 12013838499) (lf 442420) (lf 12013838499) (lf 12013838499)) (node (lf 46734412161093) (lf 1035937872303685684) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892553) (lf 138000118751274) (lf 1892553) (lf 1892553))) (node (node (lf 1155211) (lf 3506547) (lf 738671708655091732) (lf 1155211)) (node (lf 837765199679471754) (lf 123159530176596) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 927853687049044106) (lf 1008918473160097846) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2023669) (lf 1103486372243030036) (lf 2023669) (lf 2023669))) (node (node (lf 1204243) (lf 1138794) (lf 828755800930730020) (lf 1204243)) (node (lf 11879702701) (lf 1116998268757737512) (lf 11879702701) (lf 11879702701)) (node (lf 48933972254741) (lf 7822338327135587500096) (lf 48933972254741) (lf 48933972254741)) (node (lf 2089087) (lf 1130496975964553252) (lf 2089087) (lf 2089087))) (node (node (lf 828750302635278484) (lf 139648178307096) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 69823216705591) (lf 7822320301741961707564) (lf 69823216705591) (lf 69823216705591)) (node (lf 1843297) (lf 1008918473831350348) (lf 1843297) (lf 1843297)) (node (lf 3522841) (lf 1130514569895690302) (lf 3522841) (lf 3522841)))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 5903624713299868942348) (lf 7158066364012550996100)) (node (lf 55528894275589) (lf 13690830902) (lf 55528894275589) (lf 55528894275589)) (node (lf 117111747289221) (lf 1117009263874179124) (lf 117111747289221) (lf 117111747289221)) (node (lf 109412288176133265261609002) (lf 1130493675550572552) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 7527046280383705464964) (lf 3506557) (lf 855765298966937620) (lf 7527046280383705464964)) (node (lf 103915460059301) (lf 139653010145376) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713499443340) (lf 1144034160575987766) (lf 112713499443340) (lf 112713499443340)) (node (lf 2007157) (lf 1130500273559961622) (lf 2007157) (lf 2007157))) (node (node (lf 7748434236364146507923) (lf 954857684640038919) (lf 7231889380094826070054) (lf 7748434236364146507923)) (node (lf 29140480991253) (lf 1035944469373550632) (lf 29140480991253) (lf 29140480991253)) (node (lf 16510402710) (lf 9371954901322555981888) (lf 16510402710) (lf 16510402710)) (node (lf 17249067233) (lf 1130496976098770982) (lf 17249067233) (lf 17249067233))) (node (node (lf 981886983952621706) (lf 1026904284635512856) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 1144019871287689390) (lf 8412670155297269645356) (lf 1144019871287689390) (lf 1144019871287689390)) (node (lf 6913040483) (lf 981901274113589332) (lf 6913040483) (lf 6913040483)) (node (lf 3260711) (lf 138002266046538) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3318163) (lf 6051225687487578062860) (lf 10000375941)) (node (lf 56628540203047) (lf 126456320278586) (lf 56628540203047) (lf 56628540203047)) (node (lf 15503843527) (lf 1117019159478976564) (lf 15503843527) (lf 15503843527)) (node (lf 15906676909) (lf 1130484879725854732) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187975) (lf 11543085067) (lf 101165136805910) (lf 1187975)) (node (lf 3288719399) (lf 954857684640038952) (lf 3288719399) (lf 3288719399)) (node (lf 16040714443) (lf 8265006138411358617658) (lf 16040714443) (lf 16040714443)) (node (lf 16712130791) (lf 1103478676064174106) (lf 16712130791) (lf 16712130791))) (node (node (lf 84022336846697872777953286) (lf 1144019866924613643) (lf 792726998811541546) (lf 84022336846697872777953286)) (node (lf 16644513944) (lf 1144050653250650152) (lf 16644513944) (lf 16644513944)) (node (lf 51133398278219) (lf 8412697192288196706376) (lf 51133398278219) (lf 51133398278219)) (node (lf 3350935) (lf 138001058709546) (lf 3350935) (lf 3350935))) (node (node (lf 12819112095) (lf 8486511163792654336024) (lf 12819112095) (lf 12819112095)) (node (lf 106115557171377) (lf 1026915280154820652) (lf 106115557171377) (lf 106115557171377)) (node (lf 13134604257418382426148) (lf 1144030862041235540) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3244337) (lf 7231790284410349322248) (lf 3244337) (lf 3244337)))) (node (node (node (lf 40134926082057) (lf 3391851) (lf 6124994653782087483412) (lf 40134926082057)) (node (lf 1333091880732508168) (lf 119860189937736) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 13490495625) (lf 1026926274868150326) (lf 13490495625) (lf 13490495625)) (node (lf 140203773452495) (lf 1103492968776024076) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 2214731789) (lf 14227767307) (lf 828753601639006240) (lf 2214731789)) (node (lf 12819226791) (lf 126450682724392) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 981886980462428218) (lf 6107586579) (lf 6107586579)) (node (lf 2089211) (lf 1130496975696117792) (lf 2089211) (lf 2089211))) (node (node (lf 48930482233365) (lf 1144050654123114616) (lf 48930482233365) (lf 48930482233365)) (node (lf 105015911276699) (lf 954857684640120876) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510321755) (lf 9372062992111659581512) (lf 6510321755) (lf 6510321755)) (node (lf 3326221) (lf 1130534360165761072) (lf 3326221) (lf 3326221))) (node (node (lf 106113677861009) (lf 16643981352) (lf 106113677861009) (lf 106113677861009)) (node (lf 5033746499) (lf 1026922976333217844) (lf 5033746499) (lf 5033746499)) (node (lf 16040911075) (lf 1026943867457142880) (lf 16040911075) (lf 16040911075)) (node (lf 3440955) (lf 6125057697579801018376) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 90117) (lf 3350935) (lf 7231862342004387381256) (lf 90117)) (node (lf 1008894837821472912) (lf 105564659515436) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 13624713411) (lf 1008911876090232884) (lf 13624713411) (lf 13624713411)) (node (lf 16040911015) (lf 1117015860944126048) (lf 16040911015) (lf 16040911015))) (node (node (lf 110511187435657) (lf 3244397) (lf 6051252713483388846100) (lf 110511187435657)) (node (lf 90067113590792198824411146) (lf 136352864600136) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979623499) (lf 918844280247222326) (lf 58829979623499) (lf 58829979623499)) (node (lf 140753462198448) (lf 1130534357749841932) (lf 140753462198448) (lf 140753462198448))) (node (node (lf 139273) (lf 15033171975) (lf 909828290536620064) (lf 139273)) (node (lf 35737416622125) (lf 123151745204264) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1026922976736215098) (lf 14295916691) (lf 14295916691)) (node (lf 1711434936395595868) (lf 138001058627616) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 84122774184073) (lf 102264782405656) (lf 84122774184073) (lf 84122774184073)) (node (lf 9224227824150619963546) (lf 1116987273641377836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 6241820749) (lf 954875278302806092) (lf 6241820749) (lf 6241820749)) (node (lf 3293455) (lf 138001998348358) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597573) (lf 3162443) (lf 891813890416492552) (lf 1597573)) (node (lf 12013887651) (lf 14227767348) (lf 12013887651) (lf 12013887651)) (node (lf 97926090784102505085681668) (lf 981896874993221684) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 136354878750920) (lf 138002266234954) (lf 136354878750920) (lf 136354878750920))) (node (node (lf 24740152582149) (lf 3449251) (lf 7010510426915794632724) (lf 24740152582149)) (node (lf 24741897609229) (lf 139652204838996) (lf 24741897609229) (lf 24741897609229)) (node (lf 5167996997) (lf 1144026463994478646) (lf 5167996997) (lf 5167996997)) (node (lf 2056439) (lf 1130514567077117972) (lf 2056439) (lf 2056439))) (node (node (lf 3422773267) (lf 17046683659) (lf 7010555471708161441828) (lf 3422773267)) (node (lf 12953460881) (lf 1008916274136809512) (lf 12953460881) (lf 12953460881)) (node (lf 102762974726248130400518164) (lf 8265096213702441074752) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 14093884496544902529118) (lf 1130507971080994852) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 50031738740763) (lf 1026904284635398168) (lf 50031738740763) (lf 50031738740763)) (node (lf 96114251527134608856825886) (lf 9150485875051465343020) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 6510338081) (lf 9150611993433217990732) (lf 6510338081) (lf 6510338081)) (node (lf 3293467) (lf 1130512371275055172) (lf 3293467) (lf 3293467)))) (node (node (node (lf 4630585349) (lf 3178841) (lf 828743704692031500) (lf 4630585349)) (node (lf 94569074278532) (lf 15435874358) (lf 94569074278532) (lf 94569074278532)) (node (lf 8412634141899923931268) (lf 119853881704500) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315742821) (lf 134702523547656) (lf 7315742821) (lf 7315742821))) (node (node (lf 253969) (lf 3441023) (lf 6125039690877872898070) (lf 253969)) (node (lf 103915728511117) (lf 15435907174) (lf 103915728511117) (lf 103915728511117)) (node (lf 647243) (lf 1144037459110920246) (lf 647243) (lf 647243)) (node (lf 2040053) (lf 1130514567211335702) (lf 2040053) (lf 2040053))) (node (node (lf 10182981044251920580612) (lf 125353654517812) (lf 855785095410728998) (lf 10182981044251920580612)) (node (lf 34638307680295) (lf 119853881704488) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526426865737) (lf 1035933474525855808) (lf 66526426865737) (lf 66526426865737)) (node (lf 2105569) (lf 1130507971215212582) (lf 2105569) (lf 2105569))) (node (node (lf 2214846487) (lf 8265042148516679974936) (lf 2214846487) (lf 2214846487)) (node (lf 1581121) (lf 8265123224305089069100) (lf 1581121) (lf 1581121)) (node (lf 15504023779) (lf 1008922871877861460) (lf 15504023779) (lf 15504023779)) (node (lf 3162411) (lf 138004682096734) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221798021) (lf 3391845) (lf 738667310608580620) (lf 13221798021)) (node (lf 95668720124038) (lf 112163071557696) (lf 95668720124038) (lf 95668720124038)) (node (lf 40136939708425) (lf 954865381221548086) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438324303) (lf 1103472078054785036) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1433739) (lf 442375) (lf 6493992588950267789338) (lf 1433739)) (node (lf 7449468971) (lf 1116987273641295912) (lf 7449468971) (lf 7449468971)) (node (lf 6510190665) (lf 8043681238323460374586) (lf 6510190665) (lf 6510190665)) (node (lf 2039929) (lf 1103489671180615706) (lf 2039929) (lf 2039929))) (node (node (lf 10268893331) (lf 1026937269984591883) (lf 111063023157322) (lf 10268893331)) (node (lf 34638576050203) (lf 918828887084269612) (lf 34638576050203) (lf 34638576050203)) (node (lf 52232909840411) (lf 8486511190180933402696) (lf 52232909840411) (lf 52232909840411)) (node (lf 3383707) (lf 1130514568553513002) (lf 3383707) (lf 3383707))) (node (node (lf 1318945) (lf 442408) (lf 1318945) (lf 1318945)) (node (lf 141300197630113) (lf 1144008871808679980) (lf 141300197630113) (lf 141300197630113)) (node (lf 15369789637) (lf 9150593986731289870426) (lf 15369789637) (lf 15369789637)) (node (lf 3424565) (lf 6051207670890045292552) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 286727) (lf 3522881) (lf 7010510420318724866056) (lf 286727)) (node (lf 1335331) (lf 119858310889516) (lf 1335331) (lf 1335331)) (node (lf 14161600707) (lf 1116998268757737524) (lf 14161600707) (lf 14161600707)) (node (lf 131407143297191) (lf 9371981942711529554020) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 900803497552822404) (lf 3285391) (lf 720657310548230164) (lf 900803497552822404)) (node (lf 96218878664867) (lf 123158993305676) (lf 96218878664867) (lf 96218878664867)) (node (lf 99740291179273090748661770) (lf 1026930672914726966) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 1130491477332590612) (lf 974899) (lf 974899))) (node (node (lf 9731940489) (lf 15301640199) (lf 6272640672762163413028) (lf 9731940489)) (node (lf 35737416605713) (lf 139646432886824) (lf 35737416605713) (lf 35737416605713)) (node (lf 14698569923) (lf 9371981919621785370682) (lf 14698569923) (lf 14698569923)) (node (lf 2105589) (lf 1130514567882424352) (lf 2105589) (lf 2105589))) (node (node (lf 101715094462601) (lf 116558433779736) (lf 101715094462601) (lf 101715094462601)) (node (lf 12685107373) (lf 8043618180232095678508) (lf 12685107373) (lf 12685107373)) (node (lf 69825498701855) (lf 8412697194487219961932) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277077) (lf 16845832280) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597575) (lf 3490125) (lf 7305766411889671651336) (lf 1597575)) (node (lf 29139809902627) (lf 15435874356) (lf 29139809902627) (lf 29139809902627)) (node (lf 125908377182403) (lf 1117004865827602484) (lf 125908377182403) (lf 125908377182403)) (node (lf 59930565173291) (lf 1103463281693196296) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 9887797105876965343236) (lf 3187075) (lf 747678907909849108) (lf 9887797105876965343236)) (node (lf 11068262641749675245580) (lf 14630600794) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 42336231399437) (lf 1035944469373550646) (lf 42336231399437) (lf 42336231399437)) (node (lf 2056419) (lf 1130534358286712852) (lf 2056419) (lf 2056419))) (node (node (lf 12013707411) (lf 116553870016519) (lf 891813892295540772) (lf 12013707411)) (node (lf 3959857203) (lf 981896874993221672) (lf 3959857203) (lf 3959857203)) (node (lf 134154714382484) (lf 9371900858127027437632) (lf 134154714382484) (lf 134154714382484)) (node (lf 1153061709118619886) (lf 1103492970386636836) (lf 1153061709118619886) (lf 1153061709118619886))) (node (node (lf 10404369013426501148682) (lf 8412490000317058220056) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 106115691405471) (lf 8412634126500250615852) (lf 106115691405471) (lf 106115691405471)) (node (lf 12986944728738600517664) (lf 9371981929517390020684) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3244321) (lf 138001863393348) (lf 3244321) (lf 3244321)))) (node (node (node (lf 2483200005) (lf 3391835) (lf 7453151215494289850380) (lf 2483200005)) (node (lf 1026915284114751620) (lf 105565599039546) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630279) (lf 123152416636980) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 1130512367248523272) (lf 7315693613) (lf 7315693613))) (node (node (lf 647179) (lf 1138695) (lf 6493992586751244533782) (lf 647179)) (node (lf 8707709976289488486564) (lf 17046683754) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 126450951569462) (lf 5302214727) (lf 5302214727)) (node (lf 8523817079) (lf 1130534358420930582) (lf 8523817079) (lf 8523817079))) (node (node (lf 83572884127876) (lf 112159514787894) (lf 101166210547750) (lf 83572884127876)) (node (lf 11437512784544503578662) (lf 1035951066443415592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 53332287234073) (lf 7822338331533634011208) (lf 53332287234073) (lf 53332287234073)) (node (lf 3195139) (lf 1130514568285077542) (lf 3195139) (lf 3195139))) (node (node (lf 4228112411) (lf 8265096191712208519192) (lf 4228112411) (lf 4228112411)) (node (lf 175926222913568) (lf 9150566939844758159404) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 1026937270387376212) (lf 15504007331) (lf 15504007331)) (node (lf 3309867) (lf 6493884492663606050824) (lf 3309867) (lf 3309867)))) (node (node (node (lf 581639) (lf 3539301) (lf 765688908372852748) (lf 581639)) (node (lf 1035923583015338118) (lf 125357211287616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286981) (lf 1035930175722176566) (lf 5973286981) (lf 5973286981)) (node (lf 13503516619794991923246) (lf 1130496974353940492) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1695879) (lf 12482723851) (lf 7010528444612839030810) (lf 1695879)) (node (lf 11879702699) (lf 105557411659816) (lf 11879702699) (lf 11879702699)) (node (lf 1513262256589733904) (lf 8043699252721969889338) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 206716307144792) (lf 1130514567479771162) (lf 206716307144792) (lf 206716307144792))) (node (node (lf 18143619768341) (lf 1144034161448697946) (lf 891820484265033796) (lf 18143619768341)) (node (lf 11585104751532957843482) (lf 1026915279751774252) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 104576584825608357357895706) (lf 8486529204579442917448) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260681) (lf 134702523875376) (lf 3260681) (lf 3260681))) (node (node (lf 10625612834976808763408) (lf 13690830888) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 9445602264933595480224) (lf 123151745204276) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 61029808365607) (lf 9371972930014716657754) (lf 61029808365607) (lf 61029808365607)) (node (lf 3359031) (lf 7010438362724686807048) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 286739) (lf 3227973) (lf 747672310840082440) (lf 286739)) (node (lf 2886000675) (lf 11543593004) (lf 2886000675) (lf 2886000675)) (node (lf 1613893) (lf 981894675969933364) (lf 1613893) (lf 1613893)) (node (lf 16711999717) (lf 1144050653250650218) (lf 16711999717) (lf 16711999717))) (node (node (lf 221195) (lf 3359091) (lf 828752501322055700) (lf 221195)) (node (lf 783720904639398026) (lf 136353133035596) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 120410416455883) (lf 1144024264971190326) (lf 120410416455883) (lf 120410416455883)) (node (lf 811059) (lf 1103478675661520916) (lf 811059) (lf 811059))) (node (node (lf 11879456905) (lf 15435874315) (lf 7453232293481722200100) (lf 11879456905)) (node (lf 11215908654132681342992) (lf 1116994970222805032) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972369429) (lf 7822320312737077985344) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007229) (lf 1130534359092019232) (lf 2007229) (lf 2007229))) (node (node (lf 101715631349897) (lf 126454038577176) (lf 101715631349897) (lf 101715631349897)) (node (lf 35738356244535) (lf 7822284272944942678060) (lf 35738356244535) (lf 35738356244535)) (node (lf 105785658228184424664121374) (lf 9371927886321861476428) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3277079) (lf 138004682702958) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1335443) (lf 3260753) (lf 891787498916200456) (lf 1335443)) (node (lf 29139809902597) (lf 12482723894) (lf 29139809902597) (lf 29139809902597)) (node (lf 125908377215173) (lf 1026937269984591924) (lf 125908377215173) (lf 125908377215173)) (node (lf 61030076604459) (lf 1130488177992351752) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 3416479) (lf 792714904183635988) (lf 112711552835717)) (node (lf 97318390292645) (lf 126458870415456) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 1008926169741606966) (lf 112713566560397) (lf 112713566560397)) (node (lf 1859763) (lf 1103472078725873686) (lf 1859763) (lf 1859763))) (node (node (lf 14161207443) (lf 126450682626059) (lf 882795693226885156) (lf 14161207443)) (node (lf 12550824099) (lf 981901273039798312) (lf 12550824099) (lf 12550824099)) (node (lf 14094483606) (lf 9371927879724791709760) (lf 14094483606) (lf 14094483606)) (node (lf 1148555360443678910) (lf 137999715909668) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 120409073868947) (lf 1008889885857579032) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 9371864818334892130348) (lf 140200551866543) (lf 140200551866543)) (node (lf 17181712544) (lf 8265123246295321624660) (lf 17181712544) (lf 17181712544)) (node (lf 3227941) (lf 134703462678598) (lf 3227941) (lf 3227941)))) (node (node (node (lf 10000343173) (lf 3162463) (lf 6051207673089068548108) (lf 10000343173)) (node (lf 56628003282983) (lf 119859250413626) (lf 56628003282983) (lf 56628003282983)) (node (lf 12027736546106338197510) (lf 125351439925300) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1941709) (lf 137997836861448) (lf 1941709) (lf 1941709))) (node (node (lf 647199) (lf 327691) (lf 7231916392896497319958) (lf 647199)) (node (lf 8707709976289488437388) (lf 837764092583575592) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 1144050653250650166) (lf 7449731143) (lf 7449731143)) (node (lf 8523800631) (lf 1103473178505953306) (lf 8523800631) (lf 8523800631))) (node (node (lf 116558232961156) (lf 1008908577555300359) (lf 7305793449980110340134) (lf 116558232961156)) (node (lf 136902151184537) (lf 1117018059967332392) (lf 136902151184537) (lf 136902151184537)) (node (lf 1794139) (lf 954873079279550536) (lf 1794139) (lf 1794139)) (node (lf 3285391) (lf 1130534359494672422) (lf 3285391) (lf 3285391))) (node (node (lf 6375858207) (lf 9150539907251877609496) (lf 6375858207) (lf 6375858207)) (node (lf 106115691389089) (lf 1008900881645305900) (lf 106115691389089) (lf 106115691389089)) (node (lf 55531981545509) (lf 9150621005030519259220) (lf 55531981545509) (lf 55531981545509)) (node (lf 3522861) (lf 6124985639985762959368) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1630343) (lf 3457383) (lf 909828289194442764) (lf 1630343)) (node (lf 26940786647049) (lf 139650862661696) (lf 26940786647049) (lf 26940786647049)) (node (lf 13490512069) (lf 954868679756480566) (lf 13490512069) (lf 13490512069)) (node (lf 16040911055) (lf 1103489670241091596) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842271574581133446) (lf 13690830859) (lf 6493992592248802672672) (lf 7600842271574581133446)) (node (lf 11745452199) (lf 119852807651368) (lf 11745452199) (lf 11745452199)) (node (lf 5704933443) (lf 8265123232001670463546) (lf 5704933443) (lf 5704933443)) (node (lf 1007723) (lf 1130493677161185312) (lf 1007723) (lf 1007723))) (node (node (lf 48930482233367) (lf 1117019160754192486) (lf 48930482233367) (lf 48930482233367)) (node (lf 105016045559963) (lf 1144008871808237612) (lf 105016045559963) (lf 105016045559963)) (node (lf 137453652033690) (lf 9371981927318366765128) (lf 137453652033690) (lf 137453652033690)) (node (lf 3195149) (lf 1130514568956166192) (lf 3195149) (lf 3195149))) (node (node (lf 106113677910169) (lf 15301640232) (lf 106113677910169) (lf 106113677910169)) (node (lf 4765294659) (lf 136347495350324) (lf 4765294659) (lf 4765294659)) (node (lf 13208400242012121219110) (lf 1144034160576118874) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3522871) (lf 6493974564656153624584) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 7305703361494888349704) (lf 1106053)) (node (lf 15235063971) (lf 12482723892) (lf 15235063971) (lf 15235063971)) (node (lf 55530505183301) (lf 109958276907060) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711999689) (lf 138000521404464) (lf 16711999689) (lf 16711999689))) (node (node (lf 1269899) (lf 3252619) (lf 738671709057744916) (lf 1269899)) (node (lf 1417261) (lf 125358553464916) (lf 1417261) (lf 1417261)) (node (lf 981897982156300426) (lf 1026932871938015286) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056437) (lf 1130507970007253012) (lf 2056437) (lf 2056437))) (node (node (lf 1543675923) (lf 16644104312) (lf 7010528450110397169700) (lf 1543675923)) (node (lf 12953460911) (lf 1144019866924613672) (lf 12953460911) (lf 12953460911)) (node (lf 51132995510293) (lf 8265060184905422045248) (lf 51132995510293) (lf 51132995510293)) (node (lf 69826975227999) (lf 1130500274499485732) (lf 69826975227999) (lf 69826975227999))) (node (node (lf 828746454143238280) (lf 774702701744554008) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823216705583) (lf 8043681230626878980140) (lf 69823216705583) (lf 69823216705583)) (node (lf 53332690051161) (lf 9150593979034708475980) (lf 53332690051161) (lf 53332690051161)) (node (lf 3162395) (lf 138001460691006) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1089541) (lf 3391829) (lf 6051198665889813790732) (lf 1089541)) (node (lf 88253503491431971867082756) (lf 14227767350) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125907840311429) (lf 1144030862041055284) (lf 125907840311429) (lf 125907840311429)) (node (lf 109412288176133265261412394) (lf 1130494775062216712) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 918828891648401546) (lf 3539325) (lf 882786896731209748) (lf 918828891648401546)) (node (lf 95119232770189) (lf 126459138850916) (lf 95119232770189) (lf 95119232770189)) (node (lf 129756131049612) (lf 1026943867054456886) (lf 129756131049612) (lf 129756131049612)) (node (lf 991349) (lf 134702523662358) (lf 991349) (lf 991349))) (node (node (lf 1220629) (lf 116557292929076) (lf 828759099599880230) (lf 1220629)) (node (lf 1387172460461703204) (lf 116555346772008) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 135254024700054) (lf 8486529200181396406336) (lf 135254024700054) (lf 135254024700054)) (node (lf 17249067201) (lf 1130500274633703462) (lf 17249067201) (lf 17249067201))) (node (node (lf 981886983751221386) (lf 83569997692952) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1144019871287689374) (lf 8486457131592242069548) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7181475939) (lf 9150566961834990714964) (lf 7181475939) (lf 7181475939)) (node (lf 3309863) (lf 1130534361910591562) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3342687) (lf 6272586616372495335436) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 12483117114) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8486430125394151096454) (lf 1144040757645852724) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906480301) (lf 1130485979237498892) (lf 15906480301) (lf 15906480301))) (node (node (lf 1302673) (lf 11543863340) (lf 855766398478565398) (lf 1302673)) (node (lf 4228259887) (lf 981879282806915112) (lf 4228259887) (lf 4228259887)) (node (lf 16040714439) (lf 8486367067296275890234) (lf 16040714439) (lf 16040714439)) (node (lf 2040055) (lf 1130500273828397082) (lf 2040055) (lf 2040055))) (node (node (lf 10256524826167014998022) (lf 1008916274136809479) (lf 8781505959779352690736) (lf 10256524826167014998022)) (node (lf 136352328261784) (lf 94561624293420) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398278171) (lf 981894677043822664) (lf 51133398278171) (lf 51133398278171)) (node (lf 3416479) (lf 1130507971483648042) (lf 3416479) (lf 3416479))) (node (node (lf 10671579287) (lf 9150593950447406153752) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 9150611975841031946284) (lf 106115557171361) (lf 106115557171361)) (node (lf 13134568224772871192612) (lf 9372062998708729348180) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3260721) (lf 7453151213295266594824) (lf 3260721) (lf 3260721)))) (node (node (node (lf 79790579942186610048679940) (lf 3441003) (lf 6493929535256949604372) (lf 79790579942186610048679940)) (node (lf 1333091880732491784) (lf 123158724870216) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 110514207752328) (lf 1035933474257109046) (lf 110514207752328) (lf 110514207752328)) (node (lf 1144045712428351662) (lf 1130514566540247052) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 3288473613) (lf 14228217940) (lf 7231916398394055458848) (lf 3288473613)) (node (lf 16040452263) (lf 136347495333928) (lf 16040452263) (lf 16040452263)) (node (lf 12470404363979179180050) (lf 9150566947541339553850) (lf 12470404363979179180050) (lf 12470404363979179180050)) (node (lf 2056411) (lf 1103478676466827296) (lf 2056411) (lf 2056411))) (node (node (lf 48929945329673) (lf 10200875032) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015911211163) (lf 981879282806997036) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241869909) (lf 8043735291414593568844) (lf 6241869909) (lf 6241869909)) (node (lf 3162383) (lf 134702926594110) (lf 3162383) (lf 3162383))) (node (node (lf 123705863905425) (lf 17046683688) (lf 123705863905425) (lf 123705863905425)) (node (lf 5570617411) (lf 102261695397940) (lf 5570617411) (lf 5570617411)) (node (lf 15504007367) (lf 9150612004428334268512) (lf 15504007367) (lf 15504007367)) (node (lf 3473723) (lf 6272631650169745866760) (lf 3473723) (lf 3473723)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 7305649318299359805448) (lf 155653)) (node (lf 1008911880453079192) (lf 109962706092076) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 14161584323) (lf 1026926274868150324) (lf 14161584323) (lf 14161584323)) (node (lf 16577781959) (lf 1144037459111002208) (lf 16577781959) (lf 16577781959))) (node (node (lf 684626317392527492) (lf 3211631) (lf 6125039689778361270292) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 139651399532616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 58829979639883) (lf 954873077803057206) (lf 58829979639883) (lf 58829979639883)) (node (lf 1007735) (lf 1103464382010146836) (lf 1007735) (lf 1007735))) (node (node (lf 3288604689) (lf 15033491552) (lf 101165807894560) (lf 3288604689)) (node (lf 35737416622121) (lf 125351036895272) (lf 35737416622121) (lf 35737416622121)) (node (lf 1794259) (lf 9150611983537613340730) (lf 1794259) (lf 1794259)) (node (lf 2105595) (lf 1130507970812559392) (lf 2105595) (lf 2105595))) (node (node (lf 101715094462613) (lf 105563317338136) (lf 101715094462613) (lf 101715094462613)) (node (lf 9224218816401005428890) (lf 7084387488397454164012) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 53332690034767) (lf 9150539935839179931724) (lf 53332690034767) (lf 53332690034767)) (node (lf 3326223) (lf 138002266783818) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1138823) (lf 3195211) (lf 101164197281800) (lf 1138823)) (node (lf 15235113123) (lf 14630469684) (lf 15235113123) (lf 15235113123)) (node (lf 97926681079912863791333380) (lf 1008918473160097844) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030211084387) (lf 16845283422) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 42334217707533) (lf 3473785) (lf 7231871355800711905300) (lf 42334217707533)) (node (lf 26941055082509) (lf 123159932829786) (lf 26941055082509) (lf 26941055082509)) (node (lf 6241755211) (lf 981901273039798326) (lf 6241755211) (lf 6241755211)) (node (lf 2023651) (lf 134700107235348) (lf 2023651) (lf 2023651))) (node (node (lf 5570256915) (lf 17046790270) (lf 7305703376888051138596) (lf 5570256915)) (node (lf 864788446912544912) (lf 1026930672914726952) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 134154714497220) (lf 8412670166292385923136) (lf 134154714497220) (lf 134154714497220)) (node (lf 14093884496544902529086) (lf 1103489671851704356) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 50031738707987) (lf 774702702281457688) (lf 50031738707987) (lf 50031738707987)) (node (lf 96114251527134608588390430) (lf 7822338316140471222316) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 6510321753) (lf 9371972922318135263308) (lf 6510321753) (lf 6510321753)) (node (lf 3326235) (lf 1103492972534120516) (lf 3326235) (lf 3326235)))) (node (node (node (lf 1409392645) (lf 3277145) (lf 7010429357724455305228) (lf 1409392645)) (node (lf 125355869642914) (lf 868406) (lf 125355869642914) (lf 125355869642914)) (node (lf 8412670170696942895236) (lf 1117012562409111604) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742797) (lf 138001058430984) (lf 7315742797) (lf 7315742797))) (node (node (lf 647185) (lf 3473791) (lf 828750302432985110) (lf 647185)) (node (lf 103915460010125) (lf 136354877866086) (lf 103915460010125) (lf 103915460010125)) (node (lf 647239) (lf 1035953265466703926) (lf 647239) (lf 647239)) (node (lf 2007269) (lf 134700241453078) (lf 2007269) (lf 2007269))) (node (node (lf 10182981059645284720658) (lf 102258474139655) (lf 882806693175001126) (lf 10182981059645284720658)) (node (lf 34638307581975) (lf 1117012562409111592) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972287513) (lf 1116998268758081600) (lf 48933972287513) (lf 48933972287513)) (node (lf 2105537) (lf 1103489671985922086) (lf 2105537) (lf 2105537))) (node (node (lf 4228128799) (lf 900803495471939608) (lf 4228128799) (lf 4228128799)) (node (lf 35738356162593) (lf 8412697176895033917484) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 9150593983432754987092) (lf 15369789635) (lf 15369789635)) (node (lf 3195179) (lf 5460866824533992112136) (lf 3195179) (lf 3195179)))) (node (node (node (lf 73735) (lf 3424613) (lf 738667311011233804) (lf 73735)) (node (lf 1035923583015338118) (lf 116561118134336) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5973286983) (lf 981886979388424246) (lf 5973286983) (lf 5973286983)) (node (lf 69826438324271) (lf 1130493675819008012) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1695883) (lf 442379) (lf 6272640667264605274138) (lf 1695883)) (node (lf 4228243495) (lf 1144008871808172072) (lf 4228243495) (lf 4228243495)) (node (lf 6510157841) (lf 8265042167208377647162) (lf 6510157841) (lf 6510157841)) (node (lf 1693419988264583256) (lf 1130511268944838682) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 10671562903) (lf 116557293109332) (lf 130854232637528) (lf 10671562903)) (node (lf 32439015923739) (lf 954857684640104492) (lf 32439015923739) (lf 32439015923739)) (node (lf 50033349713947) (lf 1008916274808094792) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178761) (lf 138000118513706) (lf 3178761) (lf 3178761))) (node (node (lf 53330676293663) (lf 12482723880) (lf 53330676293663) (lf 53330676293663)) (node (lf 7121298999747529801888) (lf 9372062976718496792620) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15369543845) (lf 9371954915616207143002) (lf 15369543845) (lf 15369543845)) (node (lf 3473717) (lf 6124994647185017716744) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 155659) (lf 3547567) (lf 7231871349203642138632) (lf 155659)) (node (lf 2617548835) (lf 123156845821996) (lf 2617548835) (lf 2617548835)) (node (lf 15235342531) (lf 1144019866924613684) (lf 15235342531) (lf 15235342531)) (node (lf 135805189808295) (lf 1117018059967381604) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 900803498022609030) (lf 3309935) (lf 6125057704176870785044) (lf 900803498022609030)) (node (lf 102816082665643) (lf 125358016593996) (lf 102816082665643) (lf 102816082665643)) (node (lf 99740291233317385855918090) (lf 1035937872303685686) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1007715) (lf 1103472078591655956) (lf 1007715) (lf 1007715))) (node (node (lf 10805715085) (lf 15301927012) (lf 828753601907441700) (lf 10805715085)) (node (lf 91880723694654925561987088) (lf 1008908577555300392) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698569875) (lf 1116994970223198266) (lf 14698569875) (lf 14698569875)) (node (lf 2105581) (lf 134700912541728) (lf 2105581) (lf 2105581))) (node (node (lf 88520954912905) (lf 119856968712216) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953559213) (lf 8412553061706957799468) (lf 12953559213) (lf 12953559213)) (node (lf 69825364451407) (lf 8486484170782192386124) (lf 69825364451407) (lf 69825364451407)) (node (lf 3162391) (lf 16443179102) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204363) (lf 3178833) (lf 855758701897170952) (lf 1204363)) (node (lf 55528894275619) (lf 868404) (lf 55528894275619) (lf 55528894275619)) (node (lf 117111747322053) (lf 1144026463994478644) (lf 117111747322053) (lf 117111747322053)) (node (lf 59930564976683) (lf 1130484879457419272) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 81000834017446539126980612) (lf 3219847) (lf 747678908312502292) (lf 81000834017446539126980612)) (node (lf 11068532859376786292772) (lf 136354072559706) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 5167947789) (lf 116555346772022) (lf 5167947789) (lf 5167947789)) (node (lf 2056403) (lf 1130488178931875862) (lf 2056403) (lf 2056403))) (node (node (lf 14161191059) (lf 116553870016523) (lf 101166076330020) (lf 14161191059)) (node (lf 3557187619) (lf 1026932871938015272) (lf 3557187619) (lf 3557187619)) (node (lf 14161600663) (lf 8265123235300205346880) (lf 14161600663) (lf 14161600663)) (node (lf 9445881521099734106302) (lf 1130514568150859812) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 85232590957989897410068490) (lf 8486276976612030644248) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 140200686117051) (lf 8486421102795223040044) (lf 140200686117051) (lf 140200686117051)) (node (lf 2097377) (lf 1117004865827848268) (lf 2097377) (lf 2097377)) (node (lf 3277089) (lf 1103512763743715396) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630683653) (lf 3440987) (lf 666609716570521612) (lf 4630683653)) (node (lf 125355869642884) (lf 109963645616186) (lf 125355869642884) (lf 125355869642884)) (node (lf 12027628456416746422278) (lf 1117015860944044084) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 7315497005) (lf 1130514566271811592) (lf 7315497005) (lf 7315497005))) (node (node (lf 385031) (lf 125353386082315) (lf 828753600967917590) (lf 385031)) (node (lf 8707655931444491223180) (lf 139654620758136) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 1144040757645852726) (lf 6375989323) (lf 6375989323)) (node (lf 8121147495) (lf 1130491477735243802) (lf 8121147495) (lf 8121147495))) (node (node (lf 954846693886673028) (lf 125351036895243) (lf 101166210596902) (lf 954846693886673028)) (node (lf 11437512784544503578646) (lf 123152416636968) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 8043699260418551283784) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227907) (lf 134701315194918) (lf 3227907) (lf 3227907))) (node (node (lf 6375596059) (lf 8412670144302153367576) (lf 6375596059) (lf 6375596059)) (node (lf 106115691421881) (lf 9371927868729675431980) (lf 106115691421881) (lf 106115691421881)) (node (lf 1035953273856082082) (lf 9150611997831264501844) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3326251) (lf 5534689829625983565832) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122439) (lf 3359079) (lf 792710506137124876) (lf 1122439)) (node (lf 26940786663461) (lf 126456722931776) (lf 26940786663461) (lf 26940786663461)) (node (lf 4899512329) (lf 102261695397942) (lf 4899512329) (lf 4899512329)) (node (lf 13503584176538449985582) (lf 1130500272888872972) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 1433759) (lf 12483387450) (lf 7453250302382673575962) (lf 1433759)) (node (lf 11879702695) (lf 109955995041832) (lf 11879702695) (lf 11879702695)) (node (lf 1513262256589701136) (lf 8412634134196832010298) (lf 1513262256589701136) (lf 1513262256589701136)) (node (lf 1153058410315284664) (lf 137999044821018) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 13745439023113) (lf 1026943869403299936) (lf 107758448476228) (lf 13745439023113)) (node (lf 11585104749883086422042) (lf 1035922479140732972) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 104576584816600607743361050) (lf 1026930673317609544) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293449) (lf 138001058758704) (lf 3293449) (lf 3293449))) (node (node (lf 10625756950164884619280) (lf 14227767336) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 9445602264933327044768) (lf 125351036895284) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 65428391780391) (lf 9150621008329054142554) (lf 65428391780391) (lf 65428391780391)) (node (lf 3408183) (lf 675614716802023432) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548883) (lf 3342661) (lf 6494019600652427411464) (lf 548883)) (node (lf 11208532131) (lf 136350985551916) (lf 11208532131) (lf 11208532131)) (node (lf 46734143692867) (lf 1008916274136809524) (lf 46734143692867) (lf 46734143692867)) (node (lf 15504023753) (lf 137999045009434) (lf 15504023753) (lf 15504023753))) (node (node (lf 352267) (lf 3391859) (lf 7010501419716539875348) (lf 352267)) (node (lf 837765199746654346) (lf 139651667968076) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 120410282221763) (lf 954875276826345526) (lf 120410282221763) (lf 120410282221763)) (node (lf 679987) (lf 134702523645972) (lf 679987) (lf 679987))) (node (node (lf 11879587985) (lf 1106026) (lf 747687704002871332) (lf 11879587985)) (node (lf 11215908654132681310224) (lf 1026926274868150312) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995625029) (lf 8265042170506912530496) (lf 51132995625029) (lf 51132995625029)) (node (lf 1941693) (lf 1103473179177041956) (lf 1941693) (lf 1941693))) (node (node (lf 6789122479188201341064) (lf 10201415704) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823350956091) (lf 8043645201829859950636) (lf 69823350956091) (lf 69823350956091)) (node (lf 12913288357932668928030) (lf 8412724216084984234060) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3293463) (lf 1130511271360757822) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1597587) (lf 3342673) (lf 5534689831825006821388) (lf 1597587)) (node (lf 55528894308389) (lf 12885426230) (lf 55528894308389) (lf 55528894308389)) (node (lf 117111478853765) (lf 1035944469373550644) (lf 117111478853765) (lf 117111478853765)) (node (lf 58830516477995) (lf 1103469878763061256) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 774698310208405636) (lf 3441021) (lf 101165002588180) (lf 774698310208405636)) (node (lf 103915728511147) (lf 15033253984) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886822541) (lf 1035947767908483126) (lf 130305886822541) (lf 130305886822541)) (node (lf 1728691) (lf 1130493676490096662) (lf 1728691) (lf 1728691))) (node (node (lf 12013756563) (lf 126453166161960) (lf 891802892078989348) (lf 12013756563)) (node (lf 12550824083) (lf 1008922871206674472) (lf 12550824083) (lf 12550824083)) (node (lf 16510501014) (lf 8412724209487914467392) (lf 16510501014) (lf 16510501014)) (node (lf 17249067257) (lf 1103512761596231716) (lf 17249067257) (lf 17249067257))) (node (node (lf 837756402512576650) (lf 1026904284635496472) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140200551866527) (lf 8043735273822407524396) (lf 140200551866527) (lf 140200551866527)) (node (lf 17181712544) (lf 8412697198885266473044) (lf 17181712544) (lf 17181712544)) (node (lf 3162407) (lf 138001997611078) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074084997) (lf 3244383) (lf 6272568601973985820684) (lf 11074084997)) (node (lf 56628540153895) (lf 123157785346106) (lf 56628540153895) (lf 56628540153895)) (node (lf 13893181639) (lf 1117018059967332404) (lf 13893181639) (lf 13893181639)) (node (lf 1941677) (lf 1130534357481406472) (lf 1941677) (lf 1941677))) (node (node (lf 81605370723245044590002182) (lf 1138728) (lf 7305703369191469744150) (lf 81605370723245044590002182)) (node (lf 1433647) (lf 864785690750451752) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 7822284280641524072506) (lf 7449862223) (lf 7449862223)) (node (lf 7986798647) (lf 1130494776270176282) (lf 7986798647) (lf 7986798647))) (node (node (lf 116558434312324) (lf 102261695397895) (lf 882796792335859750) (lf 116558434312324)) (node (lf 12886417560) (lf 1144039658134208552) (lf 12886417560) (lf 12886417560)) (node (lf 52233044189259) (lf 9150539933640156676168) (lf 52233044189259) (lf 52233044189259)) (node (lf 3293443) (lf 1130500274902138922) (lf 3293443) (lf 3293443))) (node (node (lf 10805829787) (lf 9371900836136794882072) (lf 10805829787) (lf 10805829787)) (node (lf 141300197744825) (lf 9150593961442522431532) (lf 141300197744825) (lf 141300197744825)) (node (lf 59930162274341) (lf 9371981933915436531796) (lf 59930162274341) (lf 59930162274341)) (node (lf 3178801) (lf 6493920521460625080328) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122313) (lf 3539303) (lf 5903633724897170210836) (lf 1122313)) (node (lf 1333091880732508196) (lf 112163608428616) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 110514274869385) (lf 981890277923356726) (lf 110514274869385) (lf 110514274869385)) (node (lf 17114718415) (lf 1103490769752735756) (lf 17114718415) (lf 17114718415))) (node (node (lf 1187857) (lf 13691347020) (lf 828752502127362080) (lf 1187857)) (node (lf 12819226795) (lf 123151745187880) (lf 12819226795) (lf 12819226795)) (node (lf 5704933395) (lf 8412697184591615311930) (lf 5704933395) (lf 5704933395)) (node (lf 1007707) (lf 1103473178908606496) (lf 1007707) (lf 1007707))) (node (node (lf 48929945346057) (lf 1144040757645852683) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916399648923) (lf 900814488306368556) (lf 103916399648923) (lf 103916399648923)) (node (lf 137453651968154) (lf 1117002666804592712) (lf 137453651968154) (lf 137453651968154)) (node (lf 3244301) (lf 134701986332720) (lf 3244301) (lf 3244301))) (node (node (lf 123705863954585) (lf 15435874344) (lf 123705863954585) (lf 123705863954585)) (node (lf 5033730115) (lf 139646432886836) (lf 5033730115) (lf 5033730115)) (node (lf 13208400238163494748198) (lf 9372063002007264231514) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3359035) (lf 828750301493461000) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 792708307113869320) (lf 1138821)) (node (lf 11476983971) (lf 12885426228) (lf 11476983971) (lf 11476983971)) (node (lf 55531042054213) (lf 1117002666804314164) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040037) (lf 138001460928574) (lf 2040037) (lf 2040037))) (node (node (lf 1400971) (lf 3375481) (lf 8781388850795878055956) (lf 1400971)) (node (lf 26941055131685) (lf 126458065109076) (lf 26941055131685) (lf 26941055131685)) (node (lf 981896882577490058) (lf 1035940071326974006) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2007267) (lf 882786899080019988) (lf 2007267) (lf 2007267))) (node (node (lf 1812111379) (lf 16643981323) (lf 7453250307880231714852) (lf 1812111379)) (node (lf 106114751766673) (lf 918844280247222312) (lf 106114751766673) (lf 106114751766673)) (node (lf 102762974726248130400632900) (lf 8412634137495366893632) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 69826975227967) (lf 134702523777060) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 828750302635278472) (lf 83566373699608) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 69823216672815) (lf 8265042159511796252716) (lf 69823216672815) (lf 69823216672815)) (node (lf 53332690051105) (lf 9371954907919625748556) (lf 53332690051105) (lf 53332690051105)) (node (lf 3195163) (lf 138001460740158) (lf 3195163) (lf 3195163)))) (node (node (node (lf 872488965) (lf 3473749) (lf 6124985642184786214924) (lf 872488965)) (node (lf 88255274378863047984037892) (lf 14630469686) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 1008926169741606964) (lf 125908377182341) (lf 125908377182341)) (node (lf 109412288167125515646877738) (lf 1130496974085505032) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 918828891447050372) (lf 3359103) (lf 81370169409556) (lf 918828891447050372)) (node (lf 103915460059277) (lf 15301689444) (lf 103915460059277) (lf 103915460059277)) (node (lf 1062962225558880396) (lf 1035951066443415606) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 958565) (lf 138001058545686) (lf 958565) (lf 958565))) (node (node (lf 46732801122323) (lf 123154362794036) (lf 7305703377987562766374) (lf 46732801122323)) (node (lf 1387172460461703188) (lf 1144030862041055272) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 53332287332425) (lf 1026926275271098432) (lf 53332287332425) (lf 53332287332425)) (node (lf 2105593) (lf 134702523793446) (lf 2105593) (lf 2105593))) (node (node (lf 8043618172539877081226) (lf 7527109335172172431384) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9371810785588751483038) (lf 954857686116761644) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 7181492323) (lf 9371927890719907987540) (lf 7181492323) (lf 7181492323)) (node (lf 3408169) (lf 16442441816) (lf 3408169) (lf 3408169)))) (node (node (node (lf 13221601413) (lf 3490145) (lf 6493974566855176880140) (lf 13221601413)) (node (lf 88859811084653856798556166) (lf 136351925076026) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1646665) (lf 136347495776308) (lf 1646665) (lf 1646665)) (node (lf 1957999) (lf 1130488178260787212) (lf 1957999) (lf 1957999))) (node (node (lf 1433745) (lf 1105972) (lf 8781505945485701529622) (lf 1433745)) (node (lf 7449485359) (lf 1008900880973791272) (lf 7449485359) (lf 7449485359)) (node (lf 130855776895174) (lf 864793390150582330) (lf 130855776895174) (lf 130855776895174)) (node (lf 17114783975) (lf 134702523695130) (lf 17114783975) (lf 17114783975))) (node (node (lf 10256632912558071889926) (lf 1008916274136809483) (lf 909831590682116158) (lf 10256632912558071889926)) (node (lf 136352328261784) (lf 837764092583641132) (lf 136352328261784) (lf 136352328261784)) (node (lf 51133398212635) (lf 9150566955237920948296) (lf 51133398212635) (lf 51133398212635)) (node (lf 3449251) (lf 1103489672254357546) (lf 3449251) (lf 3449251))) (node (node (lf 12819095707) (lf 1143997876692402200) (lf 12819095707) (lf 12819095707)) (node (lf 106115557105825) (lf 9371972904725949218860) (lf 106115557105825) (lf 106115557105825)) (node (lf 13134604253569890156580) (lf 8412724223781565628506) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3309873) (lf 666607517547266056) (lf 3309873) (lf 3309873)))) (node (node (node (lf 79791760533807327459983364) (lf 3457387) (lf 7010438369321756573716) (lf 79791760533807327459983364)) (node (lf 1400875) (lf 125357748158536) (lf 1400875) (lf 1400875)) (node (lf 1663051) (lf 105560230330422) (lf 1663051) (lf 1663051)) (node (lf 1958065) (lf 134699570413580) (lf 1958065) (lf 1958065))) (node (node (lf 139277) (lf 14630469639) (lf 7305703374689027883040) (lf 139277)) (node (lf 16040583343) (lf 139646432870440) (lf 16040583343) (lf 16040583343)) (node (lf 1745107) (lf 9371927876426256826426) (lf 1745107) (lf 1745107)) (node (lf 2056379) (lf 1130500274231050272) (lf 2056379) (lf 2056379))) (node (node (lf 48930482233353) (lf 94568200896536) (lf 48930482233353) (lf 48930482233353)) (node (lf 102816351084699) (lf 1008900880973873196) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241869901) (lf 8265096220299510841420) (lf 6241869901) (lf 6241869901)) (node (lf 3211535) (lf 138001461477438) (lf 3211535) (lf 3211535))) (node (node (lf 123708011454617) (lf 11543150636) (lf 123708011454617) (lf 123708011454617)) (node (lf 5570650179) (lf 1116994970222805044) (lf 5570650179) (lf 5570650179)) (node (lf 15504007335) (lf 9371972933313251541088) (lf 15504007335) (lf 15504007335)) (node (lf 3522875) (lf 6493992579054663139336) (lf 3522875) (lf 3522875)))))) (node (node (node (node (node (lf 286725) (lf 3408193) (lf 738665111585325064) (lf 286725)) (node (lf 1008911880453079184) (lf 112161729380396) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15235326147) (lf 1035933474257109044) (lf 15235326147) (lf 15235326147)) (node (lf 15503777959) (lf 9372063005305799114848) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379382255801213173892) (lf 3244399) (lf 828750302298767380) (lf 7379382255801213173892)) (node (lf 90068884532267570048622602) (lf 116561923440716) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 58829979607107) (lf 981894675969933366) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 1130485979774369812) (lf 974947) (lf 974947))) (node (node (lf 270353) (lf 15033171979) (lf 882793493800976416) (lf 270353)) (node (lf 35737416605737) (lf 126450682740776) (lf 35737416605737) (lf 35737416605737)) (node (lf 1728707) (lf 9371972912422530613306) (lf 1728707) (lf 1728707)) (node (lf 2056429) (lf 1103489671583268896) (lf 2056429) (lf 2056429))) (node (node (lf 88520954929289) (lf 109961363914776) (lf 88520954929289) (lf 88520954929289)) (node (lf 9224227823600260169882) (lf 7379535393577343860780) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825498701915) (lf 9371900864724097204300) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195157) (lf 16443179096) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1204359) (lf 3342667) (lf 1071957875511640072) (lf 1204359)) (node (lf 8338730055520019054755) (lf 15033172020) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 117111478853827) (lf 1026932871938015284) (lf 117111478853827) (lf 117111478853827)) (node (lf 61030211084363) (lf 138004682154094) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 42334217674757) (lf 3506553) (lf 7305658332095684329492) (lf 42334217674757)) (node (lf 59926672416805) (lf 125358956118106) (lf 59926672416805) (lf 59926672416805)) (node (lf 7315497035) (lf 1008922871206674486) (lf 7315497035) (lf 7315497035)) (node (lf 2023635) (lf 137998642118676) (lf 2023635) (lf 2023635))) (node (node (lf 10134659219) (lf 9328558120) (lf 792723700276658212) (lf 10134659219)) (node (lf 1466419) (lf 1117002666804314152) (lf 1466419) (lf 1466419)) (node (lf 134154714497172) (lf 8486457142587358347328) (lf 134154714497172) (lf 134154714497172)) (node (lf 14093884496544902398014) (lf 1103490771363348516) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 10404224882845061103626) (lf 774702702415675416) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 96114251522628260181950494) (lf 8043699245025388494892) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 53332555800609) (lf 1035940071595622476) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178785) (lf 1130514570298343492) (lf 3178785) (lf 3178785)))) (node (node (node (lf 2483134469) (lf 3342681) (lf 7231790286609372577804) (lf 2483134469)) (node (lf 1026915284114751620) (lf 16643981366) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8412670172895966150788) (lf 1026943867054456884) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315742765) (lf 1130507969201946632) (lf 7315742765) (lf 7315742765))) (node (node (lf 253963) (lf 3506559) (lf 720658409657204758) (lf 253963)) (node (lf 130303739076749) (lf 139653412798566) (lf 130303739076749) (lf 130303739076749)) (node (lf 778319) (lf 1117018059967332406) (lf 778319) (lf 778319)) (node (lf 2007253) (lf 134700241502230) (lf 2007253) (lf 2007253))) (node (node (lf 117108257235091) (lf 102263909990454) (lf 891813892429758502) (lf 117108257235091)) (node (lf 65425170161703) (lf 1144034160575987752) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426865689) (lf 1144019866924957760) (lf 66526426865689) (lf 66526426865689)) (node (lf 17248821441) (lf 1130511269750145062) (lf 17248821441) (lf 17248821441))) (node (node (lf 6375612447) (lf 9150485864056349065240) (lf 6375612447) (lf 6375612447)) (node (lf 175926223028272) (lf 8486484153190006341676) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 9371954912317672259668) (lf 15369789603) (lf 15369789603)) (node (lf 3244331) (lf 6051162634893771505672) (lf 3244331) (lf 3244331)))) (node (node (node (lf 188423) (lf 3457381) (lf 828753600296828940) (lf 188423)) (node (lf 126455045701766) (lf 119859653066816) (lf 126455045701766) (lf 126455045701766)) (node (lf 4899528713) (lf 1008908577555300406) (lf 4899528713) (lf 4899528713)) (node (lf 69826438291535) (lf 1103473177566429196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302663) (lf 1138742) (lf 828753601236353050) (lf 1302663)) (node (lf 7449468967) (lf 3624304680) (lf 7449468967) (lf 7449468967)) (node (lf 12396644405983100600336) (lf 9150485882748046737466) (lf 12396644405983100600336) (lf 12396644405983100600336)) (node (lf 206716307161204) (lf 1103490770692259866) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 711652314142883974) (lf 1117012563684425818) (lf 7305793463174249873470) (lf 711652314142883974)) (node (lf 11585104751532957909034) (lf 981879282806980652) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 104576584825608357357961290) (lf 9150593976835685220424) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3211529) (lf 138000118562858) (lf 3211529) (lf 3211529))) (node (node (lf 53330676293657) (lf 12885426216) (lf 53330676293657) (lf 53330676293657)) (node (lf 9445602264933595545776) (lf 109955995058228) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9003074083391570215076) (lf 1026940568922259546) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3506485) (lf 6493929528659879837704) (lf 3506485) (lf 3506485))))) (node (node (node (node (lf 286731) (lf 3178821) (lf 7305658325498614562824) (lf 286731)) (node (lf 2885984291) (lf 125355869110316) (lf 2885984291) (lf 2885984291)) (node (lf 14161633475) (lf 918844280247222324) (lf 14161633475) (lf 14161633475)) (node (lf 9076870067985174806694) (lf 1144039658134257764) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1138699) (lf 3342703) (lf 6272631656766815633428) (lf 1138699)) (node (lf 102815948431523) (lf 126457528238156) (lf 102815948431523) (lf 102815948431523)) (node (lf 99740291233317385788735498) (lf 109958276907062) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1007667) (lf 1103473178103300116) (lf 1007667) (lf 1007667))) (node (node (lf 11879456909) (lf 15301640203) (lf 7231871364596804927524) (lf 11879456909)) (node (lf 11215908654132681343016) (lf 1026922976333217832) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1744981) (lf 1144016568390074426) (lf 1744981) (lf 1744981)) (node (lf 2105533) (lf 134700912590880) (lf 2105533) (lf 2105533))) (node (node (lf 101715631349909) (lf 123155503644696) (lf 101715631349909) (lf 101715631349909)) (node (lf 105565801365676) (lf 837764095804915756) (lf 105565801365676) (lf 105565801365676)) (node (lf 69825364451359) (lf 981896876067078220) (lf 69825364451359) (lf 69825364451359)) (node (lf 3211543) (lf 16845832286) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335435) (lf 3211601) (lf 7305793433487435923464) (lf 1335435)) (node (lf 29140078370853) (lf 16643981364) (lf 29140078370853) (lf 29140078370853)) (node (lf 125907840344261) (lf 981901273039798324) (lf 125907840344261) (lf 125907840344261)) (node (lf 61030076801099) (lf 1103464381204840456) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 9887797121270329483274) (lf 3375485) (lf 6494019607249497178132) (lf 9887797121270329483274)) (node (lf 11068532857727317475340) (lf 139652607492186) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 59928551661581) (lf 1117009263874179126) (lf 59928551661581) (lf 59928551661581)) (node (lf 2056371) (lf 1103469879702585366) (lf 2056371) (lf 2056371))) (node (node (lf 10403111059) (lf 125351036780551) (lf 1071957877390688292) (lf 10403111059)) (node (lf 3557187603) (lf 112157300195368) (lf 3557187603) (lf 3557187603)) (node (lf 16577519767) (lf 8486484164185122619456) (lf 16577519767) (lf 16577519767)) (node (lf 1153061709118619838) (lf 134701180977188) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 120407194820755) (lf 837753097467363352) (lf 120407194820755) (lf 120407194820755)) (node (lf 140200686117039) (lf 918828889097732140) (lf 140200686117039) (lf 140200686117039)) (node (lf 1843360) (lf 1144026463994724428) (lf 1843360) (lf 1843360)) (node (lf 3326241) (lf 1130534361507938372) (lf 3326241) (lf 3326241)))) (node (node (node (lf 4630814725) (lf 3473755) (lf 666609716973174796) (lf 4630814725)) (node (lf 30239321546787) (lf 112162668904506) (lf 30239321546787) (lf 30239321546787)) (node (lf 98531217785703672605851654) (lf 1144037459110920244) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13429720636300764741676) (lf 134699301928968) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 647175) (lf 9060565003) (lf 747680007421476886) (lf 647175)) (node (lf 8707709976289488486540) (lf 94561490010152) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 136347495776310) (lf 7449731147) (lf 7449731147)) (node (lf 8121147447) (lf 1103472078994309146) (lf 8121147447) (lf 8121147447))) (node (node (lf 116558434312338) (lf 864793387331960843) (lf 1071957877524906022) (lf 116558434312338)) (node (lf 11437512780695877238806) (lf 1117015860944044072) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526426767385) (lf 8265096218100487585864) (lf 66526426767385) (lf 66526426767385)) (node (lf 3252619) (lf 134701315244070) (lf 3252619) (lf 3252619))) (node (node (lf 4228112407) (lf 8486457120597125791768) (lf 4228112407) (lf 4228112407)) (node (lf 106115691421857) (lf 8412724198492798189612) (lf 106115691421857) (lf 106115691421857)) (node (lf 1876069) (lf 9371972926716181774420) (lf 1876069) (lf 1876069)) (node (lf 3440941) (lf 5903624711100845686792) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1237127) (lf 3408231) (lf 855785093665898508) (lf 1237127)) (node (lf 22542605918217) (lf 12885770304) (lf 22542605918217) (lf 22542605918217)) (node (lf 48933166948361) (lf 1116994970222805046) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584176538181550126) (lf 134702523580428) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 1695903) (lf 12885426187) (lf 6125057710773940551712) (lf 1695903)) (node (lf 12819243183) (lf 112155286732840) (lf 12819243183) (lf 12819243183)) (node (lf 1728595) (lf 918836585679126586) (lf 1728595) (lf 1728595)) (node (lf 2056315) (lf 1130534358689366042) (lf 2056315) (lf 2056315))) (node (node (lf 48929945346069) (lf 123154362876000) (lf 1071964470836445252) (lf 48929945346069)) (node (lf 105016045559987) (lf 94565113954348) (lf 105016045559987) (lf 105016045559987)) (node (lf 120410684874907) (lf 9150611991234194735176) (lf 120410684874907) (lf 120410684874907)) (node (lf 3326217) (lf 1130507971886301232) (lf 3326217) (lf 3326217))) (node (node (lf 10625756967207516225552) (lf 14630469672) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 9445602263833815416992) (lf 126450682740788) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808136231) (lf 9371981937213971415130) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424567) (lf 6051252706886319079432) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 548899) (lf 3162439) (lf 828759097586614280) (lf 548899)) (node (lf 11476967587) (lf 139649520484396) (lf 11476967587) (lf 11476967587)) (node (lf 55530236715075) (lf 1026930672914726964) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040039) (lf 137999716098084) (lf 2040039) (lf 2040039))) (node (node (lf 614411) (lf 3424627) (lf 7305649324896429572116) (lf 614411)) (node (lf 837764100167843978) (lf 119860995244116) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8043708269824413548682) (lf 981896874993221686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 111830139851395718072385586) (lf 138001058529300) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 792721505079361672) (lf 868363) (lf 6494019616045590200356) (lf 792721505079361672)) (node (lf 106114751783085) (lf 105560230330408) (lf 106114751783085) (lf 106114751783085)) (node (lf 51132995624981) (lf 9150485886046581620800) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058959936815292) (lf 1103475378200330276) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 720660063086346376) (lf 136349643374616) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 69823350956087) (lf 8412580083304722071596) (lf 69823350956087) (lf 69823350956087)) (node (lf 12913288357382577569822) (lf 8486511192379956658252) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3326231) (lf 1130512370872401982) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597603) (lf 3277139) (lf 5682263784414951669772) (lf 1597603)) (node (lf 55528894341157) (lf 13422362678) (lf 55528894341157) (lf 55528894341157)) (node (lf 125908377247941) (lf 116555346772020) (lf 125908377247941) (lf 125908377247941)) (node (lf 109412288176133265261609034) (lf 1130491476527284232) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 918813498284261508) (lf 3473789) (lf 101165002637332) (lf 918813498284261508)) (node (lf 97318390292621) (lf 136354475212896) (lf 97318390292621) (lf 97318390292621)) (node (lf 129756131049668) (lf 1117012562409111606) (lf 129756131049668) (lf 129756131049668)) (node (lf 9224480056518695862450) (lf 1130496975025029142) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161240211) (lf 9329000488) (lf 828755801064947750) (lf 14161240211)) (node (lf 102266595197074) (lf 1026937269984591912) (lf 102266595197074) (lf 102266595197074)) (node (lf 135254024700054) (lf 9150593972437638709312) (lf 135254024700054) (lf 135254024700054)) (node (lf 2105599) (lf 1130534359360454692) (lf 2105599) (lf 2105599))) (node (node (lf 981871590588432522) (lf 1116976278525083672) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 864796144299262110) (lf 8265096202707324796972) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 8486484175180238897236) (lf 1859683) (lf 1859683)) (node (lf 3227943) (lf 1130534361642156102) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3277151) (lf 6493929530858903093260) (lf 13221568645)) (node (lf 56628540137507) (lf 125356808634426) (lf 56628540137507) (lf 56628540137507)) (node (lf 15503794375) (lf 1144039658134208564) (lf 15503794375) (lf 15503794375)) (node (lf 15906676941) (lf 1103463281961631756) (lf 15906676941) (lf 15906676941))) (node (node (lf 1187979) (lf 11543085063) (lf 792716003695263766) (lf 1187979)) (node (lf 3288719403) (lf 918828887084204072) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 8043645209526441345082) (lf 13893198023) (lf 13893198023)) (node (lf 17114800375) (lf 1130496975293464602) (lf 17114800375) (lf 17114800375))) (node (node (lf 1237015) (lf 1144016569262653498) (lf 828759099868315690) (lf 1237015)) (node (lf 16644571321) (lf 136347495776296) (lf 16644571321) (lf 16644571321)) (node (lf 52233044189211) (lf 9371900862525073948744) (lf 52233044189211) (lf 52233044189211)) (node (lf 3318163) (lf 134702523826218) (lf 3318163) (lf 3318163))) (node (node (lf 10805829783) (lf 8412724187497681911832) (lf 10805829783) (lf 10805829783)) (node (lf 106115691323553) (lf 8486529189186280128556) (lf 106115691323553) (lf 106115691323553)) (node (lf 13134604257418382426180) (lf 1117009263874359380) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3211569) (lf 7010429355525432049672) (lf 3211569) (lf 3211569)))) (node (node (node (lf 22541666230281) (lf 3359083) (lf 6051207677487115059220) (lf 22541666230281)) (node (lf 1333088032240467976) (lf 116561655005256) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 13490512009) (lf 1008911876090232886) (lf 13490512009) (lf 13490512009)) (node (lf 17114718383) (lf 1130512367516958732) (lf 17114718383) (lf 17114718383))) (node (node (lf 1140957193) (lf 14228185172) (lf 6494001599448057430048) (lf 1140957193)) (node (lf 16040452267) (lf 125351036878888) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 8486484160886587736122) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 1130494776672829472) (lf 1007675) (lf 1007675))) (node (node (lf 18143619751945) (lf 136348770959466) (lf 18143619751945) (lf 18143619751945)) (node (lf 105015911276715) (lf 918828887084285996) (lf 105015911276715) (lf 105015911276715)) (node (lf 1126020317460381850) (lf 1144024264971468872) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3293453) (lf 138000521216048) (lf 3293453) (lf 3293453))) (node (node (lf 123708011454623) (lf 868392) (lf 123708011454623) (lf 123708011454623)) (node (lf 5570601027) (lf 1008908577555300404) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012120989734) (lf 8486529217773582450784) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3391803) (lf 720650713075810312) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 855785093397463048) (lf 1204357)) (node (lf 12013854883) (lf 13422362676) (lf 12013854883) (lf 12013854883)) (node (lf 55530236715013) (lf 1144024264971190324) (lf 55530236715013) (lf 55530236715013)) (node (lf 1876169) (lf 138001863581764) (lf 1876169) (lf 1876169))) (node (node (lf 1663115) (lf 3408249) (lf 6494001592850987663380) (lf 1663115)) (node (lf 26941055131661) (lf 14227947604) (lf 26941055131661) (lf 26941055131661)) (node (lf 981897982089117834) (lf 112157300195382) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 2007251) (lf 1130511268542185492) (lf 2007251) (lf 2007251))) (node (node (lf 5570207763) (lf 16644137080) (lf 765702102512386084) (lf 5570207763)) (node (lf 12953460909) (lf 954873077803057192) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632852) (lf 9150503900445091135552) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 69826975096895) (lf 138001058660388) (lf 69826975096895) (lf 69826975096895))) (node (node (lf 828750302635262088) (lf 837753097467265048) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 69823216672799) (lf 8412616112101741101100) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510338137) (lf 8486529206778466173004) (lf 6510338137) (lf 6510338137)) (node (lf 3244315) (lf 1130534361105285182) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1409359877) (lf 3490133) (lf 6272559594774731063308) (lf 1409359877)) (node (lf 125905692565667) (lf 15033172022) (lf 125905692565667) (lf 125905692565667)) (node (lf 8412670172896167502018) (lf 1026940568519524404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 109412288176132714901618730) (lf 1103478674856214536) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 139275) (lf 3383707) (lf 6125012669280108625942) (lf 139275)) (node (lf 130303739125901) (lf 136354743648356) (lf 130303739125901) (lf 130303739125901)) (node (lf 129756131000460) (lf 123152416636982) (lf 129756131000460) (lf 129756131000460)) (node (lf 958549) (lf 1130507970141470742) (lf 958549) (lf 958549))) (node (node (lf 46732801155093) (lf 123154631229492) (lf 7453277330577507614758) (lf 46732801155093)) (node (lf 11363716796102272647188) (lf 1026940568519524392) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 66526963769429) (lf 9150611986836148224064) (lf 66526963769429) (lf 66526963769429)) (node (lf 17249018081) (lf 101166210834470) (lf 17249018081) (lf 17249018081))) (node (node (lf 1302559) (lf 7822284261949826400280) (lf 1302559) (lf 1302559)) (node (lf 1144019871287591070) (lf 9150539918246993887276) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 6913024067) (lf 8412724220483030745172) (lf 6913024067) (lf 6913024067)) (node (lf 3457321) (lf 16845095000) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074183301) (lf 3514795) (lf 6272631652368769122316) (lf 11074183301)) (node (lf 88859811120685952419553286) (lf 139650460008506) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4899528773) (lf 139646433312820) (lf 4899528773) (lf 4899528773)) (node (lf 69826438324327) (lf 1103469879031496716) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1695889) (lf 425995) (lf 6125039693076896153626) (lf 1695889)) (node (lf 3154468903) (lf 1026915279751708712) (lf 3154468903) (lf 3154468903)) (node (lf 5302231113) (lf 9150449853951027707962) (lf 5302231113) (lf 5302231113)) (node (lf 2089207) (lf 138001058578458) (lf 2089207) (lf 2089207))) (node (node (lf 10256632915856673923078) (lf 1117004867103031372) (lf 891820490707484740) (lf 10256632915856673923078)) (node (lf 1531963) (lf 864785690750517292) (lf 1531963) (lf 1531963)) (node (lf 52232909905995) (lf 9371927884122838220872) (lf 52232909905995) (lf 52232909905995)) (node (lf 3514795) (lf 1130511270018580522) (lf 3514795) (lf 3514795))) (node (node (lf 12819095703) (lf 11543085096) (lf 12819095703) (lf 12819095703)) (node (lf 106115288670369) (lf 9150620983040286703660) (lf 106115288670369) (lf 106115288670369)) (node (lf 107598678076771388835266596) (lf 8486511200076538052698) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375413) (lf 666607517949919240) (lf 3375413) (lf 3375413)))) (node (node (node (lf 79791760605864921497911300) (lf 3506539) (lf 675621313871790100) (lf 79791760605864921497911300)) (node (lf 58827831877675) (lf 126457259802696) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829174317131) (lf 1116998268757737526) (lf 58829174317131) (lf 58829174317131)) (node (lf 1941681) (lf 137998105296908) (lf 1941681) (lf 1941681))) (node (node (lf 2214731785) (lf 14630469643) (lf 792721501253402656) (lf 2214731785)) (node (lf 1450033) (lf 116553870131240) (lf 1450033) (lf 1450033)) (node (lf 14698586323) (lf 8412724206189379584058) (lf 14698586323) (lf 14698586323)) (node (lf 1007725) (lf 134702523744288) (lf 1007725) (lf 1007725))) (node (node (lf 10330573015638421438472) (lf 10200973336) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 9224227824150620029098) (lf 1026915279751790636) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510321749) (lf 8412670172889455689804) (lf 6510321749) (lf 6510321749)) (node (lf 3244303) (lf 134703329247300) (lf 3244303) (lf 3244303))) (node (node (lf 123708011454609) (lf 11543167020) (lf 123708011454609) (lf 123708011454609)) (node (lf 6644392003) (lf 954868679756480564) (lf 6644392003) (lf 6644392003)) (node (lf 16577847527) (lf 9150621011627589025888) (lf 16577847527) (lf 16577847527)) (node (lf 3244351) (lf 828752500516749320) (lf 3244351) (lf 3244351)))))))
set_option maxRecDepth 524288 in
private def p41267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x48fc0828f1324a23e4a92ad21d1f8548fe16c80690dfa1be492a47538f3648643ae829b0dfa1be415d82c100b63da47bc809505ae1d4c07381bf03be07740ec8fc31d963bbc789921d00ce041406a92151ea648fc92ad22724970f0c1dc523f84e2395404281692495488691087b4a41f07240ac47538ea63c4c37e86f9247e0ee23a9d27501d20be47a987531caa49e40b480690f361d741608f79020a48b40f186fd0df20ee492a83c3031607ac76587a7241e1d243c6815a8ea71e6c3ae82bb1ed249d417c8f5301d20b047bc82d70dfa1be41dc83c30ea549e63cd805b2432021293bc8ab0f6949d637e86f90781499603680848f371e6c07092748f373a0c3ae927124ba3c4c07c82ef01221c24383879b1ed20b44932927501ce077c0ee8fc31d963bbc93c816902e205ac93b527980ce4874916924b01aa0b7c1318f52a4eb1d7493882ef0dfa1be493a52779d56395402f91c8a4cb1d7493882ef0dfa1be49329275a4760ef2932ce830eba49c492e8f1300664924777879b1ed21c2438382d1042a3d4c16f8069006e03e491680910df603bc0ef849f1f863b2c7dd921d0242158c9325273915a1e723cdce830eba49c492e8f1301f248b4177809105361bf437d86f905660a6479b8033006e011c9248eef01521dc43a4879b24e60ef407781df093e3f0c7658fbb0242158c0d452738eba48ec938c7090e0e1bf416782d3013a0bd4936526f85a649b610b8298a4d722ac40b5269898a01ac0e6926781aa1dfc3a7881b089949960d4926381aa49863ce925f915a1df292ec1d90dfa1be4177925b87ae0ef23aec75d1f2549663d381eca4970484033924aa4af488c3d352558e121c1437e86f90772491e1e082ef07dd1d7637e86f9248e1d747bc83d1077a494e06d8324a4a31bf437c81d907a60ef23aed2391ed21d7414e8f37053e3a0c02d8099243202d2927c121249b0354925c77f0e9e1e440ad524983ba4602923c75d24723da406e80e305de3de414e829f1e6e3a0c922c05b01691d4e3a9816902ee05c47558ecb0fb7049c0b3475384e2041491681eb0f5a1d4c3ed8314a4871e4c44587b8a483056403d92358f1a488645587648f0f22b43c3475da4421bf437c83c113be1d7417c82ef1ea63de413682451e6d488637d86ad0d46077c0ee8fc3244248d291fc3d31f2548f645f8892a4770f447c952398dfa093604e824ca41f0464090920ea46f1d5c3dd52359f76471c29d5233918221e64598878a4631eec06a87570f0548a637e86fb2451093617a8294848b0914010824ca45f1bf437d81b9813606e2916c1bf0dfa1bec0e081c31dde3b2c04d9228a457084c12d5229825e06f2913c30d244b03543ea922391561dea910ceef0df6158c505521f80b202d290ec6fb09a2133490dcfb7238e3eea90cc6fd0df2485e06d80dd0781485603882f924270854131408b80da022a713c6cb0e4a45fc372475d9c4e18743ae8be0a423008c01b82428ebb389c30f8fc10df22e8c5f2861117be1b442de921111861d7443884650be1484637c8be50dde0e44392520fa3023bba906c6d124171c943b1c8bd0ec622be4578702a3031bf437d809b0379389e1c88e270dde0eec8c05209889614da8c0c6f9142d0eee365918087730eec07683b88fe71cdc338872c885b1b1c21685248ec31d843f9520786d21fd43b1889d0dcd47be8f787f4a40b1b1c3764221843e088435b475f8ebe229a901c6cd0dc9480636591f2a3cb47943fa51ff913e1f8645987e0a3fb22843ae8809078d47ee10d8038a3f31b4c39351f783ce0f228fac3c9069a201640287eb917e1faa8f9c6f10e4d1f8e3f183c90eba20228f8c8bd23df22fc3ef51ed867a46a638191a90fc547ae19482550695225e44b8696a3d31be436b872c907320e4424c8bf1091479e42491e5917e22728f1c75d0fde0d328f0c697109a228c44b51df8dfa0e041c183330525477645187e2a3b70fac8ecc323063603ca8ebc033006a17328eac2f50521474e32b8437096d474636983970695473e00f8035088147361c091c1013a085c17a82928573085c15c8290a3970eb41c051c980da044c04251938812464a8e3c09f09ae102424f51c58302049c0a551c38f6a22ac3ea43858dfa0e2c1c251c18dfa0e128dfc6f90e7646f61c68716a377037c0778202a37301cc370845aa36f01b4088818d010d46d640e91b391161e4a8d8c45b0bf6181435b51af81ca03ac01c51ad8d7a17848d5c70310ca46a645188b48437086410d86b68a671b84299807309ae116a8d3c6a50d6214d28d2c4c309d5468e08881d7030e080a429c11100da064c04242099156214a0a6c181024e0532102c20901b608128d0c0ed040d467e37c86fd1a1d467603681130111466e0368479011146662739197902e4656455882ca327027c26b84968a7314e43538532a32339342b18e52a2e71c0c1e388b11166201a3adc8b50eba1f8c458875b113e45ca8c7c57d0dea120c3228567231b1c0c424918b917e22ba8c4c2f7052918ee37a8645090618ea8c3c6bb0dce17648c2c89f10c722cc43151838d5a1a7c32d8716a3031b9c392917f913a45f645f88bca2f704dc0db51798d76152437546e98d761b3c37451778a02140c01c51758d7645ce374868b067545c637b833107260d9a135c21d05e609aa372c6bb0dc9) (ReplayFast.packedGroup 6 0x3db49a88f5924da038c07480ed01e20bbc1788f7d1f264dc475e931b02ce0d8c019801f006a127c7c282430c660c5c66ed19f19b949b69a88f5905be084c0b4806524da3c0c92e81151efa4dbc75e937182ea3e2a92fc01901aa497c3a5536f812a055c03781d72636059c0e58363006600b400f80f30982090c06a829b0f060a0c3e5c8590f9549b60be8f8a9e371bf478d8f55013a49b29b6d36d1ddd4d4610b9350a6c31b8c9b0536d86c63da2409c89b10254dae37193611e814da610b82cea6cf19f479d5365824e4bc29b1c80310414d860b48358a6bf026437e82b705294d7695c80d4a6b71df406a526181aa49840d3519581aa4654273535981aa13b48cad1950ef54c3e07f930f1ded4d5e7aa83631edd4d5604e9328a6a74cac1e553518dfa02741598296a66f05b499b534f80ca03dc054807d269b4b643ba534b824205624ddc07113754d2601981baa68f02541414d478d76351a9a2c30707954d0e1ca83c6a6831c2438386fd05a60b4499fc2eb05314ca637e9328a60b4c14743533da60a3a2a99dc11903751fde45987f6a673222c3e4533782ee3ac299ac8352667200c3bc53318eca22ac3c6815e8eef1f2c42c8776a65f043c1608324a65b026408782c124894cae45088088eb31d6441a5329843a0bcc14c5327945a4a564ca813f153d4a4e1768262a4271b9c903c703113e22cc4584f798fca1efe44887be8feb181c29d469b948a1a6c3fa83990df22b2a667c6a30d5a14c263ec0d51ef201f25f8c0db01ce4a4a3afc75f107d26ee17692128d371a6c3fac6fd14b51a6e3fa93270d3626ec63e83d117e20bf494b4bf18d461ab497c853493771fd476f81dd25291fd67be869b17e2387498e93270d3631f437c8cd10dde0cac1b487f5117e1f7c44e833d1a8e333c1a989bb02de3e6a6a3c6cb0dcd27763038268909722cc425469b8d36351c37789dd0fd9351e19886d3264a0d324eec8b30fee4c0a34dc3310dde1be434d8e130d761b3c903469b86621be462f86c1264e1be46a389f70dde1bf41b487f5117e1f7c34d8f7d1dbe07741e082f905de317c7a08f6d04da0cea34dc69b0df21ab41a98c5f13ba0cf409d813f0a4e3762993c6f90dfa0f0c1dc931d264b055c991c6a326431ab429a48a19146228298fc78301a94c7677092291d7d4c6e75e92291dbd20ee459883aa6331b04195833ca62f0a647ad519f87861bf498c9317233d4c6637c931907260e646a353198df233441ca8c7ca62f0e5c6365315a4560e5c18a531386560cea988c09b0dfa0a5c14a803301da46023adc75b0e054c3e0ea922ea61b16e48c3522983b648a2985c09b26131bec37e9304a60f026c37d86fd007e3a6c982c12903754c0e198839906d14c060869280917b22fc45e9200a5ff3b5c3198eeaa5fb04440c38084a323464471952fb87f20062969c4d1099a4b4a97cc6f90dfa077c1e052f783ba0f0297ac10b24f9487e06d80e1243d4bce37e83c0a5a31b0496852eba5d60bf437c86fd07820bf435186f90d5a03bc0ef867b0c0214ea978c06f03be059a977c6f90cf6130418952ed8e0e1a0a968c32b25a14bae17f9296a5bb0a1406a925f0f891f0e45587c29ccb4b747328e6aa5d3042c04252e78df63d8c8e38f608e9301a416e80d50ef61d243ea92e6a47f027417a86fd052a0a6c91f52e78dfa1be41dc83c306294b9610985ef04c14b8e44d87b69d233adc7488e3d25c305b40ac52df84da09c471c52dd854a0a7c78c52db8316021296cc89b0ed14b5e37d8e4d238e392a96ac06702b54b4e7a591c71e914a260339288a5a30cec8f78368a59f22fc3fa52cd880612fa965c0ef07814b2608281011c6d4b1e360833b23fe1b9a732c29d1cc946de02991b6a58b3d2c2f78fb08ee722b43b95225a44a0c428c5c6fb1daa3bac2f791c71dd11d8e34b87032316224a393c7630e4d4b0e35d876324014b062ec923d8d2e48f443052bf915a1f1295ec06925514aee0e080d501564ae63bd88ab0ee14ade02e80b8a4fb026493e52b5942228ac11b8abaa50f133c2698fb08f6b20843acc0d50eb21e123abc7b50f761d243ab8765103e4a1a959c77f01a91d3e06a877b0efe1d243a7876510364a1e943807ea563226c40d52af8fba0c42956c06900d63d22955c20b05314aa6109825ca54f0fe422952a58bde113a951c03305314a867b991c71ee14a7e31983f90ac6123a914c09b24514a768e38fb4a5373ba48e38eeaa53301ec0028158a52f1c1c3828682a52b48bc76f529380a60212948d28d01a94a2e94580d4a51f226c3c8528d8f22226c3bf528b8f0246cc0ac528981aa1dfc3a7879102c10c4e06a878306261f763ab87dca50f002422752858126025476b52838cbe2db2940c099243d49fe455878ca4fb014405a524f80ce493a93dc067008203fc0b8923b80f6488e06a8f79a4461d923cdc07104c51d7644587a08ea71c2438386fd0eba1e6c04c87531ef20be491d82cb043a0a6293cc5e908a5494637e86f907a20ee27bcc7531e6e1e6c90c86ad0d463d4c7bc826f1caa3e4c0368051010a022423b922d831614da7bcc7530eba1c2438386fd0df23de40df922d1e264974165924985ea0f027bcd2491ef248ee37e86f924760ee2924c7531ea61e6c04c875d05361c2438386fd05fe0b2c17a829900664924777809324aa)) (q (ReplayFast.packedGroup 6 0x3d6c14a935f05363db4738537d837e165a9bdc7210ac6165a9bbc6fb0df23d6c7b187210ac637ba9b7c0ef01da038403286fb0dfa11f424f803707e2100c14c8f5f1e724dbc97352a582064a929b7c5ef16154a9607080ef0df64c8c0ef81d709aa06fc032809301aa1df4456879d104a1e04445880126de127c1f891c70efe226c40d93771dee3c2423392a4a6ef4c8c0eb87050b66038437d80ef03be13540df8065012603543be88ad0f3a20943c0888b10024dbc24d84a1238e1dec455882d0df21bf49bb872106c64de62d18d00a6ef3e5c2d1846709cd4dbe04984d5037e4dd47cc85630c664dba9bac6fb0dde1be437e872106c633f41d38d0f0ac615842ab86310c523d2c7119373868e0d0c3b153718c6633e2918d23104b94dbe2479361802a06a29a4c1bf26154cf6173806502024d22922c29d1ce2491479151c385b203bc07686f90cf617a412e91c3062948e618f9238a66f0a6477c533188b6117403f531791664c3e44a8696a6171eec42c879502c14c26109836305360a0a982c39514914b4e37d86f90dfa4dcc1c9839719f94aae37d86f90dfa31d4699839919ad4a9e032826f008201ea94cd2d90fb149b607680e10dfa082c1099316a4ab11c47cd524185363db601e80a89e8f17a433d4f199ed24d4479b4eb985c20b5c7b74eb581de03b437c84cb099e3ed47e187f58c1619ea0ddc7f503763d449aa8f6703421a6c07780ed01ce038437d8263006e1e3424f8fc31d6318cc7dc47f5837603b407086fb0dfa1fd4758926d1e713ac60dd8e8b03ba3d0c98781a10d3606fc07780ed00ca1be404a82e101aa1dfc44d881b1d623d2c3198f530cf617a495386011e913ac60dd8e8b01de038403286fb238e127c7a483f1080611342318f469d171bec9694e8785d23da272dc3c506291fd691480ed01ce1a8c35687f504d12c2e231844e929f17a413249498b4613b23c6c0ef01da1be412fc6030cf506ee0d0869b03aa077491481bf01da038403286fb0dfa1e3412f8eb11d7e3b2407f82e524aa25249848e8701aa396c3bd877d0efe00f445588ad11361dc43a587b7129e09bc75a93511d6e084c0dd494f81da038437e922b04b64aac75b4949a452077412f8ebf05ca075475880ff0f1a0194384870507d63ae413883c512924d8212fc1d500ea097c4a780ff25923bf24a7c25f0f1a068434d81d5037e03bc0768065129e09c41378efd1e363db44458f18929f1e340ea9229037e038437d86fd129e0b941d2933702e24cf21d2c0651d1621643dd825b0026001c920425f8f1a07540df80ed01c2019437e83a5129e0b94585825f1e2205c474588590f7648ac12d92ab1ecd3a2e032876d0f2a4a62585c3a5129e0b943c681d5037e03b403280ff01ee3984985935f1d163be40b6811b2456490c0ac425f874a253c172878d037e03bc07680650df22c2c44587810f72096c12f800f0bd2035433d919f89aa4872585c3a5129e1e3437c8f19161607549b7494f8f1a07740ea81bf00ca4c1c78280ff02e24cc403d43a583421a6c0ee826f074a253c9828f22929f03b41d281d504de040c3c681a10d3606fc0778065129e02541098f6d11164dd4319919f26e24cbc799537583aa3c649b553738df61be437e8cb9072a31928cfc06503aa09bc08181a10d3603b407781bf0f1a253c7b6888b0426025407086fb0e0e18cc9b8919f1f714dc6172878d03aa06fc03286fb09aa03543bf889b0f6e09842f78f1926773c2c8e38f089e331e4c0df806502e2057a4a7c6f90e0a253c9b986f90e0a3ccc33e93711e6d0e960ea826f02061e341e1933b074a253c9ba8f19063e4c429bac1d50df21c149b9d3511ece19f47b493718b661c842d18cc29de7222c400494f9df24d4477943a585ca1e340d0869b03aa06fc07780ed00ca3db4445879310020e944a78f1126df1c849b5c67d1e25253e0df80e100ca1bec37e8171129d4cee3c681a10d3607540ee81bf01de03b407080650df61bf47828f2301fe05c49a88f5b1eda222c3c9894fa67605623c6c1a10d3607540ee81bf00ca253c1a2878d1e0a3e74138826f04a203fc0b88f6f1e464d447ad8095260a0f0c33e8f9f09aa168c92bc0d524ae07c2982d3511eb603bc07680e10df61c1c997867d1f3e18cc7cc919f89364b3424f494f83aa077491480650e121be438286fd1d623afc07f82e5260a0fac8cf8271078a4d844a7839912b14d8691481d51d62077475f83c51d9249540df934981aa4c6e3bd88ab0faa0c52982d22903aa038437d86fd26364cdc982531ba4523a1c72d803d1d9249540ee8ebf05ca075475880ff037e0194076930901aa1df4456874b0ef622ac3b2877103421a6c07086fb0dfa01ec12781bb837648a407780e10df600d408c849f00323b0c24080aa9d0f48a4764925503ba3afc17281d51d6203fc0df806501da4c2406a877b11561d949858e87007e05dc03d826f265a3ad2984c09501223adc9af8e5aa4ab1bec26684d11d86471c760478d83aa07740328345260e3c1407f817100f61d94455878d24a949b69a48298a4ab07740ea8f0502e206fc03292551d36046c0ad525581c24c228cfcf6f068a3ae27b6c2df0426025437c87810f72035413085e90cc219ec92a4f1f8df21bf417792f6862f4a3c3cf40778df61bf40b4807726d609c413793611e3e) (q (ReplayFast.packedGroup 6 0x1e340d3801305060a2414d93251f6a3f0c8e38eb0a64b06ec4ac9355250a06fc03280d50f02222c400894f1e6e036c076856324361c849c683a29d6b03bc07686fb272a467c7da8eb526494e563fa84c71f69486e37d921aa7071bec7cb8f9d238e158c7cc533da5ce158c7b3494f837625649aa9285037e01943c69383129e3bbc76b939505c6035294fc1211d6d253e4a79386a4973d6c1718f9e83d705c492581ea929f4cf49c1878d037625649aa9285037e01940ef8f9d1eb63e7c17180d50efa22b4412894f253e3e624a7c1bb12b24d549429383037e019499e878d1f3e3d6c17180d501de03b407380e10df6127c4a784031f293af60ad8ebca72f1c842cb53918e420e9a99ec9590f1a06ec9aa9285270606fc0328e8701aa4e5499e9390a72b4e0c3c68959037603bc07680e701c21bec9c5849f129e100c7725391837625649aa9285270606fc032878d1d0e03543c0888b10ae4e447b48ef9272a3d9c39085a30b254e460dd895926aa4a149c181bf00ca1e3474380d50efa22b43ce8363034e00542339390a72b06ec4ac9355250a4e0c0df80650f1a3a1c06a877b115620b407780e10df63be42338f670ac6168c7b184e70942126a0adc06502e2056a9c9c61104914e460dd895926aa4a149c181bf00ca1e3474380d50efe226c40d80ed01ce113c9c7c5e904d14e361e18324a71725649aa81bb27131a6c97f8eee891f18cc2474e8785c23a1a9c3c44b270b1a8c356853a929f1dfc44d881b07e200dc0328463129e113a9c1c78d09a613447e15381893e3d8a9acc5a326b14df69288f8ea6df4b64418536b80ca05c40ad91b508a11fd637c87f4a6cf0b841b18015002e06b4243828884c700dc131533d88961a8c35681d70a751d3e032874ea6771ed422853378242069a992d1c71f714a1e9438fb709963eea991c065008209cc03d876911361f641888e5b053a3d6a936c77b01a92e161e2836317093cde94b878d8f1a2562745ceb905b63d6a699c0d5244a1dec45587d51cb63d6c14e8f2292b306ec0df80ed01c2019438487050dfa4c8c0ef81d71a663cdc76a8ef71e863d44745809301fe25641f58f3b078a0c4c14d82951e7216cc90ec3630b4633624acc67d12b13cde07689592646075c07080650dfa3cdc90e8f1101fe4c9433e8f77078a470c105821324d94c9690e895904e219f47bb526d85323d9a90ecd3301de03b437c89590cf617a499181d7037606fc07080650df61bf4936921d1d9a03fc94d931b053200dc105849f2462025c775531ba50a3b5c1099230a5371bec26684d1253548769368d3301de03b437c89590cf617a499181d7037e019437d8093243a4c6c0819231099a134499d531b81da038437e820b04264cda90ec0ff012649b479b8d3312b206fc032867d264a487406a83c526354c9607780ed0df219ec07086fd099a134495283c52386082c109829925cd4a963008f70a4db256432e932303ae09c493680ff098e48760dd8959253a024c99181d70cba49b469981bf00ca1d6490e529d8cfa3b6a936d36b1df9487607786f901da256433d867d0c023dc42d1846709d93db61b18cf29e6f34cc07780ed0df2256433d85e92646075c0ef9325037e019498e8f0524da3e7404980ff1eda48c41388f369edb1bec26684d11f32471c7cb4d3392b24c8c0ef8d3305ca0b6479bc67d1edd34ce4ac932303be3d0c16d936692b34c8c0ef895916172c2c17382e91e852c2e7a982e51f3d2566081932303ae077c0dd81bf01da038403286fd12b23d4c7778f131f3e3f0c90e809301aa1dec455876516163da414c82171e6e4a9c0be8fc0961706ec7778093037e019490e80d50efa22b43ce80ef01c21bec1b181a7035600542b18fbb238e127c7db84031f5e118c934495982064c8c0ef81bb0df625647a88f9d1dda34cc7b383631616133c2698f1ba53a3ee2585cd331ece084c0dd8eed012606fc07780e100ca1bec06a877d0efe22b444d87c510360a243198fb9238e127c7da83f1080617bc5858faa9a6706ec7768093037e03bc07680e701c2019437d86fd053200dc1058217093e3ccc7dc826f0082133c91880d50bd217bc3bd8fb511564cc24acc1032646075c0ef81bf00ca1c2437d86f90e0a13547b683eb254a256404980d50efe226c40d936f1e363bdc7a18f4b1e761c846994f1b81da4cf4138826f1e3534ce1e285631a654cf626a81bf00ca024c06a877b11561f54382870903be075c1f593810e424df499e8f0b0ac64b4a9c0c0ed01c21bf47ad8f6f052a4dfe14d8310a6fb1c8499e83c526fa4b4a99ec09309aa1bec37c8d33267a4df62b18f7292b31c14384932303be075c1f584d5037606fc37c8ed51dc23b3476d872104e20f144ac933ca54b4c8c0ef81d71eda13540dd81bf012a4a9476a8ee11d9a3b6c13883c526793db626a8103037606fc07780e100ca1bec7b6869b1daa4df49428ed725fe035431991c7093e1dfc8c58ee907e2100c44d8ee510362c2a9bec1bb037e03bc07680e701c2019437e829926be4d4401b820b1cba3b44048803d04de0354918877b0bd217bc4558ee926631d949984f6d89aa040c0df8065012603543bf889b10364a949b787811116215c3bd88ab0ee24c8c0ef80ed01c21bf49bf872126fa158c7b1829526be0a6c7b68e7aa6ff024c07680e10dfa) (ReplayFast.packedGroup 6 0xb5417882fb05fa0bdc7bb8f511f3a3d9c1388213039603543be877f115a226c3e287b7244a0a2491582a10c6a4dca143c1a303561be437e8287129e3d9c75a81cb1f053ad637c81a31f7206ac37e8eb51f053396261806507f2339275ac6f90cf617a426181030126019417080d50efa1dfc456889b0f3a1f1440d93671a6618047da4d3380ca3396233844e929f068c01286fd013a4ca414c8f51042e253c799428783463ee414392611f390a1e0d184db1f6a119c06f80e50986040c012809300ca072c0d28f6705c203543bd877d115622b441687c509d2128424184a309520a1c7d58e7f03d70a6c95b41a580ca1bf499482991ea2085c17281eb1e65068e0d182fd05aa03c407185630df606949c18f99093e0fc475a41a583460bec17882d501e2038c2ab85610ac6073401280930df6069467291c70936127c25083f1080634ca0ddc1bb01a934ce0e6809300ca040c2638eb501aa3e8c3bd846d19d322ac41684e899cb01943778e231ee63d2c08184c7042609c406a92310ef61df43bf88ab115a226c3ea87c50f6e0c44144825b0c8e16f49b941a583460bdc0748563039a06920d1c1a3004a06ac37d86f90e0a1c1c699867b24d2027c8e3849b093e00ac20180f3097e043408785b30c324bac23386f90dfa33a42c38ce4a4d3068c2b18f9924c306ac93a4d338346158c35186ad09b6136494f853a929f09bc4f241a39a660e440d586fb0df21c1c0d1827d05c2253c04f91c709b2126c24f867b006e00ac01183f1080603cc25f80f5021a02c40878611048e3ad47948ec11e123dc40b89322929f068c1708d33039a00940498065271a048408184c724c1068e2b181cd01261bec0d1894f013e1364015849e970b0a7c5c24d3380de0e440e68025012606ac03286fb0df21c1c4a7827d05c249a404f91c709b2126c24f80f30cf600dc01183f1080603d425f810d0162043c3018611048e3ad47a48f091ee2131c1388d32a4d3158c0e6809300ca1be408184c701aa1dfc44d881b24d219ec2f493370c023ec299bc4c725f701942338450a4d3024c2b18103039a019426380d50efe226c40d877d115a1e7426d8fb108ce069c781c0150899253e2b181cd0126068c79b81a5929e4b9a0d1c6fd1ec6131c04e932905321e3410582171e0500960d181a5004a49a417e92fb1f3949a60d586f90dfa4bec7c1c3c11f39256601580f2804b009404986fb24d2027c26c849f07e23e0c16a82fd12b24e0a7c1c70724d2027c37d84d90936127c20184bf07e200ac79b91c7004a158c7c181a5034606ac37c867b01e617a4086810f0c324dac99b92eba7064bac7b8536b9df24b9c75b84d108ce4daa934c0250ac606ac37c86fd1f323afe17e83c0804b158c37d86fd06c63afc0148025005603a4075829927013e0e0d281a31f064bec9348f9ca5f7024c37e83631ece027499482f71e6e0a647a88fb90416085c1728f3304de010403286f90206130c91880d50bd21df433d88ad09b61d2c97d8fb49f0701bc75f8f8324d24e0a7c1c56300de3afc7c186fb253e027c26c849f07e24e2c16a8eb4a717158c94f809f0df6136424f83f10df219ec30c933788ce3ad41408a80a53f49a47cc4f839f063cdc7ad926985fa4be27c1cf631f320bd497c4ebf8ac6068c04986fd06c63afc99e809d26520bdc14c820b042e3c0c79bc6fd013a0bdc14c80370df6136424f4f0380ca1be47d88f4b1e5a136c08184c705ca09bc33d85e924613afe1b181a3129f13442b1809303561bec383894f0f1b019437e8f63013a4ca417b81030f19253e04f84d90936127c01b83f1080612fc4a78eb581262566081846724d1253e37e82d505b603cc14c810f1ea91e3614c84671e96085c1728f2d03d70354137804103771dfc96c807e8357040c4ac81bb01de03b437d894f03563ba48e387f5271506ae4a781bb12b24d5494281bf01de03b403281eb0f1a075c0ec924b1d6a03543be88ad0f3a06a40d5929e9d7b0d8c0d641ab835206ac09083631d7d1e364ac93551d7a1e3407680ef129e492c3a982e31e6e49447ac4ebd8f1a256479b894f1d6a07ac0dd9355250a06fc03280d5266e49440ef8753037625649aa9285037e019406a877d115a20940f586fb272a3e0c8e38ebd002a04842478ec29d7b3c0c0dd895926aa4a140df806501aa1dfc44d87911d793e0e4a78f82a72b25649aa8f58a66f1df445688250f3a4a140df86fb035606a400a878506c63e5c7cf91c7091e3e623c2c7811116215c7ad8ef91ece3da439085930b423d92131c78501a907ae4a781bb12b24d5494281bf01de03b407380e100ca1bec0f581d703b24e0c925933d1d6a0d8c06a877d115a1e7413191c7266e4e3676485631d854c967e185632435098e37d8fb50ac63ec4131849ea497492c17082e31f2e1fd47cf524ba6aa3d6c7b087f51d0d3ac6743924a83d7253c0dd895926aa4a140df80650df21bf499e8eb51d620784992875305c603543bd88ab0f4e4e3476481eb1e214e364ac9355129e4cf40dd8eb103c24c943a982e31d6a4a140df86fb0ac64e548e38f0b271a3b0a9cac94f037625649aa9285037e3c24760938d82e2493a992cf3712b206ec0f09251129e03bc07687f51f053ac64ac894f1d6a4d5499e81bb250a06fc03286fb03be4e0c1b182e101aa1df4456879d0f8a)))) (q (q (ReplayFast.packedGroup 6 0x4cee37d91c71f32019438383f100120fd403f8f9504de3c8c23985e500c64cb425d8442a6671c847dc4f298df61be43838e770e42164c27184891b264b9c8cb84ba9cef3ee47b38489232e12a473f41a58f1a01940128e770982024c0e58b0b01aa3ebc79487811116215c0d28471039613047dfd3971f7d3ebe3be88ad0f8a1e740e5809324363c649b38fae834b4c240d24faf8efa22b441284c101be039401280932436122425084a309523ebc741805d016d069637d91c70f02222c42b877d115a209401286fd034a3c641b1845519c506960e584c101e203940128093272e06947dc848f1ecd4c263be88ad0f3a072c012809326c13e8e1ef82009e53009437d86f90dfa3ed47a48fb70e4233f41b18f6126a23ca41378b469cef072c26080f101ca024c37e84d909b63ec47a482e501aa1dec3be88ab115a1dc43ce87c5104a3e8c244800926ce3d848cb82951cee0a6c0564fa385ca037c07280930942128c2548fa31cee465c02e8f61261202e23c6c09300ca1314233878d0cfa2c2c99d8f9d039a4cca99dc78d0cfa2c2c23384c5012601940e5933381aa1dfc44d881b26653db638285b3004a1bec37e8fc31e263c642d18f6ca667112c226845107e20fe49af92c51f751e3623384c5012601943c68f9d1e86073433e89dd161617bc99d48219ce2465c7ad478d898a024c03281cb0f1a2c2c06a877f1136206c3be88ad0f3a072c23384c5004a024c032936108991e3626c81cb01e2039423384c50126019437e938101aa0b84172878d1e720fe48cb8295089a39a414d882109524ccc4a7538180ca1df43bf88ad11361e7440d844d26fb072c0128093002a0fe40d683630f194de60d586f90dfa3afa9bac0d50ef61dfc455889b0eca206c03e9373801211329b5c6f90dfa07041e08f04a6bf1bec99bc09f093d4cc640b88ab265320b4276532381aa1dfc44d881b08ce4bae1fc844ca56f0d143198c6ca54b01c417680f29c4b1e743e28e24a53f11b42735269813e1bec24f84030056126c38382ed1c4603ca3fac2fb0fe9097e37c825ea4c301942f4923104e24a920d1c1cb0126068a712c36305c2072c04986331c49490641684e6a33f4d541fc8065089a11a47b24f198efe226c3db877b11561d947b4809d26523d4c1c88b0b0356019437e8f1905d609bc10692a70532096c0b4802900660d140b38eca84bf0bec12f4fab868a0e927cfc4c509863ec24abc2db05ca3cea3a7c6f905ee180433d45ed80ca1bf47a48f611ee2027417b829904e2082c12e41a382420d149444025804a068c2f6874f1f56040c04981cb252e1bec8e392411f863ed426982e300ca03543bd88ab0efe226c40d8f9f00e220b41768957271e34ca4abc09f0df60fc44ab4f9f9f863ed426980651ea217bc228474f804a068c7e186fb0bda471c7da84d3013e024c7b393291ea20b9c2f781031f3e3e740e5809f26523d4492086fb238e3ed48cf874f04e23dda920c6fb238e119c7da519f8df6471c7da809f05d6119c0d245ed820617b2684cf511f861aac35186fd1f6a183c2f78d08a32f0bac9af45ed804a068c7dc85ed1f573e749be92969f3f06ac37c86fd249117b601281a31f86133c049806503960ba406a877d115a1e743e285ed26aa3d9c31983631c4b0a2400981a68bdb00940d18fc3099e024c0e5806505d203543be88ad0f8a3d442f68f670c660d8c10982888bdb068c7a880251f86133c04981cb00ca0ba406a855d0aca3e7c7bb8271013a0ba406a877f11361edc71286ef0dfa489414d82970416085c918825b1e6617b42f58343054e1d8a7cfc09d0ef622ac3b881a301261bf4175935f052a490473f4d0b81aa1dec455882d0efe226c40d809f0df6119c27484a1089a0fc424e41a39a16068a7c1c4031c47043c25f4d0b8df6471c667495992b2127a4eec7531f3d255e24e84a109d1253e01e80ac8f070624100474981aa1e0c42c888d0cdd0e9e7dd86ab0d461be437e8956834700942b18fbb233e073404980650206068c16a80d50f02222c40083a71ec6253c7cc82f905de3d2c7b982710e91253e3828707129e0bb4341494f8ac6253c7dd49578c1e4b1468543a78e0a1c1c17586828347158c08180251f76155c2b0919f039a024c0d580650df21bf40d189dd1ec60b8c06a877d0f0222b444587c510020e9c0388e231f761be438287070dfa0d8c390895701e63ad408a86829d6b1be438286fd0b664de478543a783561be437e83a71c470f047cc43a79e96084c1718e23039a024c37783630e420a0c14483a70c8e18c49b949dd80ca1bf404e932905323d2c01480370416085c1738f2d01aa09bc020877b246222ac2f493312589068e2b18103004a3eec8cf81cd012606ac03286f90dfa03ac26e844b03463d8c17180d50f02222c40089dd07824e0a4eec5631f7627744a7c1cd05c64dd20d1c0eb01ca00942b18fbb233e073404981ab00ca1be437e932905323d2c019820b042e0b9c79680d504de01043bd877f1156226c3b287b700f6096c0b4816707824e341a28f98804b1bec0d18025013e471c26c849b093e3ed425083f108063eac02184630126019408184c5050e0b5417882fb05fa3ddc7a88f9d04e2072c0dd4287898a040c37c867b0bd213a48cb8d32804b068c7dc855d0aca3894012809300ca1bbc08184c3050e) (q (ReplayFast.packedGroup 6 0x1dc9aa825f1d16136426d86731c423ec47da8f971ec203541b1877d19f233f4456862d0c6a1c7c3ce87c5104a4d9c0d68489024a048c9c740778ce607ac2538593034a024c03286f900ee3e5c7a1874f04e20b647ad821324c219ec07180dd244a0a6c14f924480ef07ac253865d034a009404980650df61bbc37c86fd05b603543bd877d115622b43b2879d0f8a12941b18cf919fa01dc0d6846d00260494091828305420a742f68cf70b7a1b442f8886d10de22fc4598861112a176c34b8cf51c2e179470f45ed8c0249847a444a5834a024c03281eb094e0b6c06a877f11361edc2c985ed1ec21294039860108ba11b422d84011ebd17b637c82f70e9e19ec2f485ec8b270094049806509b619cc7a48f9705ca09c406a877b11561f549698314894f19740d280250126019437d86ef0df21bf47b78f711c36072c8e384db0e9e3dcc3fa8f5526ae3cec4ab821319f233f493080d50c6a33dc3be86d1115a17c43ce886f035a22cc0928123261d07ae0d287050e0e07ac34143658e4217bc6f741eb83d6119c01286fb0dde1be432e836507220bf433d86190c22185c6af8d591aba1af41dd436583d6097c3398467034a024c03283651d7203543bd877d0efe22ac456889b0eca1e7440d84a700ee0d8c7a1827126e601fa03bc0250126019437d86fd19c606b4002807f00fa188403b8cfa894f024c03281a51d7203543bf889b10361df4456879d04fa00949ab878c86cb06941b284a712ae0b647a144a786ca07ac233809300ca1be406a84a51e6e0bdc7a38fb6894b024c03280d50efe226c3db877d115a1e743bd88ab0faa1d940128f391eb609c403f8005000e06b412d839306290d960d28f6f1eaa3cdc1b241eb834a1c14383868301e206ac37c86fd094e03c40d586f90dfa0f0426c81a5012601940f58eb901aa1dfc44d881b08ce01949c092eb1f3107ae26c81eb26aa119c25241eb834a1c14383868301e206ac37c86fd03d6129e1e0867283d707ac0d586f901e24bca0f5c4d901e2039423381a50126019437e81eb094e0a6410b83651e863dbc79182d904e201040dd436588ce0694049806512ae0d920f5c4d901be039423381a50126019475c80d50ef622ac41684e9270212847a18f991ede12a42518271244a39c40f58f94894f1364252c1a5012601947aa8f5b05b60d969c080d4834b06ac0d283650982131426484c324361fd49348fb087fb1bec37c86fd06c61c8467e439b81aa3c643be4365834a0bb40d5836503964dac92e867286cb069417681ab0df21bf41e0839b034a0ff41b2825f1f3a4d5401283ff8df61bf47da8f671f86471c1b193711f710d9604980650736069417683fd249603543be88ad104a4d5401286fb0dde1be437e867d07fe38747ad89dd1f2e471c1b28f9887fb0e6c0d29355004a024c0d5806508ce19f475880d50efa22b441284a51eb627741fe92691f3112963bf889b10361df4456879d034a009404981ab00ca49a42268fc1002a3af21ffc39b034a0bb49aa8071004a06840d586fb0df21bf41ff811501e625444b5872126d90ffe3c0888b10ae06949aa80250df61be437e8f6d0e4233f42c983630b463be2140c28126b10e6e0d282ed03561be437e83c107350ff61fc848e873719cc7df81a526aa0e6c75880250126019437d86ef0df21bf406a877d115a20947d78e1d1eb63e5c4ee91c71f323e741b2c63326c233e46f9848d07fa0ffc1b2871b094a129c3b14faf834a4d541cd8eb10126019406a87811116215c7df80250df61be437e8faf272e3d9c1b18cf919fa197c67b86071f693efe33981a526aa0e6c7588fbe9f831dfc44d881b26aa467c7b14fbf88ce0694049806501aa1dfc44d881b05da01c413485e908a119ce0e581cd1f390a0638281e30b4616cc140439b834a0bb4038867304d10a0637d86f90dfa33cc6f28de105020e6c7ad4fb78efe226c40d877d115a1e746728d3326fa3e620d2c1ab0df21bf40d28fa385de0f027b2c17d03d93ca618f82949e3322b44124f03813a0bac0794e77813e126a3c6cf0303590696012809300ca1bec3c68969034a3e747a18f97039a471c7cc867d1616277406a877b0efa22ac4568765104a4d8492a933a92d31bec26384c31e3506960d2878d004a06ac33e8b0b12d21bec8e380930396019406a877d115a209401286f90dfa39dc2388f651e320d8c67e8fa31f813c663c0888b10ae1df44568825039600940498f291e313d9604981cb00ca03543c0888b10ae1df4456879d004a00540d683631f7e3c6273bc6fb238e1df445688250f3a1dec45587650396009404980650df21bf49848e7706c633f40d6800500fa05a47b28fa3891e4cca7b2c1ab1eda3e8c7c94e778df6471c03987811116215c3be88ad104a072c012809303563c6473b87210b26167c9ca8f649f4704547d149698df61be437e8fb51f6e1c8467e896906c63d849cac2eb27294e6603280d50ef622ac3b2807f000e48c29cac6fd013a0a549c5c32101e506963c680250126019437d86ef0df2039407884c1034a3e7470e8f97039a471c26d8f991616277406a877b0efa22ac45687710f3a1f1441293610012005400b83fd07fe06b49c58f5b06ca18cc6f98285091a1c6c326938f894a1d8a9c5c6fd232e0a54738829b095202b29b0c48f09123d6c25491971ce1) (ReplayFast.packedGroup 6 0x18bc313876283d70d0c33e93890c6a1d2c1a1867d27120e9c22581ab0df607ac7cc938313ba18cc55541eb88964e2494283630ea6157c38f81ea8abf0d8c37d86fd099e18cc4aa8cf90ac6389478888ad0efa157a3a9c36308961bec37e932514a51c6e382871a874f18d41d3874b830e01bc24d43a78d461aac30783a70e963e621d3c3630e9e3eec99983a68e9f0d8c37c86fd0e9e18cc68787211a111d3e3828fc30ac61c6e2d9871a8e973d0c7cb89dd0bde18cc561471f8e423ad238dc6fb0dfa0d8c1fe8cf30b463c4a31ac0250df61bf47238e4d1caa0d8c319919119f1126e0b3801f25f90d1e01281071c6d0d0e03781ab250a009471e8f631e7201a433e8f69099e126c0c38347068603521a3c7811116215c7b38f631ed2133c1a38ed68c5b3da435586a31ec2183c4b5937689373d8c33e8f69099e3ce40348ed703564a1477c849b0abf041c06a45558306021224dcf69099e3d9c2b18784868f4dec7ad434381fa39ac02892e8835706ac17082df1e8506ae44a8f5a8187158c7c740778ac6168c2c840258df21bf40d580770aaa25d403b802503561be437e80c324923b5a061c343004a3b6c76a82710df60d1c8e38ee908fa126c06980c301a201dc032855f0ea6462c95484670ead157e9bc8076868f25d41a344f591161e2a1a3c07703561be437e924900ee06ac37c86fd068d126e0d580770206157c4ba84f506861bec8e38077004a019435586a31daa3ba476d827105b2126c3a9860f09a617bc98d8933247d13d603b84f50356157e37c86fd0aab0be41e044f5820625d41a180251db63bac76a84c304e20094775809700ee06ac37c86fd247e0d1e75f8790868701dc0d586f90dfa3e8a091c4c109961fd47cb4077804a01dc4ba8ee080ef0d1c0918077252e06f626c825e80ef00942f6834712ae1bec09191c7013e11f401281ab0dfa13d403b8ee91e92040491481bd04e204a41a144f5868e048c37d91c70d461ab427a92290a7513d64ab849b08fa00940328eef1db63b548c584d3020209c44a8935f08063b9423193990eae003c12e449b8df6471c01281ab00ca136479b935f006a100c8c08ee51db63ba476a92850086118c080827100fe1d94455877b098a0352143cce91d95048e1a39297004a06ac24d8287104a0a1c24d8347035648bc09143a595aa2b4c1ca8ae486873b041d28ea08247255c0128eeb1daa0094774874f1dae084c34d862d0c6a025c76d82710202385403286fb0dde1be437e85ed1dda4a6c91880d502461dfc44d87b7244a48ac13f86d5068633f42af85550ec50a1e0d5922f050d0e961a2816d07490a1e24d80251dd6097c1a380251db6009476a8271050e0bdc76b82130996025c16d81010d36019437d86f90dfa17b406a877b0efe22ac44d87d5105a1edc188831504b609fc1cb846709d2120c67e428787f2009434d86fb0df219ec30c8467050e120c590449f9d723a2c7aa449b868e126c91486a30d5a136c29d449b804a17b408184db0982019476d8eeb1dd20b6c04b9322868f009434d81ab00ca1bec37e867d068e3b8498e89dd013606f4983803502523a6c0b6849b012a0b8c3198f99238e127c7cb84c102063e7423381d118f9126e1a3871b05d63d6a1a3c67d03561bec383871f068e4d549178791013e126c24f8f8325490d1e38f802503561bec37e834709ea027c8e3849f1dd200d40de44f5868e19f438f81ab245e00940d58ee90f2201cc9ca43478cfa2c2c38f80250356019437d86fd12d211f404f849b093e128401b803507e2100c8c08ee51dde3b548c5804308c6134c22988171032207c45588ad10b2203c3a587bb084a108c99f80250d36190c2dd8e1500ca1bbc9428ed704264aa4972801904de0d1c1a184f5258125a60d5867d161648bc4b44975835648ba4b4c44b250e00940328eef1daa3bac3c885ef07f24d442298ed1103e083413788590f7609723c8c02527111c7e07580e50cfa00940d586fb0dfa25a42f6871f26aa3a1c4ba81bd00664a4a38fc02512d217b433e8b0b0206130407880e50356019437d86fd12ea48a40de8033023204a414c871f08fa471c9738f491d823a8404a834502da4a2a38fc4c1004a1a6c032871f012a03543bf889b0f2233d43198f4b1d86338c7514cf580ca3b2c7558ce31ea51c7e26080f101ca019403a871f1e723adc04b834501aa4a3474849758206130407880e5004a1a6c03286fb0dfa3ba477791c725fe3bac9a89197052a025c7688e5d0536035402084a9257202b24b4c67d12ea25a2674c6331d6d338e1a292e092eb48a49c3496b9ed217bc79c496982061304012869b00ca3bbc174895126aa4a1497f85ed1a1525460128eef1daa17bc22586a30d56183c17481030982019437c85ed1dda1c844ba80d50efe226c40d92fa912b0b9479c48258fea48bc774478da4d61d9238dc02503561bec37e8ee11eb6026c38d471f804a06ac37d86fd1dd63d8c38dd2a3037917b60e781d31d9248a477645db81aa33a43bd459380ca025c3da8ce4804b040c01244a7878a335a252d2d325550a861e292aa83d71bec78d41a589823cdc3a78f9e8247019406a877f11361edc3bd88ab0faa09c498a4025804a13144b440778df64a82012c1a50e0a1c1c34181ab0df21bf475f81eb034a009404980650df61bbc37c86fd094e))) (q (ReplayFast.packedGroup 6 0x255c2ae877b11561f543c28563094e1bba3c2cf111e6604141368e5a8ea7009471d8e3725924b7c03483c5244d1d3e37d86f90e0a1bf477e8f770ac616cc2d18d2d19e60e546f244df80a20a0e30c808883d7028c4ab81cb012600940f58e4d1e963d8c034821306c61d3c141805110a63e12141cf631ee6009472687090e0e1bf41678e7b053e03ec14187c5115a1df406a84bb098a2e247d884df095a2e1c23a8fa68e9f3d8c1b18f730e121c141f58f0b078a1d2e37d86fd19ae1be467087051f72161c2d88cd88e3f0b2c05c462d8f020352253c18b25d10d0e38487070dfa0b3c1ff83630686129c2b18f11170a39fa253c6fb0dfa335c5c583c5053e39821a1c6fb0dfa0d0c7bb4287804a1bec37e8e3d1c8238dc8c88363094d07ae05181eb050e3ce41b1862d0e3e01444298f408e3f3cec79c87090e0e1bf416784bb1cd212a414f8b888c5b0a1c79c836301463cec38486fb0e0a1bf41f58ef7078a335c2b18f50850f028c0f5862d050d18d62418b888c5b01a44ab81cb0c6a1c7c1b182130e96130c316474b8c6a01442b188530ddd18b608880931eee042431680d48e3f01440368f670e3b158c377867383264ba231ac7090e0e0b3c25d863506c619cc3848707059e1bec37e8e6d1cfe158c5c58e650dde1c6e02a88528ddf1c2438283e7094919ce37d86fd09522e24675829f0ac63dda31ac6fb0df21bf47358f670ac612a46758d930732325a143c0a303d6255c384870507d60a1c08580690396024c1ff836304261574316c77d115a1f14141829b24f9157626180d50212041c77e43ff8e0a16cc37d8f551df23d9c1b2c3c50ac6168c69642878e0a1c2405183eb0e0e12ec37d86fd050e0d8c1b283438ac6294a143c7050b663d547358ef91ece12a41e285a31a3507ae4ab81cb0126009471d8e3d1c8201a408484c306c6084c06a877d115a1f14141829b053e0a747148e390132016c0f5810d016907ae1b1834281471a8c37e86ad0146038407681bf03d63b847758ed5012e01a4172828727123bbc9a89197052a133c7688e5d0536011c25481ab01f23b340eb8534850f0bfc94e41eb814603b407080250dfa07ac1438e4707fe19cc7ad43ff81460a1c0f58f990cfa277431980251c8e036c073836100a215921b0cf990e0e39c425d84a915210a1e0f580a301da038401286fd0cfa0d847268f4b050e3b0c1a283ff0ce63d8a1ffcfbb0df21bf41b1933318e10a1e33e83611f76009472680a301da038437e81d71f721c841ff83631ec60a641438f8487ff3ad47dc43a78c6633721b0c55d0cfa07ac22580a301da038437e81e1074e0a6431a80250df61be471d8e311caa4644729834506c10e9e1d3836307fe18b21d3cf691e723adc1a283a68c5b1bec37e8c6d18ca18cc992455d8146075c33e8b0b03d6112c0df80ed01c21bf4316855d0ce718d414c455d81261bf42ae83630ce63f0c78884cf0c66389408388ad0efa255406a46738ac61c6a316c7050b66009437d86f91caa46447298e370e42168c6f2455d8e0a16cc37d86f90dfa3be499e8f670b4632cc6f2839919e50d9637e8e7f0952293a1a1c7050b66009437d86fd2322394c71b85a319e507ae0f58f991e8619f44ee8f970bde1a8c355860f0df63e742b18aa883d71a8c051867d0d56183c07680e10df21bf40f58f4b1f764b141a18ec3068a31ac6668363072a3d8c7948c7a86871be438281d71e1616cc7dc85a30e4238020f5d385014619f45859287255a024c07680e10e121c1437e81d706861d3c1b2935105320a1c1f484a50ac63ccc788919703d639fa1b2c62d1ecd07ae25480fd008e4aea051c0250dfa028c04e82eb053207ac7198635014607ac33e8eef1daa3bac77091970d561a8c383860f1dd217bc2ae8ead068a12ec1b2455d83d6009471986fd014602741758299050e3b7a0f5c6fd014602741758299004a07ac723863503d63d0c33e89dd1f2e17bc35186ab0c1e028c13e88211f32465c38384bb09522a3a0f5c0930cfa1bf4051809d05d60a5414d919726a2072c2ae81ea8c6b044c317c0290042159623b808883d700940f58e4c8abb028c04e86fd05d60a640148ccf0042044c0798455011107ae0128e55099e38ec03481ea850f044c14343658df632d4665848319390d0e35186ab0c1e009437d86f91c763954725919106ca394a143c02900424b6a0f5c0251c7638e471482e5008e12a407e81aba6ba02b2051c0a30cfa19cc9c440a3a50a07ac33e9389068615940518f9913ba18cc22586fb27062aaa051c1ab0df21bf41b180a31e963b0c7dd8069042604841a28c7118da197c985826081470d8c0d586fb0dfa157408980a30c5e33e41438633068a3d4a317c3630aba044c24380a287ff121c1ff84a507fa0f7c7c944878ac64e341a28f5081470d8c37d86fd128a251c6328c6d090a0a1c319848702423d4c10981a302c21e4c44587510f920064141803b01460a6c05a8e828acb07ac9c2455f94660e5c525455d804a1bf471d8e31256e39521a1c67d271207ac0d58f5b1ec63ce475b8f69068a133c1a181a3004a38f4089806d0e0e03f473580510aba12dc23a80888abb014404c8113016d0e9e37d86f91ece4cf41b0c72119710d0e7b48e190df61aac35186ef0df21bf47b0860f12d631ac65a8ccd19960d842b2855d0e3a) (q (ReplayFast.packedGroup 6 0x1548ce426b80e209aa3c8c0251ca91e2e0128e528f0b00947264781804a392a3bfc0251c811df60128e3c8ef7009471d4769804a38e23a9c0251c6d1d3e0128e308e970094716471f804a38a238ec0251c651a6e0128e468c6b195c38b461b80de075c0c481668abb075c03781810fb51556049811d034d137e3b4889b0fb20c52253c7e511221f42252c7430b59127e1c682ca893701bc0eb818702cd121e32d82ca87fb0b6c08283c506190fb603781d7030e126a1f2c05100de129a1d3c26d06210d960e58069068a4d2a1a1c09306850d8694787fe868706b414493390f410a861f6870f07c9030e03b8f1f00ee1be437e83b924720a8434d807724a21bec0618aaa854301dc9288edf00ee0a8492886f90dfa0ee437d8f59063e294c13f8a0a854301dc92880c2850f200c413428380aa47220d2c0530aa901de03b80d58d4648a499040a3804a3912042c235230d01de051935500ee3bac9c481a51dd201ac26583f90506035476d8ee11dbe0094719811126aa3b5c170928500e2064c38d80851da2007c01d805100ae0a741d38e5d1dca3ab407d84ab039e06aa06ad355250a3b8476681c5034a3ba40358ed705c23b6c08280d50efe226c40d83c505f601c4143821524f20992143cedb034a3ba403582fb26aa3b5c9428ed1053a180c977428380ee028c9aa867d271101de1438f7d050e028c03b82831ede0094723811126aa3d6c7cc80710e121c1c0c9871b010a3c8c165805100ae0a7473883431f290a0e01282831c8d0a1e1b0807701460d9414383fd07fe0a847c943ff85f601c4301826887fb1c140c985ad04090a1e03b83650222028c14380710e121c141f38193011a0214010807106b2186c13343a780e2075c0b3436586c20d8c1438077252e028c1d3802126aa0d9408680990e121c1c1d38215059602d21d3c2fb024701c40914365804a390472687090df61c1c37e82cf1c520a7c5c78b8b097618d21b0c07701464d5414380711eb2009471e81111ec63d54384870703261c6c04282cb00a2015c7358e651ebe0d0e25e84ab140d0a861d38f84850f028c03b867d050e0a0e038848705050a1e9aa802507fa3952141c11505da01c4141826884bf075c07941238c06099203bc25f1f32028c9aa928506c24a5c0918f0503823dbc0829355093e06947cb806b01aa1e04445885700ee3e7212fc7050e120d841f580a326aa097c7b98f0b1ec60f141b1874a8503060c29b425f86c24a5c05181a505f60d84382870907d60a1c0e59355093e4a14038870704be039406f834307fe0a843a780510aba1df43bf88ad11361e743e2881b26ce0a04044826508f2085425b871e85034d540d282a1039601c42f4828108ba0222140c4c3089e3ed4784856302120a02143d355050d0d861b28f9901464d547ad867d13ba18cc0128e4702263c1403887050e0e0d84028808908f23e6c2da84b71f2a16a42518d9886cb0d940128e4d094a028a1b2c0a326aa4a1433e8365094b044c176807104d20a0c243c02125250e9622b853686cb072c9aa8eb1004a1bf472a8e3d099e18cc1b189551c4a22b43be834701a90c4e06a87811116215c2c842a18e0a16cc37e806b1ec23ed478483630b46254a0d2c4db0fe9028e15081a51dd6025c0518ee11daa255c1898edf1db6009471987090df21c1c37e871b090e3b4476b82cb04da0a741d243139dc217b476d80691dda4a6c0128e3300da1c2438283c307ce1c6c768826d094a0d9472e42a1834a3bac0518ee112ae3b6c384870507d63b3494b8ee11daa1a6c189848505410c4e04b8105038a01a406a8781111620043bd88ab0faa0f1437e8e5b06260a6c26f8ed70ce702748c444df804a38cc036869b0dfa09fc14f83a11cba095408584df19b5069605181a51f3219cc7a18f9d0ac63df47b780251c8e1c6c791826d090e3dbc79187090df61c1c7ad82cb053a2b6a339c1a501463e643398f428ddf0bdc33d46739e0a07040498f6f020a01a416c8f9d099a03543c0888b10ae01da1d3c6fd06c60e9a243c11100da027437e81930e36121c04243fd804a38f48c883fd1ca5129615280fb244d121e010805126820a5a1b2c0510ce507ae04e87090e0e1bf49378294834b1c1405192ed0146009438487070dfa07ac04e82f7052a0a640108029042e0b4c1b28487034a39343398f84890f1c1c38480a303d6027417b86fd052a0a6410b82d306ca0434105802912ae1be4077867b0bd2121c26f81d7004a38ec96f8e3100d209740908345269106963838709014607ac04e82f70dfa0a5414c821705a60d9408680290042255c0e58093034a03cc26d92ad094a1c7433980c30ddd1c7637e82f7013a0a6410b82950536009471d810925be4892252c0251c821c747bb436583d61bf417b809d0532085c14a829b0146255c0e5809306ca3d2c7b98f2d1e1601a413683c5020a06949134365814607ac04e82f70dfa0a6410b820b0052008437c836501b603bc33d84870506009471d8e3725924b7c03483c52385121e0148021004a0a0c72043658e0e1c2404e82f70dfa0a5414c821705a6082c014802105360694382870907d6255c0e580930df61d3c3a9810b01e6136c2d992ad090e3bdc1b28f50890f024c0e589570aba1dfc44d87b70e0a1c241f58785094a158c2438f3304da096a3c2c0930396) (ReplayFast.packedGroup 6 0x10dc2f34eb98ff2477498c4eb78826149275ac327067915ae2c3856a9d6320fc45386e49d5b1b2c3724eab913e1b92751c7450e2d3a862e385c500713a6e27f85709d2314142b94e8b86324e2a743c38b0e2d38ee2bd8e3a9d0719dc0794e7fa6560f22157c7d3055d39ee1b987169ce31b7c3974e6d90ae1fca735c391079139a638186850dc93996457832b259e0db2730c31f0d053976195836c9cb7085c1494e55812e025471e4e538dca3936450887a9c97481c3724e419c822132723c36d1c8b1fe4720c8a10dc938f62dd863c9c7713c42b64e3985ea0dec97b4e378dbe1cca719c069103e4ac491b92b3001e0972718c099021a03ca716c01f048538a602e80b69c4f39dc96693369c4b113c3c6807e87430b6c1e283a09c431b1412444638086118c2278e1f8f1a01f270ec051016d126e097849a9c37076c09781b49c33044c70bc057233538560c281669c0314142b84def81fa012425680ac9b274abc3ca4783822a1e0a6afc5cd0d6d34ce08a8200881b0b0c38b43e3881a102c35b4365868a0d94921825a87bb0f8c1ee87169a5b13f42924d1b8cea1caa685c20d254e488412d4d098e8a0fa267ec47308b533de263882299eb01bc0ef80f299e70f6438b4ceb8dbe1ce43974ce988e201f4671c76f104213b2670c05f11551e0e0eb83df0f0533760ef82ef07a20eda4eec05313b9336e2bc87da99af0604100425f80de097a667c5530359332e39d872c9167083c14288b3047932e627e842c996b16a42734c9d87e611323d4c1ed01561dcc3d44c978f121dd263ec32b06cd31c625680aa98db49fc1664c6b86761f8440383c698cb16a40f64b8b843609225c3d2d5058f46cc3a842c5858e0b1438b43d587aa1c5a5c2c82324b12c8628c814293bb06449324317a5aa0c5c0d4495592aa0eda27ac4f50ea11dde3bb80a892eb0d7c0d3496ba5b201fa4b4c4db0802116a4abc05524c9255617e872a92a70f4c1aa4951824e059a166c1c902424b52164c2cd0e2a0b224a7c40108e611124a4d1ab0bbd251e1af83c3076d2516200844492674a3c96a44078e06202c1e44405880e101435b48bf839a208a45dc73911731b7c39548b780f61d9493f92d4916b1fac3ef48b38f661f1a458c57d0fe922b602992648f731ee48d981609157049c451c18502951f560b887d491374a3c0b041ab812206aa44cc06924611c9e3788726912f01cc8d845938996164a3abc06b0ead22560e1927a8a6714cc29a489382064a7a448c4c71291223e16d8e5a891f025c24741a385ca068a446c6f12585222e048934e87771bc41dd48838dfa47322b2c0730ac9056e0e1815a90fb131469948778122253a439c6f725a121c637b930290db1bc471348678de247e2432c6fd239501fe032807e80f7019403d407d80ca01f2040c065010118fe379863e8c7b1bcc31e46398de618e231bc6f30c6d15ae37a856a8acf1bd42b345dd8d7a17722efc6bd0bbd069e04981a684b701a412d40ad812202b2142c095050906a604981a8835b024c0d6444f80d6113a054c0910151122e04b848a889b01ac226445380d6114a228c06b08a10986034826084bb01a412e416180ce05820aec06702b9057e033815e82b3019c0ac4489812e1222246c097091902ae04880aa815f0244057433f8d820cfa19ec6c106790d0636083408a471afc29145218d7e148228fc6bf0a3d0cee360833a8513025414446e78d761b9a391c6f10e450d9e37b83668adb1bd42b645698dea15a21b6c6f706d90dae37b836a86d31bdc1b446eb8d761baa28ec6bf0a391c9637887248bc31af42f045d78d7a175a2ecc6bd0bb1069603781a490bf228c44b485d914621c23f7c8a30fdd216e45188648feb22cc3fa474d91361d323d9c89b0f651e2644d8788904722ac936480d9156208a405c80d10151ff640687fc8fd320343f447d3901a1f4a3e0c80d0f811e66406879890b3217c42e485190be214241fc85f107d20ae42f882a90af224443e4847912221ca414c8911051211644888668eab22fc3aa4837917e21da41ac8bf10d9200e401888e904f200c42d48259006211a410c8031069205640188149037216444644fb911613ea40bc88b10ad204644588448f5b222c3d64801915a20423d8c8ad0f611c0e45d87028fff22e438147f591621c0a3f9c8b70e051f6e45a87028d2f226434b475591261a5a327c8830c9d13ee41b84fa80331d5400c47518ea200623a6c74d00311f560908067241d15560e085548fa3042c02892648f9301c494947c58d824c4a3ddc6db24091ede37c87f28f4302748ea42b9813a0ae224bc09f092d02f604c80bc8173026405c4499813e126224ec09f0939099e038826684cb01c4132426980e209a214cc09d05310a4604e8290852702741494295813a0a5214bc09d052d1cce37c87328e631be4398472d8df21cb21c0c6fd07011cae37c872a8e5f1be439745278d8e149a2b9c6fb0ae515d637d85748ae31bec2b8445b80e6116a0b3c06f02cd021e0368086811b01b404640b7813202da05ac099016902ee04c80ba8bcf1b142f3452b8d8e14aa292c6c70a4914a63638528811301b404446ed8d861bb21c3c6fd070d0e0e37e838286ff1bf41bf479d813645ea0dbc09b036d06d604d81b48aef1bec2bb40c388fa030a2f6c1cb0bd9009601292d68f27))))) (q (q (q (ReplayFast.packedGroup 6 0x25ac41852a180a2042c043529f89b6116a68dc7371a354a762018496a53708843cd52978ac606b2949c1d305d24e42948c06703a24c7a946c3d307b60dfa943c10d01694a1628384110d6d49f616f8260a4f7073c0b05279839204840b58316a4df042c044526d850a1f34401866a849f093c33552699cfe1baa930c1ff0b6549667188e26a4ab13642088498a4a31ce42d6524d8fe6492e42b8636a48b215c427523f906e1f7a917ca29132204fc54d521b80e2099401780f2a37b227c43185d6a2471bf41c48716a23b19c488dc6dd0e55438632490e0a22f1d1c8de50f180a6022a876c41d21d716ec2eb50e98d121a2c91750e58a0a15c4788853aa1c3106c2eb50c183b23da2834c5790b0e159a498c3970791029636080a4924b44dc8a48633229d2466240808e920300f40d548ed82760cfa047c08f11d923ee2a492028f6f1b743db457587221cb2047c575011e247a47ac2a520d1236e11885e0811f023c8b6457591ce236c2ba8911120224c436786bb0dee416c47a857d242518ee44f86e68aeb236c47d87450aea416c47a457592620cc435d86f70b0622bc41b891904fe3f041c88399124a15d4480863b0cba1cc234bc69720c320fc28e505f907e1a5a498c6471231023e0478930a0b7194c9255059867a250e3f488a90dc924c624088da924f197439649098132007404e802f04920b4246ac5d9119721143f24481871a026404e831f243511fe194833c811f023c47643a58dc20e92127c81b263d038e8ee87c481c308dc8c340a78d760e641dd408f91e2023c1e983df126102968d487c4811f23c414d80e1003a00bc12190591286242491f80e3005e1e6c04f8099011e02743a292450ca6194448c8927222e447482f910b21e2432416c88e71196235447a847f0902029405381c30242093c92f5059928648fc071802f0f3602741f083d1248a1944493911b11cd252e44f87e10f89242691f894301c600bc3cd829b013e026404e809b20b6430487290ed1212438415290e907c20f4492290eb0ca60d14254894a92870f341ec893185360074017824301c61e6c04c809d11ce2354470822f20b2446c1b19061053e448a493c927045e08dc4984927924e08c44a1524b813e026425d52498b761762922c717003a00bc710809d11c2235448c822f04fe3c5a070c0e301c2027c37c83c100ed48fe13f8918a237446c8648345221548e62a0923189e2147a488c09f01362442917c51f24570cf4871c7e91081416604c809d01364164870829f21c5244627f857692130074017824291e323c4484802d01c2059c488916d123d24461a9891e91e323c448488ed01c2055c07183b711ce0cc448f88d511c248ac1a687ed0fc20cec11a861d122148ae36d86d3124a1cd439745f98bf21ada8c4c73d231123c648488ed005a03844788166a44f3884168521b8caa0b3a8cfc8570ff523c6473891f07260e64478919f06a64622907c8570c7148361689205803a00bc1244e6d9cda18e28fcc34d23c7470c37351d58dee1fd27e0c6f71f81472e2788587231d24262ba89091201467636791ca9213467475f88ed1212239c0ab86cf06621aec37b88fb11e213c42bd8393069a1fb43fb93170fea45c4315891892130384016816712123cce3a38f32a39b478c4614909a33a23b44738ebf0d9e0cc435d86f7121223ec470857909e214fc374889f0fc220ec98b87f50f8a14742db86410ba208a420985e71221472e1a691c98dca470e3b088a8a363161c2b44575813e026c2ba519f91e21cec492519d91c204ec476832b11ce466e3679197867a44263f49108a32300f403e934d10ed462e3678331072647d28c4c6db0dd946061c6831f07dd3bf677e851ca2f7218c3fa868d0bb145b636d87410dd9442645486e6a20f0bb47dc4b1f966e2ca420d8b1e9f871bc4323865f24193f06323827f115e4b3c1b34fbf8446089435b4fbb812a0b5c98f4fb9842a099267ec40119f93ede2f784509f6b3a4499b4fb1812e13344114faf8b3e16527d3cfa70b3e16a48844fa7a2da168c8834f9f83ba0dec0da4f9d8da21c927cdc1151f3307640794f97842e0a427cac11112ad22f645e889c9f2746143734f7380de3dca7c7c5bb0bbd3e167b480f3013647027c1c4a90946411a70fce1f08993df6826817520693dde1aa86ec9ee701cc29c435189b61caa1a4c3490d160d427b8c56309113dbe02f8150964301345904f6d8c6619b27b4c09d05ea03ca7b3c11b024240da7b1c06724993d8603185e504913d7e10782a3268d0c7618e838d0cb63d6e05882ce9eb3179c32b865901793d5616b820f053a0a127a9c0f101be099401080889e23135c7884f5183864a440af4f4b83ba0dec17a83b69e930dec3d04f47872209f41bf4f43a3ba202279dc3991e731ba48bf91f29e6707f42da4f2d8b721762794c7410e2d055609481b4829f055400f814e9e47104c28e4f1f89fe10b278dc2f5077d3c4e27f85249e23102422d4f0b90b621ea224c6510e2d10fe21f802308913c2639e87169e0b0ca43f4833a9dfb20fc3ff45ab8b0e15e42d54ef989fe149a77bc6431ca93bb641d88630bae1a4428e4ee589fe14a2770c39506d53b7e21b85289db714fc3724ed1886614aa766c7470b593b2e3a185b49d930ca41cb834c9d871fcc760c8570c793afe27e85269d7b) (q (ReplayFast.packedGroup 6 0x1c5a9e4c6f3115e4b3c41b863d0d2616ec1b68a56a72f2b2c903c6f121171b2c7254fa7a40e1baa606cf9f0d321cbc34182f70cf618046068e1b0a753036147939700712fee15b856f03421bec13e847d279200cc0d9812f025206bc14c82f717f61a0a604c59f0b523e9c28c908a97f7501435f87450e6e1cf410394071812303445792cf106e2fec31e86930b760db45fc4c09a812302436586cf17e94f2615b8f9f02a64f243418e3727a61c2c35f81a104fa027c23e87450e7a237401c8fbf05160a3c36480f31c360754a038c09181a22bc3fa92cf106e227c5fd86e50c7a16ec62a4c0998125024372889f0fee2fec3218bf91dc2315a5fdcbfb1dc2317aa04cc550c863172604cc090c863012a03c9b727da065c23b8538a80b1bdc3798bfaa8073c342d18fbca7930af417b8f9f013e500c38587370cf623749e454038e2e1a64397867b0c024e5c079940183b614ea9ffc3571f0d4fb629e853f18394f4e37886f318bd30363a28c0b181230146068ead0b76393431e53cb91423ab24dbc53f0a8226da9e4c0390dc23efa951c10325453cee3698f3aa77f040c9e547b589a21ed2913c711244d4aee08192ba9ecb03fc7b24faf898e3eba1b2c2e506c9164e0818592a763190c9e9536d808e4db291cc57b24714a5e0e69296a1db190c8764fb789a63eda638c0fd18e13e6e1778f9a8ad715e42b54891820e2242447c105111d123e267848e911700f444543bb8d760eea937c21f04cd460603193c89f1f130c9df4f37821e4ec2777c74523013bae3218f8e9dd30e5c4334ed78226159243bc0f710ed21961c488649dab024c37d80971dd6471c77480951dae4d5476a8f371dde1aac35193ec85730bd415c511d8e6e4472028c05124dd4ff61a9916ca3d31cd48f453f3816e01749f942af8122025448b88d9055e243a9fdc4030a514fe62de863c8eaf17bc3ab53f78ae61ad48e053f58126025472e53f380460164772849ca7e31c342d653ef81ba037c149803709314fb62f7860f12254fae36086f70fe54fa6354837ea7cf04ec1a053e591421b9a72ac2150f350abe72a8237055e22029f1c2310c963cb29f0c2ed04d14f7e019801f04914dd69ba80030022387a665c6df19954f76093801f006a4f6e75f8444a7b308541334e25802211321fec29d07f91d5e7128756a4fb084c93e53d78dbe141429853d580be054a9e8c57b27a14f4e2108f8ea7a3160c54453cf9316261c2a18996a79b04542d74883a3820acc4414b1d8842107458e53cb88e216a42764e1d821638729e4c2b3278f179410b8246a78b13fc2b941ab81fa13240d544058d6e10149e1c5cb00714f063a28682a77f0fd42518488a77b0f041df838923814eee300929ea24b3efc14c5111a22209c48924cd783ae043466b53b9825e4bc29dbd3b7277227f411a8a0ea77308bc1188a28a76f277c4f9823713c14ed6011814a9c2b049c70a53b383be0efa9d8c2b7275f017405a525f88d612b402480fd098a0fcc95588192562200441884230a82139a090c0930242072492f47b5812601ac0e687b525554eb61f984c51bde1dd49d5d2b108994ea602b8479010d4e9e101911704014e9632485d6a37b1b342dc91bd0dcd4e8e1948762a74319248c3539f8b721b9c44f8863262e1bfc2eb52a58bde4a929cec57b09e2147295bc20d256d4e6e09d8ebea72f01cc03793958d3e4e4634c853a85730dc415c538d83864e329c7c2430bcd3eee9a387cb1f754e360828f62a7171cdc38b53898386046c96a538783a24b529c1cef908814e061ca934aa24b09bc8924933823624ca9bec073003600a47108f26a6f7011407c80aaa6f301140a14c97808a03e464b53778d6214a29b9c6471c954dc6370853aa6db0a940564cf3914a1baa206c68108190f861f08cf2a6d7098c41084eaa6cf09fc8b8475f8ebe1baa9b0c07300de4c8a9afc7e906814d76354853aa6af040413882d926a3208c7b18765000a01ea9a7c2131131178632582370682232c2f052bd85be4af2685c26f1a154d2e45e8d468faf08f418887b10fad0976971825ca56f09b495b534982e6070c0f85341a21211fa061c0c30f0948c62bd9230a67f250c98c533d8d160cf299dc89f0fc211fa99cc6e50eaa2272999c81d256246cc959800d25a94c962dd86430bb14c8e35893218d4a14da98ec38d1d454c6e3a29122a62b1f841a050df8386437a224c6c5089141fe0b8907ea62713f476f530f8d961c8a7a8c34505ca3d42981c0eb00564c0a927c1c9249d4c2e44f93098fc20cea983c2350f89325e0558c9702854c0e3298498a5ff457c8114e25802e001c71248db8c96236a97ec5790e4d457e233846d22bd4bde3b2926b08994bce32c8716a27b04fc2914c6b865231aa231c3f308c54446888827322794bbe039806f0a6d4bb6136826f20394bae465833aa5d309c40bd90909fcf3f9c0b78fd4a5cf1b6c039806f09fa14da972c80108453fa681281731fd11ee63dc8260a5c30e5c43383c725bf202c46452db85660c9296bc3ad25a70e241f552d1a1c64c62964c27104de4482962c8992587005c22952c180520922913c713244d4aee3b5881d08ce113495cc00900f90e860e283a0a56f0b6444c47578eae09728fac1c9039647d2957c38b07014aae1f9846108994aa610692a585ce0972951c4e712d7) (ReplayFast.packedGroup 6 0x29042c38f38922b515c85889152142424c1368b4ca8af066494a4961920209f44b08c431896317462f94558b0e4d2aa29c1df255e51463548530a89f0adc966544da11634d2a23c36b266e100ca2384be9e131b0c784544b80460922a23c36b266e00d40db81d503b60df40d0802302a6100c208840f07161bf48e3827d08fa0aec7ac943d1d96511c9c8870b0e7a1adc36494498d82422c54d8aa715622afc71d8c091c81511e9c8870b0e7a1adc54f86c9288b2aac5648e3b2887479c37354418e6e1cbca1fc6990e2d50f613e93910e7a42de48090b69d8316ec760884ea7234e4438b543ba116311aa1bc38b051a1d1418f9425266e00ac01a8403286e12fc18f94250dfa027c05880f3263a0eaca1cc6a1255d50de1bd81b703aa0faaa12c4d92781508622b93d6805300a407482989e531b0c79451ef9cba47bc3e2436b86d63a42586cb0d280d22f645e86e4a82b1a0c15a8716a80f16f432f863ea80b085c2f35361853203a401c533ba6761ba28b4c857118b231439251519cfe1ba286ec43b0482179a1b5c36b1d331d0c1b64c0381b202c474c4b0d90be21ea1b6c49306da21ca480c6bb0d7e30e2439d4170b6607540da8033004e0a6478193608e67075407946b9863e4f021b6c56f0926125437d809f071606cc147871712022fec01c80b10b6612fc08a8b0c86d7068413e86b9280a0db4387863d06d61d1439b8a55157229a472e83950fee21cc4038229078e0bfc169436b88fa09f439987451806312c5fb827d0e6e1cf46278c4d072a1b2c1b587fd11921c94606c65f0c223122399cc0d0d821ccc55a463d892a027c31e8f73051e06cc01c843b097d18f614781b30e1e124c24a827d013e11f431e90dc961b018c169496f8fea25b644f8d468e67422c558463d92de24f4a12896c86db501435c84930df6027c8a8941728160db43628717056a50521b6c09f0926505ca0584950df611f4a10943704fa3034a0e84bf088a12fc209941d2832507ca0b8e1b034209f4250829b22d2501ca0882b50e2e0d5c0cc92650e664a5491786430b7618f443d888110b61ff4775823506720db45865437813e124ca0b940b1ce15086a0e86fb0ade125404f86db284150d609f898e8e67395c74780690e65501635c801b28093b0e3798ec2a867393490154319c9a45e2a07c53d0a7e2a0a6b7c53d0a7e35ba490c6cb230d006e23e84bf003650bc13e940f284d006e00d84bf124250be3878681285b17941694921a83a5064a0b8e1b08fa1d14a08942d0d7e09f439e892121160d5c0cc922f122924861ab8199124150b623e827d28571afc85bca2d12c3422c5144921a52a245684385a3216d10c69ef82d2803712fc249849504fa027c0d9828f00362584a15892080370a3c0d984bf092a027ca1584bf0e1e124c24a809f00361afc14781b3097e125413e809f08fa10c401c890d21162452a15c43b28533dcc01c5427986630dc4b2c6bd2115258604f847d085e10c401c893b12ca2584a12c6c121152486387809f0037111400d806312422feaa02d151282e5074a02542383ce25faa10c6c30c2e50828b4c31f22d150867df82990b9a03a435b81350071507e10e82f3053145a61c69168a83b008400f829901da06d2a0bc0dd01b60a6401981b4a80b124c37d94050d8a1c5c15a9416a8371b5c39754198252054aa0bc09f2816505673894138d060bdc308867aa80b027c249940b0d7212fc8a884950df61114a0282b51ce2501aa08c1d5040d501e34186190ddd501604f871722d20bac14c802901e60754787516985a6456e10b8248a2a31ae42b78493092a1bec04f838b03660a3c38b890121bb2fec74cc0391ccb12fc031892186420b4a480c69925dd1cce7548e991d1e38ac26380fd03a60b9448046b98ade068424984950df609f404f847d05360aec15b84b3057a02cc058940b12421ae4385890517f6386c73285e70d4a170c89282d505ee0bcc3998ab514aa240c55c8ab3147e197c1cc915121ba456c8b484c704aa074408492249ccb30343608e64981b311ca02940718951ae604f86fb04fa11f438b86b90d8a24145fd8c0d03421b1435c827d1ccb2ad45588a550c8639929b0c2f70d0530366239405181a312a5fdc28d036203ca490c2bb12424d8470d94110bce1a942e18bfaa82309f423e9409281f1b0454f940d8de6303454d4f0fa806167c2d48f0ea8170bd47cf81dd004e03caa04cc33186e5014a03c6bd18194d8613e809f08fa06cc147803912ca24ec360908b12c24d842f3508b8de63036321908a92430aec4908c0d0bcd42f684485a321794f269b08038981b170c11286a5013e4d8401c812f17f7187c87249218d7e0af415b81a104fa11f45fd8921006606cc09481af05320bdc9e0820718124f24606864314ae1a0c19587370e7a0db45608abf27974f2c3fc4c0d94b60cac1b686830ff21cdc39e88a115963ab4564451f8a3e1a5419e492182a6248460653c99cca296c52b86f32115399637b8e64a11716ec76149218e161afc2b781a10df609f404f847d0e8a1cdc39e8921036a039c0ea803918123efc36494072792422aa03d08b0c86295c55f8e478656391a845ca6f15922b2c52d83950dca47941b549218d7e0a340d880f3040e30244869407122a1bcc490908b1235501e3218914981b15bc37d809f181a))) (q (ReplayFast.packedGroup 6 0xddc0ec86b7119e3ce20f0d3370056027c14680f3081e471c466945303c1233699b840f0056471c04f8960889f1a0c74386ef0c063b8c7738ecf1db217a4769845f04da38cc227463d803618f400d8e47283223349f2837d0056471c1c5828d0dfa0dac049827d013e11f42488f09266e03cc20784110806076ca1e93910e161adc467c6c92892245a466c01b286d18f606d936080370a3c1c586fd013e125474881b30c7a1b1438b801b057612cc05993c90bcd006e00d8e908c7b3a440d98493092a0a3c1c5836b04fa027c23e88cd00722fec0598e648037006c31e48cd919a25944674e878dfa3a1aa42c55d0a71502e37c940aa9074c6419e832918d106be0d79417218200ac8e386c709fa14c4292944d0d4612cc10b94150e1e1a04169547d813e00aca15917728e310dc2925417851e027c0d7802b285645dca0b53fb813e00e40a593faa89b32e404f85250a7210e420193dd0071505e0d7828f282d50ae21c80b3097d507607783bea82f00ac04f842d0a4a149c21c84030072049c2994e5d813e3974292540b8dbe1ada9f2c1d5040e4d860db80df006a4cda72ec403007204a42934e47803e008c67fc1b701de4cda439c38d1e5110c643d885b21d5089635d86bd18a906be27f857328fa124ca0b8029044a00cc0d7812905323c0c29482f7086e12cc341870f0861089637d86c7263a13fc2b9947d013e5074a0581a1092a09f423e9361085a089410b8fbf1d7a1b2443987430e7a33fc23e948290e713fc2b9947d283a10b424a84930d8e1bec04f93611f7e1b2410b82251d7a4c74a0581a104fa11f438b8873056a51c4a418cff8d8239744b28abf14fa391c6fe944d285633fa723c5491c8e295a72ecac914b639749f287f8a90728b44b28a28a8e31b643778682a81713fc2b9947d0926125437d809f282e5074a059483006651c414c54838d8e027c9b086df1f7d52061c99150a8ff1cd4a0d547d8926125404f8f7328f151ee1cb9150a8f306cc1478bfb007202c421c84bea8ef059429c4f8587160a340158d1b0e5e4cdc1bb83b508063e1405884bea86350c4a03547582760cf2075c13f067900ae01580eaa8e71b0c39f87168a0f141c01c5353a6a61b92a37cdf70a8618646b04e3d8c8638f2a17c35d1e393b0636983970e492c3636786e6961731546308ec1189903ae0759336922b1cec395436b86d624545868b0aa47b1b842984e618dc2183a63ec6f30b7a1b3498b863a961b1b0413e847d077a48f48458a9b077a398491e847d04fa1b048458aa709e22b0452b832b161a2aec30c861714fa2afc2a18ead2812227c91787f7109631f4a16839515623ccc5354b0d8de616f43688b0ca47b2a7c1de8e611556430413e923d15922b2c52d86b914de50ae1ca8d4723ca31f291ec4f10dea1b0430b862113ee2a0455e8acb14b62b0c11a841d065616e4368923d0bb9502698c91ff1a8d398686087371c6e0bd414c8037266e03bc73083b6a183136417b946e961724541b59409077b0ef407885eda66e104420190c0877b187ca1586c5283e471c250829b053200840198037044a085c0a993370bce037c07784d909660224a178683056a0c7c38b83bd0e961e449568b0b0d361c7c2f68045035550aea15829905ea51c617b8e36a8571cdc37c86c5006e4cdc26c9414a81309f423e942b281151be14c8037266d3906720942ca8db14fc2a18d64a8b347c439248c58da2197ca03887f10ae0e44462487f89e21bcc2de86d1280e21ec43f885f10a20c9ca2c8e3aa8d7076c09781b6a8d314fc725451f8dca227c3f0883b0a3d519e98586eaa8cb1bc44b754639c2637c43789456a8c31b2ca2fd3e510f53b06760942c9db71bcc360908b0fea3b0c55f889f0d0e3b6aa2ec7f50fb6227c8ee933da67a1b9aa2dd285266d51660d092aea8af4634a165245a48a50b2a2ac6db0a61513e43d91dd0681511e3ef833aa88b04fc4cc5443881e00d436d81670a7550fe2de8ec2922b0dac2488914a62b4c5444f543b955613c4834884d1142351c564542d89e241a2a06c4f120d21b2ca2153218dbe346a85bc039066a310e28486b68d4b1b5c68d449189b2124407780df01d60e2c37e86b10d4a50dc8e390b7051a0efc19a92af025e14e241ccc431896317462f84f10a7e41a441c851ca16f50dc0db828d0d021bf41c587170d424c82358cd1b0e6e50fa352c6fd07163c24a1b828f051a471c04f847d0d061c2c39b8743040e503425f82bb016600e485b85e70d621a94a1654398cbe0eeaa16c3bf066a4abc097853aa16f0cd414690b726430efc9574985827e261285bc3350dfa09f40d094190f3a04bc85b93210d6e1b24a249445153d5036259942d05a6018c124491586d624548f3d44f266d24561b593370806104448a90c18bce42c615d84be922b0a3c1b593370046092448a4961851a258407950938dfa0ed4a20491588fa0dac8e39437266e00ac2078403006a008c0a994470dfa0e2c78482d3013e0a3405880f31b72245279cc27d120228b4a1d8a25145e28c450c8a23181213c437491e720d136e61c586fd0e863b2c38b90c1287124561c582d3016224544b0d0c103ae4d749574915851e0a3413e945303c20e441da879b06ae25843608915281a37646eb8db928aa370a48ac6c1122a422c5588ac1181214ec3648aa7157e) (q (ReplayFast.packedGroup 6 0x24124b0c0f101be2582a18c5bd0cbe18da9fbc6470c8a2d8a9c7c4210b761bcc977c7db10b64e92782cf050e05302630b8aba980708dc21091ac975f300c3258649175d300e5ec864d1b412eae323864517552fee39e80f112c30c947ad49058822100c9c748f78bce187c220444f8dfa0e2c604844f0e6e51048498e870d3e1a642b9872b06f64bbc4b0444f9812124c24a844f1e721bf41c58f090e02027c5fd93f7036224145518aa1153e23dc36582b51d16300c54d49058e0215fc37e838b1e12027c2528905156a2adc55c82b51d161b2c5588c03859616ec114918697f7302424984951e720e2c04f828f180650c447b8bfaa863113c2bf8c09013e0e2c79c8495051e300c24984a5120a2fee5fd8e90a84f509c54385811531509e2c1857f1515505602d80b69813258c2278c09150e1604a09c4a5153130262c1857f18122a2a9e4d3e527920efa58cc2351631504611a8b58963708d458d444f8036258c9eb844ea8030bfc16550e98a7e28fa2b7c53f0a3d113e1c5801b089e4f249f2856f12c60e2c39c4d1d8c8a190c68e451fa1d2147a9f4c6450c86309a39cc7390a620efc9f4496f8de61afc6268c4f184a19144b753e581ba03c418c8499059e008c05b53c98e8a0c7c7ad82cb059e126402d8037016e037435c93930cf515be35a856f07094e5e3088a2aa7231b2c29f86f30d7e392a9b0c6450c8636529aec6450c86368a98ec53f23ce4b32985c421274a461475652cd8d7e3e9a8f3c6450c862a3247dc65f03c1113e22786c511f61cdc74348fb8036113c30e91e70d8a478413e8611153e11f496686c111f636147228dd291f71b0423e88fb1c8a2a7247dc47d1b0e35f46c094070c3e21ec6a588a111f54b364808c211c8a30d28f3c01b089e479c36291e11522187c926cab509c62a028f3c44f0d8a478400d924d23cd4b062de8a7ea49b184423e827d0d7e4b0413e847d0c2249328f3c27d08fa184430f91e715254b067228ac4a49b191437986bf249a2b1c55992598d9651a2926c6bf1c89479e54a8a8b151e50c453a51e18e863a1a7adc4d90d053ce628681b30ae53b9e11a8f2c9dc71bf41d694409db71aa44324ed98a0a48f2227c01b12c64f5c2274ecf884246f26dcc6492379113e13e801b12c611f422785051b723b3c4b28d831bb2192476994551bad3b4e36094649d9f1b046bf8dcb1c8a48f46e44db98a0a113c13e801b12c611f46dc89651d9e14c434c86db1d0e1d0c564853f15693b3ea2a89650d822a443249397159136e6282844f04fa006c4b1847d1d9e14c434c86db1d0e1d0c6dc8e0d0a7e37e2767ca8d157a1b043798e450c8a3b0c3ff8691107e147420c8a7d1d33186455d4e658d82392a722c645287d36e65468ab10c8a3b6a227c38b0dfa3c2400d8963089e30263a18e87119f1a7c34c8530889f11f400d827d089e509c35f88cf1896314c62f8c290a7e3022467c6bf2116233c29f8c469813192490348cf919e422c9038c5692c7102426b8498919f19144b28c26889f31544b28c5c81d3136433d401b803603a48e3838b119e113a4b0c09f09b20bf4063444f80360e2c07491c7089e470435a945092834fa439748cf81de4cdc20787398e7207740ef88cda6ba470239cc37f07061aa4a0045eda3c250b2227c6fd0716006c07483bd036e00d419a933706fe03c435883be877b0e2c37e8745063e0b2c1679425058a4cdc3508035070a0dfc18ec1dd036d03a600d80e9013e0e2c24a849327ee06cc0d88f73056b3a2c1b5823f059503a600d838b27ee06c424984a5077a03a454f88f70d820e2c04f8e8b059608a431f8a9a81d3006c1c593f703620ad418e844f01d217b41df837e8bdb0e2c9fb807300de15bc9ae444f813e006c249838b27ee06c415a831d094a0ef40d9856f0dfa3c2424a8e8b018e0dac16582cf01ba086411493d5096650441bf844f0e16086c36485ed0d8218fc5608abf148212446a3463f8de616ec321863da35617622f6cab51812291456486e509230ca4985444f9d16031c17e8682877b288c04f801b09260e2c9fb82b5145a1bf4784890127a606c41de8c47127a16ec3218e8b0fe60b2c42282290bb10ef67b9801b0716027c24986fd1e124fdc0d981b1056a0c7451689011d16031c16582cf01ba4f542599411181228c45148a2f06db190c903436b9d1600e405982ce863b124c1c586fd013e4c7418f831d0d3e1a8416582cf0ae60dfc05981b107524b0407942b58dfa0e2c249801b013e424c39b944107663a1c34f869925de031a0f0c6f30b76190c92640c79d163d6c079401b803607841de80c683c3031c24986fb06d6006c23e836d03c21b143a18717056a504a1b6c6c5122e18741b688df11f2241c48e892311d614fc3658e4527e90db613e8737223a5054489865d0b7a18fc44087fd11be4fd447541e18e720db474840c786d611f413e8917018e0784360908b12c5078635f908b121d031e4b289408037113c00d81e1005612440638db8889f006c0f0802b051a3b2c24881d524b1078674c8e908197170c05fc6e10d6d006e05f801b092217b205fc01b092202fc063d33701624b3205fc63d003600ac8e3838b051a1bf41b580bf0022032c06380c9012609f404f847d09223c248f3933701e600d4011840f0822100c8498153097e0aec227870b03c2) (ReplayFast.packedGroup 6 0x2afa76cc47d12c63b62845cf5f1102113c329847d29b6422c3288653151a08dc54a86cb0ca2194c54685bb0c82461aa6dc6510ca62a343208a8f291221ec42d93e313d5422e30b8a929ebf2204227865529b6537450b844f0c820d7c23e87778842160c37986bf03c21fcc8458665108a20a49d884b104723d7c07e8776a9bb531c22754db889e536632a8651141d535611a8ae4a98f194c32a8a06a98700843e4488191021bcc227847d29861444a6354d38b061bcc41554c78ca62882a61c65114512206227865513f914462c1882a889f1bf4288873729a61444a6a8881223a113ca638bbd1b9637446568237287a530c3f254c78e6e532c32e911d0dfa531c726c47d1c9a2a6c32385bb046e18dc78593249c9b2ee45df8bbb0c8616eca518e4d0c6d535e6578b79195232ac32385bb299f08dca6754d591021444a65865d0e6e447422786fd08fa2d9461b8c350c8e16f431b887b10b65354a698c32a9ab447461a93e315e1220628887370dfa2204a69c6c506e70dcc38b54ad8afe28fa771c83511390dce36f8e9106e61cba440c511223a113c4408a2d14262af45618a451cd7192c11b85b929592206a65865d1dc611f4a6986f30d7e4474a6a86430b7618dc43d885b1102280c5368a35046e1b5419481e11dd6145442f48818c8616ec31b8881101621ec42d88a10d7e447439b81e10afe536450694d71d96506c0f18e6aa9b308dc99254d7942228544ff86d50dcd535637986bf141e2aec52086470b7a1b54194863710f6215c8ee885f0fe6145c19e54d3a23a11f451489fd145624ec2dd863710f6216c9f189e0a9a316e4a67c6cd230d533619486d50ea9492e925847ea9971cdc37e8e370e561a9c34c8e7b0ae5531ea0d8f0906e63a4249dc6430c8e2daa288c44f0a2224ec30f8a771546282454f86470c3a2a84a09847d0d961524372889f10f250c43088a9c92771444227847d144624ec5518a09153e2a6c323823717ff16ec30b85d9298e2a7249dc511153e113c2888a231412191c5518a9b1542248611b892087533b2c3a1893b07522ffaa61c84527c62ceaa5fcbb911f62eeaa5cc6c10de252e2a5ec8cb0681524e37886cb1cc91446252851098bf21e4a184511889e1444362931b0d7e11f462f8a6914de29cc501857f0de6191c3f98857291750c49b9c61114d9317e288861d18be113c288861f08fa4dcca4587010afe29ec55b8ab50a861b2c372889f10f250c43088ab2a917524ca4585430a7e29eaa49c6f10d7e11f45648a150c8e1fcc42b94310c222b12a45c6cb0dca22a4405889f0fc21bc4732948b0c8e29141cb943d054e0f1aa45c6cb0dca22a4405889d0fd645f444f87e11426236450689ff06520e5ca5e947aa6e7285c55c8acd159615fc37986470c22522a62fc51127a628c4252844f13fa28b432386bf08fa289c2bf8c5f0fe6215ca1886131455317e2278a27145e1afc29f86cb13fa4dcc5164c5b989e31842bf93d30d7e2dcc6278c5f0c8e14fc3ed88a12406184462d4511894a144277ed34513f13026a18861714551e6635f8efc8a2314442278799157a28b455a8acb14262b242bf86f1046e192ca49841d0c422a023ccc511089e11f4604847d297e1e6411b94c30afe2adc55c94c98b76190c30b85d91566531e43094c5906e50c2a61c2370d7e18faa60c13f130d1e6632186f30d7e285c506857f03c21fcc32f884521da1e62a5fc6430de61afc5178a270afe1fcc422862121da287a604c6f30d7e2ac455f8ac1141e15fc32387f310ae3022a5ecec1069a0cf41e381e729771994331811b271914462278511094a52ec55e449189221ba2a5dcab51596284c2bf853f0de2192c96654b5846e18fa3ccca050c322842288c799089e12942885469913e218ca5a4511a8d216ec37986bf297614fc55c8a0d147e1b2c11b8329287a1f943ef88450eaa144477554bb8c861bcc966857f1572283436582370dca227c43187e11dd6146c1a054698de61afc5588ac1141e15fca3454b98d964dca3ccc799145952d69db85d88f33113c51484a513fa1e64420c57f144d1e6635f863f046227821d4c3892636498435081f723b203cc9e083a9296905fe420879902fd52de321945ca96b0bdc1bf54b3a4061ba45f754b198c2197c62c5283a5062dcaa57cc4f0cbe3122a34c6cb0c8e51a2a56c8d5287952ae36b872aa9531bcc36081e10fb619748ee872b0dae32bca298bbea94f1b548c3549f920a527a9c7c583271d529637986bf151a2aec52085830b7a1b5419487db274639948ee85130679492e92587e49dc70e2477154a38d9a1b9aa50cb6b16c63b3c5b649218b762482a4fc961093152762079454a9370bfca4cc65d0d05525e6bf94531929525619491d0a9231084a4854938d7e1f6c42d85df0b72185c56154918de246b2a47ca93291b2b345628645287d50e650b94391421522e35f8ac715721b34a345489952a50c454754878a7e3992604d4311811514e11b943d86520cea76cc6f30d7e479c3f98857287a20ac56094311db22aeaa1ec6bf0de6479c3ed885b0e061fa45468237287a4b3428c8eea9057108432286bf0ffe1f6c845882b10b612c415193b0a6bf4d7c38154518de62ec46d88da92893191ca1fc7f310ae50c25fdc0df17f54e3e35f938ea87b08dc1a04bab8c862eaa482c0370046)))) (q (q (ReplayFast.packedGroup 6 0x1ffa5cac6f3179651246f64b0b88fa2c2c37986bf013e2e546228c590c8e1ffc4288e3b03420efc8ef4c598d962f444b688818b7a13c437986bf109621e498b8e3b1102501a622c6f3178651246ef4b95a81a14fca5c86cb172a2f1c32f86e5113a45f47608b7a96171afc5858c4518b650b42c3940d10a23164463872298b71bcc5b49449189131163798b6728923102462c61118b62b3496688c50a8614fc30f8d68918b23143798e6512df1b343678ccc918b191c50b475b834e1b1498d81a70de61afc1bc847d0eb625bc4628c451bc615ec00d8d9b0c8a184445794c51bfd311635f837908fa15fc00d86110c3e3114278942d0b0e21444638723231e36a2391c65f0da21c8a622cd9109c63572462c37918be4d8462f838b0d7e0de48e3847d003639dc24e80f1081e184430f8d8d188a1914a4985431ac64c744624c4589e20e2c35f8d97118a197c6228c7c9b1b3624651c6451da5317e1c5837908fa15fc29f940d0036127420884030c22179c114938f1d5a227c43c8d8d28ce197ca038c4587760c9c7a3496f8eb6069c1bc847d1616006c73b849d09b2100c308861f12de31146268c2b296230742c3841922dd25be585896f0a7e50347568c231882227c3228c5e8eb7069c3798379259a28c400d861f0eb636c46bc8df51c0e191420c853d09e21e623adc379259a006c24e84030822179c114861f0de6328c6ce8d690c8a150c3ad4ca380360de429f86f3093a104420185e70452328c322875b8d7e1d6a651d4670652328a5f2c6430de646325e6cde90af649825e2c3292671213e2108eec909b13c42dd86cb0de61afca168587109a213c428885f10ae231c1938e3d1e8e4802490c231230d1e8e61e8c230a7e4c2a258cc3f281a311a0d3c4b106f211f40d387a3124215ec37986bf178a498432188af109250b455b4bc589e215ec37986bf0d9650345e286430b7639143ed94930ec6146442d8bcc978b1bcc35f8bcf0c8e22bca498837286251ba490cbc50e0215fc6f18bc3124237725e2caad0de61afc3658bc50c8616ec72287db2926144c42d885f0a322f3619c8eea978b2f146ee86470a7e524a3d1cb0b0f4624ec37986bf179a515c6264bcda81a289a3d1cb0b12761bcc35f8c3d24b231120d3c47d14622f3456684f1259a1bcc35f835f1582190c0f089651c8a1f6c45782e3027a228442485671c7613540e681a70f46206ca51866e979b4b3437986bf1bca37d46f58bcd0a7e190c11b875a907b11f441e8e1117ca534c6d844b186f212c43a2831f1eb6390473b47778af615fc55244b186f237f4258877706f23906720801b26c315ec55251cb87220c9c1bf4e418afe006a3bbc29b06be11f443f8e4126ba472c6fd87771b35472e9ae829b0de61afc8e594570eee36428e5c6bf1bd2472c6d14e4190fe39049b08ed29c831b2c29f8e412762190ca4953b19b164e3e3229492896337f41bc84b100362c2e2bd857f187912c61c591c708fa39dc24e93e901e2103c43f84b1188a2c2c98ec27d0e7121fe2bd85830afe3622258c38b0d7e4c746238c25187a13c42588543182a14e439c93b30c3209f443f8c48a63b1b2c29f931d0b7639049858c22a63b14fc3658e41187d37f61bc8a311bfa006c966c57b0afe37926fec6f30d7e471c23e8e77093a13042078dfd1c2237d46d8935d0af61f6c42d9411276137f61af92cd26c237f49c78d9ca59b4c7496653d1827e147a98ec29b0c8614fc2bf86f30d7e25943ed81e123ba228417192030cde221495f9347041e45d2966c53f0afe1bcc6d286451cca1b24298483d8de64f4498e8ab8905314fc96644b18c86108428e883d108a20a442b93b1096238f411480a104fa0b42a48c03705255096424942c910309f4440509d920a258499b4e279c4e3b2a84bd08d213a17bc84b4c3787121d1404f8c3726363b2c07880ef284a1a841eb91df06fe06dc0198292a61b14fc65d4e2797f62ffe99b8bff1c4d4c0e5e5942d17a9498637986bf1bf62f6c6f4908b8c8e515a722c6f30d7e52da6ebc9651b4a39147054c37a66e008c713926101692ffe01192869103068419391c0889f06dc2274511a8623104a168c48889f0efc1c14379889e190438687110caa19443298511110244741bc8bff1412288c54d8a9d14762a8411b85bb294d2ffe5de8c371b9637446568dd7046e1b5498648818a222a7c440844f0a222a8c8458aa108fa194454d8655141208dc3208bfea117194454d85bb0caa282411b8653150e1b2c9d04f5f845e2cda767c87b10b63cb2440ca230a23113c32986510e221c343208881223a0de42888abd15222b247678ac28a23113c32988810e1a1c441bc85111ebe194c328847d21162afca698a92a1174474329864108fa422c2dd823729a62a3ca538a38a117447432986510c8252927afc655142a536488e86550c82531c21091bd1421144638687110ca60de488e86510caa190423e8f5f0de628a42888a209ebf52845b84ed98ca64c0c32a87150e1a027c398894109b219dc9f780f286f31bf436b941b0d4a1cac24c9255081e15cc1bc86b69103113c32986510caa19044408acb157a28b45098a91046e160ca48488188fa1bcc7af908b0b0620ac4404523a456148a440c44f0ca2194c560908b0b0622047af86f30d7e190423e87f310ae50c455d8ed90c2e) (q (ReplayFast.packedGroup 6 0x22163608885034e0de423e88890e022e042bc8b0b1b812e0638086cb1b6636dc5bec87f2862166c72948898ca21b0437981a706f2471c23e801b120a20e499b870f01e2222432387f5115e230441b94311b8236dc2c38ee9195522265db8bbb176a161c39188c1109621e4834940709de4c72442c6510de6069c1bc8dbd1b8e15e400d8bc10c8e18446ea86cd24252206328847d093a104420189050c22187c2f38c59045222046dd8ddb1b8a36146e985870c8a21fa440c6c10de622046a3889f0fc2212c19d8695110a19144588b80910b35ec8348d7c91031bcc6de8dc71b0e37546ab85790c8a1b342a48e648adb12942b6463f8d96190ca2f94308adb069c46683790c7e15b46958d291a461b2c0d383791a4215e432186c10de6484a2b6c6430d821bcc2b68dbb1bb637142c38579115e45f47748cae8adb2a5c23e88810ada21462bc8a988fff0e5c635456d8b76190c36086f31d8607843ed82e3114215b46a38dc68adb1b043ed88a106be351c36087ff10a21fd440387db23ba17a490986890ada159c2c2866e8adb2224779888524e61a2434586cf0ace15b419e92930aaa0f2256ac6431f2643aa440c6430d8222045be8dd51b82161c2bc888d072e32aa440c6431b6636f46db88810cbe21fc2cd81e08c7f0de40d388cd0c7e194c6da8dcf1b9a34946df85870af22b5436586c10e4e0e5c6544ad58c8e006c5dc463f88fa18fa47dc6e10c1d18fe56a864311f636ec6ed8dc50b0e15e443f863f1ba523ee32188fb17022e6c31fc6c10c861bcc3f988450c3218fc8758235163d2e6e2be85791af92e066bd8db3170236f247dc6430d8223ec5be8dd51b0237045c0c5811da52df632186f30d9a1b9c44f88790fea50c42bc8dc691f735ec6d98dbd1b6e160447d4ad59b6a373c6e68dbf1afe15e4651494198b220e2466c1a7144522063219433286121fea1892330e45217e32587f4909b194441c838b018e39dc24e80ef1a363d6c01a841108061aa40db88830bcd20ae39b8379075a1e6439880c7105520f683088689073194484e482b89b239da3d1c237046a2b52358d3370806194c39b802b013e38dc1d983b501e6388c34140c78ca61cdc1bc802b0dfa027c1c58e870d625104849869907663e1406347998e6e0e241d687311282136433b9491266d069e1bc81a7238e1b7c68d93370eb7103c29845eda64239da288d1ab21d512c6a188a2a834f0de48e381a70e2a19543298e77093a03c401b829309623b2c207803501de14440fe81b702ce2332288c035089d12c60d3865506f2194c328864108fa21fc25885110bda1d6c3cc86f110fe1e8c210882b17a6138c3108ba0905708dc8d647a38de221fc35f8d9928ae363a3ccc6f10d7e379ca2b8df88eb7188460d45ed8c42358a288c379034e194c24e8e770962185c32a80f1006e0a4c32887150c8211f43ad85110de61afc3cc85bb0c421e8ca69882b09e2217c5c08bd106521b4c2f6482b9786138c5cd47a390fe1afca5a88808f331bcc43f8c2d0c42316c278885f1bee35ac20c853d0f31144631085108eb7194c3288715093a39dc8e3861701de03c443f803508fa36343ad44b186f2069c329887f0ca21954320847d09622eb43788bc90f4630245e98d99180637e23d1c87f18a620e42108c28896311f41bc81a70c821c5432a86510ca620f425886f310fe1afc3d1884d16fa2f94981942d1056366a5becd9129a62f2a426c5bb0de621fc35f86cb179a13c44268b7d10561d8c1948c9896fb16ec37986bf27462df25e6c87f27223624a698bc28c1f1e6c30747a3979a21fc76944b18de621fc25887a3185620ac5b847a38b761bcc43f8bdf0f4621344158c2497bf2da44268b66896312c462a41a797be18741bc8d5d17be18741bc81a708fa362c56586f1199a1afc55a8aab14262af4a16864b231936369fe94429b17317c5ef4c4ba93a127260dcc4b1852138c60d4d639c0a36bc2718d7697bf0de45ef87431ac631644829337186e25826b1cbdf06f235766ae8c370e863b2c4b08bfe9abb0de40d38acb155615ec516801b0de22af454889f70c92108411a91ac9ab3171ca024bc98de2333435f8bc91bce37c46f0864b24b12eb65d78ccd1be6383c7098e051b5e1bd4278853f1759302635f940d28c52f7e1bc81a708fa2f7c6044ccd8af615fc6f04c09834e2b2a5efd43b15692eb62108798974f14f420e851c834f069c1bc8ccd0c3a2e9c61b8e26974f11f45d38643175a30242dd86430d7e4edca6485d90afe2184a128bde98131afc9668b94975b289c5188a25248a30225d3c6f30d7e2ac45608aa7141e15fc8454881974e2eb442fc4f10de61afc2de865f0da250c4440887b1182217c8e58724999b069c62fc73d0d863a1a62dcddd09c63562616cd8b1b2a367c2c386d1110223043914511a7d230b462d851110c243ac8768421181d144642488370a21316e6238c2709c6305a616cc4f185a138c60f4c598d8a4782622ca15296a2afa5efca0b296a2a9a5cacac1296a285a0d3c4a5034d231e42d8808918b16ec11a85d88eb71afc6eb827d089d069e1bc81a70d8a1d6c98d8905266e184407780f108fa258438788c5118e1c042bd857f1bbe378c585d4612861231e23e86f30d7e2c2c5ca88c717aa51246ff48c78de61afca16858710a2231c3918bdf0c8e) (ReplayFast.packedGroup 6 0x52bc486c6e10809231625281a68ec7092c3b188c500362c6c27f842d0d761bcc3ed91dd1142216c4868b1994fa2c642a48b81894a2ac258dc6430c8e283a1b9c6fd0e6e0dca462c01b04961d8c35d8bab0de61f6c42d84ff121a231258cd4931cca45d456086cd223a4ad24a0cbab09fe243629288ed882643aa3b1c6bb0496006c27f86f3127628a420dc5bb0fb6216c75b85d686d7104c09d85288497006c27f85730362027c32a838b04961254249836b0ec61c045178abf123616eca3c8e8b059e0b2c25982290a5204ec46a834086d7092c00d84ff0ae63ce43b187010926125432a86c7071606c427f86fd013e3dcca3c8e8b06d6106c16585bb0452086c36491868ec7092c32a801b035e124c27f857303621d8a20dc6550716027c486841a9163124452047638caa0e2c04f852509663dcc74582ce88373a2c16784b30a49092e32a801b0d8e3a1c39b91e109fe1bcc20d86c111624d742c5824b1a7e1f6c8ee885b16323bac2098c7f0a520ca4476458b9526160455b424ba6ba1b041c586f308fa1f6c45787f523ba1fbc8be880704962b345238abf123a3ba42c58329072e1b4c8e885bb12ca16243b1833d069a0f2416f811f02d607a47b1424b8d821bcc7038dfb19822594125839704fa08a4a009172919b381ca188dfe9163106c00d86c70caa4784466888900361bcc4668d1d116213fc2b981b108fa0e2c32a86c71d0e1cdc68e89410d82258c37987db03c225948ee865d0cbe09f49f293c906fe1aa435983330c1e31ec352c6a508fd22c636088b118f1250636086f31a8232043ed832923ba2c6c19d48cd8caa006c3638e870e6e478446687010ada1b2c47d85bb010a27c42c08a39072e24042d3859b07924b7c4334901872e1ba4a3d889d0b3a45f443348fb9562160454648cd8d82195400d86c71d0e1cdc1c584ff0ae606c4379847d118a190c4b287db04fa47749e48ef906fe04ec75a48c58d821bcc8f38a4111631f6c19491dd067a04ec77c488994d222162c08a62909b02144f8482b8b7602144f5475b89320d048d780df04520a3c9f982d08d4b04ec293456d9572160454a441b80361b1c32a8e870e6e28c411284ff0ae61b1c32a91e1034e3a1c39b81b11452258c1c5865508fa07844b2865d0cbe09f49f293c906fe1aa435983330c1e28aa0d3ca270b02288200dc1a700362a7a1bcc6511209092e3608f04818f0e5c8b9401b80361874063801b04960e2437e86531e51092e466824b018e006c0d383790c2e194c39e8e2710a21b0423e841b0cba15b4a0d83910d821bcc0f08d2517722cdc32385ed860e45ca2b6c1e11b9e34946e48ca917720e5c7e1441b8ca62fec358865315461b0423e8e2710a252fc32385ec8497031c3298c5f0035031e00d81a706f211f473b849d09b21a9401b80230c2e18742b6862101c2092c0638e77093a00d420184d90c2e03c401b82650c4203841c4861d077a1a94077809f08fa106c2f6875b0d720e440db91de8eb736dc2be8d808837373c6c38bc11962355c6ea8b3d083608dc12a910e8bdb1b0437985ed287e1b046e494b517751ae632f943124663e722f6c6c11b9e52d45e0456d86f239dc078801b0d4a03bc24e83bf238e00dc2b6829317f61c541bf86a90eb515b639e86c30863195474343bd8c8a190c6bf40c7987630cc61093e9186a3044a18841b0861006e063801b07531b14328931a86db356414940b98ca239dc24e84d90d72241200dc0c7034e0de405c865300361b041b68c37075236ec6e68bbf1b8a15e4a5a43a986f2194c1b68c37034e214436086f3110a1b3c373889f10c60ea432387f487532ee456c864311890db632994370779006e05c8653018e20ac0d3837908fa30bc4808c39187630cc321801b186e30c42bc858710fe30d430c8c110a920db200dc379034e30bc32987450786027c18f8f5b00360ea42bc8c308173031c41581a706f2471c73b849d01e2136401b80350046104420180e10526288c05c8dbb1b9a36142be80e1177e1b04a5a40b989b203845d5847d01e2288c07783890de602e40db91c1064e1aa4307856d0bda21342be8a86909b1b043ed91dd06760cf42d7823703fa48ba05cc4d91446037c07080b90496222436784d901e211f447d80e1109922266548cb1192a32946538b79046e161c89984ad20c922163608ca9296a2de2426c6c117561bcc373889f0fc215b42f688b1292d17b65dc8bc10c7e2eea2b6cdb51b7a18fc6db40e18caa1ae2063c1a706f223342b68737110a34a442681a718e6447469385bd0d9e0de469286430bda031c0708b92910b15b439b88cd034e0de444486511072031c73b849d09b2346c20884031c6e1b242f3839104523d6c17f8c6b110a32ba444c8cd0ada069c1bc85ed018e1cdc88e94d70bda194c4a08ecb17fe136468d8f5b1c6e1b2417f8391111231ac6e68237177d250639b847d128236ec6e68dc50c8615e4a544941a23a535c2f686cf11121974726485190a22a5a444c6530e6e38dc3588391110b3d6c17f8881a3fa1b9a2b6c1a706f211f42b68651110a22046908d2b1a4615e42c38889003618445c98d270c8e21fa444c47d1a321914308887f1a4d22061bc856d110222163288743128122061bc81a7119a15b4440865108fa18444428dbb1bb637146e985790b0e006c43f8647177d))) (q (ReplayFast.packedGroup 6 0x213404280bf094a00ac04f847d056a092c514896504fa183c35a850106de45dc99b8e4701e203bc9de460fa38e006c42682b500565132208c6bb1f4d092e51385791449021605f802b003602144268e77093a136401b80350046103c07084110f32092a208cecb03fa4fea125c84d017239dc26c80e1093a00dc0788293082200d40778389238e027c23e81b723be47041c886a90c1e092c42684d901c22eac35d86f3118a52d4a1c48c58d761f6c4508d470dce1b34705424b975623ec125856c909b1b1c329931a810b02fc042882b893a100c2078525003518fe35d9212810b02fc00d86c70ca6129441586430b76021439b911d1d0e18fc42685791416533c554484d941a533c5594085905602fc0424763846e2b6a042c5cf003612943298763010a505c48d431d8d6a140c1b7831d07091d8e25280850de6190c35d87db1142173c6a38762810b16ec32188c50d96021442688cd8af227ba462cab90af22aba415c01b017e129432986bb0de61b1c4158737223a3a1c41c8b1b154e2ac455d8a410af216f436693a30fb613bc8ee88a1085a2c62415c0bf1056006c329802b0d8e027c466838b2856505c74389050d96231448dc36d1a59231632984370d022312482c653285600ac04f8ac1086e184456386810d9a231616586e7045208fc46248cd9056006c35d86f3056a2c6c3ed91dd114232e458c48c5a2ee227c29487e127cd20ae415887f94ce15e4534482b8e0211f44158579154e2abc30886cb16fa2aa2415c47d15622ae43088ab30d720e5c51f46b18d76392a31fc7370ca61aec23e81e10cba258435845df87220e0a1b7c6b50a02140c67f838686db0e2c329840309664cdc16880f101de4f7c227433fa66e1cbc1b79284856b194c41c8437120a1c3c25f933701e2037c077836d016a007c22740bf856a28bc15a801b09fe02fc363931b0ca6194432a86410de61b0450a8abf046e16ec2ef858b0fb60cfc1948a468bbf1b1c9f8931a867f477442d833f06d6177a15ac01b09fe15cc0d880bf0d8e4c6c20b865312c6194423e82b5145228c431f923d14550ad605f82b500361b1c98d86510caa190441586cb10fe16ec462808513bd2316363931b09fe1904328887f0b761aec37982370fb6216c75b85de90ff1aec27f86f30fb647743528a40905713fc2b981b10d8e4c6c20b86510caa1d8e35d8b948eb7461437242b580361b1c98d8653056a4fc40d342b58e8a16b400d84ff0ae606c4363931b082e194c32886550c8223ec2b686cb105616045068a3f046e0ad2125c75b0b0228341258ab28eb72a3c503824b846e092a258c13b08fd105e1d68ed8856b0ca419d87e5108a2502125cecf286102fe00d80bf04960ad420b8a2f0ca21bcc363847d0d8212c474386110e6e523a258c6c10ca21bcc23e949f0e6e1844a469450856b092c517801b09fe15cc2498495049602fc79c809f09623dcc15a44b189621b0430886510de611f450a8ac50c8e16f44578837286218dc3b18acc896313fc2b98493092a3ce404f84b112360ad2258ca7109fe10dc294813b08fa12c43088ac50b7a1c04328875b299619749258a468eb718445628a150e022b34462887f100e167477e44b18ca210dc27f852909621c0409d861108fa2f543ad944f1bfe16f431b876311991d6e1178b4e849702fc00d824b0b961d6a46bc6cb12dd231630887e110f20d044629431142208bc4fa48c5942e08bc4fd47638cba532a3adc01b1e721294462865108fa1d6ca4f87370ada1844a3087628eb7194427f86c708fa0e2c74386110e6e1d8c43d91dd0a4a3be421e840302761d6a3b1c56d0e025224a18858115650ad632881b1071651e415a45cb89fe51c2125c01b09fe092ca3880be8b4b1bf439b8e7b0e5d12c67659301097d092e35d80bf0ca2006c27f86f308fa129412584b10b4a527c39b88af14e620dca4545a5803613fc252824b0ca21b1c23e8e870c221cdc5368b0b14e512c600d84ff094a092c35d86f309621f6c8ee88a10b4912c600d84ff094a092c35d86510de611f42e5949f0e6e22bc51888370c2212c22e5c01b09fe129412586510d8e11f474386110e6e28ac51886b9072e2862125c6510d8e19143238a631516281c74386110e6e2a3c1258a950b961b942a48525086629d22e5c65f113a45f47608a3886e708fc1b945a59df204ec99e4373851e0b42125c6cb0d9a36aa05fc01b09fe092c05f8a2f157e285411b8372882f12942c543738a4a3be4209813b17250abe3608c44817f092c3b183730e02006c15784ff173610b41af847d0b96105c44f80bf0b4a1baa20bc5bb09fe218c3f08879127a38f431b822d046e08e417188d7140a4d1c3e390eb0826105c294874d02760cbc19e45cb970213fc2168a7d0a92172c37292030d962aec88e8ac08b97227c9db87e1287a290205fc4a504961d8c1b9801b09fe15cc3808b9b0a4a104c77c813b172608dc8de84390d8e1bf47b98bd11cba172c19980be927b13fc49e4bad845e2d225cdc4a511f613fc2928ef9082604ec9db8b93a97a3baa49ec8630fc23bac1b5834086e71c0400d84ff0d8e2314329842d1452287c1b98a31127a152451485bb0e0251a4756493d803613fc32985250872129427f8525082616ec2b98f390d8e1bf404f847d127a397419990eb10c220dc31b865d2996) (q (ReplayFast.packedGroup 6 0xecc33b872c9a4b1d141f54d238652149c09d891a83c307842ec45c98dc21adc2e493c292431b3c2dd8643124122f636588bc99e733cc2ec4d218722101a68ec16906b5346632984be97c3192c3218be099e721146794d13842633fe16b8fba999b1bd420b4bc58d9e2f125dec64b0c862ef265bd0e30a41256604f895881d70ca40754cb1846e32c23b1c2350ec532c6a6a8b72994b05b486b4ca39dd232068f8943c98f345a462f4c6b8ca63c2262fc5bb0c71316611a8c588a231bcc2884c5b8fa621aa4cec23113393166a1e88cb2491314e11b8c4da5d64922625c6f50de6379a622c7f30b76483a61ccf43067930de12a85f2985b235419d4baf822202325d5cbab175d30a602c815098470ca46014523827e148a60dc54b1aa9305e32e839123d1304635d920698131a5436c4c03827e48ac91c4bffa3823c6c1c04bfb8b0215fc6104be58de21bcc7094be38de61fd25efc6cf17dd2f4e09f923897a30ca448d4bcd8a8e4f4242dc6df10b52e96379841696df1b3c758939c95bb2b74326864517792b766c18647174922be9fb8add16dd1a2e45787e906761a3c3458e4a979713c48d84ba9979619143238ba8979736643268bd2976b2ed44e34bc98a7e150c2a389c297871b3c3668caa976b15042a28d669737371c2a48d56972b330429e8c9097270ca4367834a93b7276c6914b81860e0f1a5becb7d183a313429e8c3896fb2df49f6854918212df660a85431861276e2a48d1293a7329c2a18c88938f276c4e3853d13a52c6619a837e95bb1934614496f8b0215e4611496187020e0c04e83349283026c04e8382927b13f4a05433586660cd401c493b8b8e089a48dc6c123d923b676d885a915f22a4734485b8e760eb439748498d8a19449c5483988061262415c6cb20b11ce639c86450c8e2ec239ccbe10c9a36b22efc4ef0d2a177a36cc22f0675177ea3a85288b9708a496345a58436090a227c22f2879105e3678e64880b195c2f343738806127219fc73529550c766a382afa30e227c349930883c31a2c975401b894a006a0d8c6f10d9606be324863e80574c54375401b803606c4415401b810a28b400d81b10ca61b1c37e802b0e6e1c5c39b86fd0dbe346c19f402b803606c41578653285600ac04281e1063a0ad40d788ec86df08d44fb431d810a2ad2157c6c103c2021400d81b106de0c746f98e051c1e0abc5f186f50af21f6c11b91dd287a334218ecac909fa2ad418e8549085a2a0218ec44f056b15e455541e1803606c442686c7056a1cdc0f042b5886220e20f0c6530362006c21b81e128561494015c02b013e0c74147917683c3213415a41b1894a006c0d884ff080a06c400d84ff085a185c0f042af97c6192c70741b1803602141578373145a2ad436084ff0ae606c4363931b082e194432a864115962af45098a910de208dc2c087db23ba0dd69f38ef886e70214516801b010a0abc36383730e6e0dd42188ac9223a2af45098a91158608dc2dc86cd27410dd63288e87293d0dce00d82af06e60e2c4b184ff1e723be429280610806126407891af051e1ce21b9c0851592006c04284ff055e3ce41b989630a4a104c91e837486e7027c3288f13080610f424c8f730072037c9f985a507160dca2d2cf1308663dcc201809f087a00e42e384ff0dfa1b1c19986b70d922b2455a85a50a922a022d2cacb14262a44378864d0b023992157c01b09fe15cc3638653055e1b7c2d2450391963cb21bacac3157a177c50942af810a006c42684ff0ae610b47b98493092a3ce437e809f0b962ad41578439096600e41998375145a104c7b984ff0d8e027c5658503121a2b242a48d6d1ae22e842efc64b2379140e564844f14de2404522444fa926106e55e864b14250dd632981b107163a2ca3c82ce855f3c4c00d4085810a006c15791c718960dbe363865306ea0dbc99b42af803613fc04282af080b258ca2a43758e7a4c6c7438bfa855f006c04284ff0ae61b1c39e86fd0ca61c5c1ba842d1e723c4c21c82ae86db08dc11a8adc855f13fc363809f25ce0abc36c8404855f13fc0f0cf1128a902162528084817f02fc2be85791b3502fe6f185811b21021605f882b010a28bc05f8085003621340f086530d8e1cdc7438839118a0aba0f0c01b0ca6021405f86f308fa231442d864303c20e2ca0b831d06da14a409d88c50d821f6c45791dd1092246c49d8acd0b0e41a42b586890342177c39341e1918a2134360865308fa07844b2865d04fa106c2808503266e03c406f80ef089e1c3c19286828837231436086f30c86106a49dc47f1981246e23f8cb6920b08dc11a8ae290b702fc04288c50036194c42d9417063a23b6292836d909a10dc1b648c5956e15e4556485b8036213404280bf056a2afa3cccc250afa30f2042c01b017e021424e836f8806103c2924085810a1aec05f86f300361b1c23e8653109a12941b78737223a3a1c41c824b12761fd444f879903c2197439586c90dcd1e6662394b30a9232e460b436f8036213405f836f006600dc99b80f101de1e641c5828f089d1e6605f836f006e4cdc06f80210036213404284a50ca61aec37982b5049602d449d87db097e28a442d88ec86df006c04f80bf0056194c1b7942b22ee213404284a50496505c3cc85cf06da14923ccca290ca651f2307d1c107020bd4149436f8036) (ReplayFast.packedGroup 6 0x144632185109b9b1b3c6ff4d6f9b9a35bc6fd52038a86480a6b0cd611ade3542901c5491b7d480636286c7128947f66e0854d139d47d636186c71541276629f854713b147c655091ef827e28ba8f6c6c50d8e2a6c29f8ab0a3c31a843898de111e1392621f8e489ef308d46bd4c378daa30da6bccf791af123b60ea88eca39b0ca436a82550db217cc41a87dea3970e4c8b883c704fa50022bac65d0ae9470e11b81e09ddb3bb475551b1851e0e1205ec059017946be11a81e0a35b0e643678ebd2386351a207c505081d3af612a8ebc83df168c0f7507f85ae18b2186d07f04e60c3218ec6cb0c960c728d5c6c7231b1bec38b51858b0e4c3a5aecb8d16ba08d456948a389fa3afc451852496df14fc5b7517b8d962b528bac39906620d9a8b9c7d9062145be094812d0ae51d5e2698756a2d303dc03f5159838a041c131515785ee0a62899c6d504aa39ea88fc73b07621cba498d2df126144665a98afb046e2b8a62ac22f04623152876d0ed17da08bc5bf50ed846a08c45ad507f808241fa86cc04100f93fa67f4817d02e24362875c033029543866c2814a9147049c03088a2a1bb049c86dc0610295431e7df8290a13b087409150938b2204642a981b6861b4a64186508b85b6495a2fec5fd0d6d41fe139807aa0db035438e506b807a01f21b4c33106d141a60b59042902b20543bc50659566264c0f38a6ca0c72a1453d858714f131960838c649c1328fc4f882551565372610e82f30f352fc60938bf102cd05460298150802f37dc6e4853f1c11004600880171131418627e8534a05b29cc55c81e7133132d62328cb4a02f019c034834e893f195424f42c7869e405c03382c6a0470bec13442af827650220f0c2af0d0e0782157c2af0dcd2f163608bc4a03f130c274501786960d3c0e792d49fef1ad435485349fdb19740704fc38a1214da734c5bb108a215c73485d89a4b0e3418f8d249b6f018c6db4c458d7a31127ddc655263536463698d909f4f1b4c8e688669f274d747068dad8c9236b27c2c1d924b506ee03281ba9eb7181c67e4f51898a4aaa7a3c4cb07f2113279cc1d70312080a794c1d102c13c6e28c84229d9f3b3c4034f058caa46fa77ec3910e5d3bae080807e9db71dac03e482b865620aa76cc3931d853b4e2c087f49d9f1fdc761c32b06d13af6198834a9d6f06844384eb59d8236248e84eb18dee0cac3aa4e838fc21bdc19585df0ea939fe80485ef204539ee1988393069539a6428822904fa0b2a72ed3770bcd34563058d149ca7131495d4c5f82d64e221d9c737076518de321863690a3190c62f48498df221223bbc77710a1393632d90dc9c97190c8754e478cae3af207dc0fb26d939163788d0e844b1b041124e418d824e8a71dc6bd273d38b60348f509c4f019c9454e23838247d270fc0672665384e13792e89c1f11b4021807c82b705c495d84672366056c00a80051c3d382e049924e90bf1af442f4e078d7a45ea702c57d0fb537fe73f86e69b8719d474143b187620ebc0794c39987236626a9d46d1aa615246e14dfd8b0e219a4b7c05701151a9e04c809f097904e635386a902711e664b787989b37497403b4b9589e214824e9c9d3172935266cd8d489beb450c137901e91ef171c47b4d179a2e1a0a6f9c2d105a60c6414c4df183b22ffa6f6c39528b21f12156c27f0559243627e890c9bcf09fc6b4923f0c7137961958ddc846708cc3e24d0f8dee1bcc6874de38c9a191c6774c438dc2310a6f0c09b013a47026cac3951b2923de32888f691eb455c47a91189b6f027c6db4ddf9bbe456483682a3224d377e6ef829d054a41aa6efd063053e447a6eec39506d1376e17582949baf0c1c13d4dd381da494a1bcc379266d31c60248c709b9f076c09781669b8f09fc8f74dbb806638b26dbc4030071127624e85c50806179a47bc021006e23da6d7cdaf211241fc7ee4db5966a09546e04db3a5aa00344114db1863e0b4a6d7cdab1fda05dc8634dab82d605b47fb4c5d98ba2dc224bc6330509103e2078496990b136c29c49d393a6152464247e38fc60cea2b0c7f7262e15841b44da985f209926cfc2fd0cf536763698ec89b3734441c98cd29b330e541e44d9597023d0c3e2499f86c6267a6c8d43d116a3b22642cc85191214fc6484d8b9b2242e25dacd8b1769363e01f807c995f32bc7ff92c9221935e611782749ad308bc3e24b47967a4e745a34c5d97fa09fc62e4b99973a14fc5cc4d378d76235c7254bbf97462f5429e8bbe9a5303bc22d4d1781ba037c33d4c7d8d7631f2657ccaf1b1d345617d826499bf337c4e0854d1a9d337e2a3853f1385306e0349356976b337c1cc8c7e938f2ed44e38c1b1b8932be139826d20112e6e6bc8d6917352e565ca8cae98c714fc63149db93b6345c694853d1a6d276e4ed85430a7e34526bccd791bb614f47034d698a8614fc6b44d91a1b605b48164d8fa2764b2480b4d8d80d64dd266ac06102a131ce66a839918e5362e1cb839518dd36263f788c29b0b04ac09686b69b070cac1948c669af7252c6a34c8199023b026b8c25523a135ae5a782551bfd359e20e85109ac70ce42904d5d8b76438218ec2370639356606e80db077d18de2dd863692b313644ac4d5785de0efa6aac397078d350620991bc9a7f0eb46754c5b98b60ac2695cf19105d349e39f85b48767)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x100c91553039dba0b04792805d063e3bc497483650d8e3cac981807d007e054c746530389861dbc41093bf1e5d3b7618c831f0536010c76e9303058211b4974807d0ede0b0441088911e614ba636192e8a61f01640a9530385360c7c18c8edd00860d949818e6308da4aec985c07d0ede20844488e7ca613128c80f530386ca0c7c14d846d00861b0c9738def0eea4b64975c07d25d305a4a1752e791164aee363816902ee3dbc95a4edd80861b0c778932f08da397c6f7877525b201f476bc16906ba3bfa1b2c6c3063e0d5c95d86c7029e4aec0938ed7063e0c8436293df1e3a01041b28027005a3a2c76e807503393b762608edd02d2081c7c392df8b3233a276ec6c7029d0d9695d86c706ca05a40a7436581de4aec09381291dba1b149ef8f1d1dae01d4013802d00661b1c18c83651f3606740a743659d763dec3cd8f3d04de08341b252cd8c32099295dd2bb063e4b2636193fea5771a6434f831f00de4ad40b18534a56b1b0c1ae8e9499d3040c674526180de3a5276bc01f06420c7c93092b51dae058c9ca52b5863e4a2a949c18f1c9e01bc715528b8d860d5c7215261a4ca496a92ed33509d1441e135910705a1496e361835d1c85489e01b8023244d480602e9200a4b31b14363843f00c612ec2018444a4af12fc7398fa112c621dc2548fa484031b1c0b4814f04020d7477f81771d293db61718f6c9c3f3d8c70f9253802a1132925c38503ba0dfa0fac1f50b5d49264c98a9d027e28aa922d445146148f691e897a98cf0e541cb8c66a47f15fc4f6523d93e2079c4f344618a3211844e04aeb95d61e8c58a520b822647d602b8088a3df044c04651ed8cae47b28f2c6e923ca45c28f6c4370d4d300e1958c02926324c477451e3886634b280ac2a3053e42427fec3891bc13f2e1ca920a98730cac61c4fc9a5623d1a7e3cfc91ffa3f1c14e8fca9ffb0a7c1518ffc9ff7027404d838b07053f267e48ffb054a40528edc037006a0cda8e1c6551e11447e21b93771c8d31663218c5880530b4416980291e0543a652a857f14a13e5628585708eb71d6c7254efb954215fc55b4ef58e0246ba767c57f15353716529857914a937061c58dc1051e2c626e0c039036625826dac2d1021e02da6a7c5c7047e391a15ac2b51569329e1ca8ecf1b312eb62338f2693931a64389870b0e22115c22a911f23b20f9c6cf868293631a84389802f013a007404c8de1244e023a4d0c863119f4c2434985dc83c319240f0406f90ca01bc4d08189030e27244d0806f0312061c721803f02d2040c03e876b1022233c28c85510b3e3e32467c06f134206246ff86c7119e483c7c689b10b3e353a4e4c4711c85219634c869f0a692096560823513f516c63679109287901be38585b500dd0ce657a8c4704622da2037c33900de1b0c513853f145d0db61b68bad179d0ce619c89a1104a01bc2d88ecb10ca47b411a89f090cb1b0c2cc853f23da08d44fc45b18276065c19486c3033e0d5c28c81570d4216c42cc853f281e47b498487ed13921a1c36986d50bba2b34562886b28421fa4a3587c510ca29724e4c6c313f21a6434f834f04aa272456245b18b62329c4d989f08b631b0c38585b1156d329e09d81970652055c34c869f0d9e478c1a7825513662acc4d889c988ae14c219cc33900dd26ce38585b086731b0c19c8599136526de349833a86731c2c2da85130a321b1436186c713a632ec66083390c3232f24d9d0e9148d01be4678ecb134204ec412819700de055c0cf86c50e261c2c36186c7089605941ab91e11e1e37146df8c31194e1b3c19489b308b2478c1a6839123b526ce6e08db50b7217d41a788758ec221d2412c9a1104a146434c869f136611dc23c922d1efd26ce38585b513631b0ca078ab70a8629ea412c9a10d8a1a6436186c70e221a7c41289b11dfe062c29b847700a2188c72f86071dea26cc70c8f07097e11ac2568d4a9367397c11487130d8e1c4477d82d3054a09b456c49b19d9620942d489b6904b26840b489b313623c740c58eb30236317c3c787970f0e20944e4805126f2398a4e4c45d0b5215424d8c7930d8a01541248217048a26c44e447938d8a01541248217048a1c4c38880510f260b3a4e4c9a102d2117423c939503163dfc7c085a9098a1544955926b108526ce36286990d3e3bfc778818b048a015412482170a6e26c6389871108ee3b5c02882ce93431b0c4d0817913620d6477f49b1934226c42a3854d139226cc6ff89b693a31b149db49cf84622d924dbc6c50d8e36fc59a8235186126ce088808d136626da4e4c9a102f6390c4e2c6c306b126de9328f9500ae3c924d9c7d11f2a398c23b925f1e4d26c68f791f493432684361899693431b0c36389a1136226dc6ff89b29343470c4e286c7134208d44e489d1139e186423589c093a31b1ca68864313a1272636389a1046a27244e786cd06721a5496349c98d8e18644e08549139649444ea86cb15aa27424e2c5430a32470c91e89c90d962b544e2523da38637fc2898519067218644ec51c38d8a1b1c91749c98d8e337c92889c88f1b1e347a34e3b8c96470a19cc5b90d9a1b9c71d889f0672218c2ee51ef8d86151c8f7523981620b4a919d26b101d466626291991e8d48ae2598446a3db1b1436191ed157d484e262844ca41f11cc7bf52078206383a6ffc70b0b59) (q (ReplayFast.packedGroup 6 0xbec301826500423d0a7a2c65d1eae40d47d090411e8a3e427d0cf451c32411c269904d2556207c91b811105060234932903b00423e8417692cc9f4340f417385ef041a0984821834507be41140ec8d329f2304449d4904709a60234826845d25564ac4084883109da167c8274f57830e075c7ab90411a663e161ef90429ebb1c847d74f57a0a2134c08881872752411c1f98e75089a4ac441881d7021213b42cc82029e9b040c03f4f49811a3d160c990429e87214c8214887821213b21d3c29d074d1e863d0903d042a221c9588f2b0bd2099a795c46701cd3c9ea6180889e4b395481d4f1785c649b2786c3f907ea41248238f0788ea47d276ec095269d3b5e81f8ec39e9640da75cc26d1cf340ec3d0c5ef09a6042415c8fc520861c6c82690390166119473c883085730424173827108ce1d5a105c2d900d2226495b92250416084c81d829b207e0ae47a487a106ee183a740d0351efa3eaa73ece67208539e695884509ceb11948264e7388d24132733ce672072186c738c12f206e39be0e6904e9ccf071c82747838f0640e2731c113011a17fe0c590428477083c14e823b268e3ae476145f98bfe17e266fc47327752e065c08f430db12f2639b8dc30d05272e22f846720610d963798364938f271c66f8bc90a9e15244e5498f9316263c29f89969767192c3248bb29a93151c2a68dbe99f344147fa8175218933665da8d4898e71ba46644c63976a31cc1ca8c67072e318a639cc730a7e31de63b839919b133562dc85f4985305d40bd817d20e92eb6282853493bb0e2c92549d5898e33a24b5c96b05460a7482b496ba0a60a7c865488ba48a27523b8c1650335176e4be8a09027e27f2231c7371ce10d9637a86f719f10c6625684a32095054e081896b261101c618f807102a60c6492d8e35252601c472183198632054c361831f06ca0d740c98e8900de3c321b2cf8724c20c660a983650d8e0c844ee8151031a3bfa160d28f18bd054e1b2831f0632054c36381510581054e23183190642054c0d28497a4c23e1a0a9c1e308c60c641b286c70332014c0a944638d860c7c1ab4319863e01c494542c18d860d7416040b3898a16a423284ec8153008c22d40718d860c7c1ab831f016601c46ff820480e305a405980a9013201c4020832106320c7c231825f03ae3e1c26092df040d118e363836501524c3c03a819a816702a41b286c7063e02cc61482c1a56a01bc7c340b39dfe03fc03880a9056e3d5c03281690cfa3e4426482c10eca4364707845d08ce02cc7bf42c185c6025441181c71f1902ce9008f8081530c7c0548e6f0d860d5a054c0b301520b02223c1c302bd02a608180b30caa1c4c03880410d860c7c14d816906ba118c054877525624b6403f826f1e7a19f488386071f2217a47c080e789921142059c6c30d8a1174311867d00e20c7c081847108ce02cc073844702d20d747c344478d861b1431192a71e9a181c7d940e788e211b422e86c50d8e0a6c3b3877310ee128421f8fa8816717a42318e811cea05a43038e6704de4a9c91092a880e31b14361865500e202cc073845d08da19f424b862281cf040c03880b30566489c18f80e708c605a422385db1ce6383c3b7882109d2131c73e45db80e202cc159922701ce0c7c231844702d2040c36286c700c6092410a8e670cfa3a04264894f09d239d441885ef25624b6495c887c888f1b1436384a10bb6018c22345db894205a40818e730946383c73c87650cfa49ac74089630992327473a40e780e202cc15992270d8a48145d6836506420c6418f829b0ee2176c25680e702d2222a073c6c301cd176e08186c30d8e464443b81690ef20d747b785da8ee3040c36286c30d8e018c22384a1232221dc0b4877906ba33542edd2b5104205b42748ebb0982097a26ec0f72321118e361835d1cdd039e1ae8f7e816701c473180b3063e039c0b482c18536222a073c6c3285d02ce0388e6301ee024432a871305a2019436286c30d8e0c8414d845d0c4619f479a846d08ce13247928f2726fa10fc30384a109763c5443b84d705ce1dc478181bf104501c616080710166117423692011e4902ce038810305820adc07380b300ba3c9433e8f171e6a258c2648f2b04030fd476b40e780e201cc08182c1056e3c5c04a8bad00ca1b1436383210632195405b84a10cfa253c79a84b709920b8c26b85db037e38c2038c67d05823c9c23384c502060adc78b83211e6a01c40738f2b0c660fe471484a11cbe13a2073c05d0d8a1b1c915407185820adc78b8f3505c63c9c23384c50206025404c8bad0d860c8418c831f1e4a010c26e807101ce3c542f7820108c53b5e25193090c66397e4178f190915137634c870b0e563cc472f8f211f363e1400d84dc9cbf019436181d310461d949754bad86320c7c5d680ff01ee3bc49978e5e975b1b1436186551dba3b5c22e867d0c463c1c1608f2524022eb2783c49708e23cba24bc45d05360acc92c84bf1eba3eb423382e31f42495c30389630ee23d147d287c30426125a76bcedd06ca0c7c14d930325d23b5c78392e71ce53b5e15992270d8a1b0c363831f0536018c22384a12576397c76b9190a5771b1403186c70566489c22384a106ca0c7c14d92bb27aa464472b803f26154ba673192e911154c560308152a6073b7436286c705823c9402e93032457) (ReplayFast.packedGroup 6 0x3ca4e1c0ff02fa01f21fec46709a6270c2f483fc9387119c26989c307fb08ec826859f07f9270e2f793e1207911460908e732071048e2288fc50246117406d904d23ea11ac82344518246076e238904c837f383c8234123928e06fc2289039024641140ef81dd206a3d9c8278e7325aa1e5c0d1c8211121048e11d81a303b6114481c8123207a01a40df82e51cc6413a2ffc2e51f41076e11d8123207a024c064903703b6077481a8fa12089114611d8123207a06fc09081d703aa07647e29035206e3d9c822809305ca0d147d78e2688173d0c820423b8206041c2ff41a38bd2068c824823b1f8a11dc090903903464124091903d01de036c22d8f1100461004205904b0972021c04b8f8302d2059481a8e2d208a077481b8577209e158c6a6423b88a2048c81e82e504b2094c8228e811f4a08ea228c5e90346412407784510f6b33f482344519f5e048c81e8069037e010c7078e1f0eca095493f88230126003481b815903b640d20d1c4510345111e22f8c9c8347068c81a81d72072413c2d1904d0b5e111c2328165138511460d1903503b640dc04981bf024640f403481d72072041c0ef904505ca413c22e8e62888f068c81a904f03be1ed482243fda66211420d1d04d098a048c81e83fd207204840ea81d91f8a40dc822810303450ff60838f4902e6048c81e844707fa333a7d2d23501013a060ec81df207205c481a4e1f9f5e048c81e8069037e48ec049903703b607747409044999f0d14822499f8532225699b835f199d1f5608281010bff40e40908fc487fb06fc0ef81dd1c3e40d211dc1d903be077481c87d52069048e091823b1f89048e7d783fd0246075c81c80ff00ca413c0ef90450bfe06fc03d92d91b9240fc26382e087fb03b40208f24824717fc81a812320a208ec7e28faf112a267a14ec60704c9048e091823b053a3f1481a81e302e2065c1fe429d842a087481f821f0bfe40e40ea81d9206e0e1c82283630cfa40fc81d904105920a74569499f81da1e6c81c81d9208a075481b85ff043e08744cf903e9c3f3d9c96a499f870e0d8c4f2423b81da1e6c06d802124ca08eca3b45ff81b603b470f90351f4a267c3cd80210bfe49927d2c0db01da05a47d78fc524ca00843cd4e1f81b603b43cd80211c3e05a49328faf1f89387e07682690c0e03b41348603209203b43cd802101b6267c0448dc9207e02540df905109a60b8c22e81211c3e40e2739c1732099267e076826901da1e6c10a903b2086267c30b8356933f3f14821827320820f7c1e88e732071048e0768122916f077c29c43fd9f8a06fc10a903b008242741fe904503b2077c0ee9039206a3d9c07f88b687fb3f1410a909d043a40fc10f839107fa40e40ea9037070e267a1fec21d207e3f1410a909d2076010407f807b0eda1f741fe8fa4a13b40ec1398fa48f6b036c07681691f5e3f1493280210f6a41d63cd903c8f6b41347d78fc5024240e40b9903503b640dc06d82e502fa3f140b493a9208e023423b9049020e1ed27d7d04d1efa05f40eb9038912b372481f82e3012a03b43cd82152076008413481bf01b62254044823b08ba41242698e1f820e387a44acfc5112a134c7d74e739f8a03fc82281bf01da019472a8dc904d240ec81f86070c06412482884d305c24b6473990d88fab1f5481b50539b92025481f5031820606ea7d7c60720913d5e171905105ae41043018f569f5b372481f4f49816620843cb425f822a097a7a2c4c307ea122a1f6c4c510624ac495541219e9241247a290511f4a04841f690349e9311dc7a44fab87c6116a7d2c67d20813d260888f4880630bf49dd84db006203ca337c66f0e42413a7d0c1cf00ce0d143dc92b325124b8c00982608f73003400787b886230b5c14e83109eaf251c0898fc5022a40e47ab903d01ba3e948248fa104c93e9608a903902263f1407a815a9f4303d40898fc5022a40e401b81710386019406f845b08ba413486c904f0b521d943b592d904121eb417085952692411438c83c31ab13d5e04a82df04de22544a3c4c7209d126e0b4817102ce40d2186c2d7053a0c344a39346857307440e681c7206a40dc81c849b05723f12731c4c726b1385e90a903a881f015481d826d2082398c8218113011a064c81c806900ae411c01193bb20a20b9c81a81c3011a05a482681071c2e11ac2d484c92096135c78886e11b66139c250840f0a6936ce418882d251e36ca70bc4c3012e041c23b8e17011a02248238f8300464eec8288f53207a01a417390430316413481a85a908d6070c8ca4f5388ee181c7a9845a803b007404f80d72096022423b8f5720913e46036811301e50b8604a82e125653d5e73a81071f9220c4059904c9e8719f48284ce585aa0b5c16c82dd207e40f484e905090334acc9588e751e8d0ae673a9041021209cc020807f0eca49ac40c903d0572339240cce7520820424139804100fe1db43ee876524d620642f4885319cb414426c8f472095214e820827302120b741358311053a40fa40ccce52096136479590508f6304447e28e7504e601047a6471b87a2410a317c4c920a108ee31780df08ee00dc303845a82433d0c81e82d9022201ac70b904d208e0fcc821871b10a640ec01d820d04da13140848f510242206440f9037257e1ec491b825b068a411411d83d31e9640fa7a1cf4520a2))) (q (ReplayFast.packedGroup 6 0x117409084752072411c82685a91d0201b20b0c0cd08e63df40df400784e23d24003825a82bb033481a8161038640e40908fc5019a40d408c8f7d02b905860669035023205820ddc0cd206a019c064811903760bbc1759045207e073c04a889b04764aca144d24324f906ee06690350192046401a8027005a048c72c8e5701e63e4407a81151f8a40e40b881c302b2389c8d9809300061dac81b807d026a04dc1a14133899241443058264819b032408c8035025e40dc04980cd1ce204cc82882f105fa0bdc17d9041208a40fc81e87d506c601a48278d6520964a5c266926282670334099904105da40f40348e71025e40dc04980c90376182411d935a837704bc81b80cd02664104177904505d640fc1b182ed207a084c73880f10192046401a92bf24e60a240d686330aa64cdc8254133837640f4098813300660b9413341bb819a037400f81bb04e23ae47e28565209106ee3ea8e71019a03c409790370126032401a904f09aa06ec7e283712092123c2f4847708b5123e090903900d21f5498f87dd1dba40fc17a888f20890dc63ea85ef256e39e20ddce7100d204bc81b809301924acc958931f246e06ec82485ef25864a920ddce71025e40dc04980c9019a03c40998131006a396472b81bb0687117444b41bba73206ec2f480430f69033609790371cde00b40138123068603cc2bb903906e2414412f90410992123c07a87a5208a033481e812f206e024c269820a8aef0dc48288609025e40dc0e084d30aee412c247802d004e048c1a180f301ea033481e80690126032408c8035006618b43ae8edd133e40fa269c4d320920d0c09790370126032401a85e908b6117467e8477209a413c823852f1f89134e1b89051091e00b40138123068603cc07a80cd207a04bc81b8093019217bc26985932072070471992c48b2703d40908e750eae3f122bbc5930e320dc482884cf005a009c091834301e603d4066903d00d204bc81b80930192413c0e685768b270dc482884cf005a009c091834301e603d43d29045019a40f4034812f206e024c06481190782413c1af81cd24c64a5a2bbc5630c5a205c2cb448f805a009c1a187a5208a033481e812f206e024c0998131019200d472c8e57091e412444b845d08e611dc8238fc5209a09c48208f9b20720704297904e891f00b40138123068603cc07a87a5208a033481e8069025e40dc04980c9023200d41b890510bde3ae426990411f223e6c7e290390382410c316859319ba1d7444a904a86e300d4097813102660d0c0168027024603cc72c8e57019a40f42fc8e5f01ea1e948228069206e024c064904f039a18b440b83711eba412a1b8c1cd0ac6367c38c859686871e9482280cd207a01a40979037012604c406480df098208ec1b885770686412440c8eb92082410c66e83d1070a0c921a1c577019a40f411d8371207e084c26080df0f4a4114034812f206e024c064811909ae136c827904b20a207342b1863304c60d0c143835f091e3c347e2827120863374820457784760dc481f812f206e04cc441904909ae136c8278577209641442b186331685220e066903d04760dc481f84c100d204bc81b80930192220c40cd05109b2413c82581cd1031220e260812f206e03242f78e6f1db90dc673e83710066006c14c4371825e40dc04980c90982033481e80690c5a1d7408c8033209e412c1b892968f4b04bc81b8131023200cc1c887a51aee1d747d784d91106413a7d7c12f206e00d409881331aee1d741c881190066413c7ae8883a0964a5c1b188829ebb15cc99b4e5fa09e13346b2904a9aef08ec09790370396033481e8069012603244a3862c8f4b08ec3d24883852640fa3d2d051025e40dc0e580cd207a01a404980c90c1218b440b812f206e072c306d04f1eba4132304c4d5209d0a4e14c92af052517f6304860d0d6d0dc61af829885cb395c72c86e10bf9032606482d5019b00cc3cd40c985aa009c0168033024640f416c82df208240fc0648e8b0525032681e82df207e0b54019829905ce414426c904b09b641241fc904f004e0b7c81f82d920820b9482280cd0192046401a801f005a0d7c19a837b06e240dc2b192970f3e1e941438f8f208e220c81d820d0e9a010470c8fc49acb13647da49d589ae1ed44ea8fc49ab707440e681d3206a40dc82289d502d24ee24eac0430eb3167c4ea452f80ca167c263823b104620b4449806d0942464c2a983128443396472b904f209a167c828821d207e0b8c04a84c9047600dc010875908b63d6c22e8477208e3f140328319238e1414110852f206a3df40e892231c1d0c66264904b063201b431983f51cbd1d66828903f05c6025411d80df09ae115482586330b1e02247e2458f8b3e132403284711aca22ec7008d771ab613b42c787589f4b071c7314f8384763d9e0ed807c85d3132417492b29ea301a481f80950eca208c8218783a08a073c81a81c50f053d261388eea87db412422e904d07da2242740c82726c6411c7408f5120913a0622e85a90476413c26381c71c5b139c2508e1f999e464a036c23b20960c6426184e68063025c263823b024240e4036812302e638b48228d4d2082044c0184d4d82e601a404b81c7098e16a411d812305b2098c9278f63104e424c81b4ccf8aa6164200ec2fd024240e4036812302260f4400e83bf0cea) (q (ReplayFast.packedGroup 6 0x412c178809f01e500c68208f432082054c81f82df047600747e2806501a6025413188270402058403981230062412c04f80f305de18348224031a08200c40a9903f05be08ec00e8fc500ca06ec069c20102a640fc10990432082058403980310246034c3c182ef07a203cc33e8325013e414414d904b0c663c5a100c153207e0b7c00e8fc5208608ec82081610062019426084d709b6413c82590510376399c0e89034837718cc04a824e82a700747e28153208609bc81d823b20820584039806502463c0c0dd918109ae136c1ef83d1208e413c825905120724114236809705ce07147314153847641040b080730062048c82182011e06054c26084d709b640ec827904b20a2083404b92a905ce48dc10e88988403410c11d904102c201cc018801d1f8a0194091903f012a0b7c95e92e3246e082c10080f309824c7c827821d9cce4a4481a4201a07e027c49a82012095082e81f8095047600747e2806505e20bbc82890450f060ba2100c60120a218cc49b4153a0820584039801d1f8a048c781918109ae411c825804308da054a0ddc2eb25b50586824801d1f8a19f482883fd209d01b62338f4c806301b433e9051006240f42f790490bd20584788904b099e00747e2823b03760bac19282b3209e40ec1378041209a06fe238859f19c63d320ddc23b0cfa4144018903d0bde41242f481611e22412c04b82e7003a3f1481f8633209e163c82641b3899e11b41004161806240f433e905105ce048c03981b31e0640fc8278095024101b6018903d0bd200747e281230cfa0c6c18f905105ce17bc824807302c21174239904d208e010c0d98f0301e640fc036809f06320f5c2d490388367135c827904b012e04820b0c23b09920f0c00e8fc500ca3c44825904f012e1c6c822872103a618b41318ef310060e8c7b6835f1bb640fa036c01d1f8a1174826823b09923d444e1806c824311cc823904d08ba00747e28d5b0a5d00c62f493e0803b058481a801d20a206fc82484770c024eec788803720963454827903d0062413200ec1b32082339411d81212072058481a81c300ce132400e9049209a05cc6d980b2803b132432e81b32082339411d8161206a11dc0dd903d0416025404b8093207e412c81b8f110bd23e8400e90448417413c11d84c902c240d403381b32082339409090390386098c413865d037640f42d1936b0942082c70f904a841706cc8208161206a048481c8d4d209906ee303822104cd06ce70c90470226048481c81bb0112008c82685a908d606fc8248f530b5e06ca0dfc161089614e20ddce19208e048481c847707da413a0d9cb23081e40f20b0d043000e048c0c5816682bb05a40b3413785fe414426c904b209e39d41fc809700d608ec2608215043a40ec81f82d70572499a09ac221053904ce02080f5138601fc81c8273022a4102066c2710faa001c09192d9010205a40b38f7c81931f5427640c58802337a036cf85207100460e38fb0800f001c82484c50022413a00ecf4b1c721cec88d4011802240f4066800700da40dc09b803326e2099a008c0cd206a00741a28011208900760039049003a41442f780cd206a0744064811904761ee49444011802241040039049003a41442f780c500da40dc066903501920464091904307a23d2c1df903f067e025411d81d11a3a3d8a062c0cd206a046417582ef207e41141a282891e5100760089041019a40d40e880c90232048c178823b018a3d8c944801d02d20d1481c904507ae34ca062c06d206e00d40198095012e40fc099904a803b0044820823b019a40d40e880c902323d8c944817120d20d147e2801d20890046066903503a2032408c87d5018a3f1409090390022414409a8e731ec504d60198095207e04d48ab40118faa033481a81d1000e412406485ef1d72004209ac06d206e033481a811906be0dec82283451e520d841d040c58faa033481a81d1000e41240369037019200d40198271002217bc82880c5012a025c81f904b05ee04ce26c829903664cda062c0cd206a03240e881191efa3d8a008ce330022114a036c0cd034204e47e18007819a40d4003802783a2413a003c0cd206a001c09a903d20860d1482281331f8a031403685e900ce032401a801f004e00b40918e591cae05740b0904107a20efc1db823b0e321b7419a85fb0c021adc8288137206e024c3a4416181921f54062806d0bd204cc7e282711dba40fc0669035000e0d14822820b02c2024c1e18ec282c31f541058315001e09743ec415d85de0bd4820903f0faa09c476e41358c0e01b2099c06d08ae033401a801f0112037c8dc85090a69031603686010c5d01b6827823b006a01b422d845d019a40d403380c903a2131c0628fc50242114481c8db31121031601a806d08b6117406690350192046406292d51ec646cc0018eda818b03347be406d819a40d406481190982135c827904b03a2025c11d8f63206a11447be8fc4800f033481a80c90232001c26084d7209e412c0e8809704764a22003d04f047600d4003845b0bd2142406690350192046472c8e5703a2131c94480930f7240dc81e81350bf9001e066815d23661dac0368fc5000e40f406290411efa1f547078f5b208d031601981bb05da04ca003c06d1f8a05748d9876b0f2a48dc22e80c9000e058482080c5037501b60ae87971042) (ReplayFast.packedGroup 6 0xca436086f10fea1c0c393891b0fda201c3fe85871d920c966cc92791bb90c664a58eac862315fca43430d848a092432a936885f7070c0f642f382f23192178c13f14c90bae3e28341027e2942174c2e90c862652174c97b046a185c4c98f2d10d61fa4a1e898085cb190c6b342e18762118a16ac6790e550a7636692c685130a2414e8b2c857302844b590c9054a4342155c0a1053e23d214ecb1f051210645924289963a2c7a130c9550e5d09762668f7084b7076410380dd076d094e3ed868d0bad09460968506849f18e48cf8366848f1bbc6cf837e84770e3432a91aa844304a40ea81b6843b0434107c059016d082e81682052209080611a8153068107ee29f86b083b7076c0fd8ff304de43da0fdc27304da3fc20edd0f31fde09c487741d380aa022a0e7cc5b0bb106ee32981b38e861c5a0b0c6431889056e61f8af316ce4f8c62041598d1a461a0a9c8cb0bb9050e0fd85ae826f00d49da413593b247f2099c31f07cd048e4e5846d206504867f48cf881b313f4a3840d38556129c19d40cd8cb2179a064c789028500ee8d4844e80630414912402784fe45d200ec4c703a6208a009c2fd1f31003e2598372801b04a40db4009820e33da003c9c721690016007903d006240d40028009000e26ec81d8f571f59001e00e800d000d003e00282d905ce102a006c005001204546729040800b251c0024007822e0022002c00d000a40f40038031206a002407a80dd003a3f141349215207609cc82081150c0e40e40ad9048800f00340189035003a3f14003816902e2410c4a99038800f002401380d30eca1f0c0189035039240dc0068005207a004c007904101ea037400e8fc5000e048c7cf903f1c2e083c1864027801a001481e8013001203d400e8fc500ca032491d4013800e02540498012800b00c400e8fc51efa0012009d0371f3e40fa002c005001203d401d904100260f0c26f800501a5004e0068031206a004c01380cc81a7002407a801d1f8a076c04040cd807641040189035003a306c7e2403b800a003482183d10026003e01890350012045481c81c301ea00747e2806526a100160068031206a002407a801d1f8a01941389041208604541e8903902e2070c00988230eca003c0028f62802702540498ed6801f002407a801d1ece3f12006c031206a002407a80df003a3f140329045039e003c8208115207205c4009903d068a342c006903a8027003c8209045003a3f144dd903b008200240189035022a40e40b881cf01ea01946e4903f05c24b647c1400f803a3f14007827304e2034c81d82152079003e00480f5003a3f140328031206a41140e7800f25664b8c947803b207a0d14090801324f500ee00e8fc500760326020903b042a002406e879a807700c481a9045039e00747e28065001203d400788230eca033482380dd000e048c91d849b2072395401d903a801f411401890350012037406c8007012a025c007903f2096032481d82171b6e411c06980cd0eca49dc0908e55207904861a2825a81a7002406e801d1f8a09c483a40cd803a01cc7e240c9806240d4822801d1f8a09cc829903d068a24a201dc00901be1ec47ad9048801b003441192b31c4e1d9497180050026383c03e8261208e119c2f48cfd209100360048031206a03d400e8fc5012a003481f8159230246cc823876b1c1d00c6004801d1f8a00c408a9039007605f4826407f8b46165201dc031007640f49f086e100fd00ee0048031022a40e40649049209e071c263904d0b5200747e28471279a00ec07a8065019a048422b8b23191225740694121969632f448980d384a2208a066c0090062045481c80c9209241342d493cd209e00ec07a801d1f8a01942f489d52096004412982591605032601d926b006200747e284671f6e3d0a03fc03b24d6002401880dd003a3f1472c8e5727c217a494d852d2092251c97d403ba09a002400e8fc5006200ec81e876508e204cc4dd903a8077210c3b280090062045481c80f5003a3f1403f826f2076410c826847102fa16a44e18e0f0aa200ec823850f2302179481f894f05be41242628e671b1901fe0048031022a40e407a801d1f8a4134238817d010100c600e8009000e045c30d90428013251c004903d006200747e2904d209e11c42cf80cd10620322039c04308da3d32004c0310faa00747e2807305aa0bec17982f920a240fc82284c900124124233807f20761e8406985e90cdd034e00e8fc500621f5403982f3207e0024824846700fe4f6481d4009801201cc179903f05f6414407880310faa00747e28f5b0c0e411c78881b32095002603982fb20a200c4179903f012a0b543ea801d1f8a117403f903b01a600240909048801300242f493d8801304d400440d3806201cc16a82f3207e0254090904901a604da090c121209d04de00e844b08f501fe020827300fe1db43ee831081a700747e28273207608547b04073806200747e280732092034c2f4860320a20b7409a800904e63c92004c7d5003a3f14036803b0012010c020887d208e40ec40f85e5042a1f749bf8246826b00747e2876524d63caa069c073209200c417f801d1f8a048c7dc903b008209cc036876d0fba214c1328137243501ce30381350c0e048c26d921a806341040b08031207a181c9f04031a08205840398123040200c426484c320a2)))) (q (q (ReplayFast.packedGroup 6 0xa162de8c36828b0c941c6814502760a1475f8a690a7e2992142c32503420e340a2887f0dee1b3c1428a67143a13c42488417178a1b9411485d10b6e227c535883b1e460332142c38d028a04ec75f8a64828b0cc4367829b072616142d086e922a2467444f889d115205ac08d81c318be1fdc42587eb10161e3c3ca928f22e20da41a583c7257e1e1c3ee87ab012a49e416f8213020a4e3414281ed090a15e42b384f1074e12440a245a1872604ec192838d1d7e373419886cf07261b8c0bc898f23f2078c09d815706ae06622c2c585113e2c322c2c1a1064a04ec2c28ebf0eee0e4c19886f70d9e1aec14d87f70fea45c41b4811d1c4616841e4918b101205bc16687ef0f1e0d2c95f927305be084c142862b0ac206a22d0c1a1064a04ec2c28ebf0eee1aec37b87f50d9e168454c8513113516161c983310dd245448ce889f115205ac0e3811b18be1fdc405928f22e20da41e387ab012a0b5c93c8105271a16140f6489b8fee11448b8862b15692216198919a89bb1fa44548b0c895f12bc26e48718bc61ada427cfd702ea41f2174c61d13220ba44bf47fd82e63f322b9c3c92656351a2afcaa30a862a1226bd24515450ff63108a4c87db018c2f2894e8747157c1d0c8b314e60e6451a437189ae26ba1b0c8a30a690d0e9689230864b1c3c2d64311a3e2265a0d0c70f0b5a0e341c5884f034214142b986e106220c941a186f106c20e841fe837114660e5c1f68d2286e30e8c1b843fd92a6152429284131456287c8de91e314510e861b08343071a0e2c0d0884f06220c9450e8a4b146a1bc428287fd1a461524442436186860e341c5831107420d8453443a186860e341c581a1109e15cc19286e118922fdc5f591ad15e90d866c18a3f1df2226ca3a43438716214c55c838d0716214c539838d0716154c28281a1109e214c2b986c906220c941a188b314bd0d0e5188a7314be292437b832b1a4615b465c8a850a924cfc438915124f24672192c853159a2adc5178a710aa60c9452e8361148d0c462b986e10d92213c1c6838b03422574429831112020d0c1d0893712c50d0e77d8a7114ba0d0c52343a18de20e842bf853f1a6d0e865288a6507420ff24b1c6f1176a318c69b4901945e240429f8a2292bb0e2c52a85730716213c0d088530d921b841888ab7156628fc8d689f086232ae45668d0f14620c44551432594ba28bc1928a468ae714144ae8572910b221465c8a6092bb0e2c70d8bac920328bc4a98a3086c30d841a1487192ba1b3c372889f0fee21c452f8ed914e521c64388901149525765198a49118e28d24aac39306d1254e50d83711439213e1c586db0a0a213c748494794c214f4534493792520e54874493586561e0e11a8782925329942bf8a68921b1b8c31148c7a7963792459c393260916562ca8eac8ffb1b4c372889f1d221fdc75b4533871a29c226bca51027e260a192c39306620c9477441a189ae068452084958c8629120d0c8c711661254321838b1d22068452b44958a0a0e2c52d857303431b4c1c58e1b03421254282870f0e2a0e6443887fd11921c9432e85710a6614e43418473058612fa463c38b10a6231c3218ac0918f0e2c56588538a0a214c74848b38a0a0e2c74885711c36258c29c489b872e1b4c38787150fbe1f848be88070e4a526c1e348959c520b22299c5051d22386c29944d78a0a0e2c74885711c3614e429a840909ae187c8dc488f85ae22ca446c6451459220e1ca88bc90a71b7c427ce1b0a69210e2398538903f0e644334819828e052401c48059282477a2fdc6490bf515de36885768167041c05947d98afe2e9a24ac4951f290ab632382ac8fab128c7a2423b8e8a08ea223c4c5088d1f0e0898f268f73194c25b40f781ee41aa24fc31f093d1ed60c18bf08f6300f48b447278caa1c9a2b0c6f70ac11e96363890c8d2f1afc34b47a188be4eb23cdc6551be51e263218c788f07190c626476d8e7a3dda345c6c10d151d5e3238c528e9305bc6d54727871a36c2390c57b17951c6e0868e288e3313f42b881b68d1b017c8fd46798296053c0308f128cdf0bdc72d4123824611944e54123824611ac238902e8247048c8b5463985f209a2319c581084214fc776462fa7ae258c74d460d8db63a44a3f93b921c9182e3f7834a8c131b5475e430d8caa0c7c1868db084f3095413c4603829210d429445fda7c6231c9a245fb8b06213a2fcc6bb28c917ce32d8e868b4f16e461b459b8d8a4bca2cbc545217506ce36381b28b2b4cac6cc4593915e1ac2099c38d0e8a04ca2c7c2371e5915de2de865f0be515960e381c5117914be35e86bf1aa1141e04a92dc85730ae44b5905489bf13fc75f8e01080614cc2ae85ae89a736ec9ea43e3a3b60f8a0b8d0f9219a05c4804444389fa3afc292806108861004298449b900a0d2a247c6cf0c7d11ee3de827688a708d41df44518dee0cc498b440f90ba30da205c83b0d82358c98b43fd8d821bc43fa888d2926201c2d083c887db4d2c2cd859d24d10f9e0248423102a02aa1dfc6c10fe61c0c42287e9077d0f5e325823710c61f841dfc9b70bb10dc61ca8c111d5a22f4454859d06e10e8e19586f10a4e04ec61c85a712350e861ca86cb06c247cc45e88c90b4e0dc64058d98864b3e9c46088c90fc21fdc405832526310d862ce8e910342329a1a1c6d3072e) (q (ReplayFast.packedGroup 6 0x1444387838b04220d84172817f0ace08cc3108a36846706a411980cf07f908ce3108a7e819f0e4c27883290dea1b0436a913304aa1fb43f887610fde1f843fb9317108e2324404943d067a08cc9fa91710b8216fc2de8dfd078e04f47aa83050f8e1f343a68803019e01ac33685f6835318844f4417f8e1e05fc0b485330a0e14441c5821106c20b940d489e511a627b44fa89e306560e4c29e82e90daa0d0c3f688071cf60d3409e83c707920964270938c83531c3c29986f50a0e14440d08325071608441b0877705ca06a4278853d05d21fb430e854106520bac52c8a570daa1212175d13305d62aea2a0ca4114660bae11a87d921c61f12174c5110a7a14cc278870f0dea0684192838b04220d843bb82e50d820a6c41d87f524624e743ec8141027a105420c861d1482295c485890f15761b5422885c10b7a193a0d4ca9d14a228ec19591330fda1f8419d82350c3a2a6a0bfc5330a221c3c1c583610db6141c172855702fe29444c581a90fc24c64175823505bf187491741a983ce201c0d482de82ff0e2c17285070e1e0d8428885330aae0c941c68205029e1504174853d03ce01e45e9813f02fd155e4f2897b180627b22a0c55703ce159c2a0813f2111159e3108a768aaf18844c345338a0e06841c5821105ca294c55489ef147a44cc3f687e1287a08d430e8aa68a230684192838b0422141c1728aa50e1e0d8452a86f515322acc2788511147e4c644f887df0fd644ca288c90712060cac3608141027a28fc36a839313e244cc3f687ef0fc21fdc98b8809287a45c42e085bf0b7a1d343e38f55078d141e0d0838d14ce1c3c1c681450a0e29c41b08a648a0f0c941c685070a2218844a34511828a14ca283c145071a29c41c6838b03420c9410882e509e21bd443f8a4b065629b451a86d50c4218745308a6b090b16e420e869686cf438c91842e586ce0c940d0824b0e1e18841b08a1f14461afc30e8a2905ca28b21cac61d14510d8636d84fd06c10da635e851086cf0514517436186c21eea18cc5410a7a261a16fca511b322a8a108c1450422185c5174211828a185c523814513f2184455f8c591591066636f840106a2116a0a2c199028a08444428325147e06640a2821126321fa445491790332084419586f7028a068416f8885063228dc8f18cb906ce15e42c08a8886cf32e448d8a390c92290218cc14503320b7c0d083250eee15bc1088a7726321fa445494a30c322a7216fc1990422051419293190fd222a4a518ab3064a186453d425b8d765172108c325071629540d0838b064a37140cc81450422096c29f8a5084b70e2c28f8a50842313f40d0838b064a37140cc814514a61bd41088549149a32e48f18a4f14ae19246918a328423096c44f87e104220cf212dc6e9146508461948a3283330c940d0824b071a1aec1c58709143a286c51386f7033215342a4853f12fe287c5118ebf028e34b465c91e3144228a432487f50fda32e4510841309fa180c46e88e11b7228ac1d287a51432055c19386cf07260d320ccc1a1144a0c94513838b14360e3450e85a114621b7c0cc821112fd06663848713071a0514192838b143606845128a1d144e168451886df143a27843718a1906ae1b3c1c986e9113e2274454883b0fd6202c9188e7b078e288c13684fd1d7e44b40a485250bca2e2a0a2c199028a28620ccc145071a28d409d83691d7e0b7c37b819913da096c54e86cd0dce227c3f087c5046a187c54d425b83420c943bb86151536114c3218a9e8423079c2b341a9900e3bf48fb4199827e06a436f814502761b8c192838b071a1c3c397898106ae098412d8165033106a609d832503523afc1088ab90a7e2a8a108c13b1d7e0b7c0d082110a7e4e042c38a9684231b2c16f839503420c9409d8ebf0eee0cac35d8d470dee227c44e87f70fea45f41b387250c522ad20d4c2df06561bdc35d832503420a6c0d4848512062ae41ca86cb0b2a220c756886d0b1a0c6446381c1113e22a42ab87f70fea15844058367042218949a182d7020a141a242c6eb05be068419281a90b420cac09d889f0fc21f1475f8aa30ebe20920d4c32b11fa23fc5528aaf072a16544418ead0b12231c0f281e9113e22a408e878703510da616f832b03420da42428585027a17442ea83950b2a220c7568589118e16840f281e9113e22a404981a911fa1e1e3fb880b0eba0d9c83f93428bab2a1455784f10baa2b043afc4f10dd6519c44f822910764e7420980cd0b862b2c63e8ac68bab1d7c3ec45d18342051451e8585028204f41b481a1064a04ec75f877705be0cac37b814509e21baca338411113e08a43fb883b27ea4e7420985d50ba2105420c8787223a290a3c3c6eb0452227c35d829b0d9a31f498b85b704220334485864f8e9a193a2e8ca7d019a2a042e18c7d14fd16862c388828b0b04ec75f81451475159e3878efd24d1121609d8ebf064a2a64192813b1d7e0da40d0877705be0cac37b8aa509e21bac208889f10764e74a3384130452175455880cd156a170c63e8ab2874f209c3d781ec86d304ec75f832506d229ec2a18a9886d304ec75f853f0a9229da16fc38b14660516192838b028a0b7c1b4853f14a90da616f814503420e2c1928dc514aa294c50d8b6f0dea13c42488417082617545e2822914ae16dc06642df8716051409d8ebf14a1) (ReplayFast.packedGroup 6 0x1bf449b44438db6110a0e7c64b039d07ee2bf81fa996f019c6d941bf820606fa0b0c6f302c1056637f815885570bfc1554009838e002203fc1c700fd32d636094cc9963131465a41ef838e07ba052c6f701492efe24d8bbe92973fec4a5491592822452653ca3f03ce26025dbd423144d232e375889f0fc2218c37985bb1196392a5ccc7430861126e5cc849b0a922eda2fdca910bf62a7a3aac6550365055674d849901de05549e245158d7616ec56a85150ea9329651d857b147931e6654857f197531962478cba8e4348c42d585550e41318e386870f0595141e32f850697d304ec7724ab397d614fc5f44a9d953a15fc5594c5f8af22a2a530ca611539316e51185831441314e54f8583152131360cf81270339311636786cd19890ace47e82b313b930fe36f8cf50a69045e0fc83230106045a588c6f70de62c4261cc3b508c530c665e853f1955306e4f5864513ed300e51c86451489275e6a489d697f71b8422b8bf189fa14c25f0cbfb1862160c6124bd3a95a28ea2c4c58913d52f2e54d858315192f260fb85b2977b017ca14441b9636106a5daca390b0228fa5cfc6f1173d2e9e37886f319a12e865de8bb90c8e372a5cfc6f315952cd651d858314710bb617689ec961b2c3491f8b34973b058c8d34b698b7a13c45e24b618c8a303a45ec10d059d00c62838397006222f25a5d39b26752c968e48b928b931b1c2e44b2390323afa58fcaa70afa2a3258ec54915612c663ef87eb23a12c362bf89f0961315fc55c4a97952e0b2a018c6650dd222a4405850709aa51ec6aa81c7006127363678329027e151c82c48418a9e150c4e6426584d609921eac84114450bb62c189ea84cb099417682ca879b0f341ea4b03940a193453a4afd956616045474aa9942219345474a97a82a0b3a534d025216a05dc882420781be03bc1034a618b062a3a52cc645090650fa529c6490c86369a4ebc9d70a7e27324ecc6f713b1231e3b18af2861b0e3418645018a02231c40c84390a5529460388dd2949f15ec5534a4d8b0215fc6bf4a4b9f1239924ecc6f31a052756760949b1aa925ae4b58a788b970ca42e549cb8fc227262588ebe937715ec2788cb7263126be6fe85ab0722078c692498f8c8639a2441c58725f9214653e89e9146e287c62c8a808a5f0c8c341429d86520a721c7ca83071e263c297838b11060e3c4c7852f07162e7c3238d6c8a5f1cdc29786410df214ca1c7c7370a5e1be44c78641071e1be439b864110a1267e209813b0a55263e53e8a1f235e27a21c7c38f0a6521460678532906f218441b88508b9313f42e44679a2de19e24b5c57d14e9258e53d858114e9258606e91a092bb257425484a320e125768b084ad20e50b5636f82d49197104c442c5df17890b8699082e08177043c05d452f8a5e29da439c8cb0aad14be928852f14fa2214439886d0fb6477450f89e9046a50f451b409b9ee6026a01ccf73007114367b9850c8d1b3dcc34648199ee6206219ecf73067909467b982508b933dcc2e442e19ee60b82009cf730025254e7b98bc8929f3dcc4e4494b9ee637024a3cf731d4124de7b990b6922b3dcc58c43b19ee60ec2485cf731b850cd67b9833492073dcc4b049019ee63da247ecf731d1523867b98e3091bb3dcc8ec40f39ee603ca463cf7322ed22fe32e83911c6d22d67b98ceb11760ed40a18dc291674a7c29d48738afe29ea41ec65b10e518ce2c184210c661a1c344883d274917ee2fd8eaa913708d42dc8329299a511a442c6431501220e32586431741170624185c090ff04c4978486d8de62a02412c657097d1f361bd81b887e70fcc21147c7865204ec8cb47bba13e3f5413790908f4b444c89f827320211e5665290b28f0f3f941368fe28ebf05ec0ba907a8e671bd470246338c9218ca35fc6490b724bba34bc6cf268119b607f810126a517be89585ef225d193e32284108c5309cc809437d8d6e0df486346258d9a1b3c58345dd908e30da2eac8b5069d174625488768b83392c785863680a7014c044436d9d9e2ac219cc36d0671026e04d87328b7f1c2c38983ee8a172d945b0853d16d10f061db89150781085602a850b011203747dc8215272500462d180108a53130c25484e7266a02b2286c8190a51142e02a82150c3e092201cc6fb0d6e143428580388b431324276412d825a4f522cac73d06c116369ea93150bcd16262c089f08b0b1bc437b8d108adf15bc0e081c9218515be86f90be8acf136424c43a3812622fa008c4c3020e004492043a187460e8452f45578b7208d42ee454192961b92299c6c70e2d14461c4837e8a0f1ba48bf8ec089c3006c74d449b8a8614fc5ce448599622bf4118823516e50ff639b868286874054002433d87720cd45ff41df83be075c6848dd2864b46d416642eb812a0b5c95942e996062c2429f8afe85cb192c1838231039d084625d93af096d07a60f48da30c9a2f6a0f4c64b0c922ec20bfcbe117b6191c7064145846a140c98340cf87160a6c192814504220b94283817f156e2974562832b019e2a8475f813b26321f7c3f087eb259e201c17481e703d2291c36a839312aa0d3473d9133078e0b3412c8d9285d304ec98c87e1100e0f241c98a468343167c8c740cf828a05fc1088ac503422ab41c58a5d064a2adc28382e513f2033c523423389360f220bfc5330a0e))) (q (ReplayFast.packedGroup 6 0x212427d43bd8c9e1b3c1de86f3284e479c35843bd877a2a34374889f0fc21bcc36786430eb6174c2ac43bd8de6191428a848f077a069c46588fa8a2b1bcc4ca43bd8de60ef42478be1009e14524a5c659019e3be431791ab1e2624440a38149085650a40aa894b051e35643408a9693932b7431f462b8452472a228c6cf0d7647943158450937f19145c449958c8a160c24749858d9e1b9c45086f30d761914399848f12d7160455248bf872e03aa445cbc1089e2cf2444c0511c320b4a442ca210afa2892006c38b1bc2003440c4501a3da353c28094708f970e2c00643fd8d9e1b9c44f87e108fe2872006c333051e47044ee800c81470ff405189948a9b3afc2588a2c81470ff40518547153e028c2a783fd150234b42098cb917f6478c5488ac31b722af21fec3fd13020ff405185471476028c2a783fd0a9a478c51b454d814615342a783fd0f9634b49288413110a322c8bd8c92910b34b4209925117f6235c56a8a40910317e41b48cc88f9732ec644864317f634b46a08cbc8f7f1b3c379863e87fb028c1fe87bf12fe1b3c373889f0fc20ca423f84f5245e1b8c9e7898b0c2a144c63e899289eb1b3c373889f0fc211fc2d8889d0fd60ca480b84f48f7f1d444bf43fd81460ff43df87cb0a8e288c2a386cf0dce22743f58329232e05bc6ce925115451f2e2a38a648f7f0ff4051854f0d9e1bcc373889f0fc218dc6968ebf23c6036426f813b12d611fc5b0848e8c6f1b3c373889f0fc2218c6968ebf082604ec72587ca87fb028c2a685471532028c36786e7113e1f8431b83fc89eb012c373889f10f21bcc35d85bb1dee2b541169317023e0fdc27a8b208ea31b3c37389cb113d18de2a6854f23c6272460a43fd8a9a1b3c373889f0fc2218c27e8ebf0a4a04ec209847f1c96311a051c0a307fa29122adc28f12290ff605186cf0dca0ff444f87e10ab628b4a1e822f1425156e05189f687fb028c371835b019e1b3c372889f0fc228b4a1e847f13ee08a411a813b252a2af488f86590c3e18dc2ad42c3846a50f2051c0a313020b0c05183fd13c627fc50c86eb1152202c45287bf060e4d14117827b02ee00aa1fec0a307fa09e450c80a30ea21c045e68a3a8ea3028c379841117a632943a186fb0cdb033c2cd43fd8dc60d6c1fe86550cd90ff610286e306b6028c442910485e3190c52042799432290413c89e28587028c51a42798b76190c11a8cf281d71b3ca1e888104da2e4a051c0a315fa03ac16182f112fe1b3c37289e1114a1efc4fe8a1f060e01e413c939685e303ac36786e5113e1f8423f813b0ea2113c75f85da85870ff4075c2c30dc60d6c17880eb13c21b3c37288a5108e4e5c2de8c370a0e1f5e32e88bb146103ae36786e5114a211c44f87e108fe18443a889cb249216f461b85070cba03ac45d888a81d703ac45d8aa28ea31f844e5897b01d627b2178c6cf0dca227c3f08a1d0ca20bc4336c0cf0c6d0bc623f898505e226fa161c6cf0dca22a440588a5108e1b8c1ad82c307fa19b43eb8bb7268a0f24a3d861116da0e445b985bd0ea230da3ebc2050d9e1b94454880b113e1f84371835b287a184445f83cb04da09cc87c8ff504ce0084045466d840a48f488243fd8d9e1b9444f87e113ce28742278a0285870814371835b07fa08a433685b1058519b61fe82290d9e1b9444f87e1287a28721fec2050ca21b3c37288a5108e1b8c1ad86110cda053c85a9105249248f42de82550aee30dc8a5902d0cba4f841fe466d8c22081432885cf0d9e1b94454880b0dc60d6c444866d14c62edc06783cb0fae43d2531c2050d9e1b94454880b113e1f84371835b287a22fc0678a62917f1b3c37288a5108e41942de850704aa30dc81688bf1649298e1e587d785fe09b41658dc921f119b610286cf0dca22a4405889f0fc21b8c1ad923d019e278487a829b0d9e11fc1e583c900960bfc16d82cb05a637243e890f91fea083433687d69113287436786e5113e1f8423f813b223e193e44486f30c9e298a57ec61f014529369f090230d050be6134902305f238da31bcf8b0365028e36786e5113e1f840518637245e1f2e23f8a288c6f1b3c3728ca7113d14565268dbe81471f2c36786e5113e218c9928afd276e1b8c36786e5113e218c9928e4b0826145431b864310f21bcc1ad80a3091d18de1ad863695fb1b3c372889f10c6392c3dcc4131a5918de10282c3976e4412051c6550e86316c3dc8d1908fa1f4431b80a30cba1a0c16180710e2d145611a851513d9013e36786e5113e218c9928e4b10f2190c44e87eb0fee1f843798e6528a6145402747cb8d9e1b9444f886314d64c9450e823513cd1e8e3d18aeb04622d7a3a8c65d1c6d17ee93c834c8adb17ec55e455b95022ad42718a908ab3069c24745158c861ba444e86f30d9e0ca428a8e6489f715b42838afc88631cdc218404f809e3bdc2dd86f30d9e0ca423f822d178a405c1fb811f00321d443e584fb0ab2156c31b8e3d12aa0b8c9a34ca78fc2272451445178a2e31f21c3d4c1143d0a4e149838698bf19145034b8f9bc62e3a544cc5f151122166538a348ba7124420985d3110914be329852e99bf1b0475846338a7e18ca2d0c1090b410566342815880ff131c03f4cb1820e32c20f7c10703dd1f360ee87cc86a31b7c1a84cdd8d823a0a668c6f31cd9094e35e8252926f) (q (ReplayFast.packedGroup 6 0x104410681430bf21bcc5fa888109fa0dac12d41438d761bcc3ed88a10dce1b343718143071d083637986bb024a1fcc422854918ca357464c41438de618646628bef08a62c1a092c6430c8a326a025ca9f0afe2ad2018c031009628b436786e7113e1f84075ca13089e27da027ce3b1425012e14d8031145a08342e786c50286013c0258b9914b5012e36786e71152202c44e87eb113e1fdc3f085b10652465c025839322e20f1c075888e809f1b3c01881430dce22743f5889f0fee28b42d882290652465c0518125041a140432d8a9f156a14fc1158a5b0dee0e4c4aa9481009e17ea115c03101460494516820d0a022a7c55a853f06521b3c0a19197027a245c37388a9101622743f5917d0b6208a40b4809d15963b046aa8d9d28f60b74264938c841b00c455e86cf0dce227c3f08a2d03f70b0c4fb41f58dee123a092c031028604940fa81fb0d9e1b9c44f87e1145a0ca444e87eb0c2227dc56180eb1ae20e446758aca83f71b3c373889f0fc228b4548847f10c62284629856d157a2a7c28c864904a507d636786e7113e1f84018854c83cb01441694125824a00c40a186cf0dce227c3f08a2d03ea1bfc0f2865908fe16c40258229065222743f580a302d2245c55a8a9f009e04f43088aab13ee2b0c075822b04aa35c430f850507220d3c1638acb1c6e055c1f886df116507d60188a910062079451685b104521b3c373889f0fc211fc09d865903ea4932092c03103f6314c0188ab5024a2a7a0fdc1e50062028c4a582b5091e1bd455541f5886639720f2c03103ca07d40188a2d0d9e1b9c44f87e11b420b0c59741f58c922af20f2c6cf0dce227c3f08a2d08fe04ec0f2856d156a14fc54f41e58d9e1b9c44f87e110c6228427e8ef90a5613ec209848f04a6312a0ddc6910a41050e0188a6e824b14fc36780310dc628b41ab8a4a809f14fc2788b6f178a104c2db85e680630ff40fa80a302d2013c06c81bb006212940a18a09141a1b3c373889d0fd6227c379853f03f6049450041438d9e1b9c44f87f70de6191c9b390e9091d04963fb839312aa52040e081248063028c0fa83fd009e06ec27a8143053605a401880cf0ca60e846e681e31d961b3c37388a91016227c3fb8a27041a2952018c6cf0de607ec29f86e7113a1fac44f87e1074237340f28125143623ac4748a5f01d600c2092c7f70d9e0cc44aa8451069a04942788316841b18ac2d841bb809e07d40dd84f3094a187c06c86cf0de61844106863f0c8e126c2ee86f3142227f45b48a0a89e7036425286cf0de6083431f8647141108362ee87768377028c0fa804f0dfa1b1436783fd0dce22748be80cf037613d42798507041a313c6068ec0841b08342a185658c3e29ea283c6c50dfa033c0dd86530d9e1b9c45288470c221cdc9908c39013a08a42d88af5189224fc2de88fd293230da279c0a303ea0ff402784f50d9e1b9c44e917d0a7e050c1068a31072e37f451283b380363802106c6cf0dce227c3f085b108fe04f40a08611076616c419486cf0dce22a4405889d0fd645f444f87e1072e35542b98ec123a2141c2b280eb020a1994331820d122622621d9c6110d9e1b9c194889d0fd605a44918ac718fa13cc4fd822b04aa0b1a04ec0cf0ca60ecc04cc09d01320b421d9c0cf0ca61b7c9908c39076623f491c80f289eb03640b4814309e918de028900889eb1b3c37388a9101622743f5917d113e1f8447c8a23154611fc1cb8d550ae63b04a5d8d9c8287033c424404f87fa028c0a184a50d9e1bcc0b48637009e2c6c31f414383ea194c36783fd0dce22a4405889d22fa028c27a86a502863b2c3a181e313aa0f241c98a5e8d4b13d405181f507fa194c06786cf0dce22a4405889f0fee1bcc0b48637009e18fc3218a570d62472a27ac4a5014607d41fe829b0d9e1b9c44e87eb113e1f840b48637009e13d435286430dd228a439588bf15811cae3678329202e2ac44878ac10a7e00c2374c0cf077a194c36f932118720ecc47e80f301620b4c358c2290b6228a2352c1690c6e013c3df44f58de6123c3218a9a809f0f541b684f5009d193e05884b889bf32e426f8d2c8ba7062c29c43fd894a0ff40fa86cf0c9e29cc37385d30d49193e06c86e30d9e193c35286e50c3e276a352c8a5108e4dcc14289e68c9f1cdc36f865d0e55177628280848ba7197c9b94085810a15c21fec4a507fa24a437986cf0c7e190c53545598b7a197c61b41438e86050a1dec655121107d625283bc828707d432a80cf11761b7c6758d1b04c219dc2d78143120222d4470920c8a2b528c2de865f0bba22921fecebf02760ff21dec3bd0de61454a13848f0c8a2a1c29f8a8a8a2b1b3c373889f0fc21bcc27e84fb091e191454586f30d9e1b9c44f87e1077a13f427d848f0c8a152428a861f14e9145637986cf0dce227c3f084fd09f6479c24743bd877a1bcc3678559284e272435885150c8e281a2acc6e9113e1f8437986cf09fa13ec358864718bd13ee35281a6877b1b3c1de86f3014605a427d94270d62191451086e9113a1fac44f87e10de61b3c19485b108fe012c3088a87027a23cc4f58a8f045616f465a825509e60b1a27dc6e3077a0d5c051864f0d9e033c379894b130a184427d86b11442196406786e9113e1f842d8847f045204ec24e852b22c6189c8b2867d05a6387438d819e89f7) (ReplayFast.packedGroup 6 0x27a454087c70a2a157a3e3cd3f117619dc3998299093d1cce45d8d3f011e07de0fb85ae833f11e40cf8c4d262907fe30f81fe8d0b044c16941ff8d0a1964015838d03fe1b8c35d873310921844393849f0e8a0c7c11d80511b9232bc1ac87db11020fac1c887c7111e15246418c8d191e20dca51488f8d76326449f8cbf106e1b9a3e3c6cf06521b9c44e87eb069a055c3e3819691031c6c10e8e5c909328640ff802b0d0a1b3c373889f10f21f6c44c8611093e08ec440827d109228b4322848327f11f6e399802b0fb61a1241bc645106d1f6e393849f063e01446e4832c8e67223c4f4854913c61a14015823b0fb607fc2c48c1b0e66333459547339836184431286e711421a14015823b0d761ccc4f7488f83fe27c23edc1ff15ea2bb42718aee8eb71b3c4a1844e8d0b07fc3ad861111c61a2c3ed88bf11ce1a1436686cf176a223a473c6e7113e1f8422786d9176a1a3c31f47db83fe1a2c471802b0c22194436288810d9a069c35d94a30c7e227c436854911e51a2e0ff88e30d161f6c503868b09c6239a345c8e30eb607fc3458908927f1b343678cbc8d171bac8ff868a921307fc0d388e311fb1aec375889f17c628b2479c1a723aa4c6c5fb48e38c221d6c0ff88e311e62c0c0ff8549141923ce326889911e623e62a48b0291e732646cb844f23fe528a471c75b115e2c0c375889f0fc2238c0ff8ba911d3138c50348e783fe2832471c64d0c8e113c64f48cba212113a45fca0d0a9221b44b1848f16e91a2e117844f176a1a2a3adc1ff0c2218943ad8589183618fc37a868f0de6465c09d8ef916851d6e2c4875b116b18fc3798a2c83ff3b3401541f783ee07fa459c65905a522666128549181d223e2478cbd0a923232440cc190a923122424cc3d0a92304a41bc8a10e66227c379896b0fe91fce4cc8a31227a2a8a0d5c2e703551f6e436896308211ee65118a09089e28ea3cac22f0b611d6e577864d159d1d3e165820f01ba0a623a1c74323191d363a3918c8e5f19243258b768e5719243258ad68e4b33b43268b8c8e431b2c3788d470c7e227c35f885f0c922b5a38ecb8f1bc626fa374d0a31fae09bc84a46bf95be193459646b19bea44a2352ccf1090633ea348d111201e09b480d46899b4637a42418e0c8d0f20dc99246739a3e35142418d308437086c6af457584fe3f042ba8cd08ccb1fd43f691328c171044305863e8cc72ab42be8a928843108435f41b581de06d20e7c5b9039d193e35e8948849b19cc126872c8c7b4bc43974251a8520944093853480db0104036462b8686423a2fdcbb30bf518a634385208c2b2c24551460b8d9a1b3c618457b941215ec505409f813e319c63b41e794e2079c55b45ffa6ba36b22fdcda50c9a2f720b6c2b902da3f1a2eec64d15190e4e078941c8287123c0a1409f9a0234e41c98cc28073008c01b809f007239da2b9c6d30e4a182c461456d9ac2480c6b742cb9b6a0b2a2a6c02b19b114ce204853a8a431af431e449b8dee341a1c7c49b0a690b1e1c782c6838307040e1871d24521d3a28fc1070bfd141e4c185018732266213cc27916ad13ee20091b887fb13ec23683fc89f740a4233916689eb09544c944f39fa209b47e9449b81de2542228c37300ee49c490c9414882b19442e385e687fb117c815436b86d640221d0d14b02ea43321c7c47108d640321b5c467228d0cb619692ed200e09c4893432da28218a488a4317a00e119c89a41ff83fe242a18ac31504e21e5218ad0ab02da433a03dc2d900f50b1e809846d22a901ee0808271062a4a6403d42b5856a0b1a178c0dd01da080a174d00508be400a163d00d08be403a15ac46d08ce454a0f8c0ff03e1094e12992fe8567195c29942799662120c5a2425b8cb64e9a129d15f08be4082115c0f1259508366568b3b04aa37420dfc7bd04f504f62c0857d15490496512857b1445028e4f7857b13d900c65278a9a805700ac0188a44813b131c0df40858c3e0142015c4a5010a0494018802b013a2f4a015c13d010a04940188bd30062028c21b81a1045228fc2bc8a19147a2fa401541a1a3da447c72381470292251a09ec0850e02049401886e304f2027463c8ab3235e0ba204eca3f0a9215e451e8f1f146d02160188a3f041a068401886f30dc6021404e84110c7e274c29f861517850276018864713fd02161068031010a14fc51d4085806228640188125041a068406786eb113a227c41d86570d8a28ec28f88e311ca050409e861f146e021428e8413082a184452185bd18fa0c9c196874d0f3e02743668cde813b239c37588a710b2227c425883b14661bf42ee8a3d0e42292436f809d264230e4159945b0c9e254a042c4ef09e228f430888491486292432f83bb010a0e820d0c20d00621bcc37181a102862acc321845305d1083609280d9024a00c40d0820d19761ee41b4420d8a9232e442841a180621bcc1788410824b00c45da81250de600c40d0822b041a1914018863f0d9a184461841a1806204941158253034232642a48ed11905068677c86f30c8a18fc3448ed1147e1aec2a481a1190d094e379813b04a6191464c85490c3e320a129c25b17d6152430f8be6845700c43798c03082104960188bb50249083664a853f1931050e9868ca8824b00c409286f3028610445208ab306d2114c12d851915fd050e01886f3024a))))) (q (q (q (ReplayFast.packedGroup 6 0x1492027cd4703f6013c1c681e10cb6229418f837483f729145168d47113e1f840fd404f9a8e227c43185cf276e4c940278a2c84fb09f482d865303ee4f04108849311b9162646689f08acb3fb48c242f18c323bbc17891bb0cf60382297c6cf0b960df20f0c52f03c20df411485b1147114be51081e18a5e0df411481e08a5f2864367837d045228b42dd93a089371bc424d45158d2e32ea26ec5151be50df60ac802a863b1bdc290429d8b9e17fa09ec13d151109f63a38bc883ef1d1429741f58de629620d8d31106f906be0838fa4834f1b0444d41618cf23be20a1c143082105660d88159093e1c9c0fb81a70b120c740fa827d01c219743388161162218940d78b2e834f06c40ac849f04fa069c18e823501c219743388687235e1924529829d193d0c760d88159093e1c9c0ff81f703ea03843388c4503fe276447d862883fb1b1c49e41a783fe06c40ac849f0e4e07dc18f81a70caa0e340fe865d0ce228b44c788a50dce528c5ef41fd81c205620d3c1a703ea2fe46138bed0dee1b3c446863e83ef12040fb80e083eb0eb41468d2511da238433a80e082b317740fe81b103fe216c0ac81f50aca16242fd41f5863a46ba0acc1b103fe177442d81a702b2159457481f515cd05662ee81b1034e07fc0fe885b063a1374118815889bb2d6c36784dc8bf738ec56981f515a1137631f81590dee08c45ae431d8d22137439741fd83fe177447d81b110b607f42b28b0f03ea2c120fec1ff11f617ec0fe86cf19362dfc8768c690c9a02920fec1ff11f617ec0fe88fb0c7e239c18e41fd91f607f42fdcb6b184e2fb45fc864d03e9177639981b0863b1bdc5c641fd8e4a1b9c195889f0fc21b6450741b395aa227c44e841319b906c60d981fd03622a544fd8649235d07f639581b3863a07f40d885fb0366177411d85f90e8616220d9c5fb036606c4321864913d63de467745fb83fa07fc47d85fb0bf106ce18e81fd036206cc3638fba8367351c44f87e10d961bc4a1386330c7e190c32481b30586327a319d4270d961bc40ff86298c7e17ee8f38abc8bbb46bc17685f883fb0c740fe86e306b204cc1c88fed077507f618f86550e8e07f4692839129320eea0d8c1b114610dd6070865d131d06ce5a68b2f0c662cea0d8c31d06ea06cc0d381b083670e3432a831f093e1c9c70e85dd03664d543bf87690ef609b44f045dd98b606c60d88a2086eb07fc514431d83fe0dd418e85dd0bf638ec8d78ae482b30564314863e8bbb28c418ec37503fe177418e872115ae2eac35f4721863a277c324831d0d7d17761ba85dd0e42351c44f88630de2278446d84130f311c865b186490d7e2b3a2eec37503fe1c842ee831d0d7e192450345dd8e9e351c44f86f110be27f21bac1ff158207fc507875b1a8e227c3f086cb0de2177431f89f314522c7c11783748eb707fc3ad472185da1c823cccf13110a217a3adcbcb0bba17e23a7cef518b51d0e2fc91af0f311cae0ff8ac08d7f46bc4fe46918c961cbc32482c316c5159639586be8abf476c942452981fa14a228ac0590e9d144e27088528a1b13f4286449da2221a4480241559c023be4789840302a902e605c8d9a890723e45d4440b893a01da106c71b1a4907fe0ff840b147618440ff88f704ce194401586c50aca1c9c70e820d284e0bb4530911704aa1dea106c20d081607fc3ad820d00561594393861f1c3a0c7c1c68513081618440ff88f704ce194436286e3237e17e46c386110ca21b146ea8dd9173609543a18dbd0172120c3d2420d983618440ff840b17861b9c44e87eb114a211c01585650e4e187c70e831f0a26145447b82670dc632bc1ac820d0c8a352c6c085490ab235f43e38d86841b08346a9855f1725159628985150c2207fc2058bc30aca0bb44658a088acb102c0ff8add0aca1d6e3df8b3a8acb187c0ff86110816144c28a8add0bf22a8c5e186e30aca239c5df456583fe23dc3e3802a8a2b102c30881ff11ee194401586c50dc630d46108515071a187c5be8743185e28b43e3864509062c2c61d451583fe102c6108c5b0c222f0c5b2864d1169144e0ff840b11ee00ac28987271c3a184401589ed063e099c19645138c2207fc2058bc30dca227c3f087b913d9102e20585130a86187c51b451383fe102c30888f704ce00ac289831f0e4e387419689e28a27144c0ff840b166a184428a861f1472106451b45158a2a227c37285178d9a290a28ac7e1107614744f18c0913fd144e50c840b8c2207fc47b82670056102c28b85130a2a22bc516831f0e4e191470e832d15dd145e20581ff0a26145462d88fc8a2b14fc513451383fe102c47b89e10c2228ac12a86cf005628b428986e5114a211c14285770fad144e51686110a86187c5768c1904aa1f1c60f8d471dc615da205c6cf06521454373889f0fc250f48cb87010dfe18440ff88f704ce00ac60d844f0816187c3ad8c5f1425102e36786110a86144c28c861f08164b04540451583fe1454a13861111ee099c01585170c3e15945d289f68acb15943adc31f0e4e014419645658eb628144748a0c8a2f150c29f85648a2b0ca4367861103fe14546298a610a2e465a28ac61103fe23dc01585150c3e30443e386cf0dca227c44e87eb10762a144fd8ac7152a106412a875b0fe62e4c50b855f83fa0e4469245158c2200ac2a1861f14fe) (q (ReplayFast.packedGroup 6 0x3d4276401da29a131c04f80f501220074866806703a206aa00ec091229a131c07a80df01ba035c0bb90f90222097c804913b00ca07641d1801d21ce450c0979009007a44ec04f80f503c603dc3b3876f0ee620840e580e283c705a46e741d9813e03d441684e703971684256914f038303148a241bda01200f4032913b0122131c04f80f501ba12a429484e725460a6c14f882d195e44dc1d1801d1f2e439c1bd914282ef45340e38091098e027c07a81770357208c189882d0aa6139c25084a9035505de0f1809f00ca402423b85af12b5027e06f8f3d1e8211748a5847108d611948049145228e044c08581110802031489d906721f2453c2d482dd229a027c0e38897037a14b403390cc813f452c235914508e2402402b8465228e100406b8335022243e42d480df19fa181406281130b5e05dc15091431c6e027a0dec4c7012203d49b58313094212a42a981aba32645220bbc0db01ba035c19a83c0828b19bc89b40e3815a0a7c7cf9136810b43e4804817102ee2544850404b845e3652013c2ad01c61f3a012c777284e1bec013836d009e3bec3298f09004a0f54586802706da013c77d8bd305861f9442293e30c2e2a72013c145284e195c36281ab1df61d0489190e90eee1bec1ea883d0a36021430a8bd30096009c3fc91dd089e2c320d5c1450eee1bec3a28449071a146ca13865707aa1b1498d90e9010a06ac30a41458c3a00ac77d4085961a1cdc3bb86fb010a0db42248611153a0f545e98255028a0e2c1c4851b0f8e24a20a2c8530eed02161ea9427009e3bec30b8a9d0eee1bec6358701010a146c1c590e9028a2c32042cbd3065202120d5cd7b045e2c32042c75700950096067851a80270e1c53b400f8cb2004c00785e52161003e37e8013283e035476a87090df61abc35586a30d5a128432c829b109210bc214888920da1da43bd8069001e0b4c38f80c3008e43043c58791039a06aa007c6fd283e1dec03486fb0942003c15b87850efe130c08482d929321e449dd87810f160fe412e81cd0735004e3558e4d0e121bec32c801305a23d64243800f1c32030a009c6590bca12fc0e080b1265a19642f286a7053612dc0ec81bd010a1bec8e392ad08fa41b43be877f004a04243bd8791098a084c26c80130d360d8c0e58cfe83b3196411f41c183b202140e041d9a65a19640ec80b105360bf437d85e5096e471c23e823f037a4ab4042877f20da1df434d8347004a1dec1b184c51a2506f60de82150f210bf62f284b705fa4cb434141c183821d4a17ec6fb05fa256211fd32d2931076632c85e50df603bc0ec8035266e12da0ecc0ed0cb2179435386ab1c9a1c2435186ad047e217c99681d9096e14cc20483eb25f214ea299c5e5265a076407780db01da1a9c37e84b7081216d49c28cf50a6641b43be877f0d361e2c3a983c5243914ce06d816524c907660ec81d70d5a1a8c299807690bf179432c84be90a31b4c1cc8882837720fc0dd40c78de2031a427c6c123a9212636285e70e0e1ada41bd22f009e0c421a1c3430a6118ae30e8850868714e4284861a82db05b41a1862a905300848754825904a44623fec9050ff920963fe8c55120a2dc23fecb5318aa2f6a3f9c2291af51f6e369834b1b12219a2eac32904aa175422747d784aa1f1e22783071af11efe3238de68f4b1e9409947b987321822127c399049d129e183822f055a129c6b44317862e11c423290048f53156451647a586b20d5c0fc8d248f47291c562825513f109061ab8caf13f108fe120823f285103fe07f80808a0f141c4c0464d9a4a0e34326449389262bac602822f172d1e6623c896e8ec709b480c457d97723d7c61941f58afa07d23adc873260d18d636286348e9f1b049af47498e8634ac7c743b781ba036c1db4405a34e10123a1c4c30946224a268d27f24d6134492993868e6705ec709817520f11cbe6d78c290e5e1d240bc8fe08e5f30a43fe8fce8e571cac86a905724be434a395c17320ba43ec92f90fc89eb13d44c047258caa1a12390cd8b109e05ec0b78fea8e1b37249f082c88d7f37c495746858fa21a1404646918c72408c8f4437f84d636a41bf46798cb2171c11f85e68c9b22f454b463380a212e21eec6fb107902e632886c507ba1bec05c4629886e209494093128c4b1bc437a8dea8bff0fbc16745fb846a273a28dc51b1419172e463876304622d9a1a1c00506860a9485745838b96266c11a89a487df1c3438a83ee88431af42c184208bbf16e432745218de21482233d13108ce0ba22eecfbf0595172e11b899c8a3715fc50444938b9e1e8a1f9d23307e50fa69ef93d486eb03b4077867a81f303e43d4436fa48e0fa2129c35904a5078601b944a82b309140ac404f809e00aa0d9c5430a922a62027c04f03c2124c36381b30cb646fc2e581e10366196c24986c7237e013c1b783750b761bcc56a84130dce227c3f086bd0bbe4c5c1948a4886eb07840d9865b09261b1c8df83748367124c0f0884d0a3638ec0d986cf13fd06ce1b7851b1c76124c0d98a008b971b3c52441b38b7606cc373451b86de28644fe892113c1124e1b7851b0b96316424989ec8b9712941b786430de62f4c51f88291475146e252836f0c861bcc1ea848f1431124e36786430de6123c9a0851b15a90dbe5168a4506de16c21bac04f146107ee1c687472306) (ReplayFast.packedGroup 6 0x452c023804914f601748a540538012014a024c00908d611c48a2900900c20222023c047228e32e422e914b0a1e0044004820f20ce01248a284792012394c408855100bb167c8a64049888e012425683f2808f32e422e850f0022002423b8473201245147898043240e464c107876722922574400804680b3481c25183f525ca1d9a023c3f5084500e670e825b25e9004601c81690fa200e400890f900ba42849808059043a402403681690012011c0eb8cd7029a07ec101405d80ba4022036c039002243e40048f3d1e8201b402e90a080db05a410e9301096a4e9c0eb83a0808f0e848044039801205a401c9145275240248a583a102f64374850403d81fa4974055403982d2002401c845d08da02348044039a0ce00e425680fd09d201cc4174039898e4532008c169001205dc8048011219a05ac45690a0803b12b41f3401182ee4024004914b02f20694850400981b600e40049067021600440b4808480230024833810b2012043c89d914d007243e404f801d226e004415d8caf01fe068c3b7401d80ca025416b81ae80230024833810b20120194087913b229a00e487c81c70b46131c00886b30d521ad407a80dd1e7a088c14881b106ee439c8a18093078a422a004d14d007243e40e385a3098e027c07a8091003a139c417882d10661dcc3d681ef03da02ac0b48001008e00f4004910d20120a0c89d8303015d00762569145003a037c25084a9253a452201cd14d0022037c06d80dd11c20454833913b00724284036879f015a0a6c14f80e7226e439c0e68223052204744ba40ad80da1dd406d80dd01be23848338111201200f400e80f51bde174405691452292128494e406d8072428406d80dd01be238483381112012027c96c80f700bb05ec8a5403981b6037406f88e120ce0444804803d003a453400886a90d6a027c06b8f3d1e8204ac11090e7039a00e402e82190d1a0fc412482430b9e179414d9145095a37bc40a842480bb036c06e80df11c2419c0488111201200f408a913b229a131c04f80f5195e44343d89031054a1d9c16e8773229e1744056806d229100e608a913b01b6037406f88e120ce0444804809f00be0184657910d228a1ec4152934d1bdd00762a9914d00ba04bc87c8115022203ec833914d028a034400e81bd228e00e48a4414581ea027c8a684c70b22205c41984ec825f4534263801101ea036c2d181c7025e43342c888270f5e07b40b9914a81f74534263801101ea036c08690f90b4603ec097c131038e059c2c88169074d03ee8a6810d21f2168c087913b0216402404f80f501be43340b882fb0f561e9c3d792d909a2208490391470b42451467e8601229d039e00886b30d521ad406e8f3d05360a7c0d8913681c7130c8a440738ee631c2008d14d002201762cf914a80234534263809f0356451c008906700ba43e40888115201244ec01e8039229212a40de852906024a8a01cc111201200f408a913b0072131c04f80f500e6139c951882f195e1dcc43b829b053e0512039c0df094212b441c914480bb0244035809f035e00e4263809f00ba4024089913b05ae44dc0718831105e4ac43b980731e8e4522039c0f501ba01b407d910d1cb60a6c057406d894212b42b38403228901760e384c7013e03d406f805d1062215427384a1095212b48a49145199e4a7202ec03d013e4b640ec4039a29e00e489d811521f201ac04f805d112220c4416806d041219a403f406d813e4ac4073405da1f2024404f81ae8073024403584c7013e03d406d82dd0b4206bc418882d21f24b6441183a3022207448739009219a03dc097815c802306ac8a3806b229a027c087810d227643e401c9149012e00448a782dd035d00468a483f9021a43e4087913b02164024035914d013e1974008805d2289004626380430e86128c9518831105e004413988131e320b5c21286870fa901768a483f9021a43e40e3810f227601ac263809f01ea017489b93ab05d5017602e9149021e042c039806d05764f1a036d009195e01b4886407387f2131c04f92f68073043c89d84c7013e03d401c87650ede49ac410807309ce16841f884a10ace453a01cc4c7013e03d401c84ec80e7027c263844c8073043487c806b098e027c418882d256200e471280088073043c89d810b2012037c79e82db05ba0b5c8a1914f226e01cc24c93ef24aa00dc1f88039057a455c43e87290bd2091a039c10f22760b5c89b82dd229e042c03990088357453426381ab0382452420481cb20ce042c087900922760b7416b80e3229e44dc418856725b201ce05884b30cde451465780728397453426381cb0ef2208407141cba29a06ac0e091490812035c0e590090226044489d90f905ba0b5c8a791370ace12848e380fb26f64434850916f042e2ef20e5c1c12292131c0f1913b022a072a0f1c409013e0b74071914f1062159c96c84a10f620c0443b41cb8382452406884c7013e03d40e587650ede08244108e2c839743e401e809f03b10706263809f039620c441792d91e32070489d810f022a044c83390f9201200f40ecc9c32295070616d82dd05ae450c8a7913703823e3c2a985630f9a439a0e5c09f01ea139c2549067021e221c89d41aba29a131c00e906702160434071900921f2027c07a800302ef05f48a5400380ca20c441692d90012000c03e40e3813e))) (q (ReplayFast.packedGroup 6 0x1c32097c6fb08a104b623c8888824b13c482f8b94801f1c14007411d9ad6330208cc54114a90456950896f097d042e11a830707ae06fa083c7e1058504061eb897e81ff1cec96b40fd97ca318407b8c0b1f962ff207dc97312f2197c4bb40f7945a197c63040f599562ce461a844f1775028e2bd80a3024a1e5465240e799ce35d45d18c1d164e038e2de87be81af1a9468640d18b8a179a065c6c103e903261d592d281671b1406540afa1da2b9c5688237160902b62428b5517ba08bc62b40ab945e2b2455f8a4718b227e2023c583008d027e0878d16810f01bc797408585821eaa03fc255001101f684d90ad04de3f7a032ce910145016673f9026809b074c342403b8d8200ea024cf2d10d61fa419d868f077d011e4d589b5045e268a022c68f185900f6323827f0662093a01cc0cf116500765629249026a42d200accd9220100461b883408013005487c8009094200e48a2803d009a4522004c011003a4024004845d010a428401f810300fa1dbc410803d203e452201cd14b0012117404290a1003a402401f803d2292004428c8058801300748048009228a00e4237914a807300248a2803d2292128c0088085001214ac8509145229614644e0801d0336058c3b8803d2292453426683f5201200fc211880f101a122412e8553036e439a004c03d22920024062914f099e0074804914b08e245342cf8064803b0024024800908ee02148509145007a4524251914b0a3211ac00e86331a950076042852a8013011c8a3801521f200f48a480852142004400491a320120dac01f81030039002600a90f9008e075c8a3803d2292002479e8f410b3201fc0c3803920ce03f4254919908ba011203fc03d2292451c265900906d6019600a90f9007a452404290a1002200fc081809f00fa45143b7882109ce1284026c4a90e36419a023d147007a4524866804701563d1a023c0852142046c008881d23664e1c8a6401580120054833804d228a011c2508e28808f0054833804700fe019431b407fa29a168c083803d229213340e3809700222e1400a9067009a451403f8087018a453c16e82e322763cdc89b4087a28e021c055c4652295021e01e8fc9229101fe8a685a3020e00f48a4883123490136023801520ce45342d1803d2292004404f8636808f45342d18107007a45242668085214211740239145009a0fd425184e71062204c78d914a808f011c22e801520ce45342d18107007a452400483f9010e451490992b100fd021e01e914907f245342d18107099a128c27388312562484a03fc83100fe38a202ec45f098a4e1c3cb9363193900f68a6801520ce00f48a5859f010a428470e84b3228a14ac28c9412809300247834045a296021485080110012061c0438057228a14ac230403da29602148509009007e00443ac401d8f1a01f200ac0fd010a42840228011229600f48a2846b0a3231c400e8775002a032201ed14b01fa02148508045007a452425484c301561de4410805d09d500f60568401229602148508045002201248a6859f098e00f467484a12012464c02b8475270502b68a580fd010a42840229147015e43e48a384c5229611940088009229a167c67484ed201220b426880ad219902be07e80110b5202cc41987ad03da071c8a6404988ba00248fa8048815b061c9d4409fa40e4dbc3a14085894a000a03fc4a10966038c2734049a01211c48a5404788e6451a001d14d098e452c2cf807f228a01840248047000643e40a690cd015a027c0429008813f117404f40ad83a2004493f8209059a164487385530441027e08184c70b3e4ca2001c07f228a01240018842810b11d429c4003a296167c024845d001206948048891038e041c00888311066000c96c87ad01ee020486c81f120ce0c14886932d227501fe8a5804908ba0044004914d0b3e131c04f90f900fe43340d29009240e1dbc4108085112501fe0e38107098e167c00880af00fe16442a980d121ce0b343cb8821015903460088129010a06dc27381dd106232dc8a1928f073a057a057c107102e20cc056c08509cd027e8a684c72296167c0088009015a433404f81d121ce08840ea8553040616440c6885520124b64903409f815a43340248011059a027c8d991470ed6481c23b9008815b00240c081d70405027e1928446810b002425084ad041e419a039c04f1505014e1948b1908fd012603991452296014c804846f0092011c8c4856d16fa013c593823507d24432024c0472312452c5be813b008e46248a58f3f010a01245df800909a64a0488682a920cd01263208073228a452c029900908de011c8c489c700220a6c02489db013e179c5ce930f095e419a04fd14b008e46244e3813b1e7a08a41a087df0fd64f54096812b173a502c4e994951735012603991452296014c804846f0086011c8c489c700220c7c777913b0302040486691a700fa01243b28c6d21cd02160128bd113a501ce0398047262901ce0399147008e00440938129239e433487384a1059a1e5c8d988212296021480491b7196243e2042c0111ca501ce03080471e7a3d044a284010882128403990e7262a00cc08c812b024e433404285c3188502160e4840100223c4422d8969229203c4260914d059a158c3c792731e3206b4246835f05322492039c04700c25062036d1f503390126094858c808f) (q (ReplayFast.packedGroup 6 0x6c4924897f130209543bd808510de041c2cd922e810b45b41a986db02764184924874100661f4403e81b112fe260436a832904aa008c067808507d60e441a587ed020e0b7a042c6db22da0d4c830924922da0d4c30e80e5035e48ba011d16d06a600cc3e8807d0276008c1968ebf0bb602140d880a8810b022c0ed9249010a176a045d287003e186a042c15702f225fc4c086d50ba9008e8b683530fa2028409d82ff07be043c05d80b5275e3afc9248013010a008c091408582763afc2ed872f080a011c0e7922e806745b4019835323de1c9c361861d276e19fc3b483e080671c9c03e813b0db645b41a980b70066418406481b1011a022c5d780dd0042021414840c98bb602a64bf80a90fca113c4c04085871245b41a986db006641842ed9249016e01f43a092d301fe0dec1bb84d70da2021404580210c1d0216924813b065a06c40ed897f09ea262c4c0822f1ff215bc18c85d5010a3d92019c0b700fa1d0436d916d06a61b0c06480330c364bc496940338d861d048b683530db601f405b80c90712373c01981310c1d032609d80c900660a5a064c63d02ce4bc409b80ed01b6261c4c181eb218e023429681cb02b902de03e813b0e8245b41a980b71b9e03240b6816f026e25fc4be8361026905be09d801f01160cb40b785db1f8e04d40bd897e82df1424293416d8276260c09b801f01160cb40bd8fc7140104de30d816701b602340f681da81930e248e0887f070502de36d916d06a641842ed8ddf057205bc4bf81351306032419380b70db1032636d916d0e821b0c37e8389251a03248e091a70d6e14143ce41359ad202de3f280a9908a49249f182de80fb04ec8b683530d2209ac93782670c724f6413493e1004200cc28880dd01da022c0308167026a3afc26b92490bb605b4993897f130616f432f87be806b45b41a9803504ce09a4019803701da03c40b3845b0a71018605a80b7019e121a01ac175006a45b41a986db03f6018405483df07a204dc23185310a0a13f427a807d0b5e418c7048171217904de30e831f048902a68b683530db607ec03081bb015214e2072c6db068645b2054c6db0e8245b41a985310a12186c97883eb071a18741224061a3de25bc950808d0116074c06d8111003e059c27a81ad04da420c84c817320ed00d636d916d06a60184054803480c304dc0a7845b09fa0e3a01ac6db00c214b48b680e502fa00d40e6417da2da0d4c30d92f11a4903961a98dcf0e961b0c072816725e203b4077845b07c60e2440240e58e961b0c019803502621adc30e85cc8047007c0118d2902cd01863a5806102ea1d048b686c301ca1cbc1e983df0e4206ec0de82711fba3f341a2817d00b60b14943417d9e223f6c7ec8005095612e42358c8281cb05d48b6835309e901863a086db22da0d4c361819919fa100407280ef00c21d2c0be81670a6a3fdc5d684fd0f3a0fb40dd83d907be0f441c0872f0a0e1ba20e5c501130105f62848535026221c49ee40619052018412841758db645b41a986c303ba25bc3bd81750396436a0bad16d06a625bc7e990ab08e2261c0be8175210a41e41ef861b037617949ee41dd8db645b41a981ef03ba0ad44c381f503f72fc40a741f58db645b47e990ab02fa0d0c84241dda3de4a8487881d3213e00140ee82a5211907be0f780a9811a022c06f80a883df3c44163898703de116c07781f5029e254483041f5a14a3f4c85590a9215a05d42cf90790e92373c2b1908083df00d409b8fd3215605f40ba90850c3641e20f6c32d02f206ea0d8c1b10659078e19486d50fd620d465a834f0bea13bc0ab920883bb001485387a1214907663e8895705a5075e019801f23ae24da0e6d3bb01c1072e09391a71b09072624c85708383242c079872d05de1a0a0dfc7d102224ea425f41bd837a3f9c80e41bd8ebe0c520d8c1bb0e6606c40b7878683771eec279827304e242320d8c7331fcd06be2258cd4835b1cac87f90d702d642ca0d5c3511f55068e33e833e829b0ca4651839725c209b43ed41018e06193c3f489b6803b16e4161823511a900460d18645035e00441be81ab137900460d18643132206bc00881ad130500460d7896d0fc204040d18643029a1b8c2cc801106ba08146a3889d22fa053c308861f138e007488285a30e4500464bd800f12fe1b8c1c68745056606c41148d7b002106c61c6800f0e8a0acc18f861f093e1c944e3941f065905364bf89ab13521f14a048229027605342ed41af8346190c4c886c50346190498d802a83571fcc4bf41a3835e351c44e896d10c616ec2eb84130de61b2c2cc897f034606aa0d7c96d0d761bcc0d78ed3131106be4b685990de625fc0d5884f004a26440d6c97f055e4c4a0d5c6bb0fea15e40d589828347213c66e8024820306b42cc835f0536351c44e917d03461c8c4c98611020226420d6c9830d76191c37987f50af206ae1d9898c8347161c4c686cb034618ea0aac4ff085a05520d1c879034606ac36586f30c7e00944be898313263a6c13f847d0c2238f44c841ab8c86191c4d586111359068e32f81a30c8e26a405389a683471b2c37994310c7e11f474d8024833708d41a0820103761f9a0c3c6490b02114a0bbc863046a233a0b8c54b0a8a2a620afc9ed027e27820aec32d093a11a480587632001053688f81fe828b0d9c23f4135a7b2) (ReplayFast.packedGroup 6 0x15d205bca790c3e02d60278aa6815322a4a51409784aa041c11a847a812b23d415582a32241024e08c8a26812348440e4408d9bee2d2412a8cba809b187c25289c6806b0d740a78205006a0132042c085011a0f0c015408d811a024c042408d811a02440424093809e02344a686cf0dce0212048c6112946244a046c8ef113e023443c890f1dee245a046c3a911d6227c3fb808c8117053c36390e0810b239446f808511de022c46c88d30652024404a8307045e034a046d3f511bd022e04584a5120d022e48b808b11fe025c2bc891d012a259430e890e8117237c47283290116248c48e87350dae51fc45c8391175a19749eb88d302ae112c30089130daa09541a688750bed022e045891d012e025448b808d0ff6215c77b9407121e184c489408d810a024c04a88eb1dc223ba045c38b123a470c06a8ed4810b004c48e4077a42e0a82016c53909f614d2014ca831526138c55b401587c6116a006c00d002a1b1c782400d802a00b40068029019e1d541ac82f080c34da41694015819e00a43aa802d1a5a10cc00a802b157d005665c802d009e01dc05f800d040a00d4006835b1e02013c6968433019e0ef432a8225086a109c0148cb90d8e3afc38b814b0e6e04ac094806101de4a748818015120619cc14e8d20802b0ee400a4077801a0582030c33d17fe0052016cd2d09fa1b6c2398530801b34b465c800d005a0184106872680c3003421384fd0c06033c03b855b02aa32e4030837300ee00b40068433082613f43018029019e1b1c0428fbf0caa0b2a042c13d06fa1b2436d86df0dc20212030c0611d7e13f430191c51d95018675f8cb9005a003401480cf09fa1b1c1d2808b0caa0182045d251197205541b9837d0866104c36486db0cc602160458ac480ef109c21980cf077a2c8a016c00d084e10cc27e8603019e00b48ad8914805b00a421984fd0c061b1c5c58155005a058c0a38139037214e40ea8475032d00b637086df0db61b2465c815506e60d940678029001a00b411484270866104c27e86032852085c11280770cc63e4c562808501173e4c1128cd906ae03f48ae82790d121d6c06b40858dc21b6c5628cb90cc61b7c21984131e66177c6638dfb1bd238444288d0480ef0d94027802b163e18fc320831f0c9900b62138433082632e427e802f005a24444a088f1074a01dc0428919005501de27e86c700ed021636d86df01f6257c4b889670b8225da03bc3370435003621984fd0c0600a4363800d0dbe2e2c65c800d0c5e1b7c213843309fa180c01480cf0d8e01dc22a8457010a0ef404580dd076e449424f408b9c5230fc17782f50591021636f80cf076a0ef40eb81b700fb50a419a91b080ef0034032c6df17e1003665c8473116e003403b822b00c901de239800d1d7e10cc06783bd028e22dc21384fd0c0600a465c80cf10320cd414785c9059601dc45191c500fa19fc1f7407d9ab2355c44a4077a64618e4113400d88e622dc2138cb9019e13f429c85310d523afc670948500ee13840064077a42e08ac1dc8fa31c5224042ff4065a42e3e8c7148901059100a665c80cf09fa1bf438386f90df6149c696837300ee08ac90c807d041e0b4c032802880fb1bec1b980770df21bf40978fa300cb030c23a88b680c3018426e406388ce11b417440618042177202dcbb7143901361889086806b079c4cb403381ce2b12011c70312361fa41958341162608bc5c8401f809e275a00cce951d2e1c5a009c013004618748b6835312f600cc01a8ebf02be007c30b805b16722bfc59b847f0fca1f7c422801915b2192c2c740199d7e45b457f8b37167216e4496892b0db60d4c4bd83c30536033c1ee865b16661bd465a81e307ee13e412b82590c4227a4026841f063e1d2c00c94730fba05c418790b280b7185c00f916d06a625ec01980351d7e057c02d80cf07ba196c0318b05167e308c0308b4880c710740d440619a4e51cc0df874a80b718848b6824506a625ec36189e90a8a10743298ea721322c140a28b3f0c1a0ecc1e680ad161e0e6485c401fa2da0d4c019803512f63afc0af801f1d3e42ec02d85450351016e75f8b370bc22b64067865b28e605c40d4401fa2da0d4c4bd8033006a3afc0af84130c2e007c6e780650d82278c4f689f313ea0ca436a85b90bc2277c1ee89ef0dea049200fc61722da0d4c36d8799082625ec01980351d7e057c39783d307b6016c00f85370d6a14144f689ef070226ec4f2405b880211cc22d84a5237500d636d814f09fa149421c88ab0a6900ce30e80330c4245b41a9897b0886053c0af82ed15fe2ca459b843f0512192474e8bd0806745b41a9897b0a1e04fc0a7861d0c4227a421f82890b2d008e4f080138c2e004a00fcdcf0a71004e310916d06a600d409d807d003e074c01180130bca018c18682448047007c09d805b004617940f093da804745b400f835303a601f409d80138a564924009802304aa0b1a011c981147604fc50c401f80460c7c09d8ebf010a01f48b6835300661f4419680232492004c00f89810a8a28ea00fc1570e821b6c8b683530fa20cb406786c304aa1b543bd801f03b60fac0bc839125e225fc1a4850902621fb43f886b7020e211c2db922f0bea178c22582b4803f033c086861b1e72007c03082bf28e5021601180cf0e821b6c8b6835300661f4403e813b20c2)))) (q (q (ReplayFast.packedGroup 6 0x2b2042c7f50e06230407340538d7a192c2f64033846a1b44019825506520e5c0428d910ffe014c0488232810b0e5c19486d10b721af47ce8c811182230c4648239045a1f8498b87ef10ba202c2f8847f023e36741e483fb02d6070c042409b8d7a1c0c3f487f511821fb436885b91c823b0423f83971b3a101c0638091823e19a4333816b01c901ce31584a500e629f40488a83146e1b3c373889f0fc2009450f896309624c4a048c091150621b451b86cf0c7e1b9c44f87e1140a191c516844f13d10246039800314f9023602780250285020e0278a2880b3007c0154033834e1bfc00e401f8066027c00f4033803e187c019404d945a191c04d8ace806703fc36f801f0d8a216c99080590066195c25b801f0066216c047808d01fe1b7c362932100b2474c05183650e76093432b86f9082610a421d80910c22293402680830bc6179432e86e5113e22943f0883b108e02dc19380b101261042058c0a30162104205bc6c50d6e24ec2849428816302645098a0b273a2de414280f4813728b4515828516b5026632386d91459024e4ef864713ed02461b286e31aa6274c5df8647091d023639d86f90c6a33ac1e785b281071b3c28b4033894a007c07f885b0066184430f8365027a07fc114860b090604643668aa8806700cc00fc08301fe494404c885b0122117405b804f188a023402786e3003e20dc372889f0fc220eca41809a81070244041808d801a04340484083811a0df407f9251021e0264048826910b6013c48c845d016e1bd436f932105c201341918117010619740588093065a27ca049c0250dc6005c049853f1742182a049cbcf1bf2289c52a80e316910236928810f013209a442d8919009e3114114824527be4f5417081f91e0a024c0378f0f011a3a3a049d4030125026e9188c3281331864048c90d012219c40708158812324343db83ad123219c436e873b05aa013202dcebf1081016637c855f266d013639d872d03ee0ec201cc6e5113e1f849db87c5092231a2008c4ff1b7602440da93c48007187404f80030c224f64007c3570056030a003cbf304aa2bea001c09f0c221874007802b0cb20e2c001867904ca0d5c06140038cb2048c007838b01320ecc30e8611013e12942148437087604b419a8039000e1f2ca0c837f070200ac1ab8bff07262b14001837519fa17bc02c826f13f1001e007865907160264091843b08520cd409684370c3a027c074861f094a026c092835d006a01341058007264e4414534898b00b60044a1a4125894a027c091800f0cb20e2c0748099087610a419a809b025a0ecc30e812528d60d5c0ca4125894a027c091800f0cb20e2c0748099087610a419a809b025a18741c28381051a0d5c9d9819481370e2c4b0820701361afa074c3212471003e091812b0cb2184401c812501d21a04007866c81d30b4c164870f05161a0c07484ba82570494067879a824b187c0288123001e1964362840d0c221964092826b18c62932092c61d013e00ac12040398e6e048c30f86110cb21b1406786df2642005401c80990162070201cc737007219f445c41238c3a027c1ab86590c22048c13583ff27c2318c34141238c3e12940ff861d0c22002408e89f900122b1412a8c9109c63282061c7a30011027e0708611013e04bc0928745071a0bdc09185e508920dd493a80c28247187c32c8745063e027c17b838d0d8a048c02881eb0e2d048e0958125013e184417b812309b619ea095c65d013e1844135861d0c3e04944f48a37025604cc004839104aa2b141dd8d728257187432c8125013e184417b84a50d8a04ac377931b045504ae1ac84811a4a1e940f9812a813f049418f8745071a196424f82cf0c2204c404f941482631964362838d001e3a8a097c7450cb21b141c6918c82573ce464280f2824b1b1478240e79d823ba426a83970652202c3f48761078e0f24a1e91d1020a071c07341078dea336a04bc237012d03662dc86d5020e1fb443791eb182e30da068c329170101965138e0317aa009c52a405f88560342014c61d0c3e036401984a5005600a2019c0330866184439b819900c900ce28981290cea216c36f8379011e187c8e9852b09fa19d432e86110ca21b1430e805f0bce10540ff85c50a1a00cc22d90f104a5017e02f812482531cdc45c41258df2169208cc5930a821c74208410f875e19dc665410d9972056207cc70107960f1c15881c501f103fe42d8852810b02145c340fd810a2e1207dc08522b1039e04292b681cb02149c640dd810a4a4206dc08504c5035e042862c81a7021491240c9845e371a061c659001e102a04bc64b077d01160d18013018602dc2e78617008a30045b382450b96056c579886b060e1f04064827a808b034c2dc80b70026030c2e580970c963cb4434886b107e1fa406b8169008a30b4928869506520cbc1a08cb318ea2c043ec82e5030e325c2fe40d78186172c06980970c963cb443587e90b9e0914009835528a6448463a83071601025e0618adb0b96173c12280d30b7202dc30b869116f6041c36a809704aa21bc2fa84692229035639a86d70df21b0c0d540d38c2e310400980c3016e173c6978bc7046e09145a0810b060e03262389126802b4c8437c84631872005445b40c38df2033c8e140bf8a8a148a022c6ff008902de05b8a790c422ab205dc6470656) (q (ReplayFast.packedGroup 6 0x42022c003003d00c67fe808e803f007c0154021820a034a00fc073010600c4010804f1082007c022889f0fc248bc23f8a40804300c4041804f00e600842a7805b137204ec34b402181062d2c01040478b0e3cec2bc85871bfa46142d584e3073e0e7426484e501f6035c143875d0aaa15ac2b4862709ee122a022cead18e500c60278031008a020c75f813b26762902018c031008a013c023808300e6152477c813b09be1452022c02100620114023841b003e013c1d9849b14ae2b04053865d04fa0232018c04f148201cc00f804f0106014479981b300621894022841b082d01467998047010601cc75f804f163a213409d804f003e4cec664882b18d1011e0ac80458106013c0398045008e0df411480510a9216c465d4051809e0df411488b0808f007c0278045010601cc02380510ea23322028c07300a201140238055047600ca02ac5491d5a22748be856480a301cc0418045008e013c3a88cba808f013c55881b3003e013c5608ead114e216444e917d0cb60e345208047135e00ca023c0050df63a8a022c04f003e2b04041804f14822af41948d47113e22748be852f000a1fdc3658747071a1aec32d80390e9a295c01980a7103e0e648ba86310ac1010e37886c1008500fe19483970fc500de20e807280671294512803f0c3a2a9c01f8045155e1bc436080470fd200cc3818595004900ce02387e1100e1f7c3f5917d007e011455786f1006e190c3258a3d06520e5c3698ee91d8236748e883c9078e405c26a81d105ce041400c80d3006619aa023ca3d058627ba021c09b010900de01b8a668083006c8e9403f955a00dc0154039800a17ca01bc013155a02d40098aad144a027c51e85b1141608bc4f740358462375a010c04f14810066401881b01b603740348348802f04140e380d2800b00d400b87110e26006400286c5048a0154710869f004201841f286990a69001601c806f006e00e40028019002e008436287130d861c44797847708f23ecc7d4882505a61f441f281691d8a046c02e8fbc8073001401b8019002e1a6434f8477245a005c01086c50e261b0c36387110fa2053c1698046800b005c01087130e2200e40f2800480731e4c00b4005802e014400b80190072064401b803f000a021c01b86c50d862092002c0211d1a3a4c1528004807f1b0c50a4039806e006400b80210d8a1c4c36186c70e22074c95082d3062200e402340378032005c01b81930222008436287130d861c440ec87d127520d7425f8158806f00dc00b86990d3e11dc2984039802e1b1c0c8814e806f26cc36380170d8a1a6434f8073036600dc7d48057128a14c201bc6c70d8a3c3c54c841d156100666ff8039002e1a64363869f08ee006429b8497024e054200cc01708f23dfc7c384770d321c4c38586c70e221a7c01b8eff0b522a6428c8281003100e601f8f8100723e1a01fc073007e117c7bf403f802e1b14363871100ae10fc222840300a212ea01cc017018a11dc7bf846b00e500d6010870b0e221a0a00bc035002e393a01ac017006a1b0c1ac8f86806b008443291e102ca040c00b86990d3e00e40398531259200d44a781f90b7d00e6010870b0e221a0c00b86990d3e11b47d480c50a6100d67de84c702d206240c28f0f1d4a13b49b78d8e802f1a6434f801702ae14d200bc021002e040c0848e3e802f1b1c00b8e511c5e010441987ad00c601bc715814f004206140c085be802f005c2388073006a167c020883110664b643d6803902d2481c6c7803f008601c40c781851d5d01c674481891d09010e0e381f0807f1c4c38586c70e223aec00c8f7f0302067a01cc47100e6008434c86c70d3e14d429889c51ed6125c90781271ede010c01c8f1c806b1b0c763803506b23e3201ac47100e618647c6816900423dd43858711030a3aa4526803f00f63d3a00bc6c30786005c1ab8f8c802f0f0c38585ad0d861b1c2cf8a2715320104418883325b21eb4031847100e6186401a84710d8e2a6401286c50d86020486c92071b1e0d040cd87e91bf602a400b40639c5e390c92d8189030a38d471581c705e501062cf84c70d8a1b1c27684eb08ba11c423584a11c9100d60b48547006900e61398eea806f063424b4021812200e42f486c50d3a01c418d8323048a26c417086190cfa02741e883df0042398422c80f3008227447788eb31e423cd478a84c90a3d008604883d100e61b1412280390d421b0c3638dc90f921f0c3038511004200dc222806307fa209405780ad0732013c5c68b0f045e2fe204ec0390c3201cc3628071048a1b0c3638f1d104a013c2be85431f0d02460388a510d860d5c36282451e3a209424980af00b2355c05683971ef500e601c811327c201c436286990d861b1c34f8e190cfa188c12284770a6e069424b818b07ca0d7468c8159158a20941889096808f209474640418e261b0c0b2835903bd00e603893e100721b0c36282450d8e0d647218f1d00122094057804704de013c59b89cd15ed00e63628071008209144d8832305c24f843618f330072209478a8f2f023a167c79840398d8a01c4191804f02b200e4388801b042100e646b86c50dce22743f5889f0fc20244a41806f007102463628c5117da2bdc62b87b917f101069f0807105fe1b14361824506ae4a2c0048f1d104a02bc020826f09264b2402c809d25c2) (ReplayFast.packedGroup 6 0xf2014c05d0c8e00a402c401d811e007404c406381ea08141ad812080ab1af408040538c3a02ba027c46500e500d603c80728067028404a40298d82008a013c04f01ad003e5e880b68013129400780d3018e009400f84ff1dbe04ec00487010766184403d8e9b01d211f4a18887b23ba4c6402d400f81a60ecc008807b015e016c49a801e801301bc002c00507660024007861d08c60e4401a8027223a494402a8029198a2f5c69d80d118a100a6928911d004e00d4007861d00120154231839100661bd40148b6d0496014c6034029a4a24474013800f0c3a002402a802900ea018c0858a1080c7009c01a800f24a2447430e800900aa31ec62c8d4280ab00cc37a858915c22d4404b8af88053003c0048621004e187488e802901aa0c9c5088abb14561d5c5614009801e188403980270c3a091488e86910dae001423183b5072200d439b81290cba19f402a844b018a035419386ed0eda3fdc0ab8e15031614ac00489f713c616f436a834d10ea17c202ac00f0dae00d43b687370dda174c014c00f0c4201cc013861d0051003e231911d006a18e4007405186d2007a01ac85b000900a612293b7062d009e0288004800f29044f98255157500160038621004e1b5c88e8737000a0982013c013000d002601a832c800f447439b8007204618e43984007800e027c1ab911d01ee0022003c05b223a03a400f85bd000e00a400880eb01c2235408340078d82447407485bd24a21cdc01286df000e01c405d805c800f1b7c056911d01d216f40038653045e015404384a701c6009c04e865d05fe4f0202ad11d01d21cdc36a844f0fca1f7c42387eb23d60e444938c36800f44740748737000e02c4031808d016e015403f8357013e02d422787df0fd618241c8801f0dbe249c0714055a23a0be2003d11d0e6e02a43288a4d01f602a4001861f00e61cdc01486df049a447407480550832019400380e52272179488540658152000c30f807324a244740148055083203ec01280e9003e16f4081809b012229546c1809300ca1b5405f91cd01920c2418085d50cc2382a081c0a90c3e138c03940fb8152000c30f807324a203ec081822f09c6024a081c0a90c3e01cc92884e3144d020e0418007001103ee054861f00e64944271809a810708bc03f8082815344740748011044a192408180e7013e03ec05782350146029c05486f70cc9040e0088649223a03a428180110c92447407485b924a2040c51380a70b020c72081c01102120b0c08141098022192488e80e90b7217644229251013601c42c093ea820f041c3e28070820f3164081c7c5010d03fe32a868281f7494406340ab800602aa04fc09f015500460088abe81ef00443d140078022001a032c01100c903d600889968047004401140f3802203da055c011015503ae00887fc81d3004456240e780222092072c01118b90386008817e81bb00442c240db802207a206cc01117c9035e008873881a7004446240c78022162a061c011123d02de0088ca0816b00445d840b1802230aa057c01113f102b60088a148153004460540a780222ff2051c01117e502760088c7e813700445a7409980222d62049c01117a902460088cc0811f0044669408d802233c2043c01118dd02160088c60810700445c14081802229c203dc01114b901c60088b1280df0044566406380222cc2030c01116e101760088ae280b70044517405980222bea02bc011148d01560088aa0809f004404f8f92803f2b24008c01100b2007c0278ac0803f007c0278abc803f351c452884700aa013c00f8a410ab23a6202ac04f13e6004630f8010808b4f1401940358c3a49440098617006a289c02a8045179e34d43eb8cba80ab187430b803524a2289c54c841d02ee1ef402a824508ba1cd4704869104ea09dc88782ff00ea11a40cc849c806b004c29e8a650c3a2a6c30b925100aa009422e80350a162eec06c8b78806b192c70387bd08e200d202ac3390a7a17ec54d40458c3a37da00ac6530e8a0112002c005002901460028430809b001498d4047800a0f82022c0050e2d00ae3a78bd1015d004600f8073094a004402c81b3004a000c37588a5108e00ac2e18045145a4f4c2088647008d01160d986eb114a211c44f87e1004a01645cf8411008a03ac52240458c8e01344ef402b803e184400f80030022016403984a50366194446b86e5114a211c01585e7045201145168a2b13c228c42ac8a18808b06cc02c88d70dca227c3f08045287a278a022c1b300b2235c37288a5108e01440d9805911ae1b9444f87e1004a113c5d3860b0c8e2912015c073003e129400881b300b2235c3728003082600ac1d9800300b2391446b86e5114a211c44f883b0fc21294012860b0126011428e869501320146509804d942e28442ac89fe808f000c5169283009901164528847113e1f8402c80f5147601143d48c3a808b2294423889f0fc2016412a888b089e15dc509402b914e216444e917d113e212c41d87e1114206cc35d8033273a2a6408380450056191c04c8a2d065232b2015c05916f22d9449c802b17810116019939d00b22d1c4958af115fe00ae023933a8023007c02280510c5200ac00f804500521944252807303fe004409e80550a92120c2fc8ab880ab007c022868a80a300ac3a2801f008a00a430886510646345a008c0052636))) (q (ReplayFast.packedGroup 5 0x9c0b4804125c23ba43ed8fa71262230412c81c3020a1f8423f893322e50106004802702d223442dc83970da601041e383c913ee071c08286430cbe1ae40218789099a167416b80fc80830ca436986c10de2201c40493170fde13bc6ce8157007a14d2001c73f000500f636d800280771cf40014013802628d201ac0131a7900ce0098a6c8063004c58a402f80262992016c01313cd00ae0098a6a8053004c58b402780260d52011c0131439007e00983550011007630e80028037185c00140138026000a00ac39500050046310800280134624001c00d00b602bc008809f000608bc0564003894a004404f8009004a000c052807a80230204055805b015a001403780090029000e00180110c86007a001c0030035005603d804b015d002600a801d004e016c002805701b20024056803b015d005637e801d0712005200ec057000a016c19480ad010201bc1cb8b81015d006e00f86470159003e19486d3046500360068d2d0826165400480510021003675f800d0bca34b2006c00d0b2a13f400784a5003a34b400d8357005a037c103806c8037003c006801d000613f4328805f0c2214d43548745009a00c440c801b237203c452682951275006e2ca800d001e007400d8d2d0ca202bc3a284fd0c2214d43518149004606440238a4d065a013c24e40238ca201340028023236e482c03b808880471d143088651033a02e45268cae803b006c3288611094a003c006859501ea43c41ac806302421d1405c8a4d195e02ba00dc5950c2203a43288005001204ec00684370342105407a83590006007c02080d9022a099c014803501063ffa007c01d0056003c2e38032801f00740158165024e003c00d8718801f165400f801d005634b421581490012008c37e8127027613f4019802f066601f40fe80b301ae03a4022800f00b6032c037400f8de6003c05840339a5a10ac2ca80c3164500ae0938dcf26ca25440768829029610f414986b30bce033438a88048047010400ec4fd003a1c54067805f004610dc0d08dcf12a2487c0778f5d0979008e3088595003a033c09d800501ba03a400f80d70b7a00f43608009004500762ca801d030a0d6200ec5951a5a10dc4788127087a251c00180bd0f6a184400e81fd0aba052c0b2805307721534015906f27c209ac01980ac80a71d141b7402b8772014c2a686b0803b23c40938d2d085610f4a1489470d5e087c00e89511c2a060c2248681195e014a00ec6a90d5e0594045400d8c3e18642ca800501d232e400680db0022039c0048059003a1bc402a899f0055016607380110b7232e406d80050a42021201ec01f0146018404280a701e6) (q (ReplayFast.packedGroup 4 0x278400580148033000412a83971d8215cc4618693081d002e00580051461002e2e7800b0046006c50c8ec1118621742d38a2a802f0034551400f846a003c640400b8036000455d800113ea0004019800b000228ac007c39700020ca41618235029a1f7c01f87ff09aa1fac0e382dd020a00643c1866a8017000400d8a428003197c52280010cbe28b2000c6670cd21b4437886c1065200042dc800b007a003c1cb802700d2095400b80211b39003e000865f001d00a62ab802c801f00f42dc86f10062078c430800f0aae00a2018c2550059007e0a9943c801f00340088037005d002e73580018cbe002c00e80010cd2199c00785e9000d003e1cb832917021b0437891d1001e1f6c3f687ef038e1f84404943d078e0c2c15387f50b3a007c497816901f90006194865f0cba000400583971ae21fbc40483c705fe00745ec803b01fd002e00e80348003000400e803080030ca433486d1072e010403380010016030480b8d910fde08f440487b322e60f1a020c03d072e0ca436086670cd21b44378801723a236742f5802182ae0084403931709de14d2010c3c9078e070c01040178ec21fbc464880923e60f2400b83c6804f16e419483970da2003c1a587db038e1fb43f887ef0fc2211c40482c30bea0f1c0358020801300241cb8329046e) (ReplayFast.packedGroup 3 0x74000800300362aea001c00300360014000800b000e2b1c0078a42800f00044fa40038002006c01940018002000c00e802a8003007400580030bd2001c520832900020014560400180023ad2001c00d000627b40068003005e002400c8a3a8013000c0028016800700140058011027e050400a82350012292400986f10da200046f68421146612540068a39002608d4773804910d600942bf880b0fa6000c01c89ff060e03e2008c00b002a00442dc8037040100564f180098022002c01b80150002007c01088631342002401440218002007c4608ec10059007e0bb886f0b4d005601b85b9000a27ec11a801e8017)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41267 : (runProg 6 (evenMask 217) (s41267,get4 s41267 0) p41267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z463 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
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
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4149 := (m.poolC true [19, 41] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4393 := (m.poolC true [28, 47] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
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
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5922 := (m.poolC false [33] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 33] [60] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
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
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  intro h14 h28 h30 h40 h64 h78 h84 h90 h91 h104 h107 h108 h110 h111 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s41267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3610,Z6797,(R u1 Z3 1)⟩,⟨(R Z805 u78 78),(R (R Z4923 u14 14) u78 78),(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u65 Z1689 65),(R Z5344 u90 90),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u116 Z2645 116),Z5846,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z166,Z3809,Z7055,Z166⟩,⟨Z1038,(R (R (R Z4998 u14 14) u78 78) u117 117),Z1038,Z1038⟩,⟨Z1877,(R Z5442 u91 91),Z1877,Z1877⟩,⟨(R u120 (R u116 Z2922 116) 120),Z6098,(R u120 (R u116 Z2922 116) 120),(R u120 (R u116 Z2922 116) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4092 u14 14) u78 78),(R Z7444 u28 28),(R u7 Z340 7)⟩,⟨Z1183,(R (R Z5094 u84 84) u91 91),Z1183,Z1183⟩,⟨(R u121 Z2117 121),Z5571,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u62 Z3191 62),(R Z6311 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z573,(R (R (R Z4736 u14 14) u78 78) u91 91),Z573,Z573⟩,⟨Z1496,(R Z5217 u91 91),Z1496,Z1496⟩,⟨(R u62 Z2362 62),Z5712,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3386,(R Z6542 u28 28),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3651,(R Z6840 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z853 65),(R (R (R Z4941 u14 14) u78 78) u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1729,(R Z5363 u90 90),Z1729,Z1729⟩,⟨(R u120 (R u116 Z2709 116) 120),Z5926,(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩⟩,⟨⟨Z247,Z3860,(R Z7097 u28 28),Z247⟩,⟨Z1080,(R (R Z5019 u14 14) u78 78),Z1080,Z1080⟩,⟨Z1924,(R Z5462 u91 91),Z1924,Z1924⟩,⟨(R u121 Z2953 121),Z6144,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4118 u14 14) u78 78),(R Z7512 u28 28),(R u1 Z398 1)⟩,⟨(R u120 Z1224 120),(R Z5130 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2161,Z5609,Z2161,Z2161⟩,⟨Z3231,Z6366,Z3231,Z3231⟩⟩,⟨⟨Z599,(R Z4758 u84 84),Z599,Z599⟩,⟨Z1574,(R Z5254 u117 117),Z1574,Z1574⟩,⟨Z2461,(R Z5739 u117 117),Z2461,Z2461⟩,⟨Z3446,Z6602,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,Z6890,(R u1 Z38 1)⟩,⟨Z909,(R (R (R Z4960 u14 14) u78 78) u91 91),Z909,Z909⟩,⟨Z1760,(R Z5392 u90 90),Z1760,Z1760⟩,⟨Z2772,Z5988,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z303 7),Z3882,Z7176,(R u7 Z303 7)⟩,⟨Z1114,(R (R Z5046 u14 14) u78 78),Z1114,Z1114⟩,⟨Z1977,(R Z5492 u91 91),Z1977,Z1977⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6208,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z460,(R Z4291 u90 90),(R Z7584 u108 108),Z460⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5167 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2255,Z5642,Z2255,Z2255⟩,⟨(R u126 Z3303 126),(R Z6412 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u7 Z707 7),Z4839,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1605 u91 91),Z5276,(R Z1605 u91 91),(R Z1605 u91 91)⟩,⟨(R u57 Z2522 57),Z5769,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3515,(R Z6700 u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3775,Z6950,(R u65 Z70 65)⟩,⟨Z943,(R (R Z4979 u14 14) u78 78),Z943,Z943⟩,⟨Z1820,(R Z5417 u90 90),Z1820,Z1820⟩,⟨Z2837,Z6044,Z2837,Z2837⟩⟩,⟨⟨(R u71 Z324 71),(R (R (R Z4060 u14 14) u78 78) u90 90),Z7308,(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),(R Z5068 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u40 Z2035 40),Z5520,(R u40 Z2035 40),(R u40 Z2035 40)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6260,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4566,(R Z7742 u28 28),(R Z519 u43 43)⟩,⟨Z1459,(R Z5196 u90 90),Z1459,Z1459⟩,⟨Z2308,Z5687,Z2308,Z2308⟩,⟨Z3339,Z6468,Z3339,Z3339⟩⟩,⟨⟨(R Z754 u111 111),(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90),(R Z754 u111 111),(R Z754 u111 111)⟩,⟨Z1650,(R Z5308 u117 117),Z1650,Z1650⟩,⟨(R Z2586 u52 52),(R Z5819 u117 117),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3564,Z6749,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3616,(R Z6808 u28 28),(R u1 Z7 1)⟩,⟨(R Z810 u78 78),(R (R Z4927 u14 14) u78 78),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u65 Z1698 65),(R (R Z5348 u90 90) u117 117),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2655,Z5855,Z2655,Z2655⟩⟩,⟨⟨(R Z190 u84 84),Z3822,(R Z7078 u108 108),(R Z190 u84 84)⟩,⟨Z1049,(R (R Z5004 u14 14) u78 78),Z1049,Z1049⟩,⟨Z1893,(R Z5447 u91 91),Z1893,Z1893⟩,⟨(R u57 Z2940 57),Z6110,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4096 u14 14) u78 78),(R Z7465 u111 111),(R u40 (R u7 Z344 7) 40)⟩,⟨Z1194,(R (R Z5100 u84 84) u91 91),Z1194,Z1194⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5577 u117 117),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u126 Z3199 126),Z6324,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z578,(R (R Z4740 u14 14) u78 78),Z578,Z578⟩,⟨(R u126 Z1530 126),Z5224,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2409,Z5725,Z2409,Z2409⟩,⟨Z3415,(R (R Z6555 u28 28) u108 108),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3675,Z6848,(R u65 Z26 65)⟩,⟨Z864,(R (R (R Z4946 u14 14) u78 78) u90 90),Z864,Z864⟩,⟨Z1744,(R (R Z5369 u90 90) u117 117),Z1744,Z1744⟩,⟨Z2723,Z5956,Z2723,Z2723⟩⟩,⟨⟨(R Z268 u14 14),Z3864,Z7101,(R Z268 u14 14)⟩,⟨Z1095,(R (R Z5031 u14 14) u78 78),Z1095,Z1095⟩,⟨(R u40 Z1928 40),(R Z5467 u91 91),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z2957 121),(R Z6158 u111 111),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4131 u84 84) u91 91),(R Z7522 u28 28),(R u65 Z418 65)⟩,⟨(R u57 Z1239 57),(R Z5138 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2187 u110 110),Z5615,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨Z3255,Z6376,Z3255,Z3255⟩⟩,⟨⟨(R Z621 u14 14),Z4770,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1581,Z5261,Z1581,Z1581⟩,⟨(R u40 Z2472 40),Z5745,(R u40 Z2472 40),(R u40 Z2472 40)⟩,⟨Z3470,(R Z6614 u108 108),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,Z6894,(R u1 Z42 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z4965 u14 14) u78 78) u91 91),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1764,(R Z5398 u90 90),Z1764,Z1764⟩,⟨(R u62 Z2789 62),Z5998,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z309 7),Z3886,Z7203,(R u7 Z309 7)⟩,⟨Z1123,(R (R (R Z5052 u14 14) u78 78) u117 117),Z1123,Z1123⟩,⟨(R u40 (R u7 Z1987 7) 40),(R Z5498 u91 91),(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,⟨Z3018,(R Z6224 u111 111),Z3018,Z3018⟩⟩,⟨⟨Z481,(R Z4319 u91 91),(R Z7591 u28 28),Z481⟩,⟨(R Z1362 u28 28),(R Z5172 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2259,Z5652,Z2259,Z2259⟩,⟨Z3318,Z6424,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z716 7),Z4848,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5288 u117 117),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z5774,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3522,Z6719,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R Z6972 u28 28),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R (R Z4984 u14 14) u78 78),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨Z1827,(R Z5425 u91 91),Z1827,Z1827⟩,⟨Z2843,Z6052,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4065 u14 14) u78 78),Z7332,(R u71 Z328 71)⟩,⟨(R u7 Z1149 7),(R (R Z5074 u84 84) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u40 Z2053 40) u56 56),Z5531,(R (R u40 Z2053 40) u56 56),(R (R u40 Z2053 40) u56 56)⟩,⟨(R (R Z3094 u28 28) u64 64),Z6268,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z546,Z4646,(R Z7795 u111 111),Z546⟩,⟨(R Z1470 u30 30),(R Z5201 u90 90),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2318,Z5692,Z2318,Z2318⟩,⟨Z3353,Z6492,Z3353,Z3353⟩⟩,⟨⟨Z778,(R (R (R Z4909 u14 14) u78 78) u84 84),Z778,Z778⟩,⟨Z1655,(R (R Z5317 u90 90) u91 91),Z1655,Z1655⟩,⟨Z2613,Z5826,Z2613,Z2613⟩,⟨Z3570,(R Z6754 u28 28),Z3570,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3633,Z6812,(R u1 Z14 1)⟩,⟨(R u1 Z821 1),(R (R Z4932 u14 14) u78 78),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1704 65),(R Z5353 u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 (R u116 Z2693 116) 120),Z5862,(R u120 (R u116 Z2693 116) 120),(R u120 (R u116 Z2693 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3830,Z7084,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1070,(R (R (R Z5008 u14 14) u78 78) u117 117),Z1070,Z1070⟩,⟨Z1898,(R Z5452 u91 91),Z1898,Z1898⟩,⟨(R u57 Z2945 57),Z6124,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4100 u14 14) u78 78),Z7494,(R u71 Z365 71)⟩,⟨(R Z1205 u56 56),(R (R Z5111 u84 84) u117 117),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2138,Z5586,Z2138,Z2138⟩,⟨(R u126 Z3204 126),(R Z6340 u111 111),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z586,(R (R Z4745 u14 14) u78 78),Z586,Z586⟩,⟨Z1553,Z5233,Z1553,Z1553⟩,⟨(R Z2423 u43 43),Z5730,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3425,(R Z6566 u28 28),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R Z6859 u108 108),(R u65 Z30 65)⟩,⟨Z877,(R (R (R Z4951 u14 14) u78 78) u90 90),Z877,Z877⟩,⟨Z1751,(R Z5375 u90 90),Z1751,Z1751⟩,⟨Z2732,Z5964,Z2732,Z2732⟩⟩,⟨⟨Z289,Z3874,(R Z7118 u28 28),Z289⟩,⟨(R Z1102 u30 30),(R (R Z5036 u14 14) u78 78),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1949,(R Z5472 u91 91),Z1949,Z1949⟩,⟨(R u121 Z2961 121),Z6176,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4168 u84 84),Z7539,(R u65 Z427 65)⟩,⟨(R u57 Z1248 57),(R Z5146 u84 84),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R (R u107 Z2236 107) u108 108) u111 111),Z5630,(R (R (R u107 Z2236 107) u108 108) u111 111),(R (R (R u107 Z2236 107) u108 108) u111 111)⟩,⟨(R Z3261 u111 111),(R Z6390 u111 111),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩,⟨⟨Z641,(R Z4789 u90 90),Z641,Z641⟩,⟨Z1589,Z5266,Z1589,Z1589⟩,⟨(R (R (R Z2503 u108 108) u110 110) u111 111),Z5752,(R (R (R Z2503 u108 108) u110 110) u111 111),(R (R (R Z2503 u108 108) u110 110) u111 111)⟩,⟨Z3489,Z6632,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3739,Z6900,(R u65 Z62 65)⟩,⟨Z922,(R (R Z4969 u14 14) u78 78),Z922,Z922⟩,⟨(R Z1790 u43 43),(R Z5403 u90 90),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u126 (R u120 Z2809 120) 126),(R Z6018 u111 111),(R u126 (R u120 Z2809 120) 126),(R u126 (R u120 Z2809 120) 126)⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4049 u14 14) u78 78) u84 84),Z7227,(R u7 Z314 7)⟩,⟨Z1127,(R (R Z5058 u84 84) u91 91),Z1127,Z1127⟩,⟨(R u7 Z1995 7),(R (R Z5505 u91 91) u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z3029 57),Z6240,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z490 u90 90),Z4392,Z7604,(R Z490 u90 90)⟩,⟨(R Z1366 u28 28),(R Z5178 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2264 u43 43),Z5666,(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3323,(R Z6440 u111 111),Z3323,Z3323⟩⟩,⟨⟨(R u7 Z723 7),(R Z4864 u117 117),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1637,Z5293,Z1637,Z1637⟩,⟨Z2567,(R Z5779 u117 117),Z2567,Z2567⟩,⟨Z3531,Z6734,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3787,(R Z6993 u28 28),(R u71 (R u65 Z126 65) 71)⟩,⟨Z976,(R (R Z4989 u14 14) u78 78),Z976,Z976⟩,⟨(R u40 Z1836 40),(R Z5430 u91 91),(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u120 Z2856 120),Z6068,(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4072 u14 14) u78 78),Z7399,(R u71 Z332 71)⟩,⟨(R u71 Z1165 71),(R (R Z5078 u84 84) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2089 57),Z5540,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6294,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z551,Z4688,Z551,Z551⟩,⟨Z1475,(R Z5206 u90 90),Z1475,Z1475⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z5698 u117 117),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,⟨Z3372,Z6508,Z3372,Z3372⟩⟩,⟨⟨Z783,(R (R (R Z4914 u14 14) u78 78) u84 84),Z783,Z783⟩,⟨Z1659,(R (R (R Z5323 u90 90) u91 91) u117 117),Z1659,Z1659⟩,⟨(R Z2634 u52 52),(R Z5833 u117 117),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3577,Z6780,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3644,Z6830,(R u1 Z18 1)⟩,⟨(R u65 Z845 65),(R (R (R (R Z4937 u14 14) u78 78) u90 90) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1723,(R Z5358 u90 90),Z1723,Z1723⟩,⟨(R u120 (R u116 Z2698 116) 120),Z5906,(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3840,(R Z7091 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1075 u117 117),(R (R Z5014 u14 14) u78 78),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R Z1920 u117 117),(R Z5457 u91 91),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2949 121),Z6134,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z387,(R (R (R Z4108 u14 14) u78 78) u117 117),(R Z7502 u28 28),Z387⟩,⟨(R u120 Z1212 120),(R Z5125 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2151,Z5598,Z2151,Z2151⟩,⟨Z3211,Z6356,Z3211,Z3211⟩⟩,⟨⟨(R Z595 u108 108),(R (R Z4750 u14 14) u78 78),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1566,Z5248,Z1566,Z1566⟩,⟨Z2454,(R Z5734 u117 117),Z2454,Z2454⟩,⟨Z3439,Z6580,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,Z6886,(R u65 Z34 65)⟩,⟨Z884,(R (R (R Z4955 u14 14) u78 78) u91 91),Z884,Z884⟩,⟨Z1756,(R Z5380 u90 90),Z1756,Z1756⟩,⟨Z2741,Z5976,Z2741,Z2741⟩⟩,⟨⟨Z296,Z3878,(R Z7141 u108 108),Z296⟩,⟨Z1107,(R (R Z5041 u14 14) u78 78),Z1107,Z1107⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z5487 u91 91),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2965,Z6192,Z2965,Z2965⟩⟩,⟨⟨Z436,Z4213,Z7570,Z436⟩,⟨Z1296,(R Z5152 u84 84),Z1296,Z1296⟩,⟨(R (R (R u107 Z2240 107) u108 108) u111 111),Z5637,(R (R (R u107 Z2240 107) u108 108) u111 111),(R (R (R u107 Z2240 107) u108 108) u111 111)⟩,⟨(R u126 Z3293 126),Z6404,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩,⟨⟨(R Z649 u78 78),(R Z4807 u91 91),(R Z649 u78 78),(R Z649 u78 78)⟩,⟨(R Z1601 u91 91),Z5271,(R Z1601 u91 91),(R Z1601 u91 91)⟩,⟨(R u57 Z2509 57),(R Z5764 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3503,(R Z6664 u111 111),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3756,Z6918,(R u65 Z66 65)⟩,⟨Z935,(R (R Z4974 u14 14) u78 78),Z935,Z935⟩,⟨(R u107 Z1808 107),(R Z5410 u90 90),(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨(R u126 Z2816 126),Z6032,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4055 u14 14) u78 78),(R (R Z7253 u28 28) u108 108),(R u71 Z319 71)⟩,⟨(R u7 Z1135 7),(R Z5063 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2019 71),Z5514,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z3046 121),Z6250,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z514,Z4467,(R Z7639 u108 108),Z514⟩,⟨(R (R (R Z1444 u84 84) u90 90) u91 91),(R Z5192 u84 84),(R (R (R Z1444 u84 84) u90 90) u91 91),(R (R (R Z1444 u84 84) u90 90) u91 91)⟩,⟨Z2300,Z5681,Z2300,Z2300⟩,⟨Z3328,(R Z6456 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u71 Z739 71),Z4884,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1643,(R Z5299 u117 117),Z1643,Z1643⟩,⟨(R Z2582 u52 52),(R Z5785 u117 117),(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3547,Z6740,Z3547,Z3547⟩⟩⟩,⟨⟨⟨Z161,Z3803,Z7040,Z161⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z4994 u14 14) u78 78),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u116 Z1860 116),(R Z5437 u91 91),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2868,Z6078,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4083 u14 14) u78 78),(R Z7413 u28 28),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R (R Z5083 u84 84) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z5562 u117 117),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 (R u121 Z3151 121) 126),Z6304,(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩⟩,⟨⟨Z559,Z4732,Z559,Z559⟩,⟨Z1485,(R Z5212 u91 91),Z1485,Z1485⟩,⟨(R u62 Z2351 62),Z5707,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3380,Z6532,Z3380,Z3380⟩⟩,⟨⟨Z801,(R (R (R Z4919 u14 14) u78 78) u84 84),Z801,Z801⟩,⟨(R u1 Z1672 1),(R Z5334 u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u116 Z2640 116),(R Z5839 u117 117),(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3593,Z6793,Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,Z6798,(R u1 Z4 1)⟩,⟨(R Z806 u78 78),(R (R Z4924 u14 14) u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1692 65),(R Z5345 u90 90),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2646 116),(R Z5848 u117 117),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z185,Z3813,Z7068,Z185⟩,⟨Z1044,(R (R Z5000 u14 14) u78 78),Z1044,Z1044⟩,⟨Z1879,(R Z5443 u91 91),Z1879,Z1879⟩,⟨(R u120 (R Z2928 u104 104) 120),Z6100,(R u120 (R Z2928 u104 104) 120),(R u120 (R Z2928 u104 104) 120)⟩⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4093 u14 14) u78 78),(R Z7447 u28 28),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1184,(R (R Z5095 u84 84) u91 91),Z1184,Z1184⟩,⟨(R u121 Z2119 121),(R Z5573 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z6312 u28 28),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z574,(R (R Z4737 u14 14) u78 78),Z574,Z574⟩,⟨Z1497,(R Z5220 u91 91),Z1497,Z1497⟩,⟨(R u62 Z2365 62),(R Z5713 u117 117),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3388,(R Z6544 u28 28),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3661,(R Z6841 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z854 65),(R (R (R Z4942 u14 14) u78 78) u90 90),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1734,(R Z5365 u90 90),Z1734,Z1734⟩,⟨(R u116 (R Z2716 u84 84) 116),Z5930,(R u116 (R Z2716 u84 84) 116),(R u116 (R Z2716 u84 84) 116)⟩⟩,⟨⟨Z259,Z3861,Z7098,Z259⟩,⟨Z1082,(R (R Z5020 u14 14) u78 78),Z1082,Z1082⟩,⟨(R u40 Z1925 40),(R Z5463 u91 91),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z2954 121),Z6148,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z404 1),(R (R Z4119 u14 14) u78 78),Z7513,(R u1 Z404 1)⟩,⟨(R u120 Z1228 120),(R Z5131 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2162,Z5610,Z2162,Z2162⟩,⟨(R Z3232 u64 64),Z6368,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z615,(R Z4762 u84 84),Z615,Z615⟩,⟨Z1577,Z5256,Z1577,Z1577⟩,⟨(R u40 Z2463 40),Z5741,(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3447,Z6604,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3725,(R Z6891 u28 28),(R u1 Z39 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z4961 u14 14) u78 78) u91 91),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1761,(R (R Z5393 u90 90) u117 117),Z1761,Z1761⟩,⟨(R u62 Z2777 62),(R Z5990 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z304 7),Z3883,Z7189,(R u7 Z304 7)⟩,⟨Z1116,(R (R (R Z5047 u14 14) u78 78) u117 117),Z1116,Z1116⟩,⟨(R u40 (R u7 Z1981 7) 40),(R Z5493 u91 91),(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6212,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4292 u90 90),(R Z7588 u28 28),(R Z462 u14 14)⟩,⟨Z1352,(R (R Z5168 u84 84) u117 117),Z1352,Z1352⟩,⟨Z2256,(R Z5643 u117 117),Z2256,Z2256⟩,⟨(R u126 (R u120 Z3304 120) 126),Z6416,(R u126 (R u120 Z3304 120) 126),(R u126 (R u120 Z3304 120) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4842,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1606,Z5285,Z1606,Z1606⟩,⟨(R u121 Z2535 121),(R Z5770 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3517,(R Z6708 u111 111),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3776,(R Z6955 u108 108),(R u65 Z71 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z4980 u14 14) u78 78),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨Z1822,(R Z5421 u91 91),Z1822,Z1822⟩,⟨Z2839,Z6046,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z325 71),(R (R (R Z4061 u14 14) u78 78) u91 91),Z7309,(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),(R Z5071 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u40 Z2041 40),Z5524,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨Z3071,Z6262,Z3071,Z3071⟩⟩,⟨⟨(R u107 Z523 107),Z4567,(R (R Z7755 u28 28) u108 108),(R u107 Z523 107)⟩,⟨Z1461,(R Z5197 u90 90),Z1461,Z1461⟩,⟨Z2310,Z5688,Z2310,Z2310⟩,⟨Z3341,Z6472,Z3341,Z3341⟩⟩,⟨⟨Z758,(R (R (R (R Z4906 u14 14) u78 78) u84 84) u91 91),Z758,Z758⟩,⟨Z1652,(R Z5309 u117 117),Z1652,Z1652⟩,⟨(R u116 Z2589 116),Z5821,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3566,Z6750,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3619,Z6809,(R u1 Z10 1)⟩,⟨Z811,(R (R Z4929 u14 14) u78 78),Z811,Z811⟩,⟨(R u65 Z1700 65),(R Z5350 u90 90),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2658,Z5856,Z2658,Z2658⟩⟩,⟨⟨(R Z191 u84 84),Z3823,(R Z7079 u111 111),(R Z191 u84 84)⟩,⟨Z1050,(R (R Z5005 u14 14) u78 78),Z1050,Z1050⟩,⟨Z1894,(R Z5448 u91 91),Z1894,Z1894⟩,⟨(R u57 Z2941 57),Z6112,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4097 u14 14) u78 78),Z7489,(R u71 Z361 71)⟩,⟨Z1196,(R (R Z5101 u84 84) u91 91),Z1196,Z1196⟩,⟨(R u121 Z2126 121),Z5580,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3200 126),Z6328,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z580,(R (R Z4741 u14 14) u78 78),Z580,Z580⟩,⟨(R u126 Z1535 126),Z5227,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2411,Z5726,Z2411,Z2411⟩,⟨Z3417,(R (R Z6556 u28 28) u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3677,Z6849,(R u65 Z27 65)⟩,⟨Z866,(R (R (R Z4947 u14 14) u78 78) u90 90),Z866,Z866⟩,⟨Z1746,(R Z5371 u90 90),Z1746,Z1746⟩,⟨Z2726,Z5958,Z2726,Z2726⟩⟩,⟨⟨(R Z269 u14 14),Z3866,(R Z7103 u108 108),(R Z269 u14 14)⟩,⟨(R Z1097 u30 30),(R (R (R Z5032 u14 14) u78 78) u117 117),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1931,(R Z5468 u91 91),Z1931,Z1931⟩,⟨(R u121 Z2958 121),Z6168,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4149 u84 84),(R Z7524 u28 28),(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5140 u84 84),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R (R Z2188 u108 108) u110 110),Z5616,(R (R Z2188 u108 108) u110 110),(R (R Z2188 u108 108) u110 110)⟩,⟨(R Z3258 u111 111),Z6378,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩,⟨⟨(R Z623 u14 14),Z4778,(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1582,Z5262,Z1582,Z1582⟩,⟨(R Z2477 u64 64),Z5746,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3471,(R Z6620 u111 111),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,Z6895,(R u1 Z43 1)⟩,⟨(R Z915 u90 90),(R (R Z4966 u14 14) u78 78),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1765,(R (R Z5399 u90 90) u117 117),Z1765,Z1765⟩,⟨(R u62 Z2790 62),Z6004,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R Z3898 u14 14) u78 78),Z7204,(R u7 Z310 7)⟩,⟨Z1124,(R (R (R Z5053 u14 14) u78 78) u117 117),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R (R Z5499 u91 91) u117 117),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3019 57),Z6232,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z4328 u91 91),(R (R Z7593 u28 28) u108 108),(R (R Z487 u78 78) u90 90)⟩,⟨(R Z1363 u28 28),(R Z5173 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2260,Z5653,Z2260,Z2260⟩,⟨Z3319,Z6428,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z719 7),Z4861,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5290,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),(R Z5775 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3524,Z6720,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R Z6978 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z969 u91 91),(R (R Z4985 u14 14) u78 78),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u40 Z1829 40),(R Z5426 u91 91),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2848 u56 56),Z6056,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4067 u14 14) u78 78),Z7334,(R u71 Z329 71)⟩,⟨(R u71 Z1158 71),(R (R Z5075 u84 84) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u40 Z2054 40) u56 56),Z5534,(R (R u40 Z2054 40) u56 56),(R (R u40 Z2054 40) u56 56)⟩,⟨(R (R (R Z3097 u28 28) u52 52) u64 64),Z6272,(R (R (R Z3097 u28 28) u52 52) u64 64),(R (R (R Z3097 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z547,Z4648,(R Z7799 u108 108),Z547⟩,⟨(R Z1471 u30 30),(R Z5202 u90 90),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2319,Z5693,Z2319,Z2319⟩,⟨Z3355,(R Z6494 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R Z779 u14 14),(R (R (R Z4910 u14 14) u78 78) u84 84),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1656,(R (R Z5320 u90 90) u91 91),Z1656,Z1656⟩,⟨Z2626,Z5827,Z2626,Z2626⟩,⟨Z3572,Z6755,Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R Z6814 u108 108),(R u1 Z15 1)⟩,⟨(R u1 Z823 1),(R (R (R Z4933 u14 14) u78 78) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1712,(R Z5355 u90 90),Z1712,Z1712⟩,⟨(R u116 Z2694 116),(R Z5871 u117 117),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3833,(R Z7085 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1072 u117 117),(R (R Z5010 u14 14) u78 78),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1899,(R Z5453 u91 91),Z1899,Z1899⟩,⟨(R u57 Z2946 57),Z6126,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z4103 u14 14) u78 78),Z7495,(R u71 Z366 71)⟩,⟨(R Z1206 u56 56),(R Z5113 u84 84),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2140,Z5588,Z2140,Z2140⟩,⟨(R u126 Z3206 126),Z6348,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z589,(R (R Z4746 u14 14) u78 78),Z589,Z589⟩,⟨Z1554,Z5237,Z1554,Z1554⟩,⟨Z2425,Z5731,Z2425,Z2425⟩,⟨Z3427,(R Z6568 u28 28),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3692,(R Z6865 u108 108),(R u65 Z31 65)⟩,⟨Z878,(R (R (R Z4952 u14 14) u78 78) u91 91),Z878,Z878⟩,⟨Z1752,(R Z5376 u90 90),Z1752,Z1752⟩,⟨Z2735,Z5968,Z2735,Z2735⟩⟩,⟨⟨Z292,Z3875,(R Z7124 u108 108),Z292⟩,⟨Z1103,(R (R Z5037 u14 14) u78 78),Z1103,Z1103⟩,⟨Z1957,(R Z5481 u91 91),Z1957,Z1957⟩,⟨(R u121 Z2962 121),Z6178,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4171 u84 84),(R Z7543 u111 111),(R u65 Z428 65)⟩,⟨(R u121 Z1279 121),(R Z5149 u84 84),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R (R u107 Z2237 107) u108 108) u111 111),Z5631,(R (R (R u107 Z2237 107) u108 108) u111 111),(R (R (R u107 Z2237 107) u108 108) u111 111)⟩,⟨(R Z3263 u111 111),(R Z6392 u111 111),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩,⟨⟨Z644,(R Z4792 u90 90),Z644,Z644⟩,⟨Z1594,Z5267,Z1594,Z1594⟩,⟨(R (R (R Z2504 u104 104) u110 110) u111 111),Z5761,(R (R (R Z2504 u104 104) u110 110) u111 111),(R (R (R Z2504 u104 104) u110 110) u111 111)⟩,⟨Z3491,(R Z6638 u108 108),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3750,Z6903,(R u65 Z63 65)⟩,⟨Z924,(R (R Z4971 u14 14) u78 78),Z924,Z924⟩,⟨(R Z1791 u43 43),(R (R Z5404 u90 90) u117 117),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R u126 (R u120 Z2812 120) 126),(R Z6020 u111 111),(R u126 (R u120 Z2812 120) 126),(R u126 (R u120 Z2812 120) 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4051 u14 14) u78 78) u84 84),Z7240,(R u7 Z315 7)⟩,⟨Z1128,(R Z5059 u84 84),Z1128,Z1128⟩,⟨(R u7 Z1996 7),(R Z5508 u91 91),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3031 57),Z6242,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),Z4393,Z7605,(R (R Z491 u78 78) u90 90)⟩,⟨Z1439,(R Z5181 u84 84),Z1439,Z1439⟩,⟨Z2295,(R Z5668 u117 117),Z2295,Z2295⟩,⟨Z3324,Z6448,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z725 7),Z4866,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1638,(R Z5294 u117 117),Z1638,Z1638⟩,⟨Z2570,Z5781,Z2570,Z2570⟩,⟨Z3534,Z6735,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3789,(R Z6995 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨Z982,(R (R Z4990 u14 14) u78 78),Z982,Z982⟩,⟨(R u116 Z1847 116),(R Z5433 u91 91),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u120 Z2857 120),Z6070,(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4079 u14 14) u78 78),Z7400,(R u71 Z333 71)⟩,⟨(R u71 Z1167 71),(R (R Z5080 u84 84) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2091 57),Z5559,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6296,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z553,Z4704,Z553,Z553⟩,⟨Z1476,(R Z5207 u90 90),Z1476,Z1476⟩,⟨(R (R Z2344 u110 110) u111 111),Z5701,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,⟨Z3373,Z6512,Z3373,Z3373⟩⟩,⟨⟨Z790,(R (R (R Z4915 u14 14) u78 78) u84 84),Z790,Z790⟩,⟨(R u1 Z1663 1),(R (R Z5325 u90 90) u91 91),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2635 u52 52),(R Z5834 u117 117),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3579,Z6782,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z6832,(R u65 Z19 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4938 u14 14) u78 78) u90 90),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1724,(R (R Z5359 u90 90) u117 117),Z1724,Z1724⟩,⟨(R u116 Z2700 116),Z5910,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3854,(R Z7092 u111 111),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R Z5015 u14 14) u78 78),Z1076,Z1076⟩,⟨(R Z1921 u117 117),(R Z5458 u91 91),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2950 121),Z6136,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4114 u14 14) u78 78),Z7503,(R u1 Z389 1)⟩,⟨(R u120 Z1217 120),(R Z5126 u84 84),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2154,Z5601,Z2154,Z2154⟩,⟨Z3228,Z6360,Z3228,Z3228⟩⟩,⟨⟨(R Z596 u108 108),(R Z4751 u84 84),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1568,Z5250,Z1568,Z1568⟩,⟨Z2455,Z5736,Z2455,Z2455⟩,⟨Z3441,(R Z6588 u108 108),Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z35,Z3708,Z6887,Z35⟩,⟨Z885,(R (R (R Z4956 u14 14) u78 78) u91 91),Z885,Z885⟩,⟨Z1757,(R Z5381 u90 90),Z1757,Z1757⟩,⟨Z2743,Z5980,Z2743,Z2743⟩⟩,⟨⟨(R Z297 u78 78),Z3879,(R Z7148 u108 108),(R Z297 u78 78)⟩,⟨Z1108,(R (R Z5042 u14 14) u78 78),Z1108,Z1108⟩,⟨(R (R Z1974 u104 104) u110 110),(R Z5488 u91 91),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6194 u28 28),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z440,(R Z4274 u90 90),(R Z7578 u28 28),Z440⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5153 u84 84) u117 117),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R u107 Z2241 107) u111 111),Z5638,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u126 Z3294 126),Z6408,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z650 u78 78),(R (R Z4809 u91 91) u117 117),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨(R Z1602 u91 91),Z5272,(R Z1602 u91 91),(R Z1602 u91 91)⟩,⟨(R u57 Z2512 57),Z5766,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3505,Z6672,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3757,Z6920,(R u65 Z67 65)⟩,⟨Z938,(R (R (R Z4975 u14 14) u78 78) u117 117),Z938,Z938⟩,⟨Z1814,(R Z5411 u90 90),Z1814,Z1814⟩,⟨(R u126 Z2818 126),Z6036,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4056 u14 14) u78 78),(R Z7261 u108 108),(R u71 Z320 71)⟩,⟨(R u7 Z1137 7),(R Z5065 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2022 71),Z5516,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6252,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨(R Z515 u43 43),Z4485,Z7704,(R Z515 u43 43)⟩,⟨(R (R Z1445 u84 84) u91 91),(R (R Z5193 u90 90) u91 91),(R (R Z1445 u84 84) u91 91),(R (R Z1445 u84 84) u91 91)⟩,⟨Z2302,(R Z5683 u117 117),Z2302,Z2302⟩,⟨Z3331,Z6460,Z3331,Z3331⟩⟩,⟨⟨(R u71 Z742 71),Z4887,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1644,Z5301,Z1644,Z1644⟩,⟨(R Z2583 u52 52),Z5788,(R Z2583 u52 52),(R Z2583 u52 52)⟩,⟨Z3548,Z6742,Z3548,Z3548⟩⟩⟩,⟨⟨⟨Z162,Z3805,Z7042,Z162⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4995 u14 14) u78 78),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5438 u91 91),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2877 u117 117),Z6080,(R Z2877 u117 117),(R Z2877 u117 117)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4084 u14 14) u78 78),Z7436,(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R (R Z5086 u84 84) u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2105 u43 43),Z5564,(R Z2105 u43 43),(R Z2105 u43 43)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6306,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z561,(R (R (R Z4733 u14 14) u78 78) u84 84),Z561,Z561⟩,⟨Z1487,(R Z5214 u91 91),Z1487,Z1487⟩,⟨(R u62 Z2354 62),Z5709,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3382,(R Z6534 u28 28),Z3382,Z3382⟩⟩,⟨⟨Z802,(R (R (R Z4920 u14 14) u78 78) u84 84),Z802,Z802⟩,⟨(R u1 Z1674 1),(R (R Z5336 u90 90) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u116 Z2642 116),Z5841,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3594,Z6794,Z3594,Z3594⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,Z6799,(R u1 Z5 1)⟩,⟨(R Z807 u78 78),(R (R Z4925 u14 14) u78 78),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u65 Z1694 65),(R Z5346 u90 90),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2647 116),(R Z5849 u117 117),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R Z188 u84 84),Z3820,Z7069,(R Z188 u84 84)⟩,⟨Z1046,(R (R Z5001 u14 14) u78 78),Z1046,Z1046⟩,⟨Z1885,(R Z5444 u91 91),Z1885,Z1885⟩,⟨(R u57 Z2938 57),Z6102,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u7 Z342 7),(R (R Z4094 u14 14) u78 78),(R (R Z7449 u28 28) u108 108),(R u7 Z342 7)⟩,⟨Z1187,(R (R Z5096 u84 84) u91 91),Z1187,Z1187⟩,⟨(R u121 (R u107 Z2121 107) 121),Z5575,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u126 Z3195 126),Z6316,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z575,(R (R Z4738 u14 14) u78 78),Z575,Z575⟩,⟨Z1498,Z5222,Z1498,Z1498⟩,⟨Z2403,Z5715,Z2403,Z2403⟩,⟨Z3390,(R Z6548 u28 28),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3663,(R (R Z6844 u28 28) u108 108),(R u65 Z24 65)⟩,⟨(R u65 Z856 65),(R (R (R Z4944 u14 14) u78 78) u90 90),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1735,(R Z5366 u90 90),Z1735,Z1735⟩,⟨Z2720,(R Z5942 u111 111),Z2720,Z2720⟩⟩,⟨⟨Z263,Z3862,Z7099,Z263⟩,⟨Z1088,(R (R Z5029 u14 14) u78 78),Z1088,Z1088⟩,⟨(R u40 Z1926 40),(R Z5465 u91 91),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u121 Z2955 121),(R Z6154 u108 108),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z405 1),(R (R Z4120 u14 14) u78 78),Z7515,(R u1 Z405 1)⟩,⟨(R Z1229 u84 84),(R Z5132 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2183 u108 108) u110 110),Z5611,(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,⟨(R Z3233 u64 64),Z6370,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z618,(R Z4768 u90 90),Z618,Z618⟩,⟨Z1578,Z5258,Z1578,Z1578⟩,⟨(R u40 Z2465 40),Z5742,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3449,Z6606,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3729,Z6892,(R u1 Z40 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R (R Z4962 u14 14) u78 78) u91 91) u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1762,(R Z5395 u90 90),Z1762,Z1762⟩,⟨(R u62 Z2780 62),(R Z5992 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z306 7),Z3884,(R Z7192 u28 28),(R u7 Z306 7)⟩,⟨Z1119,(R (R Z5049 u14 14) u78 78),Z1119,Z1119⟩,⟨(R u40 (R u7 Z1984 7) 40),(R Z5494 u91 91),(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6218 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R Z463 u14 14),(R Z4313 u91 91),(R Z7589 u28 28),(R Z463 u14 14)⟩,⟨Z1358,(R Z5170 u84 84),Z1358,Z1358⟩,⟨Z2257,(R Z5648 u117 117),Z2257,Z2257⟩,⟨(R u126 (R u120 Z3305 120) 126),Z6418,(R u126 (R u120 Z3305 120) 126),(R u126 (R u120 Z3305 120) 126)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4845 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1614,Z5286,Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z5772,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3519,Z6713,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R Z6956 u111 111),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z966 u84 84),(R (R Z4981 u14 14) u78 78),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1823 40),(R Z5423 u91 91),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2840,Z6048,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z326 71),(R (R (R Z4063 u14 14) u78 78) u91 91),Z7320,(R u71 Z326 71)⟩,⟨(R u7 Z1146 7),(R Z5072 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u40 Z2048 40),Z5525,(R u40 Z2048 40),(R u40 Z2048 40)⟩,⟨(R (R Z3092 u52 52) u64 64),Z6264,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨(R u107 Z526 107),(R Z4574 u117 117),(R (R Z7765 u28 28) u108 108),(R u107 Z526 107)⟩,⟨Z1464,(R Z5198 u90 90),Z1464,Z1464⟩,⟨Z2313,(R Z5689 u117 117),Z2313,Z2313⟩,⟨Z3351,(R Z6480 u108 108),Z3351,Z3351⟩⟩,⟨⟨Z768,(R (R (R Z4907 u14 14) u78 78) u84 84),Z768,Z768⟩,⟨Z1653,Z5312,Z1653,Z1653⟩,⟨(R u116 Z2602 116),Z5822,(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3568,Z6751,Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3620,Z6810,(R u1 Z12 1)⟩,⟨(R u1 Z814 1),(R (R Z4930 u14 14) u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1701 65),(R Z5351 u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2659,(R Z5858 u117 117),Z2659,Z2659⟩⟩,⟨⟨(R Z192 u84 84),Z3824,Z7082,(R Z192 u84 84)⟩,⟨Z1051,(R (R Z5006 u14 14) u78 78),Z1051,Z1051⟩,⟨Z1895,(R Z5449 u91 91),Z1895,Z1895⟩,⟨(R u57 Z2942 57),Z6114,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4098 u14 14) u78 78),(R Z7491 u28 28),(R u71 Z362 71)⟩,⟨Z1203,(R Z5108 u84 84),Z1203,Z1203⟩,⟨(R u121 Z2128 121),(R Z5582 u117 117),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3201 126),(R Z6334 u108 108),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z583,(R (R Z4743 u14 14) u78 78),Z583,Z583⟩,⟨(R u126 Z1541 126),Z5229,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2415,Z5727,Z2415,Z2415⟩,⟨Z3422,(R (R Z6558 u28 28) u111 111),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3689,(R Z6852 u108 108),(R u65 Z28 65)⟩,⟨Z873,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117),Z873,Z873⟩,⟨Z1749,(R Z5372 u90 90),Z1749,Z1749⟩,⟨Z2729,Z5960,Z2729,Z2729⟩⟩,⟨⟨Z270,Z3868,(R Z7104 u111 111),Z270⟩,⟨(R Z1098 u30 30),(R (R Z5034 u14 14) u78 78),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 Z1937 40),(R (R Z5469 u91 91) u117 117),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u121 Z2959 121),Z6172,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4151 u84 84),(R (R Z7527 u28 28) u108 108),(R u65 Z422 65)⟩,⟨(R u57 Z1244 57),(R Z5142 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u107 Z2230 107),Z5625,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3259,Z6380,Z3259,Z3259⟩⟩,⟨⟨Z625,Z4779,Z625,Z625⟩,⟨Z1583,Z5263,Z1583,Z1583⟩,⟨(R (R (R (R Z2501 u104 104) u108 108) u110 110) u111 111),(R Z5748 u117 117),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u111 111),(R (R (R (R Z2501 u104 104) u108 108) u110 110) u111 111)⟩,⟨Z3472,Z6626,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R Z6897 u108 108),(R u1 Z44 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4967 u14 14) u78 78),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1787 u43 43),(R Z5401 u90 90),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R u62 Z2792 62),Z6008,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z312 7),Z3951,(R Z7217 u28 28),(R u7 Z312 7)⟩,⟨Z1125,(R (R Z5056 u14 14) u78 78),Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R Z5502 u91 91),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3020 57),Z6236,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4347 u91 91),(R (R Z7594 u28 28) u111 111),(R Z488 u78 78)⟩,⟨(R Z1364 u28 28),(R (R Z5174 u84 84) u117 117),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,Z5655,Z2261,Z2261⟩,⟨Z3321,(R Z6434 u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z720 7),Z4862,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1633,Z5291,Z1633,Z1633⟩,⟨(R Z2556 u117 117),Z5777,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3525,Z6731,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3784,(R Z6988 u108 108),(R u71 (R u65 Z115 65) 71)⟩,⟨Z971,(R (R Z4986 u14 14) u78 78),Z971,Z971⟩,⟨(R u40 Z1831 40),(R (R Z5427 u91 91) u117 117),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R Z2849 u56 56),Z6060,(R Z2849 u56 56),(R Z2849 u56 56)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4068 u14 14) u78 78),Z7337,(R u71 Z330 71)⟩,⟨(R u71 Z1161 71),(R (R Z5076 u84 84) u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R (R u40 Z2055 40) u56 56),Z5536,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,⟨(R Z3120 u108 108),(R Z6284 u111 111),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z548,Z4650,(R (R Z7812 u108 108) u111 111),Z548⟩,⟨(R Z1472 u30 30),(R Z5203 u90 90),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2320,(R Z5694 u117 117),Z2320,Z2320⟩,⟨Z3357,(R Z6496 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4911 u14 14) u78 78) u84 84),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1657,(R (R Z5321 u90 90) u91 91),Z1657,Z1657⟩,⟨Z2631,Z5830,Z2631,Z2631⟩,⟨Z3574,(R Z6760 u108 108),Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3641,Z6818,(R u1 Z16 1)⟩,⟨(R u65 Z840 65),(R (R Z4935 u14 14) u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1714,(R Z5356 u90 90),Z1714,Z1714⟩,⟨(R u116 Z2695 116),Z5890,(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3835,Z7086,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1073 u117 117),(R (R Z5011 u14 14) u78 78),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨Z1902,(R Z5454 u91 91),Z1902,Z1902⟩,⟨(R u57 Z2947 57),(R Z6130 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u71 Z368 71),(R (R (R Z4106 u14 14) u78 78) u117 117),(R Z7497 u108 108),(R u71 Z368 71)⟩,⟨(R Z1207 u56 56),(R Z5121 u84 84),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2141,Z5591,Z2141,Z2141⟩,⟨(R u126 Z3208 126),Z6350,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z593,(R (R (R Z4747 u14 14) u78 78) u117 117),Z593,Z593⟩,⟨Z1557,Z5239,Z1557,Z1557⟩,⟨(R Z2426 u43 43),Z5732,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3428,Z6572,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,Z6884,(R u65 Z32 65)⟩,⟨Z879,(R (R (R Z4953 u14 14) u78 78) u91 91),Z879,Z879⟩,⟨Z1753,(R Z5377 u90 90),Z1753,Z1753⟩,⟨Z2738,Z5970,Z2738,Z2738⟩⟩,⟨⟨(R Z294 u78 78),Z3876,(R (R Z7133 u28 28) u108 108),(R Z294 u78 78)⟩,⟨Z1104,(R (R (R Z5038 u14 14) u78 78) u117 117),Z1104,Z1104⟩,⟨Z1969,(R Z5483 u91 91),Z1969,Z1969⟩,⟨(R u121 Z2963 121),Z6180,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4172 u84 84),(R Z7548 u108 108),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),(R Z5150 u84 84),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R u107 Z2238 107) u108 108) u111 111),Z5632,(R (R (R u107 Z2238 107) u108 108) u111 111),(R (R (R u107 Z2238 107) u108 108) u111 111)⟩,⟨(R u126 Z3291 126),Z6398,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R Z646 u78 78),(R Z4793 u90 90),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z1595,Z5269,Z1595,Z1595⟩,⟨(R (R (R Z2506 u104 104) u108 108) u110 110),Z5762,(R (R (R Z2506 u104 104) u108 108) u110 110),(R (R (R Z2506 u104 104) u108 108) u110 110)⟩,⟨Z3498,(R Z6644 u111 111),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3753,Z6905,(R u65 Z64 65)⟩,⟨Z926,(R (R Z4972 u14 14) u78 78),Z926,Z926⟩,⟨(R u107 Z1796 107),(R Z5406 u90 90),(R u107 Z1796 107),(R u107 Z1796 107)⟩,⟨(R u126 (R u120 Z2813 120) 126),Z6028,(R u126 (R u120 Z2813 120) 126),(R u126 (R u120 Z2813 120) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4052 u14 14) u78 78) u84 84),Z7241,(R u7 Z317 7)⟩,⟨Z1129,(R Z5060 u84 84),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z5511,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z3033 57),Z6244,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z492 u78 78) u90 90),(R Z4405 u117 117),(R Z7608 u108 108),(R (R Z492 u78 78) u90 90)⟩,⟨(R (R (R Z1441 u84 84) u90 90) u91 91),(R Z5182 u84 84),(R (R (R Z1441 u84 84) u90 90) u91 91),(R (R (R Z1441 u84 84) u90 90) u91 91)⟩,⟨Z2297,Z5670,Z2297,Z2297⟩,⟨Z3325,Z6452,Z3325,Z3325⟩⟩,⟨⟨(R u71 Z733 71),Z4867,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1639,Z5296,Z1639,Z1639⟩,⟨Z2579,Z5782,Z2579,Z2579⟩,⟨Z3545,Z6737,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z141,Z3792,Z7038,Z141⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4991 u14 14) u78 78),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1848,(R Z5435 u91 91),Z1848,Z1848⟩,⟨(R u120 Z2859 120),Z6074,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨Z334,(R (R Z4080 u14 14) u78 78),(R Z7401 u28 28),Z334⟩,⟨(R u71 Z1169 71),(R (R Z5081 u84 84) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2093 57),Z5560,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6298,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z555,Z4707,Z555,Z555⟩,⟨Z1479,(R Z5210 u91 91),Z1479,Z1479⟩,⟨(R (R Z2345 u110 110) u111 111),(R Z5703 u117 117),(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,⟨Z3375,(R Z6522 u111 111),Z3375,Z3375⟩⟩,⟨⟨Z791,(R (R (R Z4916 u14 14) u78 78) u84 84),Z791,Z791⟩,⟨(R u1 Z1666 1),(R (R Z5326 u90 90) u91 91),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2637 u52 52),Z5837,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3589,(R Z6783 u28 28),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z6835 u108 108),(R u65 Z20 65)⟩,⟨(R u65 Z849 65),(R (R (R Z4939 u14 14) u78 78) u90 90),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1726,(R Z5361 u90 90),Z1726,Z1726⟩,⟨(R u120 (R u116 Z2703 116) 120),Z5918,(R u120 (R u116 Z2703 116) 120),(R u120 (R u116 Z2703 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3858,Z7094,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R Z5016 u14 14) u78 78),Z1077,Z1077⟩,⟨(R Z1922 u117 117),(R Z5459 u91 91),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2951 121),Z6139,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4115 u14 14) u78 78),Z7506,(R u1 Z392 1)⟩,⟨Z1222,(R Z5127 u84 84),Z1222,Z1222⟩,⟨Z2157,Z5602,Z2157,Z2157⟩,⟨Z3229,(R Z6362 u28 28),Z3229,Z3229⟩⟩,⟨⟨(R Z597 u108 108),(R (R Z4752 u84 84) u90 90),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1571,Z5251,Z1571,Z1571⟩,⟨Z2458,Z5737,Z2458,Z2458⟩,⟨Z3443,(R Z6592 u111 111),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3712,Z6888,(R u1 Z36 1)⟩,⟨Z887,(R (R (R Z4958 u14 14) u78 78) u91 91),Z887,Z887⟩,⟨Z1758,(R Z5390 u90 90),Z1758,Z1758⟩,⟨Z2744,Z5984,Z2744,Z2744⟩⟩,⟨⟨(R Z298 u78 78),Z3880,(R (R Z7167 u108 108) u111 111),(R Z298 u78 78)⟩,⟨Z1110,(R (R (R Z5043 u14 14) u78 78) u117 117),Z1110,Z1110⟩,⟨(R Z1975 u110 110),(R Z5489 u91 91),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6196 u28 28),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z450,(R Z4286 u90 90),Z7581,Z450⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5156 u84 84),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2253,(R Z5639 u117 117),Z2253,Z2253⟩,⟨(R u126 (R u120 Z3301 120) 126),(R Z6410 u28 28),(R u126 (R u120 Z3301 120) 126),(R u126 (R u120 Z3301 120) 126)⟩⟩,⟨⟨Z651,Z4815,Z651,Z651⟩,⟨Z1603,(R Z5273 u117 117),Z1603,Z1603⟩,⟨(R u57 Z2518 57),Z5767,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3509,(R (R Z6690 u108 108) u111 111),Z3509,Z3509⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3762,Z6935,(R u65 Z68 65)⟩,⟨Z940,(R (R Z4977 u14 14) u78 78),Z940,Z940⟩,⟨Z1818,(R (R Z5413 u90 90) u117 117),Z1818,Z1818⟩,⟨Z2825,Z6040,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4058 u14 14) u78 78) u90 90),Z7264,(R u71 Z321 71)⟩,⟨(R u7 Z1139 7),(R Z5066 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5517 u117 117),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u121 Z3055 121),(R Z6254 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z517 u43 43),Z4487,(R Z7735 u28 28),(R Z517 u43 43)⟩,⟨(R (R Z1446 u84 84) u90 90),(R Z5194 u90 90),(R (R Z1446 u84 84) u90 90),(R (R Z1446 u84 84) u90 90)⟩,⟨Z2304,Z5685,Z2304,Z2304⟩,⟨Z3333,Z6462,Z3333,Z3333⟩⟩,⟨⟨(R u71 Z745 71),(R Z4900 u117 117),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1646,Z5302,Z1646,Z1646⟩,⟨(R Z2584 u52 52),Z5817,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3550,(R Z6744 u108 108),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z163,Z3806,Z7044,Z163⟩,⟨Z1023,(R (R Z4996 u14 14) u78 78),Z1023,Z1023⟩,⟨Z1871,(R (R Z5439 u91 91) u117 117),Z1871,Z1871⟩,⟨(R u120 (R u116 Z2911 116) 120),(R Z6090 u111 111),(R u120 (R u116 Z2911 116) 120),(R u120 (R u116 Z2911 116) 120)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),(R (R Z4089 u14 14) u78 78),Z7437,(R u40 (R u7 Z338 7) 40)⟩,⟨(R u71 Z1175 71),(R (R Z5087 u84 84) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5565,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z6308,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z564,(R (R Z4734 u14 14) u78 78),Z564,Z564⟩,⟨Z1490,(R Z5215 u91 91),Z1490,Z1490⟩,⟨(R u62 Z2356 62),Z5710,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3384,(R Z6536 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z803,(R (R (R Z4921 u14 14) u78 78) u90 90),Z803,Z803⟩,⟨(R u1 Z1677 1),(R Z5338 u90 90),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u116 Z2643 116),Z5842,(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3596,Z6795,Z3596,Z3596⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3615,(R Z6802 u108 108),(R u1 Z6 1)⟩,⟨(R Z808 u78 78),(R (R Z4926 u14 14) u78 78),(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u65 Z1695 65),(R Z5347 u90 90),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2649 116),Z5852,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z189,Z3821,(R Z7072 u28 28),Z189⟩,⟨Z1047,(R (R Z5002 u14 14) u78 78),Z1047,Z1047⟩,⟨Z1888,(R Z5446 u91 91),Z1888,Z1888⟩,⟨(R u57 Z2939 57),Z6104,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u40 (R u7 Z343 7) 40),(R (R Z4095 u14 14) u78 78),(R Z7464 u108 108),(R u40 (R u7 Z343 7) 40)⟩,⟨Z1193,(R (R Z5097 u84 84) u91 91),Z1193,Z1193⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5576,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u126 Z3197 126),Z6318,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z577,(R (R Z4739 u14 14) u78 78),Z577,Z577⟩,⟨Z1499,Z5223,Z1499,Z1499⟩,⟨Z2404,Z5716,Z2404,Z2404⟩,⟨Z3413,(R (R Z6554 u28 28) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3670,(R Z6847 u28 28),(R u65 Z25 65)⟩,⟨Z859,(R (R (R Z4945 u14 14) u78 78) u90 90),Z859,Z859⟩,⟨Z1740,(R Z5367 u90 90),Z1740,Z1740⟩,⟨Z2722,Z5950,Z2722,Z2722⟩⟩,⟨⟨Z266,Z3863,Z7100,Z266⟩,⟨Z1089,(R (R Z5030 u14 14) u78 78),Z1089,Z1089⟩,⟨(R u40 Z1927 40),(R Z5466 u91 91),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u121 Z2956 121),(R Z6156 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4128 u84 84) u90 90),(R Z7518 u108 108),(R u65 Z415 65)⟩,⟨Z1235,(R Z5136 u84 84),Z1235,Z1235⟩,⟨(R (R Z2185 u108 108) u110 110),Z5612,(R (R Z2185 u108 108) u110 110),(R (R Z2185 u108 108) u110 110)⟩,⟨(R Z3234 u64 64),Z6374,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R Z620 u14 14),(R Z4769 u91 91),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1579,Z5260,Z1579,Z1579⟩,⟨Z2467,(R Z5743 u117 117),Z2467,Z2467⟩,⟨Z3469,Z6608,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3732,Z6893,(R u1 Z41 1)⟩,⟨(R Z913 u84 84),(R (R (R Z4964 u14 14) u78 78) u91 91),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1763,(R Z5397 u90 90),Z1763,Z1763⟩,⟨(R u62 Z2781 62),Z5996,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z308 7),Z3885,(R Z7198 u108 108),(R u7 Z308 7)⟩,⟨Z1121,(R (R Z5050 u14 14) u78 78),Z1121,Z1121⟩,⟨(R u40 (R u7 Z1986 7) 40),(R Z5497 u91 91),(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6222 u111 111),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z470,(R Z4316 u91 91),(R Z7590 u28 28),Z470⟩,⟨Z1359,(R Z5171 u84 84),Z1359,Z1359⟩,⟨Z2258,(R Z5649 u117 117),Z2258,Z2258⟩,⟨(R u126 Z3306 126),Z6420,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4847,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5287,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),Z5773,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3521,Z6717,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R Z6961 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z967 u84 84) u91 91),(R (R Z4983 u14 14) u78 78),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u40 Z1825 40),(R Z5424 u91 91),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2842,Z6050,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z327 71),(R (R (R Z4064 u14 14) u78 78) u91 91),(R Z7322 u28 28),(R u71 Z327 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5073 u84 84) u90 90) u91 91),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u40 Z2052 40),Z5530,(R u40 Z2052 40),(R u40 Z2052 40)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z6266,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨(R Z540 u91 91),Z4644,Z7769,(R Z540 u91 91)⟩,⟨(R Z1469 u30 30),(R Z5200 u90 90),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2316,Z5691,Z2316,Z2316⟩,⟨Z3352,(R Z6484 u111 111),Z3352,Z3352⟩⟩,⟨⟨Z777,(R (R (R Z4908 u14 14) u78 78) u84 84),Z777,Z777⟩,⟨Z1654,(R (R Z5315 u90 90) u91 91),Z1654,Z1654⟩,⟨Z2611,(R Z5824 u117 117),Z2611,Z2611⟩,⟨Z3569,Z6753,Z3569,Z3569⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3632,Z6811,(R u1 Z13 1)⟩,⟨(R u1 Z817 1),(R (R Z4931 u14 14) u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1703 65),(R Z5352 u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2665,(R Z5859 u117 117),Z2665,Z2665⟩⟩,⟨⟨Z194,Z3825,Z7083,Z194⟩,⟨Z1054,(R (R Z5007 u14 14) u78 78),Z1054,Z1054⟩,⟨Z1897,(R (R Z5450 u91 91) u117 117),Z1897,Z1897⟩,⟨(R u57 Z2944 57),Z6118,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4099 u14 14) u78 78),Z7493,(R u71 Z363 71)⟩,⟨(R Z1204 u56 56),(R Z5109 u84 84),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2136,(R Z5583 u117 117),Z2136,Z2136⟩,⟨(R u126 Z3203 126),(R Z6338 u111 111),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z584,(R (R Z4744 u14 14) u78 78),Z584,Z584⟩,⟨(R (R Z1547 u78 78) u90 90),(R Z5231 u117 117),(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨Z2417,(R Z5728 u117 117),Z2417,Z2417⟩,⟨Z3424,(R (R Z6560 u28 28) u111 111),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,Z6856,(R u65 Z29 65)⟩,⟨Z875,(R (R (R Z4950 u14 14) u78 78) u90 90),Z875,Z875⟩,⟨Z1750,(R Z5374 u90 90),Z1750,Z1750⟩,⟨Z2731,Z5962,Z2731,Z2731⟩⟩,⟨⟨(R Z271 u14 14),Z3873,Z7107,(R Z271 u14 14)⟩,⟨(R Z1101 u30 30),(R (R Z5035 u14 14) u78 78),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1943,(R Z5471 u91 91),Z1943,Z1943⟩,⟨(R u121 Z2960 121),Z6174,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4165 u84 84),(R Z7530 u28 28),(R u65 Z424 65)⟩,⟨(R u57 Z1245 57),(R (R Z5144 u84 84) u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u107 Z2235 107),Z5627,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3260 u111 111),(R Z6386 u108 108),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z638,(R Z4785 u90 90),Z638,Z638⟩,⟨Z1588,(R Z5264 u117 117),Z1588,Z1588⟩,⟨(R (R (R (R Z2502 u104 104) u108 108) u110 110) u111 111),(R Z5749 u117 117),(R (R (R (R Z2502 u104 104) u108 108) u110 110) u111 111),(R (R (R (R Z2502 u104 104) u108 108) u110 110) u111 111)⟩,⟨Z3475,Z6628,Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3738,(R Z6898 u111 111),(R u1 Z45 1)⟩,⟨Z919,(R (R Z4968 u14 14) u78 78),Z919,Z919⟩,⟨Z1788,(R Z5402 u90 90),Z1788,Z1788⟩,⟨(R Z2795 u56 56),(R Z6014 u108 108),(R Z2795 u56 56),(R Z2795 u56 56)⟩⟩,⟨⟨(R u7 Z313 7),(R Z3959 u117 117),(R Z7223 u108 108),(R u7 Z313 7)⟩,⟨Z1126,(R (R Z5057 u84 84) u90 90),Z1126,Z1126⟩,⟨(R u7 Z1993 7),(R (R Z5504 u91 91) u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3022 57),Z6238,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z489 u78 78) u90 90),Z4371,(R Z7596 u28 28),(R (R Z489 u78 78) u90 90)⟩,⟨(R Z1365 u28 28),(R Z5176 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2262,Z5665,Z2262,Z2262⟩,⟨Z3322,(R Z6438 u111 111),Z3322,Z3322⟩⟩,⟨⟨(R u7 Z722 7),Z4863,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1635,Z5292,Z1635,Z1635⟩,⟨Z2560,Z5778,Z2560,Z2560⟩,⟨Z3530,Z6733,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3786,(R Z6992 u28 28),(R u71 (R u65 Z125 65) 71)⟩,⟨Z973,(R (R (R Z4987 u14 14) u78 78) u117 117),Z973,Z973⟩,⟨Z1833,(R Z5429 u91 91),Z1833,Z1833⟩,⟨(R Z2850 u56 56),(R Z6062 u28 28),(R Z2850 u56 56),(R Z2850 u56 56)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4071 u14 14) u78 78),Z7398,(R u71 Z331 71)⟩,⟨(R u71 Z1163 71),(R (R Z5077 u84 84) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2083,(R Z5538 u117 117),Z2083,Z2083⟩,⟨Z3124,Z6292,Z3124,Z3124⟩⟩,⟨⟨Z550,(R Z4658 u117 117),(R Z7816 u111 111),Z550⟩,⟨Z1474,(R (R Z5204 u90 90) u117 117),Z1474,Z1474⟩,⟨Z2339,Z5696,Z2339,Z2339⟩,⟨Z3359,Z6500,Z3359,Z3359⟩⟩,⟨⟨(R Z782 u14 14),(R (R (R Z4913 u14 14) u78 78) u84 84),(R Z782 u14 14),(R Z782 u14 14)⟩,⟨Z1658,(R (R Z5322 u90 90) u91 91),Z1658,Z1658⟩,⟨Z2632,Z5831,Z2632,Z2632⟩,⟨Z3575,Z6779,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3642,(R Z6829 u28 28),(R u1 Z17 1)⟩,⟨(R u65 Z843 65),(R (R Z4936 u14 14) u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1715,(R Z5357 u90 90),Z1715,Z1715⟩,⟨(R u120 (R u116 Z2697 116) 120),Z5898,(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3837,Z7088,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1074 u117 117),(R (R Z5013 u14 14) u78 78),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨Z1919,(R Z5456 u91 91),Z1919,Z1919⟩,⟨(R u57 Z2948 57),(R Z6132 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z386 u104 104),(R (R (R Z4107 u14 14) u78 78) u117 117),Z7501,(R Z386 u104 104)⟩,⟨Z1210,(R (R Z5123 u84 84) u117 117),Z1210,Z1210⟩,⟨Z2143,Z5596,Z2143,Z2143⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6354,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4749 u14 14) u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1560,Z5241,Z1560,Z1560⟩,⟨(R Z2427 u43 43),Z5733,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3430,Z6576,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3703,Z6885,(R u65 Z33 65)⟩,⟨Z882,(R (R (R Z4954 u14 14) u78 78) u91 91),Z882,Z882⟩,⟨Z1755,(R (R Z5378 u90 90) u117 117),Z1755,Z1755⟩,⟨Z2740,Z5972,Z2740,Z2740⟩⟩,⟨⟨(R Z295 u78 78),Z3877,(R (R Z7134 u28 28) u111 111),(R Z295 u78 78)⟩,⟨Z1105,(R (R Z5040 u14 14) u78 78),Z1105,Z1105⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5486 u91 91),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨(R u121 Z2964 121),Z6188,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4176 u84 84) u117 117),(R Z7568 u28 28),(R u65 Z431 65)⟩,⟨(R (R Z1282 u90 90) u91 91),(R Z5151 u84 84),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨(R (R u107 Z2239 107) u108 108),Z5636,(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u126 (R u120 Z3292 120) 126),Z6400,(R u126 (R u120 Z3292 120) 126),(R u126 (R u120 Z3292 120) 126)⟩⟩,⟨⟨(R Z647 u78 78),(R Z4797 u90 90),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R Z1600 u91 91),Z5270,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2507,Z5763,Z2507,Z2507⟩,⟨Z3501,Z6652,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3754,Z6906,(R u65 Z65 65)⟩,⟨Z932,(R (R Z4973 u14 14) u78 78),Z932,Z932⟩,⟨(R u107 Z1799 107),(R Z5407 u90 90),(R u107 Z1799 107),(R u107 Z1799 107)⟩,⟨(R u126 Z2815 126),Z6030,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4053 u14 14) u78 78),(R Z7244 u108 108),(R u71 Z318 71)⟩,⟨(R u7 Z1132 7),(R Z5062 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z5513,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z3045 121),Z6248,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨Z493,Z4420,(R Z7633 u28 28),Z493⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R Z5188 u84 84) u117 117),(R (R (R Z1442 u84 84) u90 90) u91 91),(R (R (R Z1442 u84 84) u90 90) u91 91)⟩,⟨Z2299,Z5671,Z2299,Z2299⟩,⟨Z3326,(R Z6454 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u71 Z736 71),Z4883,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1640,Z5298,Z1640,Z1640⟩,⟨(R Z2581 u52 52),(R Z5784 u117 117),(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3546,Z6739,Z3546,Z3546⟩⟩⟩,⟨⟨⟨Z158,Z3801,Z7039,Z158⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4992 u14 14) u78 78),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨(R u116 Z1854 116),(R Z5436 u91 91),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u120 Z2860 120),Z6076,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4082 u14 14) u78 78),Z7412,(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R (R Z5082 u84 84) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),Z5561,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6300,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z557,(R Z4716 u117 117),Z557,Z557⟩,⟨Z1484,(R Z5211 u91 91),Z1484,Z1484⟩,⟨(R Z2347 u111 111),(R Z5704 u117 117),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3378,(R Z6524 u111 111),Z3378,Z3378⟩⟩,⟨⟨Z794,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117),Z794,Z794⟩,⟨(R u1 Z1668 1),(R Z5333 u90 90),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2638 u52 52),Z5838,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3591,(R Z6789 u108 108),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,(R Z6839 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z851 65),(R (R (R Z4940 u14 14) u78 78) u90 90),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1728,(R Z5362 u90 90),Z1728,Z1728⟩,⟨(R u120 (R u116 Z2704 116) 120),Z5922,(R u120 (R u116 Z2704 116) 120),(R u120 (R u116 Z2704 116) 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3859,Z7096,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R (R Z5017 u14 14) u78 78) u117 117),Z1079,Z1079⟩,⟨(R Z1923 u117 117),(R (R Z5460 u91 91) u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2952 121),Z6140,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4116 u14 14) u78 78),(R Z7508 u108 108),(R u1 Z396 1)⟩,⟨(R u120 Z1223 120),(R Z5128 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2159,Z5606,Z2159,Z2159⟩,⟨Z3230,(R Z6364 u28 28),Z3230,Z3230⟩⟩,⟨⟨(R Z598 u108 108),(R Z4754 u84 84),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1572,Z5252,Z1572,Z1572⟩,⟨(R u40 Z2459 40),Z5738,(R u40 Z2459 40),(R u40 Z2459 40)⟩,⟨Z3445,Z6600,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3713,Z6889,(R u1 Z37 1)⟩,⟨Z897,(R (R (R Z4959 u14 14) u78 78) u91 91),Z897,Z897⟩,⟨Z1759,(R Z5391 u90 90),Z1759,Z1759⟩,⟨Z2745,Z5986,Z2745,Z2745⟩⟩,⟨⟨(R u7 Z302 7),Z3881,Z7175,(R u7 Z302 7)⟩,⟨Z1112,(R (R Z5045 u14 14) u78 78),Z1112,Z1112⟩,⟨(R (R Z1976 u104 104) u110 110),(R (R Z5490 u91 91) u117 117),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6200,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z456,(R Z4288 u90 90),Z7582,Z456⟩,⟨(R Z1312 u28 28),(R Z5166 u84 84),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2254,Z5641,Z2254,Z2254⟩,⟨(R u126 Z3302 126),(R Z6411 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z705,Z4828,Z705,Z705⟩,⟨(R Z1604 u91 91),Z5275,(R Z1604 u91 91),(R Z1604 u91 91)⟩,⟨(R u57 Z2521 57),Z5768,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3512,(R (R Z6692 u108 108) u111 111),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3763,Z6947,(R u65 Z69 65)⟩,⟨Z942,(R (R Z4978 u14 14) u78 78),Z942,Z942⟩,⟨(R u40 Z1819 40),(R (R Z5414 u90 90) u117 117),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2836,Z6042,Z2836,Z2836⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z4059 u14 14) u78 78) u90 90),Z7294,(R u71 Z322 71)⟩,⟨(R u7 Z1141 7),(R Z5067 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u40 Z2031 40),Z5519,(R u40 Z2031 40),(R u40 Z2031 40)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z6256 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨(R Z518 u43 43),Z4548,(R Z7741 u28 28),(R Z518 u43 43)⟩,⟨Z1447,(R Z5195 u90 90),Z1447,Z1447⟩,⟨Z2306,Z5686,Z2306,Z2306⟩,⟨Z3337,Z6464,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4904 u14 14) u78 78) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1649,Z5305,Z1649,Z1649⟩,⟨Z2585,Z5818,Z2585,Z2585⟩,⟨Z3563,(R Z6745 u111 111),Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z164,Z3808,(R Z7049 u108 108),Z164⟩,⟨Z1032,(R (R Z4997 u14 14) u78 78),Z1032,Z1032⟩,⟨Z1874,(R Z5441 u91 91),Z1874,Z1874⟩,⟨(R u120 (R u116 Z2917 116) 120),(R Z6092 u111 111),(R u120 (R u116 Z2917 116) 120),(R u120 (R u116 Z2917 116) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4091 u14 14) u78 78),(R Z7440 u108 108),(R u7 Z339 7)⟩,⟨Z1182,(R (R Z5092 u84 84) u91 91),Z1182,Z1182⟩,⟨(R u121 Z2115 121),Z5566,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u62 Z3181 62),(R Z6310 u28 28),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z572 u28 28),(R (R (R Z4735 u14 14) u78 78) u90 90),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1495,(R Z5216 u91 91),Z1495,Z1495⟩,⟨(R u62 Z2360 62),Z5711,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3385,(R Z6538 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z804,(R (R (R Z4922 u14 14) u78 78) u91 91),Z804,Z804⟩,⟨(R u1 Z1678 1),(R Z5342 u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u116 Z2644 116),Z5845,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3609,(R Z6796 u28 28),Z3609,Z3609⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41267 ok41267)
