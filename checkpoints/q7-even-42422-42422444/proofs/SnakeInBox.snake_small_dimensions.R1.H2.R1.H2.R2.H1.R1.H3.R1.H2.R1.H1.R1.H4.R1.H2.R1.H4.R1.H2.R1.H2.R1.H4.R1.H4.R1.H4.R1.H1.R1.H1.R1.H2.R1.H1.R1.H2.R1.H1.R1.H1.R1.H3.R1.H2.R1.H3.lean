import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s33803 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3441003) (lf 1071971067906097222) (lf 57349)) (node (lf 11611185285) (lf 954868679756480536) (lf 11611185285) (lf 11611185285)) (node (lf 114362699776136) (lf 954857686116761644) (lf 114362699776136) (lf 114362699776136)) (node (lf 66527500738633) (lf 8781325793804024987656) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 79174032212100) (lf 136348502523928) (lf 79174032212100) (lf 79174032212100)) (node (lf 11879702699) (lf 7084324429206577840156) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192781) (lf 900825483422728250) (lf 62128917192781) (lf 62128917192781)) (node (lf 974947) (lf 8781325796003048243212) (lf 974947) (lf 974947))) (node (node (lf 11879456905) (lf 963870384875814966) (lf 11879456905) (lf 11879456905)) (node (lf 9076653869361651826838) (lf 9150593952646429409308) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510272537) (lf 1035933474525855808) (lf 6510272537) (lf 6510272537)) (node (lf 3195139) (lf 828753600967917590) (lf 3195139) (lf 3195139))) (node (node (lf 51129237020685) (lf 9329049706) (lf 51129237020685) (lf 51129237020685)) (node (lf 15235375299) (lf 117661435084876) (lf 15235375299) (lf 15235375299)) (node (lf 15101321425) (lf 9150621005030519259220) (lf 15101321425) (lf 15101321425)) (node (lf 3309873) (lf 1071957877524906022) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 1035923583015338118) (lf 1008918473160097816) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132458688581) (lf 1116987273641803820) (lf 51132458688581) (lf 51132458688581)) (node (lf 61030076604459) (lf 8560081958509419560968) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 80999653353768227677749252) (lf 1138746) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 91882494649641645491191824) (lf 8412535038512355262492) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008921229322158224) (lf 1026932871938015290) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 991351) (lf 7010528436916257636364) (lf 991351) (lf 991351))) (node (node (lf 12013756563) (lf 963875879145439243) (lf 12013756563) (lf 12013756563)) (node (lf 11584834533905444192282) (lf 125355869110316) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 12691900407449786056728) (lf 9150548940839411433544) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 3195149) (lf 882787995034877974) (lf 3195149) (lf 3195149))) (node (node (lf 6375596059) (lf 1116978477548142616) (lf 6375596059) (lf 6375596059)) (node (lf 125908377182403) (lf 126458199326806) (lf 125908377182403) (lf 125908377182403)) (node (lf 57731139018789) (lf 1026943867859796064) (lf 57731139018789) (lf 57731139018789)) (node (lf 3506497) (lf 855785096081817648) (lf 3506497) (lf 3506497)))) (node (node (node (lf 4630585349) (lf 3473789) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350187) (lf 117655261069336) (lf 33538393350187) (lf 33538393350187)) (node (lf 130305886871693) (lf 8412616117599299239990) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693613) (lf 8560172030501967134728) (lf 7315693613) (lf 7315693613))) (node (node (lf 385035) (lf 15436177510) (lf 385035) (lf 385035)) (node (lf 12282388627) (lf 7822284264148849655836) (lf 12282388627) (lf 12282388627)) (node (lf 51132995625029) (lf 123152416636986) (lf 51132995625029) (lf 51132995625029)) (node (lf 1117028512710705334) (lf 8781505939988143390732) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1237015) (lf 112157702848523) (lf 1237015) (lf 1237015)) (node (lf 106115691372719) (lf 136351656640566) (lf 106115691372719) (lf 106115691372719)) (node (lf 6241755165) (lf 8412679180088710447180) (lf 6241755165) (lf 6241755165)) (node (lf 3227927) (lf 8191120065332397817882) (lf 3227927) (lf 3227927))) (node (node (lf 15101075615) (lf 94561892663320) (lf 15101075615) (lf 15101075615)) (node (lf 56630687899719) (lf 16643981418) (lf 56630687899719) (lf 56630687899719)) (node (lf 1062975421309026468) (lf 765696606900404250) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342667) (lf 999903583229689918) (lf 3342667) (lf 3342667)))) (node (node (node (lf 13221798021) (lf 100064618266648) (lf 13221798021) (lf 13221798021)) (node (lf 792728653582860428) (lf 94568469331996) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 6376005711) (lf 954863184077553718) (lf 6376005711) (lf 6376005711)) (node (lf 16040902830) (lf 7010429357724455305228) (lf 16040902830) (lf 16040902830))) (node (node (lf 1433759) (lf 954857684640038923) (lf 1433759) (lf 1433759)) (node (lf 101717107957911) (lf 8412634117704157593628) (lf 101717107957911) (lf 101717107957911)) (node (lf 65427317907527) (lf 918839884214009920) (lf 65427317907527) (lf 65427317907527)) (node (lf 2105581) (lf 828753600833699860) (lf 2105581) (lf 2105581))) (node (node (lf 1677910037) (lf 1008923973335646294) (lf 1677910037) (lf 1677910037)) (node (lf 12953575601) (lf 123158187999296) (lf 12953575601) (lf 12953575601)) (node (lf 15101321431) (lf 8265105231896812109908) (lf 15101321431) (lf 15101321431)) (node (lf 3162407) (lf 7010555471708161441828) (lf 3162407) (lf 3162407))) (node (node (lf 11476967587) (lf 954863182198259736) (lf 11476967587) (lf 11476967587)) (node (lf 57729259986953) (lf 8265006130714777223212) (lf 57729259986953) (lf 57729259986953)) (node (lf 135805726941351) (lf 6493920521460625080328) (lf 135805726941351) (lf 135805726941351)) (node (lf 3318163) (lf 1071984267011932264) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 548869) (lf 3162479) (lf 548869) (lf 548869)) (node (lf 1026915284114751620) (lf 105560230330392) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1663051) (lf 8412679162496524402732) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044872) (lf 6493992579054663139336) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 109960827576452) (lf 864776894657298443) (lf 109960827576452) (lf 109960827576452)) (node (lf 11745452199) (lf 8264916049926136627228) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 1026926274868150330) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 13651122103079349665842) (lf 7010456379322219577356) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14027202705) (lf 100063074762763) (lf 14027202705) (lf 14027202705)) (node (lf 136902151184567) (lf 1035913683316555804) (lf 136902151184567) (lf 136902151184567)) (node (lf 6510256201) (lf 8265060189303468556360) (lf 6510256201) (lf 6510256201)) (node (lf 3350935) (lf 7010555464011580047382) (lf 3350935) (lf 3350935))) (node (node (lf 10478164998020038557708) (lf 774704900767711256) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 55530505183301) (lf 13691076684) (lf 55530505183301) (lf 55530505183301)) (node (lf 1153045214564942032) (lf 1008923971792142422) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3424567) (lf 936839987327451174) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 1400875) (lf 1117004865827602456) (lf 1400875) (lf 1400875)) (node (lf 51132727140365) (lf 963870381587251254) (lf 51132727140365) (lf 51132727140365)) (node (lf 13355938164705535279146) (lf 936849886690279432) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 95118293049477) (lf 13422878792) (lf 95118293049477) (lf 95118293049477)) (node (lf 106114751766673) (lf 9150404801462079504412) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430150867) (lf 1117004865827602490) (lf 14430150867) (lf 14430150867)) (node (lf 974951) (lf 8191120057635816423436) (lf 974951) (lf 974951))) (node (node (lf 46731190542357) (lf 105560230330379) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362575917) (lf 136350985551916) (lf 4362575917) (lf 4362575917)) (node (lf 14161633435) (lf 1026930673720262728) (lf 14161633435) (lf 14161633435)) (node (lf 3211535) (lf 1071939182068809750) (lf 3211535) (lf 3211535))) (node (node (lf 1302683) (lf 12885426200) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 126458870415456) (lf 117111478853765) (lf 117111478853765)) (node (lf 107598678076771388835266596) (lf 123152819372128) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195205) (lf 7453340386469849055280) (lf 3195205) (lf 3195205)))) (node (node (node (lf 2483200005) (lf 3383707) (lf 2483200005) (lf 2483200005)) (node (lf 33538393350181) (lf 123152416636952) (lf 33538393350181) (lf 33538393350181)) (node (lf 121510062301325) (lf 7896125297933001785398) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906480301) (lf 1044909887320539144) (lf 15906480301) (lf 15906480301))) (node (node (lf 81605370723245044590002182) (lf 1106032) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 12416491669) (lf 864776897476165660) (lf 12416491669) (lf 12416491669)) (node (lf 117112149942421) (lf 7517061178) (lf 117112149942421) (lf 117112149942421)) (node (lf 136905775456441) (lf 999876089399001100) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 84023517438318590189256710) (lf 1008922874092453972) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 105565935550622) (lf 14227767354) (lf 105565935550622) (lf 105565935550622)) (node (lf 1810589) (lf 1008918473831350348) (lf 1810589) (lf 1810589)) (node (lf 3162395) (lf 936849887898239002) (lf 3162395) (lf 3162395))) (node (node (lf 15101075601) (lf 954857684640038936) (lf 15101075601) (lf 15101075601)) (node (lf 98531217821735768226848774) (lf 7822239236948668891180) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 61029942616103) (lf 104465953628222) (lf 61029942616103) (lf 61029942616103)) (node (lf 3178833) (lf 909834889216999492) (lf 3178833) (lf 3178833)))) (node (node (node (lf 319495) (lf 112159246352408) (lf 319495) (lf 319495)) (node (lf 1062946280693858444) (lf 109961632350236) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 7449731147) (lf 963870382929657910) (lf 7449731147) (lf 7449731147)) (node (lf 131407076245678) (lf 7674512144379207122956) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1187857) (lf 1008900880973791243) (lf 1187857) (lf 1187857)) (node (lf 101717107859607) (lf 8265096193911231774748) (lf 101717107859607) (lf 101717107859607)) (node (lf 135254830145746) (lf 8486457142587358347328) (lf 135254830145746) (lf 135254830145746)) (node (lf 7986864191) (lf 855785094202769428) (lf 7986864191) (lf 7986864191))) (node (node (lf 32437539397651) (lf 117656804786262) (lf 32437539397651) (lf 32437539397651)) (node (lf 17248559289) (lf 12885819456) (lf 17248559289) (lf 17248559289)) (node (lf 123710025162911) (lf 9150548947436481200212) (lf 123710025162911) (lf 123710025162911)) (node (lf 3309863) (lf 8781505953182282924068) (lf 3309863) (lf 3309863))) (node (node (lf 12013854883) (lf 100062672109592) (lf 12013854883) (lf 12013854883)) (node (lf 7047028805) (lf 7822320301741961707564) (lf 7047028805) (lf 7047028805)) (node (lf 1108013067185963174) (lf 666607516339306504) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3391845) (lf 999903577189695550) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 10847144912192639614982) (lf 954873077803057176) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13893214411) (lf 9150593961442522431532) (lf 13893214411) (lf 13893214411)) (node (lf 136904835899593) (lf 7674593206973476683784) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 352267) (lf 11543830572) (lf 352267) (lf 352267)) (node (lf 16040452263) (lf 774704905331245084) (lf 16040452263) (lf 16040452263)) (node (lf 123709085556937) (lf 963880277192015930) (lf 123709085556937) (lf 123709085556937)) (node (lf 1859795) (lf 8781343810401557757964) (lf 1859795) (lf 1859795))) (node (node (lf 1812127763) (lf 117653516009483) (lf 1812127763) (lf 1812127763)) (node (lf 33539064422427) (lf 100067101294636) (lf 33539064422427) (lf 33539064422427)) (node (lf 5704851481) (lf 8412670170690432434248) (lf 5704851481) (lf 5704851481)) (node (lf 3383707) (lf 936849887629803542) (lf 3383707) (lf 3383707))) (node (node (lf 10537312397) (lf 900805692213133336) (lf 10537312397) (lf 10537312397)) (node (lf 97926681079912863791333380) (lf 123159530176596) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7181492323) (lf 9150611998930776129622) (lf 7181492323) (lf 7181492323)) (node (lf 3440955) (lf 8560081977201117233194) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1335443) (lf 3473785) (lf 1335443) (lf 1335443)) (node (lf 90068884532267570048622602) (lf 1035944469373550616) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 100344827939109294114897932) (lf 7822284278442500816950) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7584194667) (lf 7231979435594699227144) (lf 7584194667) (lf 7584194667))) (node (node (lf 6346382602072256233604) (lf 14227767307) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 105564995960976) (lf 963856087936090140) (lf 105564995960976) (lf 105564995960976)) (node (lf 1761491) (lf 116555346772026) (lf 1761491) (lf 1761491)) (node (lf 7986798647) (lf 8560081960708442816524) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312403) (lf 109958276907019) (lf 10537312403) (lf 10537312403)) (node (lf 35738356244535) (lf 112162400469046) (lf 35738356244535) (lf 35738356244535)) (node (lf 120960373571738) (lf 9150620998433449492552) (lf 120960373571738) (lf 120960373571738)) (node (lf 3326223) (lf 7010510430214329516058) (lf 3326223) (lf 3326223))) (node (node (lf 10671579287) (lf 14362001432) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311429) (lf 126459138850916) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 9150621013826612281444) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211591) (lf 882802288686039088) (lf 3211591) (lf 3211591)))) (node (node (node (lf 10000343173) (lf 3539327) (lf 10000343173) (lf 10000343173)) (node (lf 97318390292645) (lf 125351439925272) (lf 97318390292645) (lf 97318390292645)) (node (lf 8117504253868195217548) (lf 918834386655871030) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211051) (lf 8781587002582412951560) (lf 7584211051) (lf 7584211051))) (node (node (lf 1433745) (lf 16643981323) (lf 1433745) (lf 1433745)) (node (lf 11946721428) (lf 7896107269240841109532) (lf 11946721428) (lf 11946721428)) (node (lf 117112082825364) (lf 8265042170506912530496) (lf 117112082825364) (lf 117112082825364)) (node (lf 140754200477880) (lf 8191264172823892541452) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 118209782145171) (lf 116555346771975) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 15435874362) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 1026932872340865100) (lf 14832804045) (lf 14832804045)) (node (lf 3293467) (lf 8781505947684724785178) (lf 3293467) (lf 3293467))) (node (node (lf 1008911880251736208) (lf 1035922479140667416) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 4899528773) (lf 954857684640153644) (lf 4899528773) (lf 4899528773)) (node (lf 65427854647335) (lf 5460866824533992112136) (lf 65427854647335) (lf 65427854647335)) (node (lf 3375445) (lf 122058139484230) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1368199) (lf 117657073008664) (lf 1368199) (lf 1368199)) (node (lf 4228259887) (lf 123155772080156) (lf 4228259887) (lf 4228259887)) (node (lf 14966989007) (lf 1008906379203444790) (lf 14966989007) (lf 14966989007)) (node (lf 62129856716849) (lf 5682272791614206427148) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 3288473609) (lf 94567328989228) (lf 3288473609) (lf 3288473609)) (node (lf 100617327796375) (lf 954848890426392604) (lf 100617327796375) (lf 100617327796375)) (node (lf 135254830145686) (lf 8412679173491640680512) (lf 135254830145686) (lf 135254830145686)) (node (lf 210014640521278) (lf 882786895523250196) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 87421711769747) (lf 123154631311456) (lf 87421711769747) (lf 87421711769747)) (node (lf 4765294659) (lf 117661166649416) (lf 4765294659) (lf 4765294659)) (node (lf 1843297) (lf 1008922872280514644) (lf 1843297) (lf 1843297)) (node (lf 3244331) (lf 828759099599880230) (lf 3244331) (lf 3244331))) (node (node (lf 8338730055520019054755) (lf 109955995090968) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 5436416009) (lf 900814490588217388) (lf 5436416009) (lf 5436416009)) (node (lf 62129454243941) (lf 6493929528659879837704) (lf 62129454243941) (lf 62129454243941)) (node (lf 3359079) (lf 8781695118660283990078) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457393) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 127005338427555) (lf 109958276907032) (lf 127005338427555) (lf 127005338427555)) (node (lf 1679437) (lf 9150611975841031946284) (lf 1679437) (lf 1679437)) (node (lf 1117020816129425608) (lf 7231916385199915925512) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1400971) (lf 12214951990) (lf 1400971) (lf 1400971)) (node (lf 62126769446957) (lf 7527091322972686172188) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322191048) (lf 109958679560250) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 991349) (lf 7010510422517748121612) (lf 991349) (lf 991349))) (node (node (lf 14161191059) (lf 136348770959418) (lf 14161191059) (lf 14161191059)) (node (lf 11584834534455804051498) (lf 112161729380396) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 8120967193) (lf 8265105225299742343240) (lf 8120967193) (lf 8120967193)) (node (lf 3260681) (lf 855766397270605846) (lf 3260681) (lf 3260681))) (node (node (lf 990878240020267148) (lf 1008892084880637976) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 117111478853827) (lf 14227996756) (lf 117111478853827) (lf 117111478853827)) (node (lf 15504007363) (lf 117655261233238) (lf 15504007363) (lf 15504007363)) (node (lf 3375425) (lf 1044936280029069354) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1089541) (lf 3375485) (lf 1089541) (lf 1089541)) (node (lf 94569476931722) (lf 1008923970718318616) (lf 94569476931722) (lf 94569476931722)) (node (lf 114912724082829) (lf 7527172402059630149686) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 8781505937789120135176) (lf 7584194661) (lf 7584194661))) (node (node (lf 139275) (lf 15033491552) (lf 139275) (lf 139275)) (node (lf 1499315) (lf 85769020981276) (lf 1499315) (lf 1499315)) (node (lf 1728659) (lf 117654858416186) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 1044936278015803404) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670533) (lf 1026932874287022156) (lf 117108525670533) (lf 117108525670533)) (node (lf 4362592287) (lf 125356540198966) (lf 4362592287) (lf 4362592287)) (node (lf 6510321741) (lf 8265096220299510841420) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 7231889373497756303386) (lf 3277077) (lf 3277077))) (node (node (lf 14966579351) (lf 868376) (lf 14966579351) (lf 14966579351)) (node (lf 8412634141899923931268) (lf 15435907174) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307497435301) (lf 1117019159479009382) (lf 130307497435301) (lf 130307497435301)) (node (lf 3342663) (lf 8560289146082511536176) (lf 3342663) (lf 3342663)))) (node (node (node (lf 11074117765) (lf 1105944) (lf 11074117765) (lf 11074117765)) (node (lf 97318390243469) (lf 126451354222616) (lf 97318390243469) (lf 97318390243469)) (node (lf 8707854109071898083468) (lf 8265096208204882935862) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584210991) (lf 6124985642184786214924) (lf 7584210991) (lf 7584210991))) (node (node (lf 1695883) (lf 94561892663307) (lf 1695883) (lf 1695883)) (node (lf 11437512784544503578662) (lf 900805694897848348) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6376054855) (lf 7822338327135587500096) (lf 6376054855) (lf 6376054855)) (node (lf 893021) (lf 828744804740546580) (lf 893021) (lf 893021))) (node (node (lf 963870385950048390) (lf 116555749425163) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 175926223028272) (lf 109964048269376) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510338135) (lf 1035940071998275660) (lf 6510338135) (lf 6510338135)) (node (lf 3490077) (lf 828753601907441700) (lf 3490077) (lf 3490077))) (node (node (lf 2617548835) (lf 100059450884120) (lf 2617548835) (lf 2617548835)) (node (lf 57729796874311) (lf 1116987273641410604) (lf 57729796874311) (lf 57729796874311)) (node (lf 128108608643239) (lf 6493884492663606050824) (lf 128108608643239) (lf 128108608643239)) (node (lf 3277145) (lf 1044946176573243466) (lf 3277145) (lf 3277145)))) (node (node (node (lf 79791760533807327459983364) (lf 126452897726488) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7449468971) (lf 10469900316) (lf 7449468971) (lf 7449468971)) (node (lf 16040845519) (lf 1026920777712959542) (lf 16040845519) (lf 16040845519)) (node (lf 13577312604388730732592) (lf 6493929530858903093260) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1187981) (lf 100059450884107) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 9150548916650155622428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 8120885333) (lf 1008911876761583680) (lf 8120885333) (lf 8120885333)) (node (lf 17248821441) (lf 6272586621870053474326) (lf 17248821441) (lf 17248821441))) (node (node (lf 1286173) (lf 125351439925259) (lf 1286173) (lf 1286173)) (node (lf 13624713411) (lf 13422641224) (lf 13624713411) (lf 13624713411)) (node (lf 1585320401457348688) (lf 1026937270790029396) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3457325) (lf 909828290939273254) (lf 3457325) (lf 3457325))) (node (node (lf 1315106069256880132) (lf 7114014744) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 114912455598217) (lf 918828889097732140) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129454243913) (lf 675614715594063880) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309929) (lf 8560226106682844512324) (lf 3309929) (lf 3309929)))))) (node (node (node (node (node (lf 90117) (lf 3457387) (lf 1044957166320730182) (lf 90117)) (node (lf 15369347237) (lf 963875879145439256) (lf 15369347237) (lf 15369347237)) (node (lf 1044949476249731208) (lf 954857686519414828) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 66528037642313) (lf 6272586614173472079880) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 900799099506311300) (lf 136348770959384) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11879702695) (lf 7379472334386467536924) (lf 11879702695) (lf 11879702695)) (node (lf 62128917192777) (lf 954868679756480570) (lf 62128917192777) (lf 62128917192777)) (node (lf 974899) (lf 6125012663782550487052) (lf 974899) (lf 974899))) (node (node (lf 14026940553) (lf 963870385144250422) (lf 14026940553) (lf 14026940553)) (node (lf 9076653868811560468630) (lf 8486529180390187106332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 8120885321) (lf 105560633327680) (lf 8120885321) (lf 8120885321)) (node (lf 3227907) (lf 747680006213517334) (lf 3227907) (lf 3227907))) (node (node (lf 10478020865789331144716) (lf 136348770959466) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 1613893) (lf 123158993305676) (lf 1613893) (lf 1613893)) (node (lf 17248821471) (lf 116555749605460) (lf 17248821471) (lf 17248821471)) (node (lf 3326257) (lf 855775193363628070) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 1035927981061849222) (lf 1026932871938015256) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 42336231399437) (lf 1116987273641852972) (lf 42336231399437) (lf 42336231399437)) (node (lf 58830516477995) (lf 855785093397463048) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 81000833945388945089052676) (lf 12886007872) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11216124835161333678096) (lf 8486322014807327686684) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1008921229187940496) (lf 1035940071326974010) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8121147495) (lf 7231889365801174908940) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161240211) (lf 963875882702389312) (lf 14161240211) (lf 14161240211)) (node (lf 4362575931) (lf 126455380754476) (lf 4362575931) (lf 4362575931)) (node (lf 14967087307) (lf 1008916275210747976) (lf 14967087307) (lf 14967087307)) (node (lf 3244301) (lf 936831191234428950) (lf 3244301) (lf 3244301))) (node (node (lf 4228112407) (lf 11543085080) (lf 4228112407) (lf 4228112407)) (node (lf 117111747322053) (lf 14362214486) (lf 117111747322053) (lf 117111747322053)) (node (lf 107598678076773038304280644) (lf 9150612004428334268512) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3522881) (lf 936849889374634032) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 26941055131661) (lf 1117010363385823256) (lf 26941055131661) (lf 26941055131661)) (node (lf 121510062301381) (lf 900819988146356278) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315497005) (lf 909801896486158344) (lf 7315497005) (lf 7315497005))) (node (node (lf 647179) (lf 1106026) (lf 647179) (lf 647179)) (node (lf 12416606373) (lf 7896071240443822080028) (lf 12416606373) (lf 12416606373)) (node (lf 6241820741) (lf 1117015860944044090) (lf 6241820741) (lf 6241820741)) (node (lf 2039929) (lf 7453367388276404027404) (lf 2039929) (lf 2039929))) (node (node (lf 47830836387863) (lf 963886877550231636) (lf 47830836387863) (lf 47830836387863)) (node (lf 106115691372703) (lf 12885426234) (lf 106115691372703) (lf 106115691372703)) (node (lf 1843421) (lf 963882477557563468) (lf 1843421) (lf 1843421)) (node (lf 3277079) (lf 8781415875692177211418) (lf 3277079) (lf 3277079))) (node (node (lf 12953297041) (lf 864785690750451736) (lf 12953297041) (lf 12953297041)) (node (lf 98530627489893313900199942) (lf 16643981424) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1062977070777794724) (lf 101166210785318) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3375437) (lf 1044939579503476798) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1105927) (lf 105562444922904) (lf 1105927) (lf 1105927)) (node (lf 1062946280693907620) (lf 100066027552796) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 7449747535) (lf 9150539923744552026166) (lf 7449747535) (lf 7449747535)) (node (lf 131407076245678) (lf 7231790286609372577804) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695903) (lf 954857688331354156) (lf 1695903) (lf 1695903)) (node (lf 105015777091751) (lf 918820093004709916) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232641372183) (lf 7896161332227578953792) (lf 52232641372183) (lf 52232641372183)) (node (lf 2105565) (lf 828755799856988180) (lf 2105565) (lf 2105565))) (node (node (lf 1677910025) (lf 1026938369496236043) (lf 1677910025) (lf 1677910025)) (node (lf 17248559295) (lf 125357211287616) (lf 17248559295) (lf 17248559295)) (node (lf 15101321423) (lf 8412679184486756958292) (lf 15101321423) (lf 15101321423)) (node (lf 3211559) (lf 8560081973902582349860) (lf 3211559) (lf 3211559))) (node (node (lf 12013838499) (lf 963870381587218456) (lf 12013838499) (lf 12013838499)) (node (lf 5436416069) (lf 8412580083304722071596) (lf 5436416069) (lf 5436416069)) (node (lf 1108016365787996386) (lf 828743704423596040) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3408225) (lf 882809985267433534) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 155655) (lf 3244399) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 105560632983576) (lf 1368103) (lf 1368103)) (node (lf 12175202411205714526218) (lf 9150548925446248644652) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 136904835916005) (lf 738665110377365512) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1138699) (lf 85769020735499) (lf 1138699) (lf 1138699)) (node (lf 12819226795) (lf 8412490002516081475612) (lf 12819226795) (lf 12819226795)) (node (lf 114912858317001) (lf 105560230330426) (lf 114912858317001) (lf 114912858317001)) (node (lf 2023651) (lf 7231817308207136849932) (lf 2023651) (lf 2023651))) (node (node (lf 1204243) (lf 1116992772475125814) (lf 1204243) (lf 1204243)) (node (lf 16711688377) (lf 1035913683719208988) (lf 16711688377) (lf 16711688377)) (node (lf 8120967253) (lf 918844282260521032) (lf 8120967253) (lf 8120967253)) (node (lf 3449251) (lf 8560081966206000955414) (lf 3449251) (lf 3449251))) (node (node (lf 10537361557) (lf 819740897712504856) (lf 10537361557) (lf 10537361557)) (node (lf 55531042054213) (lf 13691125836) (lf 55531042054213) (lf 55531042054213)) (node (lf 1859683) (lf 9150593984532266614870) (lf 1859683) (lf 1859683)) (node (lf 3522871) (lf 999890383050162214) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1204363) (lf 3408249) (lf 1204363) (lf 1204363)) (node (lf 58827831877675) (lf 963886874261880856) (lf 58827831877675) (lf 58827831877675)) (node (lf 59928551661581) (lf 1008906378532044854) (lf 59928551661581) (lf 59928551661581)) (node (lf 13355929156955920744490) (lf 999900281473581064) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 112710479093893) (lf 13422911560) (lf 112710479093893) (lf 112710479093893)) (node (lf 864788446912544912) (lf 864776894657544220) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1745107) (lf 963886874261880890) (lf 1745107) (lf 1745107)) (node (lf 974935) (lf 8560054939110678544396) (lf 974935) (lf 974935))) (node (node (lf 10182728842672787832836) (lf 105560632983563) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362575901) (lf 12214288438) (lf 4362575901) (lf 4362575901)) (node (lf 122060556353738) (lf 9150611991234194735176) (lf 122060556353738) (lf 122060556353738)) (node (lf 3244303) (lf 8781695096670051434518) (lf 3244303) (lf 3244303))) (node (node (lf 1302679) (lf 13422362648) (lf 1302679) (lf 1302679)) (node (lf 125907571875973) (lf 15033253984) (lf 125907571875973) (lf 125907571875973)) (node (lf 107598678076773038304034852) (lf 1117015860944126048) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (node (lf 3227973) (lf 7674701315354766327856) (lf 3227973) (lf 3227973)))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 26941055082509) (lf 123152819290136) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323533) (lf 8265060179407863906358) (lf 130306155323533) (lf 130306155323533)) (node (lf 130307430383788) (lf 1071931485487415304) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 1187979) (lf 1138800) (lf 1187979) (lf 1187979)) (node (lf 12349489316) (lf 9150449837458353291292) (lf 12349489316) (lf 12349489316)) (node (lf 121510330671253) (lf 7527172407557188288576) (lf 121510330671253) (lf 121510330671253)) (node (lf 141303956185273) (lf 1044912086343794700) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 84023517546404981246148614) (lf 1026937269984591879) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105565935485086) (lf 14362001466) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305045) (lf 1008918474234003532) (lf 15101305045) (lf 15101305045)) (node (lf 3195163) (lf 1044936278955327514) (lf 3195163) (lf 3195163))) (node (node (lf 105563720745104) (lf 963864884028997656) (lf 105563720745104) (lf 105563720745104)) (node (lf 98531217821735768159698950) (lf 7896026213243641315372) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273252903) (lf 114361558278224) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211601) (lf 936856486981271620) (lf 3211601) (lf 3211601)))) (node (node (node (lf 581639) (lf 116557292929048) (lf 581639) (lf 581639)) (node (lf 1433647) (lf 112160655638556) (lf 1433647) (lf 1433647)) (node (lf 6375989319) (lf 9150548930943806783542) (lf 6375989319) (lf 6375989319)) (node (lf 62129856946281) (lf 8191020978444014092300) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1140957193) (lf 1008900883859898412) (lf 1140957193) (lf 1140957193)) (node (lf 135802102669479) (lf 8412670146501176623132) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060220809366) (lf 954868681233039424) (lf 122060220809366) (lf 122060220809366)) (node (lf 7449862207) (lf 936849887495585812) (lf 7449862207) (lf 7449862207))) (node (node (lf 85231410240267290920763402) (lf 117655261069323) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 17248559281) (lf 136352327729216) (lf 17248559281) (lf 17248559281)) (node (lf 14967038159) (lf 8412724220483030745172) (lf 14967038159) (lf 14967038159)) (node (lf 3326247) (lf 936838887815823396) (lf 3326247) (lf 3326247))) (node (node (lf 15235080355) (lf 100063074762776) (lf 15235080355) (lf 15235080355)) (node (lf 4899512329) (lf 7896107278036934131756) (lf 4899512329) (lf 4899512329)) (node (lf 1108016365787996326) (lf 7674512142180183867400) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3424613) (lf 1044939574134489150) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 286739) (lf 3375473) (lf 286739) (lf 286739)) (node (lf 10847144912193109417990) (lf 963880277192015896) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13758980291) (lf 8486529189186280128556) (lf 13758980291) (lf 13758980291)) (node (lf 1117020816129425608) (lf 6494019600652427411464) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 614411) (lf 11543863340) (lf 614411) (lf 614411)) (node (lf 16040583343) (lf 9150359765465805717532) (lf 16040583343) (lf 16040583343)) (node (lf 114912724066449) (lf 1008916274136809530) (lf 114912724066449) (lf 114912724066449)) (node (lf 1859763) (lf 7010501415318493364236) (lf 1859763) (lf 1859763))) (node (node (lf 10134659219) (lf 7114014731) (lf 10134659219) (lf 10134659219)) (node (lf 34638576115755) (lf 11543199788) (lf 34638576115755) (lf 34638576115755)) (node (lf 8120868889) (lf 954873079279550536) (lf 8120868889) (lf 8120868889)) (node (lf 3178761) (lf 999900282413105174) (lf 3178761) (lf 3178761))) (node (node (lf 14832345237) (lf 918820090991050776) (lf 14832345237) (lf 14832345237)) (node (lf 97926681115941660810297348) (lf 125358553464916) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15504023779) (lf 1035945569153761366) (lf 15504023779) (lf 15504023779)) (node (lf 3473723) (lf 855785095679164458) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1597587) (lf 3539321) (lf 1597587) (lf 1597587)) (node (lf 90068884532267569981440010) (lf 116555346771992) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912724082885) (lf 7896071254737473241142) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742821) (lf 855758700689211400) (lf 7315742821) (lf 7315742821))) (node (node (lf 7526974222789667537028) (lf 14228217940) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 105564995944592) (lf 1008892084880883740) (lf 105564995944592) (lf 105564995944592)) (node (lf 14430134467) (lf 116555749425210) (lf 14430134467) (lf 14430134467)) (node (lf 7986667575) (lf 882806691430170636) (lf 7986667575) (lf 7986667575))) (node (node (lf 117108525670547) (lf 109960491778120) (lf 117108525670547) (lf 117108525670547)) (node (lf 35738356244511) (lf 116560447045686) (lf 35738356244511) (lf 35738356244511)) (node (lf 122059885199514) (lf 109958679838792) (lf 122059885199514) (lf 122059885199514)) (node (lf 3178773) (lf 8191102050933888303130) (lf 3178773) (lf 3178773))) (node (node (lf 12819095707) (lf 15033171992) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182341) (lf 15301689444) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307766132933) (lf 125351842627684) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227975) (lf 936845484885590064) (lf 3227975) (lf 3227975)))) (node (node (node (lf 11074084997) (lf 1105931) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577771) (lf 125351842578456) (lf 130304007577771) (lf 130304007577771)) (node (lf 8707800064226900869260) (lf 918834387058524214) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129856929871) (lf 5534689831825006821388) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1695889) (lf 16644137080) (lf 1695889) (lf 1695889)) (node (lf 12349374612) (lf 8265042150715703230492) (lf 12349374612) (lf 12349374612)) (node (lf 990909030104334484) (lf 8412616123096857378880) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 136905708339384) (lf 8781559983183671934988) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 118209782210711) (lf 116555346771979) (lf 118209782210711) (lf 118209782210711)) (node (lf 1441187619047702576) (lf 868410) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 14832803997) (lf 1026932872743518284) (lf 14832803997) (lf 14832803997)) (node (lf 3375389) (lf 7453367395972985421850) (lf 3375389) (lf 3375389))) (node (node (lf 123158188507280) (lf 94565113888792) (lf 123158188507280) (lf 123158188507280)) (node (lf 57729259987013) (lf 1008900880973905964) (lf 57729259987013) (lf 57729259987013)) (node (lf 108203214782563847118798918) (lf 5682227753418909384712) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391829) (lf 127555697705030) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1122313) (lf 123154362794008) (lf 1122313) (lf 1122313)) (node (lf 7449485359) (lf 125354795368476) (lf 7449485359) (lf 7449485359)) (node (lf 16040730831) (lf 1008906379606097974) (lf 16040730831) (lf 16040730831)) (node (lf 62129454063665) (lf 6051207673089068548108) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 5435957257) (lf 94565516541963) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 9150539909450900865052) (lf 105015642742935) (lf 105015642742935)) (node (lf 1108007568553951382) (lf 963875880487796800) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014103650366) (lf 936830091722801172) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 10671595675) (lf 123152819290123) (lf 10671595675) (lf 10671595675)) (node (lf 5033730115) (lf 123158724870216) (lf 5033730115) (lf 5033730115)) (node (lf 6510338141) (lf 9150593983432754987092) (lf 6510338141) (lf 6510338141)) (node (lf 3309867) (lf 855785095410728998) (lf 3309867) (lf 3309867))) (node (node (lf 1351717) (lf 116553870163992) (lf 1351717) (lf 1351717)) (node (lf 57729796874249) (lf 900814490990870572) (lf 57729796874249) (lf 57729796874249)) (node (lf 66527500755045) (lf 828744803935240200) (lf 66527500755045) (lf 66527500755045)) (node (lf 3424615) (lf 936856480001867844) (lf 3424615) (lf 3424615))))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 127005875298467) (lf 1117002666804314136) (lf 127005875298467) (lf 127005875298467)) (node (lf 44535388921925) (lf 1035922479409578028) (lf 44535388921925) (lf 44535388921925)) (node (lf 136355080093896) (lf 792708305905909768) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 1663115) (lf 475143) (lf 1663115) (lf 1663115)) (node (lf 62126769446929) (lf 7822239228152575868956) (lf 62126769446929) (lf 62126769446929)) (node (lf 8265082710607389065360) (lf 1117002666804314170) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 958565) (lf 7453232280287582666764) (lf 958565) (lf 958565))) (node (node (lf 10403111059) (lf 918839882200645643) (lf 10403111059) (lf 10403111059)) (node (lf 11584834534455804051482) (lf 116559775957036) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 8120770585) (lf 8412679177889687191624) (lf 8120770585) (lf 8120770585)) (node (lf 3293449) (lf 7674701301061115166742) (lf 3293449) (lf 3293449))) (node (node (lf 1302559) (lf 1026906483658555416) (lf 1302559) (lf 1302559)) (node (lf 125907571876035) (lf 136353669906516) (lf 125907571876035) (lf 125907571876035)) (node (lf 15504007331) (lf 1117010363385987158) (lf 15504007331) (lf 15504007331)) (node (lf 3408193) (lf 1071957877793341482) (lf 3408193) (lf 3408193)))) (node (node (node (lf 872488965) (lf 3391869) (lf 872488965) (lf 872488965)) (node (lf 95668988559498) (lf 1026938369496236056) (lf 95668988559498) (lf 95668988559498)) (node (lf 130305886871749) (lf 7822320307239519846454) (lf 130305886871749) (lf 130305886871749)) (node (lf 7584194637) (lf 882780298453483528) (lf 7584194637) (lf 7584194637))) (node (node (lf 253969) (lf 15301927012) (lf 253969) (lf 253969)) (node (lf 1466531) (lf 1116978477548388380) (lf 1466531) (lf 1466531)) (node (lf 1744981) (lf 117655261069370) (lf 1744981) (lf 1744981)) (node (lf 16577781975) (lf 855760899712466956) (lf 16577781975) (lf 16577781975))) (node (node (lf 14295474325) (lf 112157300195339) (lf 14295474325) (lf 14295474325)) (node (lf 34638576148527) (lf 126456051843126) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510321693) (lf 954875278302806092) (lf 6510321693) (lf 6510321693)) (node (lf 3326229) (lf 765696603746287642) (lf 3326229) (lf 3326229))) (node (node (lf 14966841503) (lf 917528) (lf 14966841503) (lf 14966841503)) (node (lf 8412670170696942895236) (lf 15435956326) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1062977070778040516) (lf 1117019159479058534) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3162443) (lf 8781695110963702595632) (lf 3162443) (lf 3162443)))) (node (node (node (lf 13221601413) (lf 196619) (lf 13221601413) (lf 13221601413)) (node (lf 130304007577765) (lf 1117019159478976536) (lf 130304007577765) (lf 130304007577765)) (node (lf 1695823) (lf 8412670160794827784246) (lf 1695823) (lf 1695823)) (node (lf 7449960551) (lf 6272559594774731063308) (lf 7449960551) (lf 7449960551))) (node (node (lf 1302663) (lf 94567328596012) (lf 1302663) (lf 1302663)) (node (lf 11437512784544503578646) (lf 9150485866255372320796) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 6376054807) (lf 7896125303430559924288) (lf 6376054807) (lf 6376054807)) (node (lf 892989) (lf 7010438369321756573716) (lf 892989) (lf 892989))) (node (node (lf 963870386419851398) (lf 116557561593940) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 175926223011888) (lf 112163071557696) (lf 175926223011888) (lf 175926223011888)) (node (lf 53332690001951) (lf 112157703094348) (lf 53332690001951) (lf 53332690001951)) (node (lf 3522845) (lf 7010528450110397169700) (lf 3522845) (lf 3522845))) (node (node (lf 2885984291) (lf 864791188308672536) (lf 2885984291) (lf 2885984291)) (node (lf 44535120453641) (lf 7379562415175108132908) (lf 44535120453641) (lf 44535120453641)) (node (lf 131407277777063) (lf 630578719320277000) (lf 131407277777063) (lf 131407277777063)) (node (lf 3342681) (lf 1044949475108126800) (lf 3342681) (lf 3342681)))) (node (node (node (lf 9740205138888510980100) (lf 9329000472) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 4228243495) (lf 136349911810076) (lf 4228243495) (lf 4228243495)) (node (lf 1712209) (lf 1035927976967716918) (lf 1712209) (lf 1712209)) (node (lf 974965) (lf 828744804203675660) (lf 974965) (lf 974965))) (node (node (lf 11879456909) (lf 864791188308672523) (lf 11879456909) (lf 11879456909)) (node (lf 9076653869361651925158) (lf 8412724189696705167388) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 5839167513) (lf 9150593972437638709312) (lf 5839167513) (lf 5839167513)) (node (lf 141303889002688) (lf 6272631657866327261206) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 15944730714125) (lf 125351842578443) (lf 15944730714125) (lf 15944730714125)) (node (lf 14161584323) (lf 13422690376) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 9150611997831264501844) (lf 123710025212113) (lf 123710025212113)) (node (lf 3178801) (lf 936849888703545382) (lf 3178801) (lf 3178801))) (node (node (lf 11611185315) (lf 7516667928) (lf 11611185315) (lf 11611185315)) (node (lf 128106595131529) (lf 918828889500385324) (lf 128106595131529) (lf 128106595131529)) (node (lf 66527500755017) (lf 7674521149379438624776) (lf 66527500755017) (lf 66527500755017)) (node (lf 3342697) (lf 1044946171204288582) (lf 3342697) (lf 3342697)))))) (node (node (node (node (node (lf 155653) (lf 3506539) (lf 1071984262045827142) (lf 155653)) (node (lf 125905692565637) (lf 1008911876090232856) (lf 125905692565637) (lf 125905692565637)) (node (lf 127556839309448) (lf 9150539918246993887276) (lf 127556839309448) (lf 127556839309448)) (node (lf 13282160193960349040712) (lf 7453178234893030866952) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 900799099506311300) (lf 10469212171) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819243183) (lf 7822194192156302082076) (lf 12819243183) (lf 12819243183)) (node (lf 101553310987325458780586000) (lf 963875879145439290) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 811091) (lf 6272586616372495335436) (lf 811091) (lf 811091))) (node (node (lf 1450129) (lf 1008906381418037302) (lf 1450129) (lf 1450129)) (node (lf 12953526455) (lf 1026906484061798428) (lf 12953526455) (lf 12953526455)) (node (lf 5839069209) (lf 7822338331533634011208) (lf 5839069209) (lf 5839069209)) (node (lf 3252619) (lf 8560036930209727168534) (lf 3252619) (lf 3252619))) (node (node (lf 10478164998020038606868) (lf 136348770959472) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 42336097181763) (lf 125358016593996) (lf 42336097181763) (lf 42336097181763)) (node (lf 15101305041) (lf 1117009263874359380) (lf 15101305041) (lf 15101305041)) (node (lf 3359031) (lf 8560145025396877279270) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 1035927981531652230) (lf 1035940071326973976) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 59928820162629) (lf 900819985864540214) (lf 59928820162629) (lf 59928820162629)) (node (lf 13355938164705535475786) (lf 882806691161735176) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 81000834017446539126980612) (lf 12885426187) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 11216124835161333661712) (lf 819740901202378780) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 1728595) (lf 112157300195386) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 765688907164893196) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 1008911876090232843) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094124077) (lf 11543593004) (lf 4094124077) (lf 4094124077)) (node (lf 14967005387) (lf 9150593976835685220424) (lf 14967005387) (lf 14967005387)) (node (lf 3326221) (lf 999881586957139990) (lf 3326221) (lf 3326221))) (node (node (lf 6375596055) (lf 12214255640) (lf 6375596055) (lf 6375596055)) (node (lf 125907840344261) (lf 136353804124246) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280612) (lf 1035951066711900256) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3547567) (lf 1044936280431722544) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 33538124898341) (lf 1026943867054456856) (lf 33538124898341) (lf 33538124898341)) (node (lf 130306155323589) (lf 9150485880549023481910) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676941) (lf 936823494653034504) (lf 15906676941) (lf 15906676941))) (node (node (lf 647199) (lf 868363) (lf 647199) (lf 647199)) (node (lf 12416606357) (lf 8265006121918684200988) (lf 12416606357) (lf 12416606357)) (node (lf 5704818709) (lf 125351842578490) (lf 5704818709) (lf 5704818709)) (node (lf 1693419988264583272) (lf 909804095509413900) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47832447000599) (lf 963886874261880843) (lf 47832447000599) (lf 47832447000599)) (node (lf 864796144030826654) (lf 13422362682) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1810645) (lf 9150548943038434689100) (lf 1810645) (lf 1810645)) (node (lf 3293463) (lf 828759098794573850) (lf 3293463) (lf 3293463))) (node (node (lf 15100780689) (lf 900814488306286616) (lf 15100780689) (lf 15100780689)) (node (lf 98531217785703672605851654) (lf 819749694074175532) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892455) (lf 101166881873968) (lf 1892455) (lf 1892455)) (node (lf 3457357) (lf 1071961177267748926) (lf 3457357) (lf 3457357)))) (node (node (node (lf 73735) (lf 109960223064088) (lf 73735) (lf 73735)) (node (lf 1062946280693907596) (lf 10469457948) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 5302214727) (lf 8265105215404137693238) (lf 5302214727) (lf 5302214727)) (node (lf 16040706222) (lf 666609715362562060) (lf 16040706222) (lf 16040706222))) (node (node (lf 1695919) (lf 963864887317676076) (lf 1695919) (lf 1695919)) (node (lf 105015777091735) (lf 918820093407363100) (lf 105015777091735) (lf 105015777091735)) (node (lf 122609976631447) (lf 8265096213702441074752) (lf 122609976631447) (lf 122609976631447)) (node (lf 1941725) (lf 7010555462912068419604) (lf 1941725) (lf 1941725))) (node (node (lf 1677893641) (lf 117654858416139) (lf 1677893641) (lf 1677893641)) (node (lf 12953526449) (lf 126456722931776) (lf 12953526449) (lf 12953526449)) (node (lf 15101321375) (lf 8486466160781729382484) (lf 15101321375) (lf 15101321375)) (node (lf 3227943) (lf 855774093852000292) (lf 3227943) (lf 3227943))) (node (node (lf 15235063971) (lf 1008906378532012056) (lf 15235063971) (lf 15235063971)) (node (lf 57729796874309) (lf 864785693971841068) (lf 57729796874309) (lf 57729796874309)) (node (lf 9076870068535266394278) (lf 7010429355525432049672) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3514795) (lf 8560172060188781084734) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 10846928735012479320070) (lf 1116998268757737496) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 1008900881645305900) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 128108608659657) (lf 828753600028393480) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 106507) (lf 85771235967004) (lf 106507) (lf 106507)) (node (lf 16040452267) (lf 8486276978811053899804) (lf 16040452267) (lf 16040452267)) (node (lf 123709085573325) (lf 1116998268757737530) (lf 123709085573325) (lf 123709085573325)) (node (lf 2023635) (lf 693631313126834188) (lf 2023635) (lf 2023635))) (node (node (lf 1543675923) (lf 105557411708939) (lf 1543675923) (lf 1543675923)) (node (lf 136352328261814) (lf 85769424027676) (lf 136352328261814) (lf 136352328261814)) (node (lf 6510256153) (lf 7896161336625625464904) (lf 6510256153) (lf 6510256153)) (node (lf 3482023) (lf 855785094336987158) (lf 3482023) (lf 3482023))) (node (node (lf 10537361549) (lf 85765799510040) (lf 10537361549) (lf 10537361549)) (node (lf 55531042086981) (lf 136353133035596) (lf 55531042086981) (lf 55531042086981)) (node (lf 6913040483) (lf 1026938369899003990) (lf 6913040483) (lf 6913040483)) (node (lf 3359035) (lf 1044926379994955814) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 90067113590792198824411146) (lf 1008922871206674456) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 100344827939109294114947084) (lf 1116992771199549494) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13355938164155175485482) (lf 1044936277747367944) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 112711552835717) (lf 13691314252) (lf 112711552835717) (lf 112711552835717)) (node (lf 105564995961004) (lf 900805692213379100) (lf 105564995961004) (lf 105564995961004)) (node (lf 14295916739) (lf 1008922871206674490) (lf 14295916739) (lf 14295916739)) (node (lf 974903) (lf 7010555458514021908492) (lf 974903) (lf 974903))) (node (node (lf 83418980732527781374738436) (lf 963880280480464968) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4094009373) (lf 105565330604086) (lf 4094009373) (lf 4094009373)) (node (lf 122060556353690) (lf 1035937872572366920) (lf 122060556353690) (lf 122060556353690)) (node (lf 3260687) (lf 6272640667264605274138) (lf 3260687) (lf 3260687))) (node (node (lf 1564831) (lf 13690830872) (lf 1564831) (lf 1564831)) (node (lf 125908377247941) (lf 15033303136) (lf 125908377247941) (lf 125908377247941)) (node (lf 128108474425541) (lf 1117015860944175200) (lf 128108474425541) (lf 128108474425541)) (node (lf 3342661) (lf 8560145030894435418160) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630814725) (lf 3441023) (lf 4630814725) (lf 4630814725)) (node (lf 90673421238059478307651596) (lf 1117015860944044056) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 130305886822541) (lf 8412634131997808754742) (lf 130305886822541) (lf 130305886822541)) (node (lf 1957999) (lf 8191291192222633558024) (lf 1957999) (lf 1957999))) (node (node (lf 1187975) (lf 16643981319) (lf 1187975) (lf 1187975)) (node (lf 12349489300) (lf 7527172387765978988572) (lf 12349489300) (lf 12349489300)) (node (lf 120960574963908) (lf 7822320312737077985344) (lf 120960574963908) (lf 120960574963908)) (node (lf 140754200477928) (lf 1071933684510670860) (lf 140754200477928) (lf 140754200477928))) (node (node (lf 84023517546408279848181766) (lf 1026937269984591883) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 864796144030826654) (lf 15033172026) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15101305037) (lf 9150593979034708475980) (lf 15101305037) (lf 15101305037)) (node (lf 3244315) (lf 855768596293861402) (lf 3244315) (lf 3244315))) (node (node (lf 123155906789520) (lf 1008900880973791256) (lf 123155906789520) (lf 123155906789520)) (node (lf 1646665) (lf 8264961094718503436332) (lf 1646665) (lf 1646665)) (node (lf 56631493189671) (lf 122058139672670) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244369) (lf 1044942878038360132) (lf 3244369) (lf 3244369)))) (node (node (node (lf 1122439) (lf 116557561364504) (lf 1122439) (lf 1122439)) (node (lf 3288719403) (lf 116558702215196) (lf 3288719403) (lf 3288719403)) (node (lf 7449731143) (lf 8412724203990356328502) (lf 7449731143) (lf 7449731143)) (node (lf 62129856913489) (lf 8559955859918876213260) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 3288473613) (lf 1035922481624170540) (lf 3288473613) (lf 3288473613)) (node (lf 135802102669463) (lf 8486457122796149047324) (lf 135802102669463) (lf 135802102669463)) (node (lf 1108007568553951382) (lf 9150539929242110165056) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 210014640652382) (lf 7674701299961603538964) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 10404098780955983101962) (lf 1117010364392734806) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1153027620231119024) (lf 112163608428616) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 14967038111) (lf 8486511196778003169364) (lf 14967038111) (lf 14967038111)) (node (lf 3162411) (lf 8781695104366632828964) (lf 3162411) (lf 3162411))) (node (node (lf 12013887651) (lf 1116992771199516696) (lf 12013887651) (lf 12013887651)) (node (lf 57729259970569) (lf 8265042159511796252716) (lf 57729259970569) (lf 57729259970569)) (node (lf 1108016365720846502) (lf 8191020976244990836744) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3457381) (lf 1071961172301365310) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 548883) (lf 3408241) (lf 548883) (lf 548883)) (node (lf 88859811120685952352403462) (lf 1008916274136809496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 13893198019) (lf 1026915280154820652) (lf 13893198019) (lf 13893198019)) (node (lf 136355080093924) (lf 7674611221371986198536) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 1155211) (lf 12214919222) (lf 1155211) (lf 1155211)) (node (lf 1450033) (lf 819740897981153308) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 1026930672914726970) (lf 123709085556881) (lf 123709085556881)) (node (lf 1728691) (lf 8560027917512914272268) (lf 1728691) (lf 1728691))) (node (node (lf 10403094675) (lf 9329000506) (lf 10403094675) (lf 10403094675)) (node (lf 34638576050203) (lf 105564659515436) (lf 34638576050203) (lf 34638576050203)) (node (lf 8120967241) (lf 954873079682203720) (lf 8120967241) (lf 8120967241)) (node (lf 3211529) (lf 1044936278686892054) (lf 3211529) (lf 3211529))) (node (node (lf 14832345229) (lf 954848888546885656) (lf 14832345229) (lf 14832345229)) (node (lf 97926681115943860034904068) (lf 126458065109076) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 15369789635) (lf 1035945569556414550) (lf 15369789635) (lf 15369789635)) (node (lf 3522875) (lf 101166478835754) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (node (lf 783720904639398026) (lf 116555749425176) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 121510062301387) (lf 8265006136212335362102) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742797) (lf 7674701293364533772296) (lf 7315742797) (lf 7315742797))) (node (node (lf 7527046280383705464964) (lf 14362402902) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1466419) (lf 1026906483658801180) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 1117009263874179130) (lf 14430134419) (lf 14430134419)) (node (lf 16712130791) (lf 909828289194442764) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408787) (lf 963882476215304203) (lf 14295408787) (lf 14295408787)) (node (lf 4362592315) (lf 117659958689846) (lf 4362592315) (lf 4362592315)) (node (lf 1810525) (lf 1117002666804592712) (lf 1810525) (lf 1810525)) (node (lf 3195157) (lf 828755800259641370) (lf 3195157) (lf 3195157))) (node (node (lf 14966579355) (lf 15301640216) (lf 14966579355) (lf 14966579355)) (node (lf 8412670172896167502018) (lf 15301738596) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307766132901) (lf 1117018059967430756) (lf 130307766132901) (lf 130307766132901)) (node (lf 3260743) (lf 999895880608301104) (lf 3260743) (lf 3260743)))) (node (node (node (lf 13221568645) (lf 85770966892568) (lf 13221568645) (lf 13221568645)) (node (lf 95119232770189) (lf 1117018059967332376) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854109071898132620) (lf 9150503894947532996662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211047) (lf 5682263784414951669772) (lf 7584211047) (lf 7584211047))) (node (node (lf 1302667) (lf 819749693805658123) (lf 1302667) (lf 1302667)) (node (lf 1499191) (lf 8412616103305648078876) (lf 1499191) (lf 1499191)) (node (lf 120960574849172) (lf 900825485704495168) (lf 120960574849172) (lf 120960574849172)) (node (lf 140754200363192) (lf 8781650055176219508748) (lf 140754200363192) (lf 140754200363192))) (node (node (lf 819742003734659206) (lf 116557561544788) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 175926223028284) (lf 917562) (lf 175926223028284) (lf 175926223028284)) (node (lf 14832738461) (lf 9150611993433217990732) (lf 14832738461) (lf 14832738461)) (node (lf 3391773) (lf 999883785980395546) (lf 3391773) (lf 3391773))) (node (node (lf 123158188490896) (lf 94565516541976) (lf 123158188490896) (lf 123158188490896)) (node (lf 40136939708425) (lf 1035922479140782124) (lf 40136939708425) (lf 40136939708425)) (node (lf 108203214782563847118798886) (lf 6051162634893771505672) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3490133) (lf 130854232637510) (lf 3490133) (lf 3490133)))) (node (node (node (lf 40133852209157) (lf 123154631229464) (lf 40133852209157) (lf 40133852209157)) (node (lf 3154468903) (lf 126454307012636) (lf 3154468903) (lf 3154468903)) (node (lf 14966972619) (lf 9150593966940080570422) (lf 14966972619) (lf 14966972619)) (node (lf 13577312605488510992464) (lf 6124994649384040972300) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 5436219409) (lf 94567329038380) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322647) (lf 8265105201110486532124) (lf 135802505322647) (lf 135802505322647)) (node (lf 6510272597) (lf 963875880890449984) (lf 6510272597) (lf 6510272597)) (node (lf 17249018081) (lf 999880487445512212) (lf 17249018081) (lf 17249018081))) (node (node (lf 10537361555) (lf 1117015861950873696) (lf 10537361555) (lf 10537361555)) (node (lf 5033746499) (lf 125357748158536) (lf 5033746499) (lf 5033746499)) (node (lf 53332690051153) (lf 8486529211176512684116) (lf 53332690051153) (lf 53332690051153)) (node (lf 3375405) (lf 882806693175001126) (lf 3375405) (lf 3375405))) (node (node (lf 1315075282931302404) (lf 117653516009496) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 7047028745) (lf 8265060173910305767468) (lf 7047028745) (lf 7047028745)) (node (lf 57731273498697) (lf 7010438362724686807048) (lf 57731273498697) (lf 57731273498697)) (node (lf 3457383) (lf 999906875724578884) (lf 3457383) (lf 3457383))))) (node (node (node (node (lf 1138821) (lf 3539313) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 954875276826345496) (lf 127005875364007) (lf 127005875364007)) (node (lf 51132727140427) (lf 1035922479812231212) (lf 51132727140427) (lf 51132727140427)) (node (lf 136355080077512) (lf 7674638242969750470664) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 1155085) (lf 1105978) (lf 1155085) (lf 1155085)) (node (lf 11215908654132681342992) (lf 7896026204447548293148) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 941365585509941392) (lf 954875276826345530) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 958549) (lf 8191102043237306908684) (lf 958549) (lf 958549))) (node (node (lf 12013723795) (lf 954868683179196480) (lf 12013723795) (lf 12013723795)) (node (lf 11584834534455803985946) (lf 117659287601196) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12691792315561036808216) (lf 963880278534307912) (lf 12691792315561036808216) (lf 12691792315561036808216)) (node (lf 3326217) (lf 8191210135125922136086) (lf 3326217) (lf 3326217))) (node (node (lf 2080595991) (lf 85769020735512) (lf 2080595991) (lf 2080595991)) (node (lf 117111747289283) (lf 123159664394326) (lf 117111747289283) (lf 117111747289283)) (node (lf 1035953273856082082) (lf 1117010363386036310) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440961) (lf 7453340383171314171946) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1409359877) (lf 3416479) (lf 1409359877) (lf 1409359877)) (node (lf 1417261) (lf 1035945568885194776) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 7896107283534492270646) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194605) (lf 7674728314962298044424) (lf 7584194605) (lf 7584194605))) (node (node (lf 647185) (lf 15436144742) (lf 647185) (lf 647185)) (node (lf 1466515) (lf 7379562406379015110684) (lf 1466515) (lf 1466515)) (node (lf 6241820755) (lf 1117010363385823290) (lf 6241820755) (lf 6241820755)) (node (lf 16577781943) (lf 7453340366678639755276) (lf 16577781943) (lf 16577781943))) (node (node (lf 14295408773) (lf 112159515033676) (lf 14295408773) (lf 14295408773)) (node (lf 4228341815) (lf 12214681654) (lf 4228341815) (lf 4228341815)) (node (lf 6241820749) (lf 954875278705459276) (lf 6241820749) (lf 6241820749)) (node (lf 3162391) (lf 7453250302382673575962) (lf 3162391) (lf 3162391))) (node (node (lf 12953313437) (lf 16643981336) (lf 12953313437) (lf 12953313437)) (node (lf 8412670172895966150788) (lf 136354877866086) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1062977070778040484) (lf 136347495825514) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3195211) (lf 104465953243198) (lf 3195211) (lf 3195211)))) (node (node (node (lf 11074183301) (lf 1138712) (lf 11074183301) (lf 11074183301)) (node (lf 130304007577741) (lf 7517061144) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 8486457137089800208438) (lf 5436465227) (lf 5436465227)) (node (lf 110620845065368920025317422) (lf 6493920523659648335884) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1433735) (lf 864785690750451723) (lf 1433735) (lf 1433735)) (node (lf 105015777091763) (lf 7822338307344378200092) (lf 105015777091763) (lf 105015777091763)) (node (lf 5839052823) (lf 8265060184905422045248) (lf 5839052823) (lf 5839052823)) (node (lf 761917) (lf 6272586620770541846548) (lf 761917) (lf 761917))) (node (node (lf 7896026205551422750854) (lf 1117009264881107028) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 106115691389105) (lf 116561118134336) (lf 106115691389105) (lf 106115691389105)) (node (lf 6510338079) (lf 1117004865827848268) (lf 6510338079) (lf 6510338079)) (node (lf 3195173) (lf 765702101304426532) (lf 3195173) (lf 3195173))) (node (node (lf 2886000675) (lf 900819985864507416) (lf 2886000675) (lf 2886000675)) (node (lf 7047028807) (lf 7822284272944942678060) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 7453115184498247565320) (lf 135805324288167) (lf 135805324288167)) (node (lf 3162463) (lf 1071971072872398928) (lf 3162463) (lf 3162463)))) (node (node (node (lf 9740205143286557491204) (lf 9060614168) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 7449468967) (lf 6715389547731715719196) (lf 7449468967) (lf 7449468967)) (node (lf 53331750395977) (lf 1035927977370370102) (lf 53331750395977) (lf 53331750395977)) (node (lf 958563) (lf 7231799293808627335180) (lf 958563) (lf 958563))) (node (node (lf 14026940557) (lf 954863185621057590) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925142) (lf 1008892085552283676) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510272585) (lf 1026926275271098432) (lf 6510272585) (lf 6510272585)) (node (lf 3162371) (lf 6493992586751244533782) (lf 3162371) (lf 3162371))) (node (node (lf 51129237069845) (lf 126453166194790) (lf 51129237069845) (lf 51129237069845)) (node (lf 15235326147) (lf 136352864600136) (lf 15235326147) (lf 15235326147)) (node (lf 15101321437) (lf 1035944469642133588) (lf 15101321437) (lf 15101321437)) (node (lf 3211569) (lf 999900283486847014) (lf 3211569) (lf 3211569))) (node (node (lf 125905692565667) (lf 136347495383064) (lf 125905692565667) (lf 125905692565667)) (node (lf 128107132035209) (lf 9150503889449974857772) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642341) (lf 8191029983444245594120) (lf 66528037642341) (lf 66528037642341)) (node (lf 3359083) (lf 999913472794427462) (lf 3359083) (lf 3359083)))))) (node (node (node (node (node (lf 286725) (lf 3539307) (lf 8560289163674697580624) (lf 286725)) (node (lf 15369281669) (lf 1026926274868150296) (lf 15369281669) (lf 15369281669)) (node (lf 127557309112456) (lf 8265105209906579554348) (lf 127557309112456) (lf 127557309112456)) (node (lf 13282196222757368004680) (lf 6272631650169745866760) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 109960827576454) (lf 85765799510027) (lf 109960827576454) (lf 109960827576454)) (node (lf 16040468655) (lf 7895981168451274506268) (lf 16040468655) (lf 16040468655)) (node (lf 101553901283135817486237712) (lf 1008911876090232890) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 811059) (lf 828747003226963980) (lf 811059) (lf 811059))) (node (node (lf 1712273) (lf 100064887128118) (lf 1712273) (lf 1712273)) (node (lf 16711622839) (lf 1026906484464451612) (lf 16711622839) (lf 16711622839)) (node (lf 8120885273) (lf 7896125307828606435400) (lf 8120885273) (lf 8120885273)) (node (lf 3318163) (lf 6494019608349008805910) (lf 3318163) (lf 3318163))) (node (node (lf 10478164998020038606860) (lf 10469212184) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 46734412161093) (lf 126457528238156) (lf 46734412161093) (lf 46734412161093)) (node (lf 17248821457) (lf 1117009263874408532) (lf 17248821457) (lf 17248821457)) (node (lf 3408183) (lf 8781505954281794551846) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 112157300195352) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 44535388872717) (lf 954863182198292534) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355938164705535475754) (lf 101164197134344) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 112711552868493) (lf 12886040640) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783085) (lf 819740901605031964) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839167571) (lf 112157702848570) (lf 5839167571) (lf 5839167571)) (node (lf 8121147447) (lf 7453250294686092181516) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 1026926274868150283) (lf 1220629) (lf 1220629)) (node (lf 4094124061) (lf 11543642156) (lf 4094124061) (lf 4094124061)) (node (lf 14966939803) (lf 8486529204579442917448) (lf 14966939803) (lf 14966939803)) (node (lf 3162383) (lf 1044917583901933590) (lf 3162383) (lf 3162383))) (node (node (lf 6375858207) (lf 475160) (lf 6375858207) (lf 6375858207)) (node (lf 125908377215173) (lf 125359358771296) (lf 125908377215173) (lf 125908377215173)) (node (lf 107598678058756990325784612) (lf 1035951067114553440) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3178821) (lf 7231979457584931782704) (lf 3178821) (lf 3178821)))) (node (node (node (lf 4630618117) (lf 3359103) (lf 4630618117) (lf 4630618117)) (node (lf 24741897609229) (lf 1035951066443415576) (lf 24741897609229) (lf 24741897609229)) (node (lf 114912724033677) (lf 7822338321638029361206) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676909) (lf 999873890375745544) (lf 15906676909) (lf 15906676909))) (node (node (lf 647215) (lf 1138794) (lf 647215) (lf 647215)) (node (lf 12013838485) (lf 8412580074508629049372) (lf 12013838485) (lf 12013838485)) (node (lf 102762974726246480931749908) (lf 126450951569466) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 141303956299961) (lf 936825693676290060) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 84022336846697872777953286) (lf 1008922873824018516) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 105565935550638) (lf 13690830906) (lf 105565935550638) (lf 105565935550638)) (node (lf 1810637) (lf 8412724216084984234060) (lf 1810637) (lf 1810637)) (node (lf 3326231) (lf 909828290133966874) (lf 3326231) (lf 3326231))) (node (node (lf 15101075613) (lf 918828887084204056) (lf 15101075613) (lf 15101075613)) (node (lf 98531217821732469624815622) (lf 7084369473998944649260) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 61029942616135) (lf 855780694075883568) (lf 61029942616135) (lf 61029942616135)) (node (lf 3490125) (lf 107764488126532) (lf 3490125) (lf 3490125)))) (node (node (node (lf 188423) (lf 109955994812427) (lf 188423) (lf 188423)) (node (lf 1062944631225090188) (lf 105563585773596) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 6375989323) (lf 8412679167994082541622) (lf 6375989323) (lf 6375989323)) (node (lf 131407076245678) (lf 7453151215494289850380) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 7600842271574581133446) (lf 963864887586111532) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 135802505339063) (lf 9150503880653881835548) (lf 135802505339063) (lf 135802505339063)) (node (lf 135804653068439) (lf 8412670166292385923136) (lf 135804653068439) (lf 135804653068439)) (node (lf 17181802716) (lf 8560081965106489327636) (lf 17181802716) (lf 17181802716))) (node (node (lf 1269787) (lf 117657073172566) (lf 1269787) (lf 1269787)) (node (lf 141300197695665) (lf 12885770304) (lf 141300197695665) (lf 141300197695665)) (node (lf 123710025162959) (lf 963886875604074580) (lf 123710025162959) (lf 123710025162959)) (node (lf 3260711) (lf 8560145024297365651492) (lf 3260711) (lf 3260711))) (node (node (lf 11476983971) (lf 1026920777309929496) (lf 11476983971) (lf 11476983971)) (node (lf 44535120437257) (lf 9150449846254446313516) (lf 44535120437257) (lf 44535120437257)) (node (lf 1071984270166999206) (lf 7231790284410349322248) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3375461) (lf 8781532989073698357310) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 10847144907794593103878) (lf 918844280247222296) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12175328513094792527882) (lf 1008900882047959084) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 136904835915977) (lf 747672309632122888) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 221195) (lf 85771236016156) (lf 221195) (lf 221195)) (node (lf 12819226791) (lf 774704904928591900) (lf 12819226791) (lf 12819226791)) (node (lf 123709085573321) (lf 954873077803057210) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 7453178237092054122508) (lf 2023603) (lf 2023603))) (node (node (lf 1812111379) (lf 112155286781963) (lf 1812111379) (lf 1812111379)) (node (lf 34638710399019) (lf 1116978477548830748) (lf 34638710399019) (lf 34638710399019)) (node (lf 8120868937) (lf 8265096218100487585864) (lf 8120868937) (lf 8120868937)) (node (lf 3547567) (lf 101165136658454) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 864776894657298456) (lf 86322065875085) (lf 86322065875085)) (node (lf 97926090784102505085681668) (lf 117661971955796) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7181475939) (lf 1026938370301657174) (lf 7181475939) (lf 7181475939)) (node (lf 3391803) (lf 7010555475006696325162) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 90068884478223274941366282) (lf 1026937269984591896) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 100344827939107644646129676) (lf 7379562420672666271798) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1941613) (lf 1071957875511640072) (lf 1941613) (lf 1941613))) (node (node (lf 112711552966797) (lf 14228185172) (lf 112711552966797) (lf 112711552966797)) (node (lf 97318457409680) (lf 954848888547131420) (lf 97318457409680) (lf 97318457409680)) (node (lf 14295916691) (lf 1026937269984591930) (lf 14295916691) (lf 14295916691)) (node (lf 7986798679) (lf 7453277316283856453644) (lf 7986798679) (lf 7986798679))) (node (node (lf 10182981044251920580612) (lf 1008916276754251848) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 109963377180726) (lf 1564735) (lf 1564735)) (node (lf 122060556288154) (lf 1035937872975020104) (lf 122060556288154) (lf 122060556288154)) (node (lf 3293455) (lf 828753601236353050) (lf 3293455) (lf 3293455))) (node (node (lf 1826975) (lf 14227767320) (lf 1826975) (lf 1826975)) (node (lf 117111747289221) (lf 136354475212896) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474425509) (lf 1035953266137808996) (lf 128108474425509) (lf 128108474425509)) (node (lf 3162439) (lf 8781505959779352690736) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9463472261) (lf 3473791) (lf 9463472261) (lf 9463472261)) (node (lf 90673421238057828838834188) (lf 1035953265466703896) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707854109071898132676) (lf 8486421108292781178934) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 62129856929895) (lf 8560226073697495678984) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302673) (lf 16644104312) (lf 1302673) (lf 1302673)) (node (lf 101167016476820) (lf 7822320292945868685340) (lf 101167016476820) (lf 101167016476820)) (node (lf 120960574963860) (lf 7896107289032050409536) (lf 120960574963860) (lf 120960574963860)) (node (lf 1153058410315186360) (lf 7674755338759085572108) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 84023517546408279781031942) (lf 1035944469373550599) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 105015575691422) (lf 15301640250) (lf 105015575691422) (lf 105015575691422)) (node (lf 15101304989) (lf 8486529206778466173004) (lf 15101304989) (lf 15101304989)) (node (lf 3277083) (lf 7453340374375221149722) (lf 3277083) (lf 3277083))) (node (node (lf 123158188507292) (lf 1026915279751708696) (lf 123158188507292) (lf 123158188507292)) (node (lf 44535120453701) (lf 864785690750566444) (lf 44535120453701) (lf 44535120453701)) (node (lf 61029808136231) (lf 1071961172771455038) (lf 61029808136231) (lf 61029808136231)) (node (lf 3342673) (lf 114361557975110) (lf 3342673) (lf 3342673)))) (node (node (node (lf 1237127) (lf 117656804573208) (lf 1237127) (lf 1237127)) (node (lf 3288719399) (lf 117658213859356) (lf 3288719399) (lf 3288719399)) (node (lf 14027448523) (lf 8486511180285328752694) (lf 14027448523) (lf 14027448523)) (node (lf 62129856913457) (lf 8781316788803793485836) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5435957261) (lf 94565113888779) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841239) (lf 954848890023739420) (lf 105015642841239) (lf 105015642841239)) (node (lf 135254360342678) (lf 8265105220901695832128) (lf 135254360342678) (lf 135254360342678)) (node (lf 210014640652350) (lf 8781505944386189901844) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 10404224882845061103626) (lf 123152416636939) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1597507) (lf 116561655005256) (lf 1597507) (lf 1597507)) (node (lf 1008928926440472734) (lf 1008922871877861460) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3195179) (lf 828755801064947750) (lf 3195179) (lf 3195179))) (node (node (lf 15235113123) (lf 105557411708952) (lf 15235113123) (lf 15235113123)) (node (lf 7047094345) (lf 8412616112101741101100) (lf 7047094345) (lf 7047094345)) (node (lf 1908841) (lf 8781316786604770230280) (lf 1908841) (lf 1908841)) (node (lf 3506533) (lf 8560226103384309628990) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 548899) (lf 3441009) (lf 548899) (lf 548899)) (node (lf 100617059360931) (lf 1026930672914726936) (lf 100617059360931) (lf 100617059360931)) (node (lf 927853687049044106) (lf 1026915280557473836) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108541542600) (lf 7010555456314998652936) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1269899) (lf 12214255627) (lf 1269899) (lf 1269899)) (node (lf 62126769446959) (lf 7379517370382741323804) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085524113) (lf 109958276907066) (lf 123709085524113) (lf 123709085524113)) (node (lf 135255098540210) (lf 828753600296828940) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 12013707411) (lf 7516667915) (lf 12013707411) (lf 12013707411)) (node (lf 32439015923739) (lf 109962706092076) (lf 32439015923739) (lf 32439015923739)) (node (lf 6510157849) (lf 9150539933640156676168) (lf 6510157849) (lf 6510157849)) (node (lf 3227913) (lf 1071957876451164182) (lf 3227913) (lf 3227913))) (node (node (lf 121506572181645) (lf 963856087935844376) (lf 121506572181645) (lf 121506572181645)) (node (lf 112713432342723) (lf 14227947604) (lf 112713432342723) (lf 112713432342723)) (node (lf 15369789603) (lf 9150621006130030886998) (lf 15369789603) (lf 15369789603)) (node (lf 3350935) (lf 936849888971980842) (lf 3350935) (lf 3350935)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 95669055742090) (lf 1117009263874179096) (lf 95669055742090) (lf 95669055742090)) (node (lf 130306155323595) (lf 9150449851752004452406) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742765) (lf 8560145008904202862600) (lf 7315742765) (lf 7315742765))) (node (node (lf 7527046286980775231620) (lf 14362435670) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3959873587) (lf 1035913683047759900) (lf 3959873587) (lf 3959873587)) (node (lf 1728707) (lf 1008923970718318650) (lf 1728707) (lf 1728707)) (node (lf 16712130775) (lf 936849886958714892) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537312389) (lf 1008918473160097803) (lf 10537312389) (lf 10537312389)) (node (lf 4362592311) (lf 123157516910646) (lf 4362592311) (lf 4362592311)) (node (lf 6510321749) (lf 1117002666804641864) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 7010528444612839030810) (lf 3227925) (lf 3227925))) (node (node (lf 12819095703) (lf 15435874328) (lf 12819095703) (lf 12819095703)) (node (lf 7822338331541218279556) (lf 136354743648356) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 128108474179749) (lf 126451354255462) (lf 128108474179749) (lf 128108474179749)) (node (lf 3293511) (lf 8191291214212866113584) (lf 3293511) (lf 3293511)))) (node (node (node (lf 10000375941) (lf 85771235328024) (lf 10000375941) (lf 10000375941)) (node (lf 130303739125901) (lf 126450951569432) (lf 130303739125901) (lf 130303739125901)) (node (lf 8707854107422429315212) (lf 7896161326730020814902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584211023) (lf 6051198665889813790732) (lf 7584211023) (lf 7584211023))) (node (node (lf 1433739) (lf 94561892663303) (lf 1433739) (lf 1433739)) (node (lf 34638307581975) (lf 900805694495195164) (lf 34638307581975) (lf 34638307581975)) (node (lf 1761367) (lf 9150485886046581620800) (lf 1761367) (lf 1761367)) (node (lf 958557) (lf 6493929535256949604372) (lf 958557) (lf 958557))) (node (node (lf 963857191810515078) (lf 116557293158484) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1441187619047702576) (lf 16643981370) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 1826911) (lf 1035940071595622476) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 8781650062872800903194) (lf 3473693) (lf 3473693))) (node (node (lf 1335331) (lf 1116987273641295896) (lf 1335331) (lf 1335331)) (node (lf 5436416071) (lf 94565114003500) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777123) (lf 6272523563778688778248) (lf 131407277777123) (lf 131407277777123)) (node (lf 3178841) (lf 936859785516154954) (lf 3178841) (lf 3178841)))) (node (node (node (lf 9739988966106397196292) (lf 125353386082328) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 4228243499) (lf 10469851164) (lf 4228243499) (lf 4228243499)) (node (lf 16040714443) (lf 8486529194683838267446) (lf 16040714443) (lf 16040714443)) (node (lf 13577312605488510992432) (lf 6272568601973985820684) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 9731940489) (lf 9731940489)) (node (lf 135801968320663) (lf 963856089278496796) (lf 135801968320663) (lf 135801968320663)) (node (lf 5839167561) (lf 9150548936441364922432) (lf 5839167561) (lf 5839167561)) (node (lf 17249018049) (lf 7674755343157132083220) (lf 17249018049) (lf 17249018049))) (node (node (lf 711654513434574986) (lf 1117015862219309152) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 6644359235) (lf 126457259802696) (lf 6644359235) (lf 6644359235)) (node (lf 6510338129) (lf 1026937270387376212) (lf 6510338129) (lf 6510338129)) (node (lf 3391789) (lf 101166210400294) (lf 3391789) (lf 3391789))) (node (node (lf 10773348923200854310916) (lf 125351036928024) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 128107132035269) (lf 8412634126500250615852) (lf 128107132035269) (lf 128107132035269)) (node (lf 66528037642343) (lf 7231799291609604079624) (lf 66528037642343) (lf 66528037642343)) (node (lf 3228009) (lf 1044942872669372484) (lf 3228009) (lf 3228009))))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 819750800901554310) (lf 963882476215304216) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388921869) (lf 94565517049900) (lf 44535388921869) (lf 44535388921869)) (node (lf 59930564976683) (lf 8191147077034557440008) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 42334217805837) (lf 475147) (lf 42334217805837) (lf 42334217805837)) (node (lf 11216124826914795126800) (lf 8264961085922410414108) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1008921229322190992) (lf 1008918473160097850) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2023543) (lf 828755799320117260) (lf 2023543) (lf 2023543))) (node (node (lf 14161207443) (lf 963875882433953856) (lf 14161207443) (lf 14161207443)) (node (lf 11584825526706189451290) (lf 123156845821996) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 12691900401952093700120) (lf 963880278936961096) (lf 12691900401952093700120) (lf 12691900401952093700120)) (node (lf 3178765) (lf 8781505945485701529622) (lf 3178765) (lf 3178765))) (node (node (lf 4228112411) (lf 85769423388696) (lf 4228112411) (lf 4228112411)) (node (lf 125907840311491) (lf 125358687682646) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 1026943867457142880) (lf 1876069) (lf 1876069)) (node (lf 3473729) (lf 8781505956480817807402) (lf 3473729) (lf 3473729)))) (node (node (node (lf 2483101701) (lf 3441021) (lf 2483101701) (lf 2483101701)) (node (lf 26941055131685) (lf 117654858416152) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793849485) (lf 8265042165009354391606) (lf 121509793849485) (lf 121509793849485)) (node (lf 7315693645) (lf 8191237149027105013768) (lf 7315693645) (lf 7315693645))) (node (node (lf 253963) (lf 15435874315) (lf 253963) (lf 253963)) (node (lf 12282388643) (lf 7527136358968959959068) (lf 12282388643) (lf 12282388643)) (node (lf 5704933445) (lf 1026943867054456890) (lf 5704933445) (lf 5704933445)) (node (lf 16577650871) (lf 8560145011103226118156) (lf 16577650871) (lf 16577650871))) (node (node (lf 954848892909928580) (lf 112159246647372) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 4228341791) (lf 12214730806) (lf 4228341791) (lf 4228341791)) (node (lf 6241820701) (lf 9150539935839179931724) (lf 6241820701) (lf 6241820701)) (node (lf 3211543) (lf 7674611231267590848538) (lf 3211543) (lf 3211543))) (node (node (lf 15100797085) (lf 819749693805658136) (lf 15100797085) (lf 15100797085)) (node (lf 8412670172896167501956) (lf 917610) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1044961022799544484) (lf 666609718516678668) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3244363) (lf 936853188446388286) (lf 3244363) (lf 3244363)))) (node (node (node (lf 13221666949) (lf 94567060045848) (lf 13221666949) (lf 13221666949)) (node (lf 130303739076749) (lf 136347495825432) (lf 130303739076749) (lf 130303739076749)) (node (lf 5436465223) (lf 954863183674900534) (lf 5436465223) (lf 5436465223)) (node (lf 16040902862) (lf 828743704692031500) (lf 16040902862) (lf 16040902862))) (node (node (lf 1695879) (lf 954857688062918700) (lf 1695879) (lf 1695879)) (node (lf 101717107957927) (lf 8265060165114212745244) (lf 101717107957927) (lf 101717107957927)) (node (lf 52232641470535) (lf 8412634137495366893632) (lf 52232641470535) (lf 52232641470535)) (node (lf 1711431637323710524) (lf 7453178241490100633620) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 13745439023113) (lf 1117009265149542484) (lf 13745439023113) (lf 13745439023113)) (node (lf 12953575609) (lf 117660629778496) (lf 12953575609) (lf 12953575609)) (node (lf 12913153249393488019486) (lf 1117004865827897420) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3227941) (lf 8560054952304818077732) (lf 3227941) (lf 3227941))) (node (node (lf 11208532131) (lf 918834384642424856) (lf 11208532131) (lf 11208532131)) (node (lf 4899528713) (lf 7896071249239915102252) (lf 4899528713) (lf 4899528713)) (node (lf 131407143526567) (lf 7674476113383164837896) (lf 131407143526567) (lf 131407143526567)) (node (lf 3211615) (lf 1071978769453793374) (lf 3211615) (lf 3211615)))) (node (node (node (lf 9740205143287027277830) (lf 7516389387) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7449600047) (lf 774704901707366428) (lf 7449600047) (lf 7449600047)) (node (lf 62127843418185) (lf 9150620988537844842550) (lf 62127843418185) (lf 62127843418185)) (node (lf 958515) (lf 675616914617319436) (lf 958515) (lf 958515))) (node (node (lf 1187977) (lf 954863185889493046) (lf 1187977) (lf 1187977)) (node (lf 9076626847213796245654) (lf 1008892085954936860) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8120967255) (lf 1026926275673751616) (lf 8120967255) (lf 8120967255)) (node (lf 3187075) (lf 738672806958759958) (lf 3187075) (lf 3187075))) (node (node (lf 33537050976269) (lf 7517061131) (lf 33537050976269) (lf 33537050976269)) (node (lf 14161633475) (lf 116561923440716) (lf 14161633475) (lf 14161633475)) (node (lf 141302345490641) (lf 1035944470044786772) (lf 141302345490641) (lf 141302345490641)) (node (lf 3244337) (lf 1044936279760633894) (lf 3244337) (lf 3244337))) (node (node (lf 15369281699) (lf 900825483422728216) (lf 15369281699) (lf 15369281699)) (node (lf 127557309112516) (lf 7896161321232462676012) (lf 127557309112516) (lf 127557309112516)) (node (lf 62129454227529) (lf 8559964864919107715080) (lf 62129454227529) (lf 62129454227529)) (node (lf 3391851) (lf 1044949469739221062) (lf 3391851) (lf 3391851)))))))
set_option maxRecDepth 524288 in
private def p33803 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45d60cf808f22e945ee23c91768fff1ffc41e917990961bb28bbc2910cc91da616b8768a2eb04448b9c2d7220d45c606982b0a2df0b541a7516d807602928abc0f108ca455a8b4c45d00ca0dd48b4516b80ca45a61ed83c4a2bf457c06451678f92121a8b2c4770cc9458e07c80e6a2c30a34332515f8e561c5c03d47318e6203228aec0cf01c20aba8adc621081d456638b87cca2af0f84382c0650e09455639380c8a17342e41074821907a20843445153866a2caa614c3371851439603290e4a2a3038c070866480ff019403f50e5807e01da852c0e101b64292864c5db0cd11da603290e50fc21da41068013000e4322872c0650e361d1487250d9a1b2084a8a7c0cf01c20ac28a6c33d1219433e11e82aa8e03006406490cf0e01452e08982cc8ee71f843b9514183c245028a4c0e509411eae41387aa8f731e5c3dc47098e1203228a3c7290191434618a80c921a205aa817c0c9090a40bc39351458e6a04aa891c0992245450e07d82aaa28302641288238a1af077c86b513f80ca03ac0508079227b1c5c391513b8222051a116c31504594476038911ca2730a141a55137812208b284bc699212d44d6191833506a544ce140823aa263212c3c7c83d0f1d44be0368051202d44b608282b0a2571f3c3cb8724a2530a0c15850fb812a03ec12c90faa24f20b43ce512583e60b42891c1e7051208ea890c283043d447e36286df105620f441d511d8506429284bc6a10d891e3688a878d1092425a416c82f10591cbe39780c8a237049c16647d3907a1f4a88cc6ab0ab21bc288bc1b3069d445615b833d063542b607c90aca22711cc33247358e6a20dc38a511188f21992887c47301cd44361498664a17701bc0db90baa21703fc0e5476d906a1db2884c1dd0b9e08523b2c8270ec91c5e4138716a04701a4811408181ee0202883c067019243740a7510590921e323bec0e3069d1dbe3b7877d053d440e0288082a04700f403b4721906e1c823bdc77b053d207e34486df2046207a880c8470de143fe34c9095108f1b7c8118846a1fb40543f350c38d12430c3f350fb80b202c2877c09100d20774877822f21f31d8c86dc8370edd436686d87648ec301a487747098e4e20d438f47078f72032438487308dff1d843b486ff0e0e1c4c3db90d8a1ef1cac064470581921c9c39586ff0e0a1c4c3d990d9a1b201ea87ac37101920f1439590f3904e1eca878c7690fc21eda877c1dd041d43b60c881caa1d70dd427183caa1d3296432d8a5ca1cf08ac5aa50e580ee00140a3503f80a640fa150c2a101911df641b877ca1c7014404050e1813611bc0734741904e1d0286fc651137543763a090db904e1caa150c72f05421e063838780a1b300241e250ad812a0644856473d906a1cf2857c077019242bc38950d7851e01c4171821e8e9f20343a750d5833a051a869c8350ec11d2e41b874a8f5f20d43d750d18e96433e41b8728a19b06b414283610695432e08981548e871d0c4068766a193051c03b90c78e7a20d438950c5906e1cd2861c849103d42de04c90b6a1831c1c3b450bf909642f641e87fea1770b940aa50b98ed20324383872ea16f0a2c11b50b586be0d1a859c1dd041942c614e877b81921dec857c8350e4d42b602b80b0a15706b41a750a9819e03441a750a780e20a3c852c1df043d428e038828f03be0882850c84f103319dc386c70d103140ae02a902aa02f03fc04043498d42405a1a3c34901c20d1a84fc0e3069542761d1878b8aa21332387c70f0f15426e0f481eb0d2d426630786cca12f1e641aa471190521c4442390958d421bc23f1c2b9059915e636f85790fc620ea849c6b9060e1b42848c6b90dee0c24368508fa0aa00da846c7990e22211c844508b83c20164104508589524212844c6ad0de1421e2548553210b04ec26747858f3221243c247e3907a1f8a841c5470dcd42060a282da9047208c344507f82421a5a83ec05d04111c2e385878905b541ee01880330b3941e614d835aa0ef0a2411a50758dea1b32839c6ed0cea128e42388491025126624c80d3094541c62dd86e5099941be00f8033076d41b61458234a0d701b40808080a0d31bd436a5067a0c6393c1ee8e44a0cb034c07181cca0c70fbc1eb8e48810701b407f808280030024002800108be0f5c26e83c3029241863da905f901a1d0a82ec0d901be00da82dc63920b31a6c2d590578dbe1fac417883ea0ab078c0f28696a0a703fc0d581caa0a311e4073504f8d161a44276504d8dee1b52825c6b50da5412607f81ab0399411e07f904580da02023eec8350fb9410e089813ea083153422c41d5819a036c0e841cf83aa033c0e7503f80da0ff4042503d8c921b9a81dc581207311c42505037856203840e850358c3a185c35a8696a06701b41fd8084a06304141b282b0a05f20d43e4502d850e199a278c4f10d1a13aa2c3c5870b0a1b9a2bdc57f0af61b9a2bec1af0396073437c857d0dcd40ae036810307f2020a814c6df06a620ec41e879aa04f081c0ff8036a04b15543735023909220e2810c28d046d407e34c86c50b4a407641587e9907a1fa280dc649203315343734497891e125c07350178d8a1bbc41490159092211a809c6910d1a17a42f18291043d404625684af006d403e31b8bbea01b18f414c8678a0170adc1988323063140260f38289044d) (ReplayFast.packedGroup 6 0xb5c0a352518b6e0ef42a284cea49f12c42a185610a55493608a81a92497062c0bb524984120aec166524782ee048c295476f847e076c3b75245835a074a921c1bb0add490608482aea47f00fc03d523d8b3a1a5a91dc095033111262a986e684bb42b40c8805704ba112291cc7b907854346048827721a1112622485872466073a91bc587039d48d689f83b6a4630654918923386d61b9a918c58705620acc07280af093d48be25484cca3a709748e9436786ce1b9a916c285020a0d84155522b85720b2a914c1090561489e0828361056148962c081d2a44700ec1f38427244301e490fd13d014548760dc8154a437007c82251a980de46a23b8c7710e8244ea90cc0e10395485e20c80a2a42b0a14896521384f243da908c1050939483e2c3849aa41b16040e8520b8aa21b9a904c315033e05aa903c2850561467e14281bb233d41460dd9050a40b04fc08b82caa40712a484e520186e20f0a8ffc4d702ad47360db806f239947f689f83baa3f714f436f51f988f2476a8fbc2d504250bd617a82ef0d2d41461499050a3eb16bc34b47fb8ff604aa8f9c10f025547c621380a2a3df0fec04151ed8aa2133a8f5c103208907d60fa8722a3d30b0c34b50eb81f243aa8f3c0d1019e0d2a12fc25f0dcd112607e8197089202ca8f2d1051071478e01a83b8a3c3415410447fb8e7a1cca303c20f0ec61dac3d487b90ff60e4c1e384f90c0d477e271814ea2cf1f948b351dd898a04b28edc2930ccd476638b807aa3af45d40aa51d586e20f128e4c0b3239207428e9c44b016947463d186dea38f06b40e5476f84da1dbc117519b8c7220228c5c7c9090945f682b85a8a2eb0474166516d8b6e0eea8b5c71700fd456e08381cca2af1b7c8aac7a306a944fe1be837b0d2d1d7e0d087e483eb1d7c0fa510980a24112878c107093543be1808156a1d712848e4849ca1c7015c0c891c686031afc17d42f985f21a3c18050d9a1e20f1285cc08d2335419e03490b8a0c701a486c50378126455a383c4650e0d1bfe03586fe845b0244116484981e645f2422c09322b5210e049918a908309ec8ba483d80d6442241dc46721d520de046913e906b17bc833482f820a40da413c45f22d5208e046916c903709d4877481187e2418a03dc06500f501de032807680fb019403e407980ca01e22d3c69b0b4d16a634d85a882d7023c0b5420d80d20832052c08d014908be048822e82db023c0b6416f811e05ba1e3c06b078d0f1603583c481430234050440d812610321e1c06b07850f2e03583ca879301ac1e4421180d2084210ac0690429083e034820e842701a4109414f80ce053a0a4c0670291052e033814a829b019c0a6414780ce051a205c0930815028e04680a2898f1a742634233812208ca207c093081d1b1634c86c48463024411845ab8d3616aa2d1c69b0b45169634d85a4901f01bc871480d905e208a3f9c82f0fe51e2641787888fd720bc3f54809907a20ea3bbc83d0eed1d5641e87548033209c00c47f7904e1fda3afc8270ebd1cde41387368fcb20d48aa46fd906a1bf23ddc83510111e9641a87ba8f471e943d147958f4a1e523adc7a50eb51f563f287d48f8f1f943e347598fca1d62401c81b10051fd640d87f48f8b206c3e247ed90361fb23fec8490ff91fc642487f08f2f1e5c40847fb8f2e1fea3edc7970fb51f3e3cb87ce8f5b1e5c3d647e18fc2203a3fcc7e10ff11f6640687d88f5320dc3d4475d906e1d7236fc8450dbd20fe42186de907720ec36f483990721b7a412c8410dbd1c0e41f86de8d13209434440198e06006237ec6fd003142ce03490b2a1ab044403390d4a24301c489051cf8d6e1b4283bc09920ed41b604c906ca077041c81d40b7812a02da05ac0950169087e038821e882f026c20b422780e2089a111c071044508860388220844b01c4112423b813208ea11ac099046908de04c82368473026411c415580de05520adc06f02b50576037815c810f01b404340b3812a02ca058c09501610566037815882af01bc0ab408580da02120bbc09702ed44ce04c9132a07f040c81f500980e240228e6c293221d465e0379196a39706ac865c06f21951de640d8778a04703c481151c98896161a8e3c0f9012a02cc05881cd237a072a8e2c6f92031470e03781ab02a947063248262a37f1adc366501780de06ac80b51bd8df2406a8ddc0d10ccd46e6324844ea277067c03482d7227546de11f81f4a36b15bc8d9c4b10a6146c6083849ca35f1b8c1b647c18f2e1f023a4c8350e9146b603881ab05d205528d5c10505060aba8d4c1ab01cd469e0ef8208a32308fc8c85021813240828d2c28d0cd1468e036805301091cb62fc907281931cb40644081809e01b404051a180a6411a835c05320d5467e084919d88e2039a8cdc7090149405e80b8154a33301bc0ab9017803e405a044c0550111465e0278080a32b0a1c1584739901a1ce28c9c671090d464658a83351625463e08280e6a31b1ebc389470780ca024c3839168903b20743d287a306b51ca606487bd0e51462e1ba915aa3131a641a450d9a1b20322859c2752165461e2a0881ea1bb1ec43dec8370f791ece04c828101cd1cae06490dd02911c9e06487270e5620d441387130f660f0c004807aa30b0bcc1a75183820a45fa8c0cbbb0cb62efa8bfc0710506039a8bec3e70909)) (q (ReplayFast.packedGroup 6 0xb429c0c6510b52163c3f387fd0c494dfe32785910c494df632480af04c93e961cd83ab006d3e4e19b931a92ef0db414a867692bf38347ba83d51eed256e7b78f790c423e024a4c7eb102d23c645088b301ae03541a788cb01b2035c44c833d118e19943288fc491db1ad4475c6f70d9d215e42b88a090f73e6475c82431f49215e459889911d61be442b887b0da223c406c80d701aa1ad44768669069e196c19e8fc490f722cc37c833d129208ac8e7896726de255427d887a9293035c06a8099069e3e4a42bc89910ae036406b80d5013223dc4c2834f0cca25244c148eba6de215c4ad88f712ee2264475895ea5df18342dd48eb930614dc34e88ea9dc716f434982ca9b8311fc33a495b8dee22cc06b80d501960d3c157836c920b026c04b85490a5d238e06c80cb0941223e06c80d50136025c346856f0a6521d634a82cc90af026c42b8875120a4dbc47f924f09f2240a43ad36f11c6215c4598875111e035c06a937d1b820d3c19e80d901ae02644ad866525dd23ae15b88ea9b8308ac31b82b7064a0254015801d013214fc6e08e9f02f604fc771537d92aa144c43d537b827e0b329bbd0150ddd252619e92ee91d70cf49a348e7824e131a43ad379038e21d44a4485791ce23ac9bc851910ad4dc62aa845491d715c42859370911f036406b80d501320d3c332888f067a4bbc44648e782f215c49bb48e3a6de238c28588eb09f2239a9aec0950132191c9ae5379812a025c2a9813b03314dce35d84ee916f152c95643498d320cf41a448b38616234c9b9937701362174927936f116e13ec4594ead848e08fc756537781aa032c0e64f6181b2035404d809726a615bc297497190f614644b84e939d26090c7b053758b1e16929b9c1c726ea154c9b95375812a025c0cc813b26e74dc428588758a2621d29b8c86d0a3225229b7c09b012e15149b750818d6642029b7c4ab0a614db63c4814105b54dae412870d0ce9370604c8097063e37048f253698c6e08ac18f862726cf200c3c94819903220929b2c8250fda168a9b1c8030c4d4d86132935f81ae032c158527388ca49ca9aec20304cd4a4e9498626a6b7211c3775347864a4d1a475c09b249e23aa4c0c69305a123d647a89810c7a23c247ac6310c6e23d2385c70b10994d6631d883ea6af077437e5355894211529a9c09b012e46ca411c03b00f244f44115351805603540aa534f81ae032c157534d8512079c110534b85064d0a9a4c05b01690e265c98b7f07122dba9a3c637045620e4882831883db07b40f78696a68b0244136872ea687077c110534188ca0dd41e590dd081d4cfe082836505554cf62e783c8a67704443955339882e4cde2a392e2a66b024c23387e4a66709ec0d390f6a6631aa4377532f820a4cb60d680e6a657153421d86e6a6530414993c1af01cd4c9614082aea60b06b498253238c0217f469753218c724baa98fc5f70bf617cc694531d8bfa16ac80ed01d0d894c6e1948354a63301bc27850858a9e42122d4c58f0b514c5e03091fca62b0ca414c9028a62719dc3868830a6230fc47d9530f82c6394a986d1a105a14c2e0b289aa9e53041c07c8e689e073c9c79485c91e0549be22f83db24de0f22984c03b083e028a983c5cf1cfd05ae0ce811102d54c16142834ca42f44f4050520d81d600ec9068581093605e490b51dd80964772981c0990516039a39ac3eb098a1cd403c5301821a044472a47358e6a04b2395c0670e554bfe0308036a5fb166497dc6bd0d2d4be613681db047e08ba97bc46d0b8e0f1297ac67105454bce0d8811b02b94bc60d9828b06890ace07d80b4855b0acc06882aca5df08ac3288f9ea05b11e481652ed955e0cac64152eb8b1a16923f8c5d50fe21f9a974c6f70dcd4b9e2a5927ea5cb152c26652e3896214b2970c11502ed4b7e32886eea5bb0e8c26a52db899a1a442dd52d98956427296bc4ab09994b0619192c0a5ab03f424f52d38b460efe3f58800876b0ed401183bea5a303f405a52cf80b610f41bc83b6a59b1b3434585bca5971a4c2e052c988de46c2963c6f50dcd4b162a284ab099d4a263199288a54b18c495252c38956134a960c33506394afe10182d0a57b0eb426952bb8d7e13ca95cc6bf05f94ade1d392b589521342959c3a709a94ac637c8588a55f2094401862aa55b12a426752ab85720b3a954c55721294a9e1d685c0a54b194431452a38ffa1f0a838c3a720e14a862cb8036a53f0e9422c529d85160d2a94dc7a90f954a6624092978c7610b294ac5970b2a00da941c53b25054a4e3fe8838a52312ac295528fa24e0d52946c13b05a1093614c824ca517078411a5285812602349425289812602449405287905a2002942c48108594a0e047808d0656061a940c58f0c5549fe37c86e686430adc19e8320a22f0a2c88b527d80d21edc87990c121ee003c1075163812a458a93dc5470a6149e62ea87f50d1149de02d80b2a41b041c90652758e421ec2939c37507c249c61e2926fa31a01ea8cec1af020e467241dc06709c620ec830814ea4db010407883ed00f549ae02083d5078a463403c4fb187be0fac7d852699da6173c7625267809e02ca932c4730cc5498e08d91c2a4c315ac258852aa4bf06c408d8176a4bb192422b525b81a6034433252598cda171c32e5257824205da92ac1012067015481952538346) (ReplayFast.packedGroup 6 0x3bd448e8dda9f1303748184e479dea111c6ed4df9897604b22c1c71300ed075603681431c4e3e2403683cd01b60334014801b1f6a12ec262850f1c760edc6fc81d50a9a07320ead3ff0dce0da40ea85830dea4c644b64df9879a3ed425d8029003601b42628e3b076e4ffc0378df902c2155437383691c8e155c98c886e9c8f036c066806d1c8e160c0e94fb5824e01bc962894309e215844978947928e14544ae4f89828601b40378df91c4e0f347c48fb51c8a0584408850307c638ec7fa8ffca173010c0bd812c9ffb3f1c09386e7258a4ffa7fac6cb11013f1e014801b0a964f627dacf8900da01bc6fc858109b6391a7c5c69109a53e2626b8e1c9e4b16d430e4f2180e21aec2f44ef387b2501a778c6bb09e5393606f80cd1f11387e12580a49c1716dc1044df183b208326f4c22b2015379e32a85d292c322dc25048658d2a1a3c279457f8afe389c1f58fc68aff0f7c1e88e24828721941e680290036050c2a6854f0a960edc012801b027e01b42bf8de907d63bc22bfc3df07a2379a0a1c57f028521960a18e0b1be2387c4b08ddf0aae4c641e684d910ca4c64726496180da20d42ab931900de39146fc8e490aee136c4b08e4d8b121b2c4b68e3f8a3621ba70fc557263201bc1ef83f11c7e3c8a705ce1f07be387ca0483cd00de39341f58e0b1e4139360a18557263238fa70fce1f0285390e1ee83e91c75387e2ab931900de01b470f8df91c7f136c45a4e1f8aae4c6426c88b49c3b0f344324e1589b621ba705c91d0b0d37c67268deb87be0fc47e74ddf80da0f7c41a83d71c9d376e1f583f51fed15fe1e68557263221920a1c14307be15fa4abc1dd20cd15fe0a1806f0afe0fc49ed8f228ec309d43b0491d81be0334a06457f82863bcc6f585810afd239646482991145217e48e829912ad15fe2bf83cd01be03341f583f11fea3ff4a09940e8aff037437c885f07be23942bf8fb491cb4f24988485f87be01c442f8f8b0afe378242fc26f10be03c41fa816311ca068c3b448e58dea1c44467485f80de3c941f8857f1e45050e7798deb079a01b470f8e3f106a39346ef8de11c8a39241f18e3b0b0601b41648e0b282201bc6fc8e4501ba018c014801b27e21b9c2d99031077237c470d84192656113432480f504de390c6ed845d008a092c85c885f028623926efce4d00da20d470f83cd00de0f5c1e88dfb1c9e38f426e85831bbd1c4638890969bbf504403680dd0052006c01393f10dce16cc81883b91be23874226864911ca38546ef53f18052006c9f854118052006c26593d98a9a0eda726c06d1c4e0f5c7144e3f9bd63bcc2c08e1e9c5739241e88e4092d325a448f829911c937c62f58df10c25387e1e680df01ba03340368e2b1c8e4c649ec83d707a2393471f82c92826504437086f92452247c24e89691c3e111c14c826911c9504e014801b0886132c1db541180da391c1e88e3f07ae39341e680df019a503e373940d888a12729ffc02900360eec32283b6a7e30eec1db864527fd3e2624e86450c3937860388de11f113dae1f88f6a9deb0fc41fa8ffe9de74fc445c4deb9bd601b46f48ef507e23bca77acdeb1dea1604a044deb87be37aa6f6c0df019a12726f5c06d1bda50346f5892ea81b01b46f693f11bd621cc28d89749bd701b42c083d71bd5502e3da90f320be43dc0068148a8130f349de53f18ae24fc2a03c3d31c7950162c786330b49500e2c985bca8031a4434584eea7ff009400d9025027d4ff630e861b0b2617029fdc58d0b454f8613d87688bd71aec9f045e78bd61a2c2f353f98aa24ab29fbc0db019a074a9fac3df1fa545b6014801b22d94af6254855125794fce35086eca7e324bc28a851711014fbe26b856ea7db19240578458a7d70cd484a53e986ea102a99dc19d26754f9e2a286e6a7cb005c0039270a7c7010403c839187221ea438a53d787ce3c8293ad27501454f5635c830911d54f0e32386e6a4d71ae418393c29c1f0dc49354df18d6e4f826f0c07100da0f5c1f88e0e925f4f549eb492d9be205846f0486590ca24bc4b08517125924be2808505125d2196439886509fa21ba9f0c06f27bf12a427753dd8b9e22f29ebd3d710b2140445c53db82c621627dad2291f694f66037806d1bfa137472353d780de13c445a53d581be036c037856f0d6e4f4e25884eea7a308543a1814ea79f3f442e78fdea79b0d4c9e5c7a310a14f2606e80cd05614f1e2a486e6a78b191c10192cb05954f0e038806f05720bfa9e0c6470b854efe2c985e8a77b037c06684a0a7774114010821ea7731c643da83db0786002403c53b784de419a37fc6ff041d1e163c28354a76b1a4434a81f0a7670dc41e883c2a76309f410751d9890a47643e6539b809e4e6a9d7c45d08361eae205838f0f561efa9d6c0e301a6074a8c2c28f230946ee06991baa75709cc07690f6a753426c10f4e15847a090c11a8e14a74f0674088814ea74b03e40c680b0a74712cc9d0c3810d2d4e7e13a8214a73b068c0a752618a8e1044930539b81ee02129ccc825100618929cbc071044200b4073539590561fa42d1539389524e4635f8696a71f12b41dc538d87164e2e2c785a2a71312c42795303835a4c0a3ffc7ff0c494e1e1969386a5df164c97753878c86027c41287c508614e1635f84e8a5a718e4328858f25a618929c1c2bd026a))) (q (q (ReplayFast.packedGroup 6 0x505ea0b884ca87f1a4434584e8a87b0e94977543b820e1282a1cc58d0be218e49b25437a17a50d640a8674a8671aa432a86eca85b50b46c154318d6e13a2a17c6b50bc550b632a8d7c9a5f194432d8d2ea857194432d8da6a853194432d8d7ea7cb14349f2542789fe14546864835896a1a5a408c8351021509625a81512575508e07081d2a8430f042e9462d8b22196c3164cbb866a32eaa0fc4910b11507680a9414a8370e942e054199006213c3775417905a425aa0ac6552661504e404882b212d504631c86dea81f163ca04540d877e1692a04c6a1203d501e14082b0a7ff4a1c95252af8d364aba9c6c5ff27194fc62f68614a7db142428584f51a414f9628484f514254f7627f8a2aa7b706a40e853d98ca20d229ebc6310c6635e2957c633255d4ef616b8f80a55f163c95751d981e647629c3c541270d49460309250a1a3067c868412f809604ba3f8c5f10fe115ee2f9857a9bcf1aa46f353b981e64ee29d7c0ff010d4e0631993809d5b0dcc9d74e939d5a3a4a9d5c08d27554da61929368a5eb03d497a533380d24cca937c0f324dd20ee0d2883aa4b311b492c470781e61c1a7dac6331f693e3623d8f8ca173043c85c4e1f808a387a9ddc28327753bce1f08ef29bb70f7c6ed53b7834205ba9c6c63327194cf6236933ca64717cc99151f181de47c2997c285265d4a1631d9284a44703bc911422d84ee08b2422c4691089210e2328842907b09e441e4837807620da8b6c1e922d9387622e8e1ca76315549f65031850e40c2447c6b7111d4e8e0d581568b5318cc2d45185836e46129bfc63126fd4c862f89320a73f0cdc84451d381fa474a9cac6f5239d4c462208257262202d40108023046a039420b531f8b9e1bfa988c0d101a608d401a8416a5db11e414680e6a537077c10f52678dca1b84266868d0da1485e9c291caa41f12ac972520d85060892097c4c5025d45b616f8222a1db077c11150eb8c72168a85dd3e5042141de34985e8a00703c437f4ffd86e20f1a7fdc47723491bfe9f286fe9fef07749cf4fd1a5da0c8c1938ac09f8f0c8c1938ac29f6b0e342d44d539aa63ed431d86391aa13ed66a98db30c7e356a6a9c6310c6a18cc6a94fb3980218f46c14883932a264428789a090e3152c267486d910621b427c88709ebb17fc7ae4d578c724c842d2858f1aad36c62ff85f90c0636c27c6c3db1fe934b632a86511a593dae35e85930bc53bd65be85f716ed20d677a883490233bd44088e4e9deb0f7c77a4f6596ea3d763018bb69e4f0e341c58b6c9a6317c42ff85fd1a61349e695931f1a4d384601d8e109e47076413d820c9d9703dc9334ec780a2410a73fc1e104113936255852c9c8f06d49704e3f8b3600da70ec3730836102a70ac1e720ed3846075921700ed382e0d580f921d937f608d90ba9bf70ae49d14661836e0d3232fc65f01ca19823f8c58d264219543f84df9850608826fbc3e3084e011c077845f06e237dc9d987b121e61ea43e6838f0a1a12126fbc3e3084e011c07784fb0a020e3c94d84848e03023c088819d0e0137b627d85010a0e35ca48ec1cd24fe072a331c63f0b4515ee351858d272a1b121fac63f203d050e2e793b080c7037c06e86628053050c03183f507be01bc0368127079a0f5c1e88dfb1bee24740148fc70af64c646fe84d91c7e4b1c4b64deb8b6e378615c82d09bbf15442694975831a02ca4b4c1490e7e431409749478c7219d2439c1d9276d217e89b8773268916161ae834c87eb0fd44b4814287eb018c0a1812700da0f5c1e883f51c7a217c014ce1d079a00a400d85851d95217e03183d107ae01b41fa8e3d1bbe050c0b084dd024e0f3442f888110de01c40368e1101be0374014801b116e0eec305866727ba394242fc0630286058426e81270a1e21bc45b886a87eb050c0b0806309ba0fd22c2d3f9125e251c284850f12e90fd6037886f09e21604439892f0a2a22020fcc64520490756219849c814b0694271814880c707540a1806f00c63c3c0af83cd1bd64ef42c093191c2a3f42031c1d5079a3e242c2806307e2217c7d94063879a16140a181d5007a00a400d8ded02be043403180a51c9a378413790230e261c5486990c50eba382c7b581d9041e17141fa83bb0b3e07e21fac3f5075a185a1fac0cd0052006c05983b702f237e2052c3cd01be03347238ef51f6a483a031cded021a057c0788127079a037c06d80cd00e2018c0528ef51d8e3c8c1fa8f8d1ff609bc81187130e2a1cf439092531fd60d7c9068e7f20053c8e014801b1dff10cc765d2c5076d3b1e1fa8eca814b37b4086815f01e200f41e6885f1bc2408c38987150e7a1c84862875d1c163dac05283f11d8d02960ec802900360294125841903ee167c1dc485f923a3fda052c027014a387c11e824310be41b47ae4e7f834a4cd2705d16d097604ba6f6c0f1007a0f34037801b004e0fc40b283f51e4601dc79387150e42393473f8ded0832029411e824b1c163bfa726c0df21d5217e0378eff1eca0434929458583aa376c0ea81430b0a217c4b4c15f10b1237e14c832906b5217e03793d71e4516167c48127079a037c0668fb1281216142c084d526323ff424e86491c9a25a442f84f711bd217e27b885e9c9b0c2c7264ffd879a3fde06f80cd0b0e12827facff507ce0fb47ff4ff59fe60fcc7fb4fb5879a) (ReplayFast.packedGroup 6 0x28365068cecaac3558427c95610a26280aabac9ff09f6333aab9c6a1203955ae350869b203a130ca095563aad613e42898a3eaac3338c2838a00aabf558cab0555daabe557428884fb1a4133de6c38a5f09f63672506ccf709f62832ab8c6f521252716ab8850f0a262712ab8cbe90a36272250cd5710a1e144c50c55719a26146c519556f8a1e146c515556daada13e428989caaadb2ffc28389c8aad7359c2838a329a3b55ac28784f91a3955ae68985031acd55a621b86e6aacf4054a245563aac628fc27b8a18aacb1aec2f255638a2213ec68e55619ace28cc2828d12aabf35a451b85051a2d557650d84f71485275e6028c0b09f6275a90ec4ef243a13a2a2ec40728ba4112aacc2292ab1556e1258e10aab31024315555781a2033c1a655558b1e1892aa9c5f51b75554630085fd16f5553e35e85e4aa9b07ccaa2554b870615eaa10c64f2841552637c9548a86b1fa4a1a55478d5a0cdcaa355498c961b9aaa3c65105324f32aa2c30d0595550e35586ad18d555069e586eeaa7f1b7419b91552891426635a86f5213154f619b8847282954ee2f8864f048954e635d86971c7f166471f5537a92600daa9ac39d09a554ce03083b92a6300d41044db38bfa505c6d9552f89fe14644d8552d80c24782a2dc519135d4dd62598599290d092625992fc848b190434d8245101220e4a2d88150ffa19dc11f9520848b092440a87e9217a4dd4122952090032004a90485f84da217aa95c51309f228e2a21c30d05993ed6a218fb4a6ef4ddc40954cf860e533aa3ec3370ca251f2a94c3072a4f183c82555258fd64c8268ccd191721548e37b830b239d35066a085011445533e09d82cca3a30ca48e88f92a81b07cc16542498b1e19dc1208249281a548260bc8090f36533a60acc150c6218dc3198c16a8335064a90c58f0c4d207682b938a8cf3207433c551f85324034a8ed50b06a5546e4a48678aa3305147855363904a163c9b152dd8aaa04ec96e44938916124aa8bc4c728864e2aa3ad13f077151cea399474aa2b1a6ca2d5513a88616aaa77c291275153b6a768d0d0a02284268cd4ef1a3213ec50a55118a1a13d451f550f81a615baa86c5171a2d542e386879eaa1312cc8135507823e0562a82c10703a6038c24f550385322d72a80c513136553fe2858b96a9fb1adca7dc3070da553de2598696a98f53dca6354f98ca2528aa7bc50b0a2a2dbaa63d4c7172153d62048383089d53ce86287b090330a6440c54f1860e1f8aa77c4f70a2228e2a76c4fd0a2e28aaa75c137040e0b42a74c6f729cf0c2c36a54e5a99a016c0cc54e38ca25122a70c2990ced537e1d585bea9bb14f46a554db963e0a645b054d983be17a28bcc80922f1535e23a8416a9ab194414c94a2a8bf164ca2f54d38522087aa68c5930b7d533e14c835aa99b066407c80b4a997008401a83b6a993164c97d4bf5a99218d431b8bf4a99335243218c0ca987530ca5f54c78a1e144c50a4fb39f6618c431b8c02a98b1ab437754c38a1a144469254c1a39613aaa5fca4d1436142451b542788ea15ba9aac0950136032c06c9354a7db53049f69427297d5306a6294c3298153166b08d730a06343aa61c4f90a1e3462a60cd2509ee362aa5fcd6909fa345aa5ec5910c9e189aa5dc13b2973154c26a54b793ae140460554b58a3213fc28a8a12a96752cc283851b1a3152ce50a8503147148ee04b923aa963165c0f854af833203e40e954ad8d4a1a9c63254ab86f2105a6d9c65127e5308e6d986350c6e18c45fd4c21984218dc3188c22a9531b8436654a78c161b4a9e6d3cd0ddd52963188637181d528e9899096a94319542fb8674a93f086c2f4543d8c8a50f2a4ed449066e4f32a4dc6510c4a526634086eea92f20243cd835a885b120404f842c984336f431e8c209bcf0f046f34db39b66356c3218c1ea92b14ec29c8ae29b6718ec31e8bf8982b36cc31e8639182936ce6d98641183d13ce0aa84f2a9271af42cd8696a9231a44346821b0bd9523e1c184d2a91b1334a45c3832039522602f83b899f733ec29d8acaa90f1aec34b4b01a90e2b9c29c8b00a90f150429d8d4ca11b0cdc2b98afba11a0d52570cafb0a7214ec5704abf957e33742a08ac4957f14e429d8abe9a8f15045384afb9a8e150457d5485866e40a285fc65b28ee42fc99854838c4a42fc9f9501d8c6640749c554818c8220229ddc0610775040608093baa8ff1fe43db46ed8ab21bb22e9c7f50ba54a862e185bd07624a82a3ed3cd289151ee35e82fea8f312c49c254638d46518a9d0c37f274151ce3199472a8ef164432d8624a8eb51d4320863f17f151d660a86431aa151ce31b863517ed2b7e04f883f0f8e10ba56ecadf28e62b7429c8ae8a8e714ec2a08d3895bf14f429b853f15bd51c602c80b295e72bcc2a08d3ea8df0cdc1aa546d852a098aa35c46f0b1151a631a86331a8d519e07e80b2a8cb11bc20b54638be61b12a30c63f0af5517e35d85e2a8bb0ffc02a8406a2ab4554428545b8b1e18cca2cd0570b494e662c786332731515e2818a16a42f485c278545588de1282a29c6b50bd9514635d85eca89f17f43008ad8a89b145428c8a16a897038c1a6480190021fac9c541b3851606cc1a544938926039a940c6332501512635683370ddd511e23d8674a88b1aec27454438faa1fbaa20c5f72866)) (q (ReplayFast.packedGroup 6 0x4c7ab4fc36523290e46020837308460e44075807a908f0a3411d467d8c625a7c4018625293619f4423569f909e209433d86eead3b154426a569b820e162267ac69d0a7e202265dccbb19e95a5e2369696ad33398c72c8e6508da0764b4bc37107a24362b4ad693176e2f0c2f88bbcad275a4c5da85f717615a4e2f985fd17755a4601783b8ad1f00ec050411182220522b46c11102d95a2e0f68234ad13079c2ed8220ad0f07b4836568589ba1472b41c37508ca0f12b40c03b00f12fbe31e863917dd59fe23794aaacfb10242955679803e59e218dc2b7063505de0da8176acf702440478e84acf300cc1dc42a384da0a8ab3bcf7705ae3ef2b3ac7ad0e4956f607f95bcace7164c30585bcace3079c144821eac5f58bc112811f01c20552b37c1ab295d06c608d81b0acdb03fc0e9566ba34e59a615c830500ba0b32b33c011002e419ab32c63d0c6e1972b31d6570a6214b42df966186f2535a70ec6751c3a5552b2fc11302b159760db815aa8d7158ca35852aacb71bd48df46d38d6e1b4ab2cc13b0fc5595e348852d0a620e04a6b546f865651bab2ac13b2589275eab689d68fbf157c0b6874b0fbd594e32a85f70691594632894352809593e32a92eb2c821fa44bbc32f102a25daa67c2b9299d593665f833d18d95846b0892deac97194480e9555083619d2b08c32f2c21592680884ccac8f0cbc10582faac8b1fd44275643896a13bab20d41521fa4c82b1fc3050fc558f61938808ac771a6419385412825584e182922aa16303d423090b08fdb163c3f688032c261692a1bd4370c4958e603095c8a5ab10e496a53638d364d8ab1bcb7716f2193c5bd56358b9e17247e9500384de400a385c6ad0e164222b19c1a902ed58c632482aca32703d48c9515f80ca457ab17d09b0445224e04c809504c2224ab16c1a509b6571ab15c46b276558a622f84dd2765589e04c828901cd58962328375078548861f5842324411cd601e8734ac470d8c37351df834a477ab10c37107a213141c74e4d8a8a3932b0fc0f100f558769e595b8923f14e44044901923e0cdc480561b9f8a173c7de561988da076486c5617a8c221da7fcc3d51ff1415e82b8662ac2b0adc19882d8ac2754840f9822904c5584614a836cac1f0a34b06c1ed0475507e2a6941e8fe31aa43f853b988be4ee297ac27325e957462a495d0aaf702bcabd55558c665552a90c6332a414e2e319938aa54f19149534e1f81da387a942c53925093e3e2a18f8e99db152467655e98c8e57a296bc54525ad502e08993a2a39303f48e4523181fa48c2229c0672815114622986e508a10e4e02483dd06e216842628392a1b3173c86c8142ac170f9c0208078a677023c99d54818d365202153c2a9054e039a837c05f20de04fab04c0510109581e02f83b6ac0b0af41665603820e443ab00c1f30b554a3e94786c486af0ca414c8356abff0a1c9944d5dabfe36f431d8d5cabff18c431a8d5eabfb09a413382a7047557ee19a93ccabf3025404d8456abef054427755f582a20bfaad0d5972b4103de346868f024902d607b80b4abe716541d085baabe31e8c7c955e58a925792af7c5e10d2d276619a89d8abdb1af42f454c38766530aaf5c1ad253957a62cb81fd0b79579e0689422abcb4d4cabc8036a9ef1afca7b55ad840e56b2af1c2b925f934e628c8d38a96f0bb434b4f8f8ac24b8a7add4b7182135361d084ad09a520d635d88349a7f35346b985391a7d353629b853d1a993a867498f8f1d42092c7ad55e1819603540e955c981365722aefc337066a2f12aeed5972721576e5ee853717c157668d9852f08e215baaebc5370a723362aeac0cb01ae0aaaae9c10503a557460988175033133b60ba8ceca72312c49c855cf80aa020a0d8c1b102ad573619493cca3e3011c8f855cb83c208e2ae4c379006d56a6ad48c930a1e32b2ad4c50b2b51571e0868148ab8b0a2c11d55c38c4208baae0c2ff05f606dc0ab55bfab6a5426ad095088f97122409590c50f9556ee1478220a84f509c298417182e256eaadec1ab03a556ee0d58124ab730c8c19a8354ab6f0ae487755b585724e42ad9c413089d43be87782f8aaf3152425c81752af256c6a6b8530aaf31524abc852d082e05d482e55af82e614b2ad6d0272b3656b261bc6bd2b2e1a5a616cc2d186d56b609882ccab570cd461254b5807a01e28a9d59522a62cb2a59d4b5296556a628a8c8eab4f0bfcad2c11f0d2d568e1ec83f31c4d568635f8834ab3f16f434985950b2e0b44acec131006d566e15d82bd006d530e1d094c2ab2f0afcacb541780e20374a0b5599896255e2acbc2c1006d565619b833d1685564e01488a8aa1b0a4411054c38276563261bcc8d067a30daa5fd4c3297e54346b9559182ea14c2ac7c33506461bc4898831cab1b4e0c16882bb006d562e09d82d2941b558450655898aa6404401b8133099d561e16982d105720c32a76c20304d14dc6057937098530cd461453e5a7ca53b2ac2c1950dcd30c6641833d186130b619b83351859560e2a481730a6156062a792c6aaff045c08c8696aa871a84aa1529f8aaa4a7aabec1af0add55ee2aa925c9deb3bd45bd55798a9214aaabbc11d09dd55d619a9414a82f01bc06d834b05f14fce23f929699db12e42964ce3a82e4fca501cce32aea144427b8a0299c7338c66685051401) (q (ReplayFast.packedGroup 6 0x39ac293852303314966b12919989ae137472981ab23314946079807aa2cf17bc07f847b10160ffc043480b80aa411a3f0c0f50ce612223ddc23f053d18166fe8e5903be03d43dd87c9101643cc3f0846d00d60f6c24480110b8a4d349a18e5b051e4d1473081a31ca6088c2adc2e91cbd00461ed846d104e45a41e480111cce156c1508e6a87a7171c73196e507a64bdca3f8604a16b59c484ac2e31cbd255e04889569bfb1fdc8d08dd08ff3173c23690f30eca0f1400b81428fef03d413e878387b64c7a3b4c4332cfd18ae6fe8e5e8c13394c98787688543066c22f82a1078a43cc3e691930832535c29380331caa067c0ce8e611ca60bcc0aa42a183360dbc1b894d71cc6151c21d85271caa067c0ce8e611ca60a3cb1182f30699090685a8e5e80230dd473383711cc600441b7855d1cda09cc33880f508be01ac398872f22ce1f3c3cb877308321224120865d0b8a173c72c82a11cd614949288e5725f24d3472d42a181ea19c42bb8488848314e41ba837106ee005c00880f508be01ac6df8635085e1f0c3e287fd104a18ac12082a10646217a2aec78325ea1e0c2e383d904e619c407a845f00d636fc14f83290fee0f143db90f30ff21f843e686050c124964b329193091214e4a40883910961ff494490f70672157484a47f78ce209cc07a8783053e0ca42e383d908be01ac00887f707921edc87987f90fc21f3487b86092cca464c24483390aba14e487f47f7802219c413980f50f060a7c19485c707b2117c0358dbf0fee1f3440590f723261224b3285390ab61aac19c91008fef0dc47318017001219c413980f50f060a7c11e85c707b21c5c3b287f700f6083c3028dd11cb2167c02a91a71cae08fc70a8e5a8f07171c1ec867101ea117c3bf878321e61f3c97b83c9232612241b783750ab2106473396f1a9ae39aa85ad1c3023639540cf90b51cc15bbe08591c2a98f1bac73551b783b646daa5fd4c7297d5bb64ca89990a162682b75c2cb0fc65b9e02e813e9ad7144c28c8d6a9dfb0cd45a44bc7abbe2f1c19e8bce9cf330d419e8c869ce739cc123823f1cf139ce73982431df94aee0a992baab5f1524ad74ef7adce3bdc2118e68adcf109c20d8e66adc309c48af55ab80c20ef2411c0eb104555b607983f10912456403c512ba256121aab0d34d2696099a229c72b08a6521e00a83c293b327644ed4c2b866a0cdc61553538a6e14ec53652b38206582291dc4c507a22842720c3372b552ab6195832315592fa689a8b4495072fa429f8a829c270ca41958a8299770f6c1e78e40924712a4a4349038c8a15441d695f891ff0e9c917488f8a964aca436c6df0f4656e2431c0d50196026c015801d012e4dbc43181cd039604fc2a185310d2a22cc1664863911e5bac0e389050a92155c9a9936f2dda21b447f89031246141c4314903a73e2144af8956c91ff240c27c88fe90db5bb42a4923b01ae0354b7581c70696025c04d85310d2a1a34015935302ae4dbc17e82c9225a5b84065801d208a223c3618e1301ae03541a586c32ada21b4ab096e70a0e0a6465d4e1381aa00ac0ab80991e0e384c0b1886caddb025c04d85490a625bac91d80d701aa071c1a586950d1a00ac9a9815701b2025404c86652dda0bf4164912d04c15bb69ae86910d1a223c36180d7005a17bc10f85e52d295bae2a48f60adc70c1c82553998d364e6298ac64920493fd634786930bc53ba631e93149c13057c7744e078bde0f847fa488f911e234a44cc6b901ae032c04a8099060e0ac4b7186ce911f223c35c85ef060e3824367488f9c0e223c44c96e981aa228606581ca9133226445380d701aa032cb6f82c9068a228419882b12dce224ab6fc0d50196074c2a7923a911f17bc704888f0d9d382606c80d50136025cb6f4e078bde4f544784dd981ae03541a54dd59c0e38246ea823f1bb1382612182471c115b9e04a80991d4141de3479076adcb395c2d08e62911f026c04b868d111e150c29856e38dc20992b70c8c7112608ac4504e079bae381c1258e12adbf1b8c37a91b50a5d4a8632292a0adbb1a3c16545bb8c8a16ea7c5c551075a3e2c95352d38c6a1504404527b806612dc93d817782ee14aa22cc45908aa0e0c20492d2adb7099cb6cc0fb016507f62cb81fd254d550619a95412b715b5e196853b10115b561c6938a829704340a5531d8c724c72b69c7af0fad5b468c69624ad9f10e407e846f0939430e86185a2ad9b463403e56cb8ae2127a3d3c7af0f4d5b262239276a4eb03bcb12841f24e95b1e0d195c6ad8b18e42c69364ac1703ccb05481d8c662072947c6a7251d35b66b6851914615b0e2858513148d5b060aa8031044d5afe2898a3aac43012cb1056bd8d7a0c0ab5dc6ad067a0c9c9ad56b9a5be43f4a02546d86460cc48058353045251b2814c32320511fb614a87ecaaef55dc90e55a785f60bfc0db95a72726055ab5bc1fb0c95478e01091e2816f015c05b56b585760b2ab59c6470406500ab58c6470b795abe07f81ccad5b15441d684ccab43568401b55ff88f257faa8dd51b0b5550862fc9420854703c433982a2ac93154cb2440b5809e02d2b55c8b70a965aa602f84ccad4f0cf415b8318ad4b19142e156a3822a046429656a18aa6134ab01c5f10caa1aa48394d8181320a34b014a5b9b2e296c27d8d80842709ec109531f88da) (ReplayFast.packedGroup 6 0xbdc72984e323be0d3e830962485ef00c4b60826b04ee089c08f82f705e63984b07924084ef07dc2e284771cce11e47358e652d8209ac0858031029a08ec72d82771cc20d3c8c282d52e0320ec72941f7ad8209ac012802b00620534073823b1cb609dc730822103ee5bc2af7c5df2bdd5b0672c82751cb609acb4cc031047518ae0d281a1034e394c72a862b1cc1570e0a68156aac31854b4a8e6ca9230afca489492a96f11b4732524184ee396a91fce61034e39ac0828e610346394c0cf8e55023605341b281570ac2074a90ac2812481464e23d8400a21f0b0408f94b6a1eb05342c250b5850e443a420c7691ccd01f63b590d30f721c4c1e2800900f9085610a81a71cc2464c90a4279a35a397a10ac3db0c0e11b4035827901221f943898215216a173c72c934b108142d6048827908da181c1ed8704842b01ac303872f21821cc43dc83db029a171441393450792005c72984d702b60b5410a96c0a05b0f3c87a4841a47e395a3bdc2792b850c262e2877b1cb20a0c90682b1055e558432386150612397a3bdc5c50b9e40b47374745812208fc3bd41038206021a303c0f326010536732814d0e8907a61e79200829b0534734845f03d2396426e8607035206b46e88e551cc203cc420414d829a4c02791c4dd1ca505360a681ad1cc105360a687458356394a0a6d69903d2396416b819b0e8a44ec0a68e55036a42d23a2c745218207a472c82d7033603849f08f23216603c472b8e5b1cba49061289240ad3f03c4980c1011ba107a6980855b03d1543684a8e60a6034c04a868e6ea67f0f7c73253019ca60384b4f821f05aa39940808dd11cbe06a40d781ad1caa4c047358e61267e477ab4fc1df03ce396c06781a9035a39547308e5f062a5a7cb7fce5b1cae3974130823f16254cfe39f874721b61ee4b7f81d703be079c72b8e5b045a08f411f933f1cb95bfe11085c50bb63994736846b07c24d12b72c7470f720f227fecffd1cc55b362e58e64ad3306ac987550d835a39840d794c6a68b138c1e441e981c207a410f5199ace2024472d516785aa087a85dc5c707c25b341e450b59cd6138c7324ef7820a39726f8c8631be2398477b90b51cb537c6138827f1be13bde13682791be33974737810908e645fa243c3e10b9642ea1e9c3db24a104067328607090e39b4431806d22ce39a48158e6306e2397c8d090472dca008400f91ad1ca613740808df1044254341418e6f07a639726f8c21d29a246742788b9e8203411c01084871cda459c734902b23425b9430396710202088ca688ef68e031bac73046079cb203fc3808e6f0c0e397483590451cae0154b4c47019cb21c0472e86079cca121c73691671cd240ac731837107ba172c13780ff208a468401c8e572dca07643034701850e03fc291d2f50561121e73284871cde5bfc291846b08be39ac73483fd2075148e07f90331cc6148c72c934523324ecc38087b71ca6430480b82d51be10f4e33783d29be337c4b7e56ff9cbe40c472e56fda342395a3cbc5c50f2e39a41488e6f01ca03843758e6b0b0215ba3cbc2891cb602441418e5d052239bc033826b01ea118c3388731228e1e5c3a5865d0c421bac7338e6b0a4e395498096fb862a05ba009c1a300ce0b5c9e890f7220e1d940098214a7a3003400793d0adf309ac14182851cb239840ee82d7042a1d0c9d356f784c208fc58b56f59ca61d761798e6083ef07dc07f8dd083ef076c0f98e650bb639b42e280e901a600fc1f0807b24e61c5438d8e67020a1d743c08e5d04da08fc0fb829f2dca19cc1bc8e690866105aad2c11d2b495bce26b84e322594cd60d281a1266940263d79095201239942e285db07920f8473656f19cbe435c72b56e1812209dc87b56c19cbe0ba472c52ffa27e4bfab44c1a32cff397cb32c2e91ca506e60dc8156a68b09ac136826f04e6396c72c96891cdd49660ec826f01ea11e423b8e6b1cce024c22f806b07ae49643db90f3218243dc10681a503420b5499ace5324c63952979c3d700d6397407a803f00f61c4c3d790d3268a396413781d90fee083473782d508f211dc7358e67266a58940d281a109ae394c9798e54a68b0f5c72e80f5007e01ec38e87cf0e361e0438987af08b64d142e2947f1cde11e423b8e6b1cce024cb1284d709c6394cb6081b105e63954730819f2dc151fe72e80f504e619c49a6829f047e396a9a2c45b01ea45a473384771cde19c4008c01109114bc607f8f291ba246de1eb803f24a1464e1ae8e5ea25b057472941e983be07a41684ef79cb6395c72e8261047e2c82380c5231cb209bc07f806b2066398c1b88e5f2342411c0438e5700720ff40ec8e6908be03d4b1487010f621edc72a875d2182083416a82d71cc246dc1af92f11cb5148e2438e6f0522176c1108021208d121e32685231ca63bdc2438e5c9def4954731846d23324ecc3db90c120d6395c77b828322593bde72c827d0b9e076410a8e5f05ae0d9490a8e60890f03fc82280ff2066398c8cc846d0046021c1e683fd276639a4879867101ea1f34243848908323bdc2bb96f08a4703fc2918e6907fa021a291ce6f01fe40cc0d585231cba41ac8238e57003a464c072912da25a4bd61b28e5ea32745fcb4c45239cde11b48cc80ff2066398c1b883d7078643cc3e6847b035619c407a919309123bdc2b88577039a))))) (q (q (q (ReplayFast.packedGroup 6 0x103c147916702863964207828f00d2394c0d28e6509c607dc0858125220e02448918e5a824b00c4092440f828639640188e61081e156cb4f8e5d0506049609285c50441156e7308e65021601a4729840f23be1d040a18e59034a138c03381f7220e5b8472d82890bbd103e0a18e5905aa01a472981a50aae032472a81230062088c10f8ef10f2d050e0348e5302860b5c2ad8e608287050c72e8e650b0a39bc2e7840f00d2394c0d284e303ee042c09293d1220d156e0a18e5d1cca161473785cf081e053416a855a881f39940348e5302160a041428e5b1cc20b5c20791de8b0b050c72e80691ca6069473284e303ee042c0a68287298e177c88382d50b091cae1b083448bbf00c404892408287050c98043178b9e03da0a1d69f00d2394c0d28e6509c607dc01880f70b9e39bc0a18091108e396a0a1c0691ca607dc0d28e6509c6042c987872a81ef49f4b3383ca819300ac0a18e5d019200940a6969f0bbe039c73280f702df117c79440f782de3984064814d22de023c07b8e5900d2394c0ce81431cba5a7c18b85c503ee418a0b7c1431cba03dc72c80691ca60b5c0b74143828639bc012802b029a0a1ca63918f0bbf050c73780691ca606740478e6500ce07dc22d847708f211cc3988e671cd639a43dc874c862f050c73780691ca606740478e6500ce07dc72e969f0bbe1cc43dc831708ee11e42398e671cd639a43a6c37509c60f5c1e14317829a050c73780c90056009418b45df8192050c73780250056053422d8317a376039a17bd1f91cd505be064969f0ec63994012802b029a1d3a064c1431cde03dc72c80691ca606740fb810b05260a347308e5b062a03240b7414381ee39640348e53033a39940fb85cf08da050c17b8e5d2d3e0c5c16b874d1cc10bde0a18e6501ee39642e780691ca60a0472d84dd2df1050e73280f71cb2173c0348e53029a0bdc0a1969f024a39742c2c2d71cc2156e2c28e5e8287399423680f71cb2173c0348e53033a023c03381f70e5e1cc486087b9062e177c72e855b0286374400b80070796051485745df80d2394c07b8e59062e397c16b8e6105ee43d218bc7511cc90bde732846d01ee39642e780691ca6067404781f705aa418c092ce6500d2394c085802500560534074860701ce39a4238846f1cd620ec73340f7806203dc092969f1bf23972092c16701ee049401882f70ec504967328069006211b47378291044e0b0425c812481ef00c407b828f212a087a07bc06902ce03dc01883170c0e5a7c7348e5d22420a0c91482c106ca0bf218bce610bbe39b42ed83171cca39bc3a8c46d0ea11d8e732875180d2394c047819d021607dc26e9106862f3994737846d00d2394c0ce808f00ce07dc08582d5062e3974b4f9671228e396c3a596fa8e9f116c22f8f2901cd177e03481670bde1d3c14885df0066007c012802b006212e461b821e8e9f03dc7fa85e30d2204923a6c2850516397472d969f12ad187e0348e53004a00ac0a6919f021239848bf82d71cb117362e6807a8ba3587c2e6c007041914ce080930f1ba1103e3a18ff6862f0a0c018916685ef0b54111411fa61e01fa064c74d0eca077416b820c80d3399417b840f1cde0a4472c8533051a396c85982d5029a056c17b840f1cde0a4472c8533051a396c0ee81f7003e0a1c72e820f0b9639b4034811b1caa0a4c73083152d3e047418b808f023e042c01896ff02de1d443a78773019208b4235823d1cd6082427391f48a670bdc2078e6f023639541498e61051a396c18a8317021617343b1440f8ba21d8c17b85331cba0a0c72c8281081d174608d8e5505ee14cc72e82851cc20a0472d8315062e042c2e6c74b02dd14ce73285331cb25a7c2e68dd11cbe046c72a811d023e07dc01882e9230a088a2e6c2f701a2486a2add69f0b9e21ccb7e4533a96e5a7c980831700d2046c72a808f03ee43dc73283df0ff1103e72d81dd0286399218bc2f701a2046c72a81f7004a00ac05d81a1033e39ac730905102020a3c7378dd11cb23994188c3df263d0bde73283171cde00ac012814d0622039c17b8e5903ee03a40808f2907ae4c7c6e843178cca0c46732855b1cd20bdc72c85332d32396c0ee845b00d2046c72a808f03ee042c6df95ef1cde11e423b8e6b1cce06841eb8375019243dc39890670e9e43cc3e085cd0ba24edc0b69625081e102c188831709be187c8c355ef83ba116c08d8e5503ee007c0a185cf0ed6255c3dc81a12bde39ac1ba84751ccd156e29996991cb6116c069855b1cc20bdc72c811b1caa07dc01591cd08e239947378e6b0b9e06844ab45338236047c3038e6908e211bc29955ef88b6034c1e288271ba20f34042455b8ab61d3c08d8e55006249040cf810b2df5156e2ad811b1caa067c04781f705ee396403494c70192116c3b380310cce17143b09240a98f0094015814d01d2181c07384731cd1156e012802b029a39bc2ad80e90c0e039c7348471298d490611d8e5a8ab739bc08d8e55033e0bdc72c8069011e07dc08580310476396c18a94b701921d3c0b742f78ab60bda8c2d5ef1cde11b42e2808f029a056c35d86970bb239b41f082410e090d3e018822085ef00c410f41f7ad8209ac018821f2d8207dc737827f2a1909de1a7814e83ef5b04135810b006207dc239847908ee39a47328e6b1cce09dc11382d507ae) (ReplayFast.packedGroup 6 0xd740378e5302023744184870704f60322184c1a301910a16732807d0202374473482151cce45a43db90c1050a103c72c82751fee0c24383824185aa0904729440f9cca01f40808dd11cd2085473391690f621ef417880731cda053420788431cdd0a1610a8e671cca39a4142855ba2523962142c07d020237448b487b121b6077413a8707232a397c737923f0ef60a1486742159cca39a422f81011ba20f6c30382f100fa0194009814d013645fc72c821506ba396c15891951cbe0a147378e61247e5b848798765079220f426b852385aa0b5c896435d829a4f243d9421585e2053404d917f1cb2399403e82151cde0a1c073806f1ca60c248b08e5a8613117c0808dd10c0e019472f835d1cc248fc16b96e10eca3fda178c0e50a45085613e81011ba2181c3c14143ace2447413340c986c2398203ec07d1cb2171473285cf0cbe39ba03ec5c505064d2c9a6920d00fa39a491482af04ce191c848956080fb17140398e6d269a396c32f8e6f1cca04046e88215061239aa039c1011ba2004c0a6886300e6171403e8e590c3e4d2c3958e57007e39942e383e11cde01ec23b84790e26399c73587af2c4a397c27196652de501f6b66807380fa22f403e807100de17bc83b80730d7a3e2417f40739cbe01f403980dd21e901ce0808dd100e2396403780731cc209ec2ad407d85e217bc03e85e700fa0bc473788630bde04046e88013029a45fc22d8e651fea1cbc734846f08e237c47338e6b0286447472b80c902aa01ca0a1c1011ba2024c1f087010e0a050c039472f820237441f088630026181c0648e57223a077c35e92ff1cc6137c02087b90e3a494203ec86300fa396430f934b1cae1cac0648e648e5704046e8801304f201ca2f0d09b044103260808dd107c200fc22d8013029a49cc03d8e670e2611d43d78e6b07924d14b3f96f280fb0bc47378863020237440a6827d0192039c03e8e6508da121a064c27d02023744072845b01923994243c3e10dfd03260808dd10026053403980c90f6e43048fb815485e3218c0808dd1029a01a41438e6901ce181c22d847708f239947338e6b22d2024c3db90f321820bc4939803f1cae4d2c2438e5885e3053443180691cd204046e884771cce39948b487b90e3a1edc86090f3012611e4735845b07e6181c14384871cb2178492881011ba2004c0028041007e398c72b911d03be4bfc16a82f12e01121e0808dd1029a4ccc2438e6105aa1caa311c055208917361fe81028b0b004cae144e180aa47ba26fc45f079e4752092ce651cb2049472b84df1cde1fdc980412584de01ac303845b1bfa39bc23b84791cce39ac049837507ae049487b90f309b20f0a092c013029a06947298101024a3744b1287b70f72430438e85850b99137e14a80e5029a49649798dd0862739bc23b8e6708f239ac1eb83750126075c035860708b6004c0a68dbf0416077c0f38e571cb609b411f874d0e8a1cbc87b885f0ce61dcc87992f907860f1431196f309c2137c27192791ca60c4c3ae474da66a1c060d281a72de9187e0a691828c1300fc074807a8bbf004c0a684d709ba394c179815c8b0b0b540aa455b9ca6068c304445387be435c8768e6105d2394c98784dd0346114a145c03f04e65a7c98f807b1cb21c4c038876d029a09cc97c931f1cb6589c72c41f79cda397c0fb828b1cb9103e14885db272d0a2eb4f84730516156c72d8713081e396414890c88ab704046e8810708e6004c0a6933f00fe01ec9878039008200fc8e181571cc6395c17682e107ee16dc4b091fc881f004c86987612166171416a91c31ca60b5c1a7d1db1cc10a2e0808dd1020e11cc0a68099051a36048d480291ca6399498784dd00fe4634b128e671ff617143b48ffc83ef40c472f414f893a1534250414385e61c02092c013029a47fa039d30f1ca6218c3038e69029a01cc03e8e6507c203a4092922503a639ac27884e310de125c5094125ad3e4bd472e407d9ba25a7c72e80bd002605341438283050239bc72c8e5b0b921d843b587b91cca0f8499e807d09ae055c98740c9829a03a43038e6910c65a7c72e90b51cde039c732846f01920dd473340c987c24bda034c1092169004e73280c91caa004c23584651cd6149c7334013804a00ac0a681251cd6053c0098e6f08f2039c7948e65069e39641eb802b004a004c73781251cd657fc72e81011ba2400c2e280691ca607dc033855b029e050c2ef8727034647e47304013829e0494735828b1cba156c0348e53069e39640a181f71cca173c00992271cc10a2e732834f1cb20494735814f004a00ac080919d1ba21fdc734414f8ab60d3c72c81251cd6032472a80691ca607dc08585271cce024c0a7828b1cde0a4c73081a322e50a2e0a780c91caa049473585271cce156c1a78e591cca01a472981f70b9e004c9a08e610c420a2c72d414f81ca156c0928e6b00d2394c08580bb0c0e5a7c7348e5d0c3e0a1c140814f1cde396c39f87bd081d0d3e0928e6b069e0a2472d82911cde02440fb82831cba5a7c0348e5300ce0a3c73081a30e621f04207c0c91caa399429388431ccd0d3e2ad840f1cca01a4729810b006204046e883db069e17141e487b520be087c16a939d2a19156e73280691e45103e0928e6b004a00ac8ce8e6882870094015814d01d2181c07384711cd1049601881431cb2)) (q (ReplayFast.packedGroup 6 0x1c72981a3000a03a40808dd100ca1f94389807f00f600fc73140c99cca171426f407f9e52001203dc0071ca6068c0808dd100ca001407487e50e26033406580131cbe0b7c17580411cae01ce9788e648083077c97f4017800e394c73081a3000a03a40808dd127c214cc003c005020a399472e80731cb209bc2c284d7000e1c4c3d790d3042a010403f820f002e0f1a020c58509ae001c38987af042a39740398e5904de434c0098e6908be0f0c00b820d05aa470a003c013029a05540808dd11cba01cc72c858509ae001407480cd0196004c16a86bf019239ac27283df0c1201ec72b8041000e415497f8e62819309bc0808dd1000a11ac79483d707a6174400492390ed501ce0098278800b0014732403f80820f9c9284007802605340aa82e11cbd0016009814d000e0314002401188de0752003c0111cb200fc734807f02023744039826f2d3e0f7c37f4005800a47fc003407f8b9e01fa003c00500de032423280071ccd032601f8e6900e6004472c826f2d3e03dc18b807f8b9607dc7374007807e39a40808dd1029a43841ef803f1cd201cc0088e5904de04046e8969f263e39bc0fb828d0b96396c3b0876b21a61ee438983c70012587a002c03f1cd201cc0088e5904de04046e8969f1ca6397c00385c500fe39bc0fb886307c2121c2358e6b0b0213740028e6120a20d7c9fb400585ae084c3b390d320be1c4c9ce80052c3d01fe0808dd100e6004472c826f2d3e0c42003ce5300e6004472c826f02023744b4f806500fe39bc2e7846d062e22fc83390630fca001c0a2858280ff00fc73480730022396413781011ba25a7c0fb85cb07c240dc7338ffb1cb61d848698713023d00fe03980111cb209bc0808dd12d3e05343fb812507b6117c73786ff0b8a00fc72d8099051a039c0378e530192214c03287e521ee457c39387130eca001c03f8145041903260d180c91cc100fe0088e5902023744039826f08be5a7c1ed86ff0b8a1fdc7378125007e0d3a064c1a505ed00fe0088e5903ba024422f81011ba20f6c039826f2d3e0194009814d007e43dc393876509ae148c106403f88be04046e883db00e6004472c826f002605340d18e53007e08343b590d30e26587c004815709ae48e201fc1a304810046039969f02023744032801300e2004406b826b05220a241478e6f1cb6398404880c91cd2118c3388e6507b6157401f8e6d1cae077c30282190b8a177432e86eb0c42397c7358e6700720a848168e62843304046e880732d3e004413582911cde0a2472d828f1cc203247348e6507b600fc72b84630122114c72f40c9802201cc064826b052239bc1448e5b051e398410c83cd2d3e04046e88013044e08cc389807f1cbe46b4987423381225a7c0808dd100ca1db43d287e5034e067c19f8e6b1caa08cc2938017108a399a113c291296e39ba10cc1011ba25a7c1e686211cce1da4731804100f61c4c38d87af0f020864873829e84330f34329864f23aa399201fc09100ca00fc11f81db00f61c4c38d876d0f024be489b8285053a0ccc32987e4819300441448e5b052239bc039969f020237440648e6d0cde086472b876f050a18843bf8e670e2e1da49368e62843301cc00882911cde0324736866f02023744038801303be0864b1c8e6307da2dea10cc1011ba200441448e5b052239bc73386211cca0f845bc40c99cca086442080110512396c1488e6f0c42086406480e500e604046e882271cae085414542278b6e43b4a788618843304046e88e6307aa032400882891cb601cc14a821921da5bdc72b42198202374473183d5008200441488e6f08da0a2472d8091051e398413580732d3e04046e8968922bd032600882911cde11b414480e501ae01c4039969f020237442e285dd0432032473381d51cc601041b883d524e103267378e5b052a04046e8862116f20f5473180c91cae098411f8b248193004c72f803985864bfa008c071029a004473490e11cce39940088e6900e2053401c8e6b08e2589c0738e5b10c607dc0644039820237441ef846501260044734807100e65a7c0808dd1007207dc73782730e9a1c148af85c5007e4d0c72b403980e604046e8814d10c6039c2398e6f0b8e09cc3159036802301c403981011ba205340088e6d10c60fcc07380391cca1574737831308f211dc1138e6b1cce0b54380967f09c609dcb1280050f721c741e940399cda39942e2845b020237441f980730ce65a7c0a6855d1cde11dc73391690f6e43cc3c087cd0fc215c40e9835105460a9472d823d1c2900460398e6505e217142ed8e6f04e619c4008969f020237441e980390012010401f88271cc6395c3db85b703be1e04104823d053d0046338845f020237441ed969f0e261c743d787cf00210bc67328073052a04046e8814d2686395c01f83d30e361e04a3f822106264e5a142c26d0f7501ce0398e5c819339bc31088c680e74bd4039407d893a053c250864924fd01ce2ad80731cda03241788e650202374403e8e6703aa398c1ea8e6500e639b417880c900fa399c0ea8e6306e207dc1428e6e83ab0fdc0ea407d9cca01cc06481f71cde11b403e8375042a0f143d890db05620ab4140823d1cb607743bd428588da4364b0c81dd1cae485472d421582020f7c6e840c985e2399403e814d1cd2085473382851cb602643d9917f1cb2) (q (ReplayFast.packedGroup 6 0x340e2588f8f0ac2340a379c6510de53e4664e850b193d34e62898d389b0f36b42868d86949329143198a4899d333a432d8cea9f13155c0a0870a9a07497c2764cff99fe18cc6814f639ec6294c3198a5c9ec718e43188a5089d712c4971925f09d50b7616e83469ebf03fc6d847618d1e1a54b06474386360c6408887430ec13ca60bb85309e4f0cf488c4f23867a4222783c63d29c1255e0838956881f17e420746ed8d561bb277dc30b2dbd32ee1ec8cba9def104c93d4ef18c72580a76cc1af24493ac62a1946a9bf300c46fc4eab8c8a4a7a74ac46527d139ce084885283d3117c0f44e6f8c92420a736c255211539ae2a895349cd303acb404e6788de4b52732c47722c1398e0b0962c9cc31364b154e5f8dea507a72ec5452521160e0c885829cb70234b3d4e5989525aaa07ec0fd2d91395e15c95089cab18ccab54dfb8d7e37ea729c633283138f6194951e9bfb18c4a4d442d8a7610b26fcc01f2af137ce2a395b29be31fe4aae4ded8a724a62400c6331001378e15f94929bbf15dc7df4dd181f249da4bac0f912e936fe02e908e822306740884dbd8b6e185ca29861c9b77090cb474db9851a4a2a6d8cdb107be0f5c1e88e3c9b6336c41f583e31c8936c67f983f11c7535b62a58d618dea1622698c54d0c8a12441d2844e8edf1bdc3b74d27a24a16aa68cc559129134360f0884695bf154c9174aab8caa20ea540c60f11d909060d7824094ff193467143d38c760f4a516c593277e45ec2f14a29843607c250ec2b51041284615b908093b34c4c36249818d32504a4b0c32d0c7a1c0a4abc47300e525269cf93cb28dd231e0a28e7a90e75a6c24e858890bf217c6dd865b1b79217e32886551b71214e23984a0908b43bc0aa48438ada56ba420c69b0d3a344241ec6390ca250d49c5483ba6ee19d2413c65504251fe63fb85032add1fde3fb85070a2634323fbca1109f2284a3f0d3e51a311c1e3838e731ced1eee25587b7916e1e5e2b092168f0713bc089921c8eff1954a0a96450ba9178617e82ff051e17823bdc3471f411dce183922a8ee316cc30b476f86161d9e165868f0da11d96a0e87e68ec716341a7475d857256fa3a8c2b710411d3e2ab94328e9b011c1c7967501451d1619a91188de74284379472f874a5a92395c72b15020c8c53f472b86520c945554727865a0cac5f0465d865a0c9c5ec43878cba0e1c5c24707813a39cc77d824b1e0d1c160108031027d1c060689218871300c401a94cb25420eea1c3c3890cba0e1c5ba46ff826e04c471f466380be47f232ecf270711194e32895208c571ec438a83c3017a01e230fc4670815182602e8059033108b60ee87710459181e11581e68c0b0e34a8b45df8c4e4d9c18c45dd8572578ca9b45d1a52a080c0ea45a9840656322c2c05728cd160e07c855d80ae02ca2adc2bd02b114ce101820d8dca083496582d08a4747a43674487ab361a5a22dcc291865114e22985f10bf22dd2229cb770bfe2ec2207c5f51769001e0038db1081e18042fd8dae881f36c46da859f1b62554a1eac031003e0822041c05301050f4e2408674878f18cc9b143c586624a3a1afd59b05a10d764c085be869f0e34331433f875e377a199c5930c1a537a18bd6692c250c4e100813705a10c4615c82cb257208040a8803686130d543d185410dbd0bde7e18f99062a3d2a178d51d0ced0b7e15c830506da46ac17d42ab85320d5ca858676851337b414485130a323582152d6c31ad90a8e04d8475264d005e00b8eb11d2a08fc75542a18dc20db2144cded0512362a145c49120810a266f6850d1ad10a167888eeb02be38a213cc279200e19bc7db42798cda19c47dc427384e6293451b84f5148509de13b8ed902ca37ca13bc16302c2378a139c2732a5628b2139c50b27b909be50e8a210a1628a2120d0650add08ce346869505f9089e0708220843306a40e642158c921272109c6390be2163433a89490b4501060388040841f12a4b56420d87420ecc265958c83ef0cb43218ade83cf18c4a5e41d58c8e17020d1c68b0d1a41c20cbc383081255ea0b7c22b056e0cf41928318829b0b440a3c3832c0104960f985a8823f0ca4a404101840204f416840c981fa02c2063c64926e101fe349868b05f501ee16582d3022e015c0cb80b30aa204fa03ac461034e1f92039c293265900fe4ec8337067a27ba00bc0171f22091c7b140178496090c7af401385064474b1f82aa800f349c9918d311a6d00160038005020a39741388e6104da396c1398e6f04de396406381011ba2399400987130bbe4022009c005020a3974732800704e239841378e5925e25bc2003c0071cca05bc0024007800e004c1af8e5e8027001c00280d1029a0d2a003c0051dee001407481011ba201940038e531cc2068c00b90f70eca1f9438980131cb20b5c9f085d100fe01d41e98e648027004c0038e531cc2068c0808dd100ca001407480170fca1c4c068929b00e6395a00bc013000e394c73080171cb20b5c44b4017a332004e73080171cb200fc03d8e630026024472d81e70126399c00280cd2c72395c00682d5000e394c0d180e90202374498780c880e701cc00240c9828e431c872407b800a3bdc01f808f1caa024c73380911cb60014794807b0f5e03249a6407b82023744389926d1cda4d3472f85d90d7a0b7c2948696807f) (ReplayFast.packedGroup 6 0x1a8c46485f70d8a20cc3d1882b217a24e447e88910406191c131822903ce230a47ec8fd117524e646f88a291fb232401488a928c620ac3f4858d0be643ac1c1859f0d86171403686150809207e318881e912b382478e48818c7218ec49c486f8d2a4a32435c0af0c9209a2434c6472b0102ee05d807890ab18fc2c69056852f23f4ac982971102250c435885510d221bc44a941710c121a62a592031ffa17ac47f88690706585c43c485591fa250c43588a300de257425492c526325004ada813b0aae21844a4885492bb0a5c47e888112ba22e24a1c8fd052e220447e88a300e201bc4a1832f05f20cdc4304943928613e4437494380de4c64a00855714fe1c444a1887892bb13fc43749438bee21f244ac8a301ba036c16a8337069a225247ec29701b603340e981cb2182062c47e89431f1e25b24a1c2971f8a23f427d895c91fb250c47e86a711460334ac9806d2632155c76c84070bde1b144149015273d23f67e294170a2623f24a1cfc50a26141c4a150c180de01b413b4fc581b60334037806d039604ec13b4f19827621d4b50489580de225426e8f0c852f49ac14b9592912b01c40378f1885371ad43684297912a228c860860f01ba036c1a688c901be199c06682b1079a0cdc038806d1f423f147de8e231ee60a5c14d931ea18341a44974f19acee3c6285ac54b0b1129fe0388f2128a217bc53f4fff8b1a17c42d14ff98d3650e2727c325064e2a4a5e2cbc51c9e3fe47ff50b390be3fc27c6c6930d1e1a542f494ef1fe932ee0309248978b3e3465d8e48952b2f141968a94a1430e942dd506d8c220e9c36686e10dc64b6a835c6cd0d1616fa118c2310ce9370631d8dc09ecb55fc2648dbe877f4e2c1df95549ebb3d74aa88f6517693d765e18f5d16f9408e1dd83b70c8a500a747c08d01263a3a801d6e5029119f6328867c9fd311b41e44fdd8d7e13bca0086951c1d3e8e34d869d1af53e5e048808d01263a9a7a4c6c304e53c462a584d49dd740442694e0fa9ee5682704c4db09ba3fa26e5c4352ad1351e26c8f0e98af1a5c579c4b9096e00da1bfc50b17310a261bf95e284e70a24139428b8c920a2a573c3370656455a4eccbc316520a645b547fb8a861bd425886b70ac2400c2764781835e16223b6c6c5105642f44ec823f0c4d09d63f490bd10124e2c210937e845f14e46a341dd83ba09d4117475f9c12388a38dc6110da51886a158da8884b1a6488f43858c1a3daa18ac477082d0a7e8279564853b02649764285811e1d7a136c4db02210956075931e84a3033c07184a08463109420d8624845b0e1c7e6417d8a8214f4567414395e614fc29e8ae68243048409589ed09f2278a095c4fb0a2631aa090c9e118ae141c6314067857a470a009c2cd057a1f8c8e183851dd63c44033810d0026025407c81211f461f8c16982cd00b242cca3881e3057a08f412a90a11f2e3d24048826d033a0204714828501e204ac11683151ef601c4876821f0b8a0a447ee8143228e11b47e74143a1b608c43108fd72c723f3c7e5846d1c1d04ae078803d04da372c7df90a71ef6077481187130e2a1c6c3b690c50f0244dc117812b053e0a74193863102fa455a090c013070a03b687d82d280270b4c7758eb700863c440868385002608f416682bd2c663d240bd81211f4603b485a4121870a004c16682bd2c663d243f1823d1e22096c128814320d63e5c7bd90cd045a3efa009ceeb1d6e010c788810d070a1fec7d1810500263dec83590cd1f7e494c39f90c5024204aa835d06b05091fee7758eb700863c441c282952182078470a928b20da3dec06880e11f7e0b5c8648f4902f61fec86381cd0df20db23fdc10d0ff64352864c38524ae0b32860ceb71dd60e147cb90c1024305ec7a4963302420b32863d10b0509430612180ed1dd6010c788810d216b028439187370256468414250b3870a016407c80b0a15f1f8c1a34385a18e0e12850d25701b6151c77b959a9be70e5c6f94739a0c204421c2d0b51dd638a401e82d30fc605e47888285021a0e14850812b1e921ccc39c873d0e921c648578f7b2276408c7df93051f4542be85396711f7e48247cb43859dd600f40bc810d02561ce438c87370e461ccc03282cd0d1e1a5416987e3031a3adc04680eb1cd20284051823d215e42cc7d18fcb228244741c28f9726ae3dea850c2cd057a1f8c0bc8eeb037a0554788810d21823d240c68eb7008604ac39c8719218e38a48508e68a18f468416950c185a643048d08e28a1833bac08682d30fc605e401e812b0e661ce439e87490e3243047df913b24123decb388f96a1830d847d19023214e3dea85ac2cd057a1f8c8e150b383c601841048fcf0b6e0f847ed50af821a03b4021812b0e661cdc39e87230142090c7cb8e152d0e3dec9298fbea1430f7c7e74a1b89ae52cc692850114353a96048808d1d493a5674a90dd2c49426e34790958d2a13ba847d1552829422ea598a431a42145c6c54c1989b2136c78c4bfd97fa35543218c1897fb190431f8bfca0cf1904831c63f163140deb568691254d40c634d86392c79207634d881c8f1b0cc43c6502d803a5a42804c33520113b6e2b492ba9bcb37940b18edaa0130d548939096a00f1944318936aa00706ac7fd4afb866e2bea7fec4a925c93feeb4d81ca9fe714ec8ab4fb98662455a7dbc2b104c1)))) (q (q (ReplayFast.packedGroup 6 0x220c4ee8fdd0a321eec61f4a198456194a50bc13b0aa63cac26749f18df6409243eca19142e21f41938ad915aa513c84a834890fb220c50b86a7192a21f44f885190a0e324c6488ffd0706407464b4a19acaa220a50bc883184a154c09d89dd255a3f72441c8411106285c6958d37188a326c68b86ad067a2a0c3ca8a18950721448454a19867a1ab488a8167143214dc6928f8f1a4234d425392df0b1e1d444254a198c7220e480a908a942f3d7466b888310821a8450c8a171a2230ec68a833d0c722b6c541879510a234a2541cacf2d4e2fbc0be853b1a0a343c37c8d131cde08ac5414bef9a2a5aec3288d1295b730ec19e928f1999286664795a909f2150c64884eb8ac213aa50bc883142e395450c488397de220c64d832715b5220e5f788828fdb19443f64befa0ae2fba50bcd110a26285a441d0c1064e2b3c2898882a183323c28989f0a12b194456b4c25984a0c9c54b508ba5be34d266bccd720af071ca5f4d29a5be344a66bd051068e3d7430e830d1f852fbe5f78d290a26335a694c9ff064627c25f7cc8f0646333245cc8b917de34a2828ce41185e390419e8c80a04f07b411c48c78d364d9204fc09f118d404e29d8424a02301844644fdd988a141c61e4fd787064c727e4c4a91e092ab634a92e4916b232426740df89a6037c25784ad040207ec01b45db955a22d464045d78bb6175cad34fc58356056a75bc0d301c6072a759ceb71f8a107c20d8eb29f8b3f242138eb49d6f3adc7eb84231f953e962a9813b113a52e44388061271d346e6958a170a0e346a683c5071a0d0cc619887851421335e64d832319ad3e1e931966e9e5704ec795487d90fa326a7b2c6910bd93cae34a94429e431c14168401b80363d92775c01b1dd50a7600d829c9e3b006c7ee4c578036315a579c01b15e5383e00d8e0e9b7f006c6df49578036255a2d4c01b0b5114ce00d853286bf006c1af45d180361742151c01b05450e2600d83888623006c1884e3f803638fa782c01b2a711bfe00d86fe841b006c10644878036121a2eec01b0bb93c0e00d90e09d5b006c97f4039803600e273ac01b2c7101a600d806880e7006c0394c37803630da72bc01b2529392600d96489b03006c6c042a780360a9a71bc01b2bfd384e00d95e49c13006cacf4dd5803657226dec01b1cad35b600d95dc9933006cad6475d80361d72566c01b2b1129fe00d959a9437006ca61496d8036565a249c01b0925257600d92a0927f006c7d2493980364c0a3d9c01b0f6524be00d93289203006c99748fd8036458a472c01b20a1233e00d902681cf006c07344978036125a01bc01b006d232600d90109187006c809430986560c2245ec6330c7234ca45dce13157a0cb45ed48b98c8218e45f948b586460c9c55e48af8a7e14f456648a99d5a19d2297d2470a5d220632492e890fb32542fe8c9890f3192405782668fdb1c3431c87ed0ced2186353842490b30c8c7fc434d8a8a595a13bc299162d036e46f950b1e0d033650d908a80e30e743c5406f803604dcace406d820a501a031c21b2a9d00a60898156804f56940ab401b869a006c3b78028803700a41a6830b003500962f8964e803707cc014834d0dee036c066806f00da006c013802510b21b4482682770d1a1a7c2f7813b039a152c97286e7070616dc0318861213a155c104825b06da0cbc378884b0fd2220445d406380520d3437b8025019a036c037885900da09dc09d81cd209a1b4434692e50d6a1a2c03880631b7921661a6892f00520d3482685ef0dee1b4435a868d004a07cc2a592e50dce16dc3178858804b0094497834c804b00a41a686f7004a006c368868f038e4dea43bc59128412166014834d0dee21e443b964f10f909f69838e7484ab09f412a45eb86e20e3a1a6c8cf1152233c1a6959310b217ac28988ae8bd72164467854b0bd6141c45a434d80de23241a688b5263250042ab8f21288222f2456c645238922062d588810c7e24fa454c8b90a32216206fc0df05a1228e09d928d0d2a5a8244ec13b251a1a5426745eb91fe17ac30a47078e0e0b42448c6ab2d712006350854108491fbe115880083131fbc04f8759031121860148d6d07ee539a383c69510e119e62a292c2883b37540b18706877f41d43468870852f4254181427588be0f0a06fc69509a503763238448805300a413a80dd117a0a5c06f80dd005209d445e8297069b141c42c4297919e183c45440df916a01bc98c94010aae29fa06ec29701ba01c42f380df0cc90a5e45e827592ba22ec13a8297083a0d341df441d81b6033435c907503a50d3613a829701ba171406f8667069a17c4464434d81b60334038806f03a6596c20e834d1e0a173c795434d81ba036c1a6806d02c613744808e36883b01c4037806d1c92058c78143bf81ba036c1a685c501be199c451887d10c217c432a83371fe10a5e47e88ce84eb23f446795930bde257414b80db019a1b2c45d858d077e224413a931503950efe4648639114601b419488e5127219e43cd847b0fd210041c190ea84eb564c456895d1176232445185ef118609d4191889c84eb18e434d806d0c9e09d440a867508f610041c196c5083a0efa4aec8fd005225744548611119d257647e88cf2b2601b420283a7074a101c06680df093e596c42c88af09f622d24a1cff11f0e172c7f648fda792) (ReplayFast.packedGroup 6 0x150451151e99e1a058c71151df9a7a150457851db8752017426a4c598be628ea5f1c2b726d127964f2851318b12f565a785f316a12ade28989b6947b28f45f18ac6951b2adc546832717a92ade1968325156d475609d8f19059a46b61d4839914fd33b635d84a90f064ab2279c843096233b427951ab8d2a55da8cfc2cb05a604dc53f519d80de0b428ccc06f14fe0b3254cca990a761504625519593c214fc4c5508d8dba4232117c22f170614ec535518d85964634166518f8a262ba28c6c3d52dcd3c8615d8f20a28f53644614a99953214e454f4c47a92a2bf254dd147188e150454d51478a7e14f454c5141a28e14fc8a051878d764efa8c1cb890a8229da8bbd17726a62e421f4c3e90bf529d653a8541170d22be2b08ad487d3123c36185ef07d222bcb59887ca2ff1aec2548783116d431e0ff88c89de70ecc1d08036915f22bc8c183e9091e1b0c43e88631c77154c09d8d4d113a133c25788ce915f17bc8c183e9091e1b0c43e8ef3115e0fa48638e3b17e21a6441c910507d22c5c5bc816f1689431e58b832d14d1342e2a08d0a9c770fa48bf4c53a1c24b12525cb710a0e26aa1f4c3e90bde5acc71d43e9a18e292c8c1848f0d86220c1f44aa798a6150455350c79496071c1f4c60307de0fa430091830d3217bc8638b8b164e4e1c53c50c7976a3bce2c990c69497180c28d8515149539161d082bb1a2138ee3018601176915a62b48ad49c0f381c7798e3b07ca39127e7d5a31c520f847e74be3865a2f8a8c2c6a10ddd460e8c18b6f2306180c5cc51838a1e144c4d54d3394f20cb45934bf3866e4b7a5f8cbf11a6618dc5f9517f891e2cba5f8c6310c7a2fc28bdc53f0a7a2b928bbc53f0a6e29c28b9c5431e5145be193832514c145a622283b48bcb38fc2f251678bde3e320dcc113037116ee1cf85ba81f7099c13180fb0ab90a0e9a68282a25b55fc09f4db786520c8c5894c1b983636da6b2c4b51ac9449e1d09126a18f0eb42dd509591921332709d3910b2e384a60dc6310c7a306a7a4ca5d0c6e2752690cd211ae214e469e4d218a6e5372247cd210bde3d2424790950bf6223c1d3912f08094256690848f10c60ae4a6484ad095e233c8634a2d8aae59f2247c48f225a1fde2899162891f123c6908f490dc21b942f786bd221644945168588891f34847a487f7091e45523fbcd210bde500c43185930eba3dac30187f69ed72e6427c8ba2891f1af42f790951ed64efc2479176a2c72e542fb8b98a2ab45545c78507135d455627c85131361451e5bf854114d9450629e8a6a9e933d242fd8d21228e0e9c89b91a12281452e32394eca28f3d2489d51419e9217ec69085ef22760e9c202513b86fe17dc152437f86fe2eb289bc8630bde16fc1ae8d518b2a3542896c9b70bee26ea157c0d124ed0a0e110828304c5041608282aea2532ea429b8b94a23f2eb429b8b98a01f403c5934db79b6e18dc60e45fb8bf61b0c77a45fb8c0617ec5dd4f499a4217bc2c991291e920e9c2df91a11a42447c8948f490bde0e9c2014f499a42447c8948f49212b164c35e88630bde4efc10d9095127e28b4a125095a12a16fa894d1292965431e2c986bd10c617bca6883b30742527c86351299a42164c15c9390a2171af488551278b260ecc863510b9ed6442c9df511fa23e3482892c4731ed5447e35e85ef1ed64efc239910b843a1992429d25b10a516a668885a8a20f34442694edb89523b6a86bd0d70a6e14e45bf50d7a1ae2e4283dc50b2a01359635f95f69ac7233c2ca875c9aa3165c6884ca181a6038c0e84bf7a0f655fa545d4731a9e2fdc6a8865b0b22189c1158ca0945f28bcb5f8d62947b0ca41958a8a946328f46b28507146128f628984f9147936261cc8acc923f18fc48f472b8e563624193832d179d43de01a8023041143d6726847521c1439ea0582f8908712c44214d6b9ad626d2872c2b9060a584cb3582faa1c312ac2a290dd9e52436e08a8530a1b3422c17f50d78a6e14f45c150d3819e543a867c32b156143262558696a18f232461b50c186564b4a84ad1a10805422e15c82e52296055a82bc6910b3234442674fdd8a06146c4d84d11827a3442737c56f036a14c2692c54b0d22166469283b925c93626195872a9a4b5aa42674d218d865a546c486bf1a4217f436188630bde39bc7ae8fdd1a4a2e627eecd210bfa3cae28989ba9cdf34842fe8e59975a14644dd4d899a4217f469bcba30a0e26ea695c3052cb134a66948d890a0e292a694c51909fe2902690c6c32d2a1b0c7ae8c971a1e1afc43185ef1a4234962a5922f1cb24f7c1cc8151006e38fc66b4d21936a345e2898b929a2b5bac38281511e39344e2b094789a2304d401b4a2f8a0e13e45174d0f973e141c4da4d05a5be2eca66bc21b2bd9326e57985dc992f2e9c28c89b4992b044c17f4c918686039a647ca970a8230e2622c32b19e912ce2598f049877045409f4c25919201c2457ca690a822db20bec8af02fa34125f7c481270d2b6e100803695ab12a456a4ad987063ff256ad4c1116d2b3e2a1927e95070cb4a40488382763cac438470b828a0adc19e870b21010c6e19e9015220a0c6c844470b8f0e2b54385431b8aae0c6a43ec87d16f91e3657d878d0aae2b3a43ecf5d15062d1443e8883067a425c388882b15ab155c3c7831b86362b3e0b38e4c9507)) (q (ReplayFast.packedGroup 6 0x20ac3f48327190a3ff41c1938b19112b0e5618ad9158d287e28c8513143a287c67285130a322ba4195829115a70cdc9474a1f8a32146c2838a1d0d4e0a4434c8a1f078a1b144159341040640dc55f8d0921822b4a9a0c6a70d8a20cc3d1934128de2b4a9a0c6a7268232dc901946910c214d4570948b245d4d061958ab2943f146428d8507143a1a9c1488cef143e334255fc203074e4c0250fd203157e337431a8c870849283e50f8503141d320e4cb85031321288e31986351445287635382910d86285c3628829202a4d046748c830d4e0a443628829202a20ac3618a170d323d8c5f98a530b1e40749a284bf14394d1635386c30b1e553480f4bf397e628d29a0d2db2437080c8d5954499d31a9c6418291078a144c3628829202a1b0c50b833725be32ca641c9a90d86285c2898b5c86931a9c14886c510561a642c78c8318621d441a48711094a486c674533f8c6a26021e2c32307894cf667788ff19a12b6656c901c90431b1441586990b1e40744109239870648e299ace6b05994cce5d98639177d4cbe78c8cba828f051cac5532d94fe0b2a994c59312454c9e04191032b0d4c8e10191ab059501b6435806d10f13c6678c9379074232624cfca35188a267a666c507199948e625292e494a748e4529531f874229fa98ed3b11baa031a65dd58b027632ec78c5319a8de2c22989cd3b0a7235ba5fbcbf7027d4c3e32783d2a3571a3c8d549f7939e37a44fb4e09a6ba191c2de86931c114c1e0f9838324094c16195832915093826a758e08a60718dcb6b4cdb95862f7c96992d919b523d647a8c23254e35447c55301a70617440ea8693020116a69ae86472be657a42e183b30b5148860759220867f1a5419f52ff8d8621f2198c323066136ee0758dba871300b41c452f381824bca4aec5bb12b9286e50d90c7a6f2431a8eac60d28bd3b6e9bc91d48ad33b6c2b451878c1a461a71dd3791c75018e2cd80629fff18e47ff489d8aa622720d1c61103453bde2a38ef69db3041c76c4df9806637e22ddc5950b753a3e0478e8e9f471a647d152f984d24bde89982669c3b18e470e46058c7e18120fbc54103ed42ee15c96ea88db11b485d4899a7aa226297ac631286d488602392208fbf06843ef4dbd8d2236f21c4c02107114bce05f93d094b728c452d52f18c72594239ac1650e6910b6321842c8a674d7429945d1a6ba174243bc6af10ed326664c919ea40b21e4aac957aa19f017c9024bd7acbe58140ac4ab997ae0cb41928ab89f8f0c9c53e4bd797ae0c9c5474ccd9f8e433c97949c186520c8c4e049ff999a144c28789fe999b280428d8ccc97bb4bc45ee832519054bc6194832317a127be4f7832b064626324e1d2f117be141c4c7832d13851c9e3938ac497bf2f7c1968ac293df263c19389ee990f2b141938c86a5e73f1c6424a1ba6f2286a978c329065626242838a8699172f741968ac093eb322c27c851313e9322e4f9850719552b269788c8b064e2b22978c32b06462ae251fc51b0a0628fa976cae328de31424ceca270a82267287ad0e1082e038c97090f4a5b71a843618f6b0242558c5f98a0ca5ab44fc02f83bca597425c3f68830a58711cc24e52bb820251d295cc6bb254312a490e529f8d2e44fc2649606a5370ea49724147828e3c6294ccc730a6e31828d6d379114646b494652959ade14ec577529183e60b24a4785aaa4fb19447294e6b8d2a39ac19f4c5b98b614dc636527b90c231b219fc2bb1a220cfc53f5135853244d2508c33d142149e632888151096584433b52738ca23c1a552caa50a7e317a938c53b144149b621286a50d4e52b428c89e298cf0a441c183a318ce2a6457086a7203a311ea4a8c470a8235221d4c3a9073234444648870a4d70a444c04c678d321c0c21287eb0d021a9435385a318cd495e266925709a9496635d84a90f064ad292bc4ad1a21494e2898b94a3d710148f583fea4a329b41968b1aa2df45bc532832d1625491e2898b9897f7220c68b47f795ca0cb45fd43e987d22ad41958c8887d30c8c1938ac685231fdc1f482910bfa325a920c6510dd92916522853b1335343ea978ba68fef0a443fb83e90a9617f4247969319da343a91fc507173d48e652894e3140d1fde1f482910bfa2e4c2fe851313690fa63fb83e8a44f461ca69945ea0f741eca2d8b90a2c7498c2784ab7826a12b446743e9852217dc1f485ef22aa0acc55b9162a437155ca2251378746037a148c2911e5644dc2a9813b255a34a2863c13b11465a8410390c6a26f3cac148848f0d86220e0e38882a0e325fc944897a8567517c904925b28b9096612c82b29187048c467803511850a4690d82910fef0fa41d3913703fe081c43188c90bde0e9c26890710b2a3442148c9bb0fee486c24785ef1ed6461ca2f8291043e077c790521b93763cac90d89bb0d865a54247854b19da48962838ba2a43714645d65219a49e3adc20b44af82b2597c25788709d634b5c96c84ab1d62314c1cc8416a42f18bc9058d529e573cac5cc49eb98c2144c4f55215aa062c6a199c207066548362588561288927964f2850b0a3227828efd1df15de14f457151df8a7e150469d517ba2f6477a904d45f230e0a4488951ff94e615045c251f7891e2cfa6b8cc670a0e279a57fcaff15e214ec6b84aff8a6e14fc57f51f59af213e46c751ef9336) (q (ReplayFast.packedGroup 6 0x1b1441987a3240645fc47f92ed26325184a378b048a1f1a9c14886c510661e8ca378afc89870ad466a8cf9240645fc2a58ffd19c2340447f838309850f1628982b50522263c67583c51961130ea308cfc8693144c28382b50d4e0a443618cf31ace1b1441987a3142e51bc57b42b585220ad41a489db09861c9c4f3850f1316465419588608a1f278428789dd13ca1b0c0908801131a21864308980931b14f44ef8f8f09220634755480193b60ca490d89be8e4f0d2415a84c313c2276c148872713160cac72a472786920ad426189e113b60a44350858f0c6640743628e55203e0e0c1c6882b065207cc4ef90bd240a26fa261c2b50692276c14884c30e4e083c4ef8635131e262c19588008e4f130c15a834913c6140c41089dc89870ad41a4829113ce1a845604349856a0a443618513069204844f288610ac212c4a22872718b90d2626185190a36141c15a8291069226344c9820f1336152c47f8a97191e30e4195933e9337083c54f8c3f1532312c19583a70c6a496421286a318dd264e28d8507104230f24c6cc33185e30d44c4c54b11fd0d2626185190a36141c15a8291131226341a48ffd0706264cab98c4093273ff41c1869924061a84362901d10562a848608c4c869331b454f83490c660cac29a881d084a0e0c351925918dd263628d8507153a30f44c6854125b231224c6c32b1ae218cc4c04989986630bc5638c348987144c4c784c290c318c44f54727a12e20ac85e94770812493a261c2b516650d266368c650c6633b4917954b18dd0ad63938349056a1a9c148898d0d8a20ac414878f202a26242618861132337a44d34861938a5124326865b23aa2742261c2b50e4e263435382910d8a20ac3c787e91322264c194863710c2130c9c589f693270a444e789c11ca9264615a83490e4e263435382910d8a20ac3c789c91bd227ca4c6c9a90e4f0a4415a834919d21c9c35386c510661e8c4c682910d4e1b14af88832931b144ca378a8493130d2414886a70d8a20a480a92da8e4f144c5ae8349856a1a9c1488699069226344c9872713121b14415899b041e267c430853511fe1eec4c8908d25a628824cfc6370c6a271a4cdc6a705221b1441589890d32208464192d3141e265648190372d5a0eb455b969c932738ec4c6c349056a1a9c14887270d8a20ac41487e9202a263425490871326287c3c5499393121a9c1489473132a21824c4c32b065226224c6c3490d4e0a444c98ac11319264e15a8349131e270c14886a70d8a20a480a882b0fd2264c31b8861132a266c0f9940514a5266e84e86950d8655124cacac123dd264e35386c510561a644c492d325b2271a4c7c6c3142d2636a2b8a3a8e4f26a41a4c2b50522141c28d851906921c9c1e2898d0f760ad4283851b0e4e0a4435386c510661e8c4c78beb11be347a4c7c821069126361488cb7041e2fd464983a711fe2b7c29a886106560ca454447278692146428d8507056a1a9c14887270a96263447f8bdb0d8a20ac3c7816f190126366678821874e4b5a393c29117c24cf431b85350aa61c9c21243498a361b0c50b898d06922b1c97f43498d4e0a441a486c510661e8c28382b51042302446f8d8e90431b0c4c686a7052220824c6c6c3142e1a9c14883490d8a20cc3d185190a36141c15a898d131e3e4c5f6498f8522480ca39898f147a2b8493d498f8d4e1b14415901d070648bc29a811f10c20cac544498d980e52cc4e1863718ce4b5a1a4c5190a36141c15a86a705221b0c34c86c510561fa485e8349142e2b0c4c68ffd07064e2c51e8cd325a6480c8bf8a8a931b336c667434999a233bc901908719ba1c9c9698ac4856b1a9c1488a1d06920ad44c986470406263c362882b10661e3c3d1946d131a265431889fa931f0a4450e8349056a1a9c4c78a010a7e27bc21286311415264e15a8349143a0a444ff89931ec6265635382910d8a20a480a882b188a2fca4c9c6a70d8a20ac3f4883113362654319858f069e264c32487ed133d27fe1488a1d06920ad43538a01140e18cc4c7853f13fd2666500850b14090ad63618999157a0ad250fc3832716294a15ac6a705221b1441490150692294c2c7863313321a9c14886c305692666361899904064d7498083a1076629fcaa24999869228743538291155e2b642548a1f13220cac4cc88610c66513452449998a6a52345224991933214544c84a1f8d4e1b1441586992406288c50f832b084a4b4c9384a1fa406288c4cc89930a72287a56ccd0f15834074558c38325ad265e4cc84ff132d2abe4c78a05140e14ec3198a1f8d4e27fe4f7842486930d2450f8513143a1a9c14886c5105627fc1e286a70d8a20cc3d18aae93ff1b0c34c8ac113fe3f449698cd9074a0c349e2434985220d241e286a70d8a20cc3d18a1f0a262874557d46f155d0d2650f85130d8628341a48ce6943f287c3618ab1157b080c9ae870726023914aa24ab18a364bfc3538291157a1b1441987a328de2ac2410c6330b1e0ad6410901f056a5532558c291157a0f1450f8507143a2ac4563cffd24060e6490c4abd8a36287435382910d321b144158ac7040640dc55f8ccb157a176c9694ac78a364bfc14886a7143a141c50f8ac30d8a20ac3f48699158e4b4c56c8ffd24060e0c9c58cde95b3287c28386a7052233c441082b719092b1e1488ac30d8a) (ReplayFast.packedGroup 6 0xc2c50448ed84c2192a448c30b10e203321cec07b13d622cc1ce88910d2a12b468882d0912301ec18589eb25ca03322eec13d21290e7603d830b13d60b2426a85430199090646484d080f7284c2ee961305a627ac03d88570596224472282410a9649fc09e82bb09a60e743254891848227ac2ee89e687b70f6c70645dd80f627ac56380611122215c2ee807b112227ac1208ac700c2152ca99924904120b1c26481e5206a41a493f84451559224656389eb0482152c44885b924fd22464f5807b04822b1c37c90930c3a152ca99966b1476197c93f844510222242475c65f144658dc77a8fe0912358dc4fd4241848203322eec1ff07cb0e84269407b93d60f94b09807b0bba1be42a593c30c2e23ac504887c8bbb1dbc30d85dc80f727ac1f282cb00f61be42a593c3112101ee4f583e5059601ec3238891ac261dbc154c61d1f19090636189eb06a209044be407b85960aec34786952bfa01ec1318a3d2c1901ee16582bb05a604f4349961305524484b6c807b20ee4a9c440861c87cb27ac47683e5040607cc30b9069000e4b9c12d82a1065e2244504cfdd143d255e5ba8b77004a2dea476c3e50406185c2eed4e9019b285c06643e587ca27ac0fd82010136134c1bc92d689a729fc50443e591da08040fd820313d60f9426986e10c920a848169679119217745248a53053618742f389570526444485a4a5391da0f9426982030c920a8419781f309320a6c30e8f5d102222464488b7889a727ac97381fb040627ac14d861d09a60a6c40880cc90a7132c1ce93551a21134e24c844310a62b4a1f2c8ed040207ec10189eb07ca1b9432482a1035a294c269813524ce4b94692861d0d1a12b4464905d01ae19942f144d390ea134a529c20103f60734065909487cb27ac97388ed040207ec4f58ac1158a0f9404a88c90f16160a1f2c203053618747ae820103f607cc56182650132232426691af065e294c1f28890958327ac24c85512bf24252476c1fb13d6096c87d8ac111da4b9c5638ad915c258fc7c682cc95c3096c10184cb058e115495d86bd15592b6624c8e7308862b4e1ce93551fea2822563d2d713d5285ea598a16958b21d42684ac38aa2115a560c2030c3a0a6e37b829a84ab2af40b18f0f1cf6095478b4abd82c63c022e5cabd0b92172c7ea4abd9eee171c7c043db9eee0f6c7bd4ab7936226bc27a89b2955f0a3411a4aad902221f254fc29b0c2d23ae18596dd11d52a7602f912c9533017c1dd4a978b0e456a545c05d20aa1a5c6df859504112a262db8a4c848f3d6474b82471edd2a1e7e08f1305ae3df2542cd1d1b36361427b8d3493d727acaaf4a5d94ba18f44e94a539d662e22526d5310775292688e90a706d929160198023027d28f606880e10399238e24c88e30a1d28ee15c86bd05f60d0c15c86bd21b122465bd8b7111222dd2511ce07178928866ed8e2a943f26f42828ba4943b152c30e85b324fd0fb69fa8e2c87cf1a44346914687cb0fb41f383f307ca38921f3ce2d07ce3f32505cfcf141520ee328883a942f285c28b84fd1485285e52685051b15284e881808305a5281e168869509a1277e222920a84830c2c37b90930ede1b448268bd70d1a1a3c35a89df059a197c8818a13048234b45034a13859a440c30b85b72d5a12646d842419a46347c6978240941738b47ed83db1fa5166634985990b36282668882cc93d71f8437c8df121260c2c5eb86d10d1e1ad4166865f220627ac6978a079e2e3f5471784dd02c6284a4f5ca0513d638ba502c6512852196c27b8d9494032d040a28ba493ff17e45de49fb800e184c7f049eb87be3f523bec0e50ef925f65b3897d13d527de16582cd00ba410a120c55904823f7a4becbc1177e0c2c54086f7239e1dbc82686110da21a344be909103e627fc84e921713ee27ec2808bab0a964b9493f864b03f623c41d449ff8d1e2e5c8c69511175646f46a989f709f627ee0128d8c93ef0094528497d94ae364c4be84fb0a0235f46d2909d25ca152c1d496b724fd27ce7ea8f810b963f824f5cb6717820c2c37b904d0ede473c368955f0d6a185c2da93e693cf2ab416549e3a0ca50ea1f6cfdb1c520fb47e549e1a78a080c86782d293bf0c2c37b86d10d6a1a34826854b25ca1dc437349dd8a9612a495686b70f05276e28d8503147527463f490bd271653d4aaa434989560d241bc8530939f4bf471f8c368f5721ac43c82812c1911a6940952106e611a43d54999933214642898ce4938f2f2429b8bcc938b4a5429b853f15f9270e989853d0a6e35223e9c099012a4d82102c7e90fa6168c34284c683fb3e2c1d681fd040a3baa4dfc099012a099a4cfc58f203a4c1ca02499b8c1a489a275c54309d5264e7c7856122c5263e2a288fe931b0cac194930509f22a1a4c5c0d104752576079807890c314e464e480183f63ab2393c1fb06bd14ce299935d04064c0495f8d4d076629fa287c5bb119e2572261cf11075207ec38343c58c8a4ff4b524349895656c472642b5856a0d244f485070a36144c28c8c691886317c63892030a963ff48bf8c5111fe0e0c63d946118f10d2615a83490522282419b928f06920ad4504832313f10d2615a82910a260f141a48ceb15de0cac5694349878a0d2428c851b056a1a9c14884c30d8a20cc3d1850f0e4e51bc56b47279ffa0e0c2a586a70522)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x295e9c593fb14ad2ab67f183df1c610ece1d9931e95570fac1e88e3295273284a1d4a8ba8aa115a482c90515e614b252fc32506523232529c0e5289518865ec832317cd0f867f88fed07c238e21f2ca490a6e1884a1583e4949350a4a164a018b92171c7c147838f0628046da4a339d7e3fbc2138fe488b7116c19e8c2919092816502942d09ee364c32a8d989447288c1eb83f11c95288e72883df200126364c6832906562a4a500c6390c7e357a4f1d6db04c5255e30980072165248e6188335066e309a475c8f704562462429d30519151e2e31c953c8f0718ec31c8d548cf3232494d465d8dea1b422b3c6930d2a391450f44498d3651621f2c6551b490d966a5850b1a790b4e3548aaa858f064422b414fa84e14b203ecd8714bd01ee88182d080274ebc00981c700f6004c1b29659212252fa03dc013038e0d9403d814f26460d9403d8a01029e004c163801d005e032c06c937900fa187443e83bb14450b1e1b28013029e0b7c16382d285bf467c0fd820123310b4e1b28013038621f40a780350066008c169937d263a01f4072823a85a7187433c42c7829e004c1b2836b297e562c12d8448829f053c37b807b06ca473a0a7c14f00260d9478c94be84934bc4519414f829e0d9403d8a01297d08b63af8f0c829f004c1b28cba8027004c37c836500f6053cb09822d0d7e0ae480d8203049242ec4fb964284934aec7fe422d80261be41b2822d06da01ec0a786bf05720c5cb1f961304920bfc0ef82c72b76164c491912c858f053cb09807b0d7e0d9415c8013049259ac17f424980f6584c35f82b9062e27dc2548ffd272641542d88208845b01ec0a786bf0572584c00986f906ca0d840e0822d05be3ff480d8203257508b635f82b9062e58fcb0990bb225a27dc01582ff2696164c82785990ace0a9a0a7c0130df20d9403d9395029e092480d82030c3a3d74457822c8493004c1b2807b0382278c124909b059909261b280130382278c42b814f00f60b1c02e82d3115a07fc56283e520de294c12443e587ca3ff2169c8af231909269ca861b11d508b61da822c829f0d9416982cb0d1e1a543c1807a80270d9403d8a010492584c32e82030026192403d86bf05720c5cb1f83650f1647f45568095029e4d523c5c2492c2619740fd80130c9201ecb1f84a910a61e2a32ec07b04920c5cb1f961300260d9435f82b90cba27dca00912c8cbb12a409a90551516240c104414f8136032c06c814f08a1166615c918c86c7393c32e8aba855316dc30c4249a97e004c1b288f1266a0d94009824911e2186c09a850f149109262a8807b09521aec1249055055218747c682cd124604f42cc82090c924d52154d2bd058e4ca2124c2cb206e0aa2009c36500f6280400983172c7e0d9403d8ac10932004cb09807b049258fc30d88110d7e12a409a905506c64dbc6b14363ac2601ec0f986bf05720d9451e822105f60d8c6a98956849301ec00983172c7e0d9456082b9049243d2560c13f00562ab2009c36500f6004c500c6f7239d19e624c8a0a802752fc24c836515820b4c33c820310fa11f4009467986ca0b3415e82d310ae19e430d8a01119e57cc3728d4c8cf30d941668f8d05a618742db867895832b04347807b026a4a82560c36505962b041018a4895830d941658135027a01ec42b8fc90c36126450088cf074223aa556c2b91a2927ee2118e9493c7472c8eb4993858a198a41ac47109390d961b281c706ca0c2c03d9087297d12ce95f82030d265ac21b2c365096517ee35d8782896712cc4c982c9061601ec2fd830b06d220d4259899305920c1403d93f910fa278c8e2901b13f6288c54bc061149927ee2228a2093c7278c40845fba57a22b4a5f44b393262ab410181ff040e20d44fd807b03820b0c459830b09662b0454b85b90bf628866ed8e4314412ab64c982c900f627ec45b83b5106a0c2c1828f5d144221f241ac993106a07fc103807b058622cc55649ff93fe2f0a556c4b3155927ee18589fb297d2b160ff84b38b2612ca560c8110bf52806a998a0093f7264c16492c4906b0c2c30e44b3906a12cc01b45fb96fa17ec4fd4aad8616186a4b4c10d12d1280630c84991559264e500807b060a264a556ca2310f9294e81d84f094030c2c5008a53206e52fa529c30b060a292628a887c947718cc3188bb4943b00cc1dd447d943a11f42418b8a943b2eb423f8b8294030c1403d8a0123560b42500c30b297e41948788583058a22cc185807b09524e0c09e8a011cae452c50f8a3b1e0a18bc2d98811143928ee03d830511660b141858a3a943f133437285c0940304f49c1807b058a22cc18583051f92287a28aca01137a14544d94a3b893252fc2549383027a3c1430d8a1f1cae16f250fc61b1559287677a89e69403146c28b8bae80f701ec500830b0dee1b440e3868f059a04ec3f04a01940201ea50bc891076a40b48f1813b113a40442674a01838e03324f5c5bf06ba165c2ca806e92fb15645b948918aa615541da439d940226f203dc891158e25f44f5807b060a0e74185887d2bd20eb44fd8a1385222df24fdcbf113cd2246563897d00f60c2c4f5889116fa26ac28c8b7293cf2db458b8b7d14d21504196898091230c2c50e439d93d601ec459839d12fa279c03088c9059222424f3c9eb00f622cc185830527063bcc43e497d80f6) (ReplayFast.packedGroup 6 0xa7eac389e120de1af4634420b82421b0cac3805f26ba0a442d489e11e4204fc0898f1d0d421b14414901502871b0c4fa8a3114be55d4506412182860484b098a1b05220a7c1058513134626ec4dc94d51351082e5cb8b9916ba535458d41218416050c50d86c305220ad40098333208e0b640908a5f2ac64f644fa42d98c1a4824203420b8d860b640a18a1b0522082c15c961329d610b425193910b2a384a216c5550c8a3134afc839d8d2616542cb919c85b3050c10582b905a204c4a75961314360a4415682d92722128a16cc5ad1126395a105c14314360a4435086c510561e3c85e82d90a262ccc58d8b4902de2e5a0a1c39d0b26050c35e820b057210b40a1820b073a164c15c86c3272237c21cec1432c261cac105829109461afc1ce8d0322ed0e7614f898085b326e44d189b71376181c4d3429f94ba144c7d9420b82860ae410586bd0b264322105c29f0d86050c10588f52c260ae4168903705221cac16c85c10d162faa16cc6e113023ac4117420b85720b4409e813504164dbc72b429f82860a7c35e8c2e853f0e9c14890971052405441590bd0286584c39590370d860ab447a861b0cbe260453a91830b22196c99886271eda46447dd420b8c3616fa0a1c20b0d860a440a19037056a004ca1e86a1115a1b14415869922de45dc6158981201e306c31e96531621082e42b82b48287050c1ce869922de0a7c2b3947310720b642f985fd0b922d548fb86990dbe1e5438786a1067a43fc105935a8b932f7c5ea831b16750b6634c86df0f2a1c3c41c86a1169e2ce4539833d2d7643fc18d820b8aae082a14fc6d90a6a45048ff922f07062f7c2bd8a74841719342f784d7056e0b6416d820b0b9205043a1829f24a5159e3509097084a20ac4f3948120c50e760a182b5073a2fd2216c333225a0b421cec01309520e9c9c192b717be3ff450f85670d1628f20a1c6c10d660e7421689ed0d2a0d8c7d18bfd02861b7c3ca870f2a862734614833d222a44040b38557134209ca4f6ccb5197a13ec4fe49a18a8614b21cec6b30d8210b415d8695073a004c94d8bfd06c6268434d8a5493432c0441c89a1063627b24d0c9fd197a1404661439d8d8210b415e8c2d068e0564186839c8d671b044d0814306c610b463c801318661aca562c33d26b52686360842d134231e24f3cb210c862e12360c9e70d8210b44f382b500261a5415d929b15a5279e21682b517ea268634982bd0576004c49f8695143d10b621689a1085a2fd24e6ca371ad2284463149a1974a2e6c27d89bc8d834504a39916f158a2602216c2d10d82279c6378b5717fa0d8c5ec840918f2302458089a1085a27324d0c9a117122aa2216c9ed06361f0c41c869b1b4635542168db493db31ac4f6850118e931e61a3830d055a31e2637c6c105a2279caa28c0915a751cc8b7822f15a5302637c8c0893cf279c6374c7993b230b47d049e78c1a17bc6118a0913cd31bea688c07874243d21cec39d1e191b0636082d117d62fd41b181430d652fd661186a1052245046034a3d827a395c34b8bf511924ed451e8236851304c415c81fb00de3ab4144957a94bb3d243188a5c9807303c29b8c0298932c7c29b8b1a97ef44fc6244a3b94764cca155c63d0555224e04c8863012a224a07dc6470e0a2fdc89980fa97ef1c148a58bf71317262c2ae4c6d8926101a634c6450b262a742e04bf784c60984323805717ed319e04c80950196035c7db4893802e224a626c645189a16f24e6c9cd1eb53196071841683bb43e40ee4c25984a26f45d28501175d31764dd8481135931461958ff2989b506c30d4c4b872e40e2624d0552479182630494cc84b31c9c01b405980b20962621cd6f090234ea620cb490a162d3261fc51314a130f6b768519231d30e66ac863f1b5d2a5654a83251f8d16a61018abf0c3616a261ac60d2d652b1e9b792d7158e4b12619c60d1f1930c631e8639164130be9b78593076643221e3c22b078d30ae5898b4d16a64c0c5324c2998d613ec4f64af58b1e16445d8481f96aa2d345a98b51261e2d1a359c6b317822ef45a08b57174a2e6c5e18591056e129c34e881e93c30c344f04223844643b4b5a4997932e146457a4c278c7e34f242ac38d10a9134e08082cb03f6134a57ac50715e91ace3598c6b0d5e31fa359c6b10d66365a603d16f084927364e6851909fe272a4e6c9cd0a0e301a612d52f173a141c4d94c098c964f9a5faca3d044913ce35d84f297bf4e0c95c4acb97be2b2c1938c8c903318f440c4bf3aa4a1c0a53fc6450d2629fc1d885c097db1a6c8be4beba1ea4e848704be787064b925f0d35d1cad2f7e1958323157529566d18d910a02295252dc87301c63fea4c6c13d184a3442429c6c313b6346a2eec135027a00dc89f85dc8fe35904b2387f08bab1b0c429898d09f22f7a251c6c313ea28344eb8f6b14b655d432a84a28b3b0df42ce44498d021122227c58d0ba90326064844e97b711ec4e84bd98956151409d90dc979314dc65f4bc58a7a32b25c4c70b15f12e0e6158e788947128c7834afd8646202436f879b0f2a51b2574d13b0d892066194881895c302bc1cb828a95b33e9c2628ee495a734a468785fd24d92b1e1cc8d10958b28bc2fe8f6a94bf3dac67b462194be188254cca4515312b0691780cc8f031e040e54aad827a19e2555caab1559)) (q (ReplayFast.packedGroup 6 0x7040f983650d42425c80f882b0b1e1fa40f983650b5614bc19f8d6f18861464124433f8a160e346a4426f84c6071c15282632caa167ca39826f06fe0cfc31243f58aaa4de409d9136854b098c0e390971052098c00992dd04c64054361837f13ca09cc6209653067a0a94279908886cf194496f883b17b6212a034d15100d24594063426f8d8634e4137433fa12e20c4386882b217a1a84b25426384c60ad218dcfeb0b9e3e12131c29107ea1a9c350831b203a1acc84b882b0fd2501402681f3217a19241c185512bf212ec00983cd08323bdc234833f04520b2c1b382628d670fd4353831b212e20c432487ed0d66425c41586330d362b3c57f963d16a91ace1fa86a70636425c41886490fda29e218dc3f50d4e29dc8de86b30026425c414871124060c6c66089f90a0232e218dc32706351c464e2909710562d4c8188bbe8d6746f4638851913d11a9e1fa84190b3e30543538013079a1acc3888b271b66425c418870d0ca219d423086a11052405496f81a729f209c407a882b217a4a2480e869b0fee387429d87c12c7a235c39847f78d42407484b88310e1a20ac85e86511b6653e433a8e1d01ea11843d2918a8e232c94359c0130d4e167c60a909710561fa41fa832d19ea1c442c794050d664b645cc47118d4e425c4158a830b3e30541968cf50d365b5c009882907ea1fdc3888d6f063631c2388c53500261be4248881f067a1c442ab92b0903f3ac455247f7a5b232c2359c6a10ca21db2353d09710561e3c53286a714ee05bc53146a7951e29f49ec8a908b9303d481743f58b3e0fd44e683e903e61acc36d859f07ea1a9c34d86a1212e407c415858f0b911ace2cf83e903e61a9c3fb86b308911fde2cf8d528d670fa40f9940f188d0fd614883e903e618fc35386a107ea163c53b963b198214644fc44ff89fe359a353c6a7139a0ad400983e90d6607ec56386a707d207cc6a986a1203e163c69d8513144d1ace60486a70d32425c416881f0dba1acc3fb481f87d207cca39914108911a9e15a8291103e1a9c009863f07d207cc1fa86c50b1e20ac3f485ab07060e344838449157207ec5638aef064e32c2483d20f23bd207e009863f07d207cc40f8449152a07ec100863f0d42425c1fa882b0b1e1fa448385ab0cf20e3462f481f87d207cc5538a9b25ae1a847eb43e9903e0704090898b07d1207e090898b23fe070415a848f103e26024c5c9e11316070466689ee931727844c5848f038227b44f384a906560c8c4f78ac90d4240745f38519156527b64f681c113c227bc28c8c8685070a0c97c49ed9316278424781c113ce3ff41c195731591279e4f081c113de144c7e844c7871a131a4f0c98b13c207042478b5b20122d1a4f0c9e7045e27824f3c9e713c2262c247909710561fa415c863f13da15ec2d1858b21921af453a49ed8706483a4f3c9e7131527864f0898a93cf45044f0c63f091e26024e6c5fd1715262e0e082b486cb18fc31c836492cf16346f34961824e0812482c54912090d262a283488e4f008439349338572459a329c2b9235506de0db86528667166c19948f584063822454c203260101c625680708347068c836476d8c6e1db22ebc6bd0bad20e634d90c2804b18e40124653a1165972302c59b20ad0c3e71d8fa4846314f430241c18522004c41c8121038246b40e388a9212e20ac3f4938b0b1e354c414901510621c3485e86a121ae26041bf865325be08c41878b46915307040e38013235a18920e0c121107207042168d53212e20a480a88310e1a20ac85e87e90d4222a456e898111ea163c9c592df0ca608c41878f9091eb2b7484b882b0d8630f48188cc10a1632c2312d4ff175514be6d4850b1b05070637c80131d6204846a988a9212e20ac85e854309d6558c2c78db30ca218940e08557081214ba454d09710561fa434c917b115223d4b1d8cc92daa32ca47acb0d2daa2bc2454cae52c7a329a42bc8a92aa908c6328823090730a44b0988390242325a279c55709e520e641c8121170920e609086c3103e20e44418857169e58ec55093d91609215e583963b198920e60e3881f024220e442b8aa1160e4f6455a4857ac762d3a41ccc3f1aed207e0908d528893112421247438caa3702360c32518811ace53589611631189e9b784ab186d17ce92d8f648bc305442f045c9988e2b8cb1e8ca48b53259c28189328507015c141456781ca427a251c21b060510b662992c525ae0de487a4333857e28a216cc23920425242157cc830a36141c568429f941e146c683414387ee1622090c29102424d7407d8a1b073a07540a180132c2630d41d286a1038e2ba4418870d13ca0dfc1529653103d050e090935d01f60e740ea8e0914360ad415c94eb00da050c30686bd2469050e09080fb056a0ae49ae839d14360a4484b8829202a4e440a142839316278a105c081080103ee090820b03aa165c34982d10d86191c2c9868b26020a4414196132bfa015c2e880fb115a0a7c4f2837f054a144cb2989a6853f292467185570a8e5a8a141c64705060b444f080fb053e0c0c089813f00ae4bdc8a5420b8242082c0098abf1e42191c1d583a513c657f4157823a84171b0c090958700be191c10586930d16164c5f085970b52044c15a828301f60c0c14fd1e72b8a481c8e0420b8d860484ac396b10416183414f9037180d) (q (ReplayFast.packedGroup 6 0x1f842e8865f2c6e0e1c7f344539356004c15684d105a20af40ac845289a326ac00982ad2cbe114e58b861716f62cbc5ac8b7108a60a64a8c440f96f62d648478b7682fb083420784d102f9174637a901a89ab007c50e44d1ab9e185c0098811039e3adc2c384452361103e0098a6916f62cbc5ac8b7706560cdc8474389930e14fc4d742838d361a745c94241881e114c5dd417d841a185c009830d050613441208013061a185c1c480831442134426a87e12036004c2ed90511082354c0be44d58106185c00983d502b228844d58eb70e02199c1a390512c6e3bbc78f815f1c7105f60be85d089a3134426a868d0dc61b322d6c2410d990e265038013061a1f8430b86f50d9a1a3c1684283841a004c186828325ae0904881861714421f844208013203605f46a98a6916f62cbc5ac8b77065654f2141c61700260c341c482830d1a0ec683a81ce8713440c30b8a21108222ec45c8a6916f62dbc5978b5916ee14fca9e4283802608fe97281ce841b08fc1418e3b041a004c18683b10a6616e41c44597a75a50ea299c39d05a216f434794a8876338ec009830d0ee20e26ac087e0847f0a0c71d820d00260c34164839f11ea573c1c48239076208fa1cfc05f058a1b2436581f9246908fe1a382ad0cbe58dc8288b171ed23e7c11f8fae85070834ae7801305060e7c10186470a663c8497c80fd0e0a165a1cfc283041a004c18692c5073e16dc2dc80132b9e1f8437a8a8b258e1b3461185350d3e1cac1d883470cbe58dc8288dcf26b50e7e009820d05064b14ae78597073e0ec61a3865f140a454c1f0439f841a004c141830d258a17bc36485ad0026573c15685970e0a03f423d8a2307620e7c53f8487146a59c4b178a5b007e29da51aca3515e5296e20e85110a0a2ffa51ad4b10e0208da511d5cf0b2e1c1475b91b08e0b197c5028a228b2f0d1c32f963720a23bbc9858e388507004c16482c5041a0c3414186e10dea1b2c36385bd227e165c68887e08507017c1648013061a0a0c8378645259a1b242d6912c85070e841d690f484831bd43f0420d80260a0c10690c7068e4ebc51a420d8506083410381ff0482020c0098a7d0cbe004c14181d5041a081c0ff8241061a58dc5f888bb068e41446e787e113d24d6c37a8a8b22810836141801306ba08341a387050b9a28d652d865f068e58dc8288eef1fce13145b7470580260754186872b0e0a0b4434985c10c5e1b943228a350fc23d7c3c04a358cbe0d1cb1b817d20a2373c2e8d15714050a0e009830d0592440c3828283027607e409889eb026e17bc2e8858525a228d453ec34714b72aac01f8511124528d6156865f2c6e2c5c1a390511f5e3da41258ec08b0b440c6d88a348507004c18682c90e0a0a0c2c284990c8a420a382c6e10d96170a2c2c2830592440c009830d1b62161445487e08b0b2a0c8354283acbe0b24009830d0dea0a0c54587050b0a191c8a58267050248a2382c6f51516004c96b870522060ab405b8a7d0a86296c238849d01a2555c11a8a8e95230d1c547caab178e107401f4a7d8dea2a2c32f963714fa2c5a545c645203129f638280b70a86296c238849d01a2555c11a8a7c8507004c18682c90dea41ac88192d70e0a36c4541864720360a0a541c5ef002628d253ed0511d263e7a53bc9a3135238f44dd4a4194ee26aa51ad63701b5083610684d4939728d427b8a4083ab4afc101869303a927264e484f71395036e5bd8b5901b62c5a53bcb2f16b22d141988b7094eb01940358e2690ab06ac42a4a6b8dc606640d4966c829f15240a74a639eee11ac7be4983891e4622475c8eb130516563f1805d03fe16543ae46198c32001c00b4a5da53a44e413241c383864b548f541c3838641146364a558c161b3a51ecb2105322ed2518c9bb13460a644d44a0994122df2516c203245528a615c86b9044e1f8c09a89e52455178605692f88b2b1a442ca86bf12da178401b48818a8e2202160c6bf05811dfe354877e944f0e9c9724a1f8d721bd43674a0f89524e124fec6b90cb91d0e2fc87428aeb52842ba94328fff155c3ff472d8caa1cb24fcd6950c2a2764156865f10be3eea4f7ca7b064e2d5a48fc69b123d27b64289118907b361429b8daa859f2ebc29b8b9a844f0ae416787e3044e07ec9154197907a065c97a49e98d521aac5d049e796ba14dc5b042cf857227844e682cf07aa2796ae090a326860bf4070815693c30ae491587e3026e04c48d395c0939b1c14113c2272b763254ae0422785fa0bec1138028938b2a2c24c498b8c7219045934907ac822e5246bc9ad071a26ba160c2c12be90a8617c82a12246063413248558362053a40fc58d0a6a3bc451692f48fef0cd435747c19f6a131a3b2c69b0a7a2152398c65522f11c463b28ffe8bd71a6c31c85ea875f01c456683af02721352359d1ed07721342357d3771e0d1a9e32a936a8bd71abc32a85ea8c4b43f47ff45eb8ab245e22a2c5450bd503262a880c9158517ae255814e8b4f1e9c2f5452f81320254132450b8d7e0ae416581fb0fc629144fb831121460bfa03fcdd90bb201fa279c21b2b8100beae2912305f5007600e802f077657e2234c53d19c90d9634a8e0e867f362472442a58b3e169c2d5858d0c7230e2137c2b504930a4413181c7054a0704137820103f6098c12493790aa604ec45a4249854a) (ReplayFast.packedGroup 6 0x35ac50b4861979232ba1b3c367189111a6185829a86cf435c4408125824a0d9c4e38a35148220a480a84691a7e21844e186a1066a4b7c6904a41a12e34fa51ac12506ce19244f89176942f35ec29b8da2938f45dc1488d3f0c9227c24b6ccb50a6e330a2f2caf32b2200da1b3c12506ce25b4aed83350982271c4c18a170ca2300a260c2d505690d9e602853718210496624917721ae128409283670a6e2e4a1b3c4a1174d0496520917721ae14d47b08a350db21b5c36e911f22a60d9c29b8b4d056e1ab45d5858f0ca24b7c45d884b04521fa43a88879098204921b3d17721ae14d47b08a3522a6447c52080af2ba2192436c86dd16921ab415b8069172e19441b388bb0bde17c4114912910f24df435a8201223a1792520d17721ae14d47b08a35147b2ccc29b8b36946b02bcae886b90ee60ae418381fb1d5a0b7c209957a88d3575c2348cdc90c321845e28c9e90c314dc4304a239af214dc6d04a1d8b1e1b6436e8e530d06177a034ca1d050e01a250ec86b1a1a4df250bcc0d0a6e30024b6cbd10a6e2f4a113c6b9060e473c11345c18d6a1b32180c96d060101d603a918a89430e74101806c873b0e7404d80cb01b2071c063957b074a12821cec64704060e742e083a5002601b2503c6eb0af1037e2a9813b01bd28166e390288927124c0634a03ad2a3f824e6d123057258fc182961303c200bcae286bf21cd272e27a8b9293933f0426c8fbc91db124420348c38122484a45dc3190f2a2144a4c85de9173004c1a348a18d6a529a3c2c785210122562a7924f0ac2372c2c448938d6a2952448d61d0e8921061018120903b0c1c01f4781939a1f8a3b8c33d0bbd1c1e14894088dcf18c414894f88d6700fc36746a7947a2d8a251c6950d1a128a16bce7b05ae3a5a32ec1571ada0552312cb59129229a22f9cb6b066a2d5a14bc6bf052d17a637082ad229e1ecc13345db85a23e34168860f0ca600fa2d6d36d09d914ce28489ae88ab025404d84548a4718e45f9450598c614dc63a44cf8c661a6c40e9515104a0e0c0f988032409112e3129432873f30d400942c5874e431a15ec4e509ce4152155c50d16dd085635a865c841b1cf43d784e308d6521c0524171a75a46eca11866682b713d44d841598d4e26ea06acc19112900fe009830d01aa1ad410a817d1df600fc2c9860b02b20b0c10685e90d2e1b8c37a90a5118652ba0acc60b0a6500fe0be965500260c3406a86b5007e0b0c98b803f058608540be82ab02b2056ca8381708557004c1a38083073e020c162403f80260354359821502fa0b4415e8159275e004c18685ef0d96112c50b9315099e176c01f89cb1406557c4e486510555133e82889ab05ba114a225c013042a0b4415e8159275e0b1416e839f9556176c01f420d8d6a0f9c291417d842a004c18680d50d6a05f410686cd0dc60e7c1f384ce873f004c18680d50d6a16b4106c39f042a4b14106441d963a2d7c14c8ba2841b004c18680d50c1605f40418215068e08341ea90f702b24eec1628aab08b613dc49142c5868e4144162420d80260c3406a860b02fa0b0c04186b5040217448fe8013041a3adc8d88db082fb0854009830d01aa1ad40be86cd0dc61bd41688695099e1f820bec17d073f004c0e7417da75e0e7c34a8013061a035435a817d0e024ea20bec013061a0e7c10a8707057a1a4c34a86cb01aa182c16e817d041a1074372864b089610dc8b9444b8f02496ca29441d8e0e1b9c2a683b50763161c6d8417d8e0e182c00985d1076a05f4106439f842a0b42162c45313550ac69af8892842b085409d8013061a035435a85ad00260c3406a82150276440cb2f82c9058a1ad430586cb0cc60e7c15883b12ce236c420e8499262a1414812441d8d6a440c09d86631b6259c400995810be64c54225967115210ec6158813b0c161f8409d86b50cc6440c00995811b620ec4246844b262a107411c8a9087631ad4881813b0cc60ec46d845f3832223b220ec59b03e24584a2943b1ab02192c35a801318ce1bfc34b85ed0be64b0a1cfc2150276004c18680d50d6a0b1430586630d96440c1568585262a0e7c9088db0873f0854158c13b04190856881965f0592004c1cf80d70196025404c8c67056222ac20e885c82130ab4914810904290e7e009830d01aa1ad41cf83b08d670c3435a85ac873f004c18680d5058a0b241cf86b5270604f471f90c8873f004c18680d5058a0e7a2c2c0e522e10e7e30586b5073e0832282c44b15210e7e331910300260d1c0becaab0a0a00fa06ac013061a05f406a8efb05924d7c449817d00260c3406a8efb05924de443180d901961b2c6338617073e07e424e858481ab05f406a80131141176e1a384530a0b141422d441d8a0a107458e44539bca0ebe0b281611be908365b789ab09f62dc20bec20d00260c3430b817d08a6573c3b8806105920ebc87b8a4d0bb622e434686b2875f0b0c03081fb1122285c1d793150d8e47f23b8c17d041a114c009830d0ee2185cae7884105a21a3c00988b990221b3437a859690832244162813b0cc60ed436386e7088a20423b8c0131481114e0be820d0c2e114c0418a2102fa083422985db802607cc2ed4705a29e574a2edcb7516f62cbc5ac8b77066e5902268c16102ca37fa10ac0e50429114e22993af0c2e2882229c8a300260c342299051068e)))) (q (q (ReplayFast.packedGroup 6 0x52fc25883cd270a3ddc29389fb1ef103e608b81911dc2059407c411780763dec01380811c1a057c0e68abd02ca3b842c18491022d057e0408e0d00ca00ec7bd80fd1eea066c0d481af035a06ac7978f7d1ee63c04047815f1dc209742c18f71083210e407882711ef20dcc23387290c3d03e60408e0c807700ec04080f8822f004c70540f980760bbc77090ad0322160c01381170356382c8de81cc807700ec07c8117957a383207cc1171eea03a6013862281431bac7c0403b8076502c77082ef0356055c00f80e880773a5c0d581e30076055401580f901de3ddc03581ab21963b8402192631e5e05ec0aa810b006209fc7b9819f21a23dbc14080a084ff06ac0aa802b06c2294c48041e3807643341bd8e97022e3dd401d81e304fe05e477080430582135c0d58845057e3dfc43180271eee0f6493a8f791baa0154706926f0b960dfe143847723510dee08b8f7503c63b84013903305df0594706427f8356009cb1f81ca83c70b0426b81ab0076045c7ba8e97004e09fc819823503c6026c7bc82ef02f2072c1b082b910890bbe70680ef08f64c2439190f31eee0f6cb12427f822e3dd401d8f7f10c6078c11ac37b06fa56d20f1c05f219a0c0201dc1171eea3a5c01386231c1a00ec0f18179157a0fc40b28ee12816472c11a84d71bf63de4125d2751eed08d60f18027022e3dd43118e0d02ca3b8455e940b23961afc26b811307e205e474b803b1eee49d47bc84b101363ddc2748dbf08221064b3041e3804e045c7ba86231c1a2af40b281ab1dc20734a058d13239501f60e9837f209a01f20cbc0ef2256028a08bc4591d2d03e623184611f0238dc7be40e9804e4112069c4270e99021e01380868143023411a8847047a3e04050827f0e11009e0838f7b07ca03e40cb86930d1e033c07f8e0d004e03a47ba80cb01a603444978f71019e23f474b80ff1c1a041c7bd8493073a39a438a8721032e03444118e1f047a090c7ac8f6f03c608d2074c0cb01a603444978f71019e23f474b80ff1c1a065c3478695073a041c7bd80e9084e0bbc79784ef2446208c0bd823d04963b847ac811700ba36fc8f0836f0b3e4f8a277c0cf01fe383407c81970d261a3c013c02715790bbe06780d101a623f474b81071ef6109c065892f1ee203fc706839d05de14dc41142ef832e1a3c34a80d1047a090c17744e79c1a582c38987af03d23dda07cc1071ef612f407c42efad163dba07cc0f9032e1a3c34a84ef032e1a3c34a82ef023a487207cc4d7073a034c06880cb1ee603e474b80ff125e38347b8827109ce067c7978f770a6e39a438987af2c4a149c7bc453782ca493477044e79c1a00ec046839d01d2457a0cbc19701f23a5a25ec45f1eed065e0838f7b09ce3dd40cb84599bee3dda0cbc4bd0196034c22c80d1125e3dc407f8e0d073a065a273c4bd0196034c22c80d1125e3dc407f8e0d073a139c0cbc1971045141622e8f7889cf12f406580d308b2034449780ff1c1a041c7bd80cf157a059477080290226139c272913f1b7e10447bb44bd88b2041c7bd8419083e109c7bc96611ee9124e20c841f2cc23de2208cf711eb2104489e8e1e88b3041c7bd83e59efa15dc7be80f91d2e03fc22c83e51ef1116607f8e0d0076041c7bd8461073a47640838f7b01a6106421394ab1ee9104670691b71eb10c5618a8f8087cb383401d81071ef611841ce841f23b1065e11e824b0486065c7ac439d820e0c667bd82cf87ae3dda150ce7f1edd06f61ef8f76832f4a2c7b7414f9046387c11e82431eb236e47b741258a4e3cba071c58f015e116423d8196805f00bc0a786d90dba447c07189e7024a0a6419a822b0ca222ec34193cc82df1ac419b86552799053e86b82cf037a053c35e85351ec245dc017823d060a0ae43f186ff272227820a7c14f04920a84167816f18b50b3e16781bc8543053c12481bd05420b3ea1e801285430a843288a22837b053c0de80e3223e594c89441bd947a053c247802f0db2038c88f91290d461b144158831105242f438690150c0e15d45d5416f805e218419e814f230a212c150878f02dd053e16790d706164244071812500262a04111853525d21914a918bd7005e1b6436e822b029e288c94c858f056e197c1f28f17277a177a0a7c02f0456004c54095230a6a45dc97486450dae28f48948af5056e193c0f386b126d2200c3448167094a06f40a742a78ca21b6436e83190bbe1e54340885125bd0a866cf85371aed04965d58537172d038e5a68537169100be8bb84bd024a435c6248649278e0c1407186910d261a2c3d59055005e0dac9be40e38a6a45dc62490d71ec20d9c15080e501c64984208849327d90a8629a9177024a312486b84bd060a3d84034839d06ce14142b782a10d7e210c153937d224651449f883e514050a8632481bd2c4648cc42a82a1029d15be32493c7015e12c429481992c460da4a0582328a0b14d47b084bd1892435c09291770a0a1a3434a84b92c26435c6249177100255ea282d57b018e3d8429595830ade0a9c35f939126fa21ac0f6876100c2034462585e4897b0d9c0928881049220f42c7896d06ce141419e82b70d5a1b5c36e85fb02ce44543c88795101a214425e90890ae635ca2fdd17721ae312405783670a6a1b640cc8273096246cc2fd8409217e2ef2440c12522ee435c624839d06ce) (ReplayFast.packedGroup 6 0x45644244087810e064a074c419087a141424240bd9ede36ec7b84087a25e05e4000818b037e071c797808701f23c02043c03b033a021c2c08f7d04da1cfc3a5968c810f38340758065011a3dec05e84bd010d02f67bd8e0d00761c4c1f88e68810f067401d873d0e921f9486a816b04d60cec16a83451ee501468158f7a808f12c427440098b023df2000c03b004e00241e6800101d23dd4028808702f205a420c84391d2e011c0e18e0d101e3ddc78084dd017a028c391871f0e82083408881251ef902f6004800100760f34043817902d2106402884391d2e03a47ba8047038638347bb8027101e3c0426e80bd27661ed40c5905f0351070e73480eb243d05a600081e300a1021e0288001004e021c21c855c810f009c163800900020f3474b803b1cd21c54390805108de009c0e180e91eea00240008f7706e20f3401d8e690e261ebc730805108de009c24f805d1efa00241e6803b1cd21c54390871301d601940748f75008e0234028800108f6021c0178dc30832208c05193e3047a0cb42cf86410412149c0eb8f2f0dfa05a42bc8b4c83873d6424f84191046387c11e82471ee245743d94051804e01444078e0d01d23dd47bc837300120f3401d8f7708ca070c74b8e6908461c4c3d2840a8387064402b8087208601467bc800100120f3401d80271e0201441fe8f771c1a13740e1815f1d2e157420c8e9480a33de40748f7500120f347bf81d300ae014402e8e971c1a3d642d0839083a73c0410c8f011ef200241e6803b1eee58943da905f02223cbc0c5803b00120f347bb96250f6a417c0888f2f010e30ea0e1c0e91eea00ec0bc92210327064474b40e9800200241e6803b07f238347bb80e91e0213740c98f7902be589474b87b501fa417c0c781a8832738347bb8f0109ba0d340f140e9804e021c004800107ee3dfc43180e8826711c49f740e98226017c0d590432396502c0e986bf057248ac8778d630682070a000c08701d23dd402f81331efa06bc00081132086472ca05818b03261afc15c922b057a44fc73a905d2369000678080011ef5094623c80e6800312f4000821989ba3dda000cf77000206749268f2e80033dec00483cd007600040a48713225e257470641498f5e1cf41e180150291073626b81b8826704cc78081cd0aae062c0c992e3281504ce26d81411ef615dc2ab803b026507367bd85770aae03a47ba805f010e00ec8218f0109b604ce2788a3881d3009c09981cd1efa3dec0748f0109b600ec10c8f7681d3009c0d5880f01d107368978027035e3dec074ce0d01d2073211ace0d007645aa10cc73903d107460138419084e157474b40e9807605e40c880e882673cbc0c5821881d3488c74b4009810e52fc04387e101d200247ba803b004e135c81c8f7b0266139a074c02703a2473c37086e30dee03a47be8009004e08d42bb8f7b138a094402b8191239108d601d80091eea0fac50a41d1810e1f82004c0870fc2135c7bb803b004e0c0470683df057e106413f905f069a3dec22f80f3001243cc3dc87cd0e3a121473485771d2e3df40c881af00260742004c4191eee017c043803b004e58941e18f7900124b3c03c8e970e2a08d43908f2f014604440bc8361a0863c021a6c03b088e10cc74b81ad1ef10afe7bb80870076581c1bc82bf1ef10c0602f8027010909fe38c803b07be4ee47348f7b088e3a5a11ac18b00264f6a043c0871eed04ce013960881d3582470640878266135c0438f7b08be03a401d802726de08d478084f10ada15ac073826b22063834079933b1e5e062c7234235a5ae017c9b78133010e3dec013827f0aee3df40d791cb0ad6074c11a80e706820c0213fc0871ef60f5c074803b142904ce0438f7b07ae03a40dc8b7081d3021c7bd84bb079a04cc0748f751eee06e41778e971eee03a47ba83cd010e3dec25d803b03d210043da87d90a3a15dc7be81af03225aba074c13301d20f340438f7b09760e8c1fd8e0d1eee09fc09cc1b9007639a438c87d90e261cf40d6851d1ef215dc7be940b0a4e06a4780413381d20f340438f7b097600ec01384d724063ddc1b0813902662b7c81983991c1a4ee482f87d90a3a15dc7be8583035e062c74b8f2f035a04447bc8f0101360d3432e4361810e03a47bb920309ae0f347bd84bb0076009c2ae8e9705de3dd41fd8e0d27721f6428e85771efa06bc0e642ef83d2011c21385a68373136426e8f7d03723c02074c087080e021c07483fe858f442470642c1804e4422043c08725ad078e01382c0810f021c01381e3058311bc24f41e383c60fe47068087004e3ddc7bc82c11efa11c424f42c18076136415fc1ad04ff160c74b425dada6147a0f1c087093106b61ef815e835304447974087810e277c96b419b87be13740afd6d11cd1045e62c8a42810f4b642a88087086640ec264852a810f1b84a1d846f058e419201dc0871c1a2af40b28ee1022606ac92580871c1a2af401d81651dc203e67c7940a8077021c7068abd0356059477091cb022656dc0438e0d02ca3b840138abd035607340c5819303a6472c01d8f7b06823c0caec408780763dec07c85811efa40ac7ba808707fa3dfc7bb8e610f621ea489791a11dc20e4c7ac40f981f244bc77040f982c23c04824854900763dec815812702c23c0482494b92b7a3dd407c8e970332498c0d8909109ae)) (q (ReplayFast.packedGroup 6 0x6546fc965702da06740cf8f011ee60bd48e140778012045c74b40438146002474b818d00ee002474b840900863dec03280011dc23b2c21e8f752d3a1314536407780123a5c20480431ef601942bb846102f23b2c20c843d1eea0f8c042848500ee1f32042c0431ef6002474b8179000203d40768f7080cb383407980108087009c0048e97087211bc02180b30046105a021c009031a3a5a004c09b007600247068f7707be39a402180bd1e5d010e004840900ca028a004c0011eee00247ba80e91ef60f5c04440099eee002402a8f0109ba000477084c507a20bbc021405580023b8401d80270356021400f805502ae3dd495a923a80133ddc0008ee100760f34044847b01d20ff47ba8f7f098a010c78080091efa136473087b10f6a43143ec90b90a3e3cbc24792628013160476c9049209a52e400440439eee0dc40008ee1098a010c01d8dc3021a137405080d3276603144b440d3898a010c3d887b50f5243143ec838f23ba147429c842b02fe15e2050ce6320c23982044cf7700023b8401d8f7b001603bc0bc817b02fe060479780891e02149c7be85770141028e2938f7c81431374086845f034a083480187c90fae122424285210bee18ec4c040898a4e414c8248543256101de879808880cb383407580119ef200047708e0d007a00ec0088f7b07e215dc23080792ada1c4c3d7807700ca028a03bc7af1ef211dc7bb8f8109b219547f4406580223dec2bb8e0d07e2118401d80011dc200f403c871d0f9e121420c87130e7a398c78087190fb2026c0328027258a06ac073826b050a3cbc08d8077076a532c73a8f770242136429040779c1a3dec1f880011dc200ec01e80790e261f743d7857708c255b47bb840709b217bc13a83c90abe0ddc0d3877e80233834013846f0022127c0008ee1007a00ec0138419087210d421984371d2e3dd41f5807903861c540bc817b0e423cbc9ed92332c463dc47b9814f014100460008ee11c1a00f401d80770e261ebc39e87dd1cc63c0400880a39eea02267308f76802315c4706855701360004770803d0076009c0088f7f1eee298c26c846d0abe3e040d391cd1ee501f6221849b0a960ed200ad1f31e5d002e0008ee100763dec00a807d021e3cbc04b808900c2034c706800b1ee2028c7bf83f30ce6384453c8b7b047a49241cd8c988147002c7b880d31c1a00540448061007616dc1ed8837047a090c150400b81a60f6c06980a3047a383400a808900c20004770807d021e3cbc04b810d1e02002c0858f7b01de010c01d8027038639a420f87171ef2375429381e11efa3dbc230837f245a3e047b981a71185034e00a808900c2411a044c01510160224051ce0d00760f6c41b407d9ef60004770804300760b3c03e8e0d228a39a2044c23d013a009c0929325048d01f67bd801501120b3c0008ee1008600ec7bb80a3083201f4096873b0fb659847be84d90aee147203ecf7b011200541bc80a30832015425d83b707f601f47bf80d30cda0c52069cf7b1eee117c16780ef00023b84021803b0f9501f625d80270ae215dc2408f7d035e01f2051cf7b1eee117c00a8089059e03bc0008ee1008600ec01380a3032e1c8c39290f30e6e1f3c09684850aee13d47be83c9054603e41fd8f7f0ce6172c1438f70811300547bd80ef00023b84021803b004e3de420f80a30e461cdc09680d31c1a04bc1e68088825f000477080431ef63de420f80ef01461c943e7845d090a13d412540d387e2070a00acf7b1eea0f8c7bd8f750076000477091f10e461cdc07784c523ba005406941259c1a3d6401d955b1ee1045e013843d24ee026c1bc82df269103e60138088817b0004770817b021e1c4c38a87490e4205b40008ee102f6009c0d0819f1efa3dcc23a8939120202f2074c37900aa0fe477f408780023b84087846b09b21f7a02bce6129e64772028ce0d2c161c54862812e80130a4451b40019eee01447ba80010ae200ec1e880090976015c78084dd2d0a1f5c3d7873d041a58940888f7d024a3de202bc001001201447fe940a8013021c0048e9700ae0d8407c8027000201447ba83d109ba03a45b8849122121002074c14100021584278400981f201447ba83d1000203a47bd849100123c0426e8b710b0213c207cc027010e157474b80e91ef600040048f0101f21604531400981d23dec0288f7507a2021c000803b1d8e383473487130f5e398400440f9804e021c2ae8e9701d23dec0288f7507a200042b8803b09ba48043da87b90fb21c742908e6907d2383481f82911efd03a60288f7507a2021c0008571004e117c0e880ef01f2121470687cd101e43ccb148f0080a3021c01d8f7701d23dec07e8e97022e3de40288e0d039a06b2028c0e900a1045e07487691ef503a67bb80870076009c1eb80e90f9a1c5c09c8f79022e3a5c73482c6822f10f42ae40e99eee045c0b483d708be11ec02f8087000215c401d82c11c1a03cc07484851d2e10647349607077a1c6420387d90b6e0fa40e6852082d3021c522413987ae43cc0e69624822f12ec7bb83d702d6045c70680f302d20f5c07481391d2d045e25d8f7707ae117c0008571007606e45b8851d07f641a41d387d71efe1ebc08b83c882d713243cb800081d3021c07e8f7b004e1574000857101e60fc40744169846a1f3207cc087000215c401d81d12c16) (q (ReplayFast.packedGroup 6 0x2de2074cb1716fa02941488b7b01cf18f4a7c8b7881c7004c2cf8f5d16fa2d148048b5881b3182c06c96730dc246fc30586b501b259cc37086b281b32cbc3568b7b01a6004c1018b59014a2c5c19b95cc81a719445bc40cb855a3e82043d09710621c3432a91892882021ca509013019501d607a846100e9033e24790968197069c23082710b9103163588655066e1aba05ec39b25dd02ee1d685511192441a059c1f3182a16aa058c9a31652146c58b40a596f609dc5ac40a38b0a484202ac32d00a9028630596b2813b15440fe409b8cee559c40940898dee2e0a043c6550bee528a042c58f17d901e642592408013184400440778c161702035c6510fdd0196105904080b7004cac340599f7a0f7c71140558a82190c38140538a1e0eea028c6510aaa1924071404f84560a9c9a3404b898604f4556803503f64cb2024c87510e1010e148901c807b08ac50e403b8d7253ea005c00b2301009e19a89828033164432d801880470aac5b9401fa94a303431e8da8803318dc11582b70ee1004600c9187002e165400c91871182000400880d901ae00648c386688033005c00a84d7079a077c00c85c513360b5453a801f012e026404a809b10c63ae47168f991fb23f4c7a580eb2d0611943da90f320be4e9c78a82f31f86067cb70401f8032164c00b81df0eba266a00cc01721da4d0c06b8594802f1cbc0908009003e170c37288ff173616fc3488bc30032005cb31816713d604845c6853d0d3a2ca453d832d26b20d743ac81270309007e004872f02422f045e182b3177a193c2c8801916522e3400b838307560e9c1cd8b9b0d3a007c53d8bc303ee10249278bef175d007e2588121178237e42a48e572cc635b40b38b4117c62d5a00cc0090e5e04849e096b10c8e0e0c1d583a70b262ef400c801f11ea278a00fc09d1aba08a45e08bc3171a2e6c0f3853d100a1f1c2178431081212049278bae8033191caf492f8802f026404a80170c8e099a00bc863012a02649a7801711ed005600a83ab208d00568d080ff22120d72008d63513e5002e32a86511771002635b8009003e12d4b218113023a1a5c16885b123d5002635b93d30da646fc37080090016014c82280cf060e0552005c5c30b7a0eac31180cb1cad0026b2d86b7237e1b84004840507560e942038471093e032c9e9893f1cae139482a85bc801310141cd91bf0dc21b4ca1f84f10b7a0c1c9a888ce800300247bc80011dc200ec7bb8465002200640118179001600548158f7500aa52e426293b307fa28ac3d88f7f0da6431451b91dd091e5bba00acf771c1a0f7c0008ee1007a008c0bc801900123de47bb83750076057c3158e97218a063400a400b8632008c0bc800b1d2e3dec008804301e6009a021c0091ef200647bb96250f721c74011817900163a5c00880011dc200eca5a8027a32e3832011c011004606ac00091d68047009c00881ab03960004b1f401989ae00440009175274500467bb8f0109ba3ddc0048f7906ea1194780801100960f2c00c85c50cbd00667bb80091ef20dd42328f010022012c1e580190e7e1ef4206865b1f0100660048f791eee3c04008804b2c4a0f341ba846500460004770810d00d6024c01d80270296029408896c705aa3df47978f7323463d640248043081a1efc00c81db222e3dba021c027012e2394004804280970004770810d00123de41ba84650076009c3d887b50f7a417c206814b014a0444b6382d51efa3cbc7b9809711ca010e88b895a80473c047bb80091ef20004770803b1c1a00f4021802300b25892021c2191e0100460008ee11e0204340048f791eee119401d841900863dec0288f7508463a5c0278e0d12be00447be81af0b0204cc025920100b31ed43dc905f0e3a02ecae3404f80023b8408680091ef2119401d804f1d9625d40bc8f2f033a0f4426e91dd02921cca028cf0100863dec20c8f77004e014474b80591c1a0fe441a8f7d034a016470684dd07f2000477080091ef21194035803b004e571c3a387410f7258941ee8f7f24aa3dc424e93ab08e63e0202cc0091ef200ec0cd40519e02010c7bd80091ef23ddc23280011dc200ec07e818d1e5e06740288f712056383401e80f100af0f7c26e807902921c4a028c0fd00b6474c9184043883200247bc841f08363a5c7ba805b1ba225d40bc8f2f033a0004770810d00861cfc3a5816c808706740008ee11eee00ec26e95c6804706f47064011814a138c3a387b9240100260048e970022013c0118f7d00023b840138f7709b2010c0598419087210f47bd8f7503d21e9cb10404380463df47bb80011dc2010c797810f00123a5c01d817900ae045c7ba401180463df40218f2f00123a5c20480271c1a004403280f11ef63dc4237843900b23ddc1ef805102f25b2c043405189b20004770803b01fa0fa47ba84c504ba3982011c0091d2e009c011843f0882014405781af123901460008ee100123a5c011843d1eea131402584391ef60f8c20c80431e5e043c01d802700a202c40bc91dd0e761eb41ca859f249200040048e97004610f47ba80271dc2010c797810f083210e47bd8051016205e401d91dd00960f8c262873b0f5a0e3c1b7809b233d01460008ee10076013c028402380ee008ca6b407780ee3dd429280011dc2010c797810f00123a5c01d8027016605e48ee87330e92) (ReplayFast.packedGroup 6 0xcf42ab8a0f1349006e0698ffd0742083c4d68989004622dc075885d0242180c2d890971062006c38686bb0e8626da08bc11d135e045c09289ad0a7a49ac4de4125937204744de829101a6045c07589810dce0e2425081c71461045e4de80eb0c7a045a08ec9af0d3a03ac092811d0c6226e2092c0d30dea26bc29e8389112a26b208ec0d32cb6182c4db8009004603ac08e847b08fe26b42a68d610aae1aa4398411d81a6596c30589b70bde056208dc9a31372269c192822b268e1a1c94940d39366034c4d7815b1366046c00480230a66034e08d81a3004626cc27e89b101a6548c0e7411b8236309428a898f0045046e83d89bc822f21044d1411181d617c42c681110dea195496b838321d6084c3f3847b202a1d3c85a4111883203ac4d98c5d25ae0e0c413410f861626a2085c307145103ae0768b69014a03ac59f40ed81da2f0ca91810b1745029608580a5174504362ca85930eb902960768bc30d720c1c15c80a5175a232c36887730dc653c40868b990a1a26ea086c4a920aa1772085c0a5175a14044dd40ed9cb2029605280ec81131bd404440ff879a090207dc53d098d03e62fe894681eb34ac44140db8652036a079c59b19ad0276481809c81e300b439340ef8c6249e2073c65f12ad036e31e824c819318c441d40bb80c22a22052c0a52ae202ec4dd40a581922da406d80e7173226ec0528b3f01de27f45e140ef9e56039e06d80c916d226ec0739659167d036e06d80ed967e03245b480eb81ce26ea06dc3071786036c79540e383f622d206dc307210a34dc5e140c9838e26ec53c86f9119602ec06d8127061611a40098bbb20d21dbc36885ef0c2207cc34680e3176a2e642c6804b213a2c9c4c58d33171616942a0818881772f0c9238bc3244a2f0c05d8bb504c6033c41587e9091e1a845df9405203a07cc1c183e91ffa15449018ac081772f0c05d8291212d02ee4208b2701f607fc103869914f2232c4168055171619141d680bb0826032206dc0e3061601245cc40a5814a036a074c5110045039e07480e717322d54191878c81d303a42ab8afb06462d52074c0e9174603ac5cc80a58a262f0c28880a5004503ae16a8ad481d30cc45aa40e78a1a2eb2071d52301b713ec5d14019864a0062062c03b0d9d029600486b705aa02945d689dd21322e6406280d980165122062d09917761adc83a85ef00122ed419b884b10a21fa43d1876317161534248931b00162efc593864913a102964dd833705aa02944a48a79210e14345cc40a5976a1a6c2ab84b12712498c29693370a922e2c6a9830914f100ee18390992cb600fa011c0e300262d640528b75018a07cc5bd80d9165e390435680db007e008cb2d85ef2d722de2011c03b01b2036c01f9087004626aa06dc01316b2036472080c5007626ac04180db16de04ec84390af0ebe3f1478640db935612ec01180e3018a07cc0528b7b16ea004c5ac80d91c82590410a8b7681b32dec06281f3014a2dd401d80e311561ae4a678307057253c45b787f1024e04dc0988b77139e129406c89e105122db429e87c116f1036607183070076533c4d59395004503165bd80e30ee603645b680c5014a2dd431c8b2f0d5a004c5ac8e4101b62de4328935b06462d1206cc0d9162e029401d80e30ee62cbc356801316b239045ba8879045249f45bc40d981c61dcc597801316b20ca414c947d16f1031601d853d113a2dba052c01316b2038c062877316f62cbc06c8b7701ce2c5c052832902dd039e071803b018a1dcc5978b7b01a62dbc0098b5901b612843238b6d0a7a18ec57e8b44818b038c01d80d300262d6406d8203162e03142f785b50c162decac0802f2c6e2062062c8ab03fe00ec10380c52332004c5ac8203162e0ca407180d316de036c2dd8b6d0a7a190c36f87a3014a2fa2062c203162e038c01d80d3060e00fc062965b005e2dec0098b5901b6390477440c581c60c1c06c8b77165e080c58b801316b217bc0628b7a81b700ec071869b0d3a2dd45b780d3a18e286c78c85b701cd00ee0698b2f00761dcc07140d380262d6453480d316e6038c356833701d22dbc0758b710d6e12a406d862528de31442ab879d0cfe16b2075ca6901a6004c5ac897d129103a60098b5914d2034c5b9853b0d3a2b9c06dc01316b20cdc16a8a690656038c5bd840f0c7203645ba40d39356004c5ac8a690656036c5b880d3165e39043c282b71689036e06d8b6f0a96038c0098a6916b21bd419585691ff6155c57d9093165d036e00980e309f61fec5b840d3aae2038a01dc03b01a622f45ba40d384062fc201dc01301c6034c2f7803b16de036c073c307059200fc95686e3237d036e5ac8b7b14d20cac07186d320d22dc45b9882f15263284abe86ab12fa14ec13c8dcd22f100ee0098b5901a617bc5348c450f36038ca37803b165d034e0098b5914d20cac0f980e301a6080c5ba8b792a2a14ec2a08b730ba22db2069cb7b01a6036a071cb7d01c62db40098b5916f218d40738a690656150493540e781c62db45bc863516fa0a4400982b501ce07cc067882b0fd250145ba8841014a53e45bd40e781c62de45be829102422dd4350901d0706228c1c340e380262df40718a13162e2dec05280e681c72d640748a6906562df442080e316e903a65be80e90c9212845ba826f091e033c4188b7b0fda))))) (q (q (q (ReplayFast.packedGroup 6 0x28bc2ab8d310812520a0a6c6a5019e338c41884d90ba5021e1e686d90dba0a446bb91df12a2254c5778419287a360c0438d7c809b052c1319563019e20c4386882b217a1fa435284f9079a1b641488043280a01347b5865110ad052e0888a6f0a7e2e3a0a4c6d904c6010c313857b1b25046e08d86c3019a0444017414784060b2a09ec3231f7104e658c829916b5037e9bc80de82671a6c8cd412d8a960ea492b41178c7e1fa429e838d12c2349a088c4ab213a10b2064c1fb04d101d61018772807b18c414890970d421944373926b1062404c8c48ce304e2150438680750ce900ee19e94c48037006c4da80c901d601e40888117137a00ec37b8469137226dc98a813c8077032408b89bd025a1dcc4d28111007a03ac03c801b136a18e401d869b135226e42c784cf0dbe268c3ca8990825b044401e801b136a00ec0f995151371045e088811701d5044608880c902375954017403d81d6006c4da85fd137a17c44db8469135217fc01185ef022226cc03c8639019200ec34d89b921be00f411e83f506ce202442586ed29c626c4a7e89a4807b26e486f80eb003626d42fe89bd0be226dc23489a90c721a6c4d189a7066a00f408d411181d6006c4da8111026617c409686b5136d04ce0758111026e26a403c801b136a03244d389b921be014419a89a3007a0912088c01b136a26e42c7807901d618e406489bd0bfa437c35080510e0e1db44d140d3870652ea03cc0eb0192006c4da89ad026626e403c89b301a604e409d8111077e0c3c30789b6827300ec00d89b50c721a6c38187eb135e235c9c68ff9004642644db4079935a04e44dc80eb135204cc01d801b136a247c4258079060e538c4d240798076006c4da80eb0c721a6c4d689b90a721c0c3f58133019201e44d89087135e5b542f786d280f300ec00d89b501d626b44dc891f00f104e609980eb0192004c09b830b2a463b6c55b40d381a60322099c01b136a03ac31c80c900761a6c4de85fd212e20ac3f4891f101226cc29a853d135e04ec255814701ea4a44ac340d38a7a59544d740c9819226bc07580d3026626cc09c952302b504f6a9d89a2827303ac00d89b50c72261c01d80c9135e33d43cd89a92b72269a099c0eb01a604cc09b89a881a7006c4da863901920e2401d80d3137904de37c801b136a0c2c23489b70ede07cc0124133803626d4075863901920e244d7803b022e26f437a81330d6a4264011838b09ee26c49ca9093025a1a6c41f87d520b2231c0f9868511ce176a099c0c9071203ac08b89bd003626d431c803b0d3626dc113953d134904b62f79074822f006c4da86390076034e2fe89808193261c01d801b136a217406980230192180413182b90d42425c41887f501d618e480989b309561eec4d88967136e378c97e8d112589032606980131352261c4de8117019227f44d9853b004600ec00d89b50d3603ac31c85ff0906455c503936a819326f408b80d3002626a44d280eb0046006c4da85ff066e1ab409686f51366120c06489b8825b006c01191cf136213f44d98a9f20d1045e18389a501a6207400989a9130e006c4da869b01d618e419b8c51115e26ca069c11701a604b44de830b060e2694075801b136a18e44d489870d362b9a096c1170076006c4da8263091e2604092c63901d5034e08b801b136a04944de8263091e034a092c01b136a04b4092860f0d2a26dc84e811113590496096940d024904b601d801b136a1b4c834904b136226cc07585eb136d049601d801b136a1a6c30780eb0a4626da069c117003626d413182b901a5045e4c3854125b226b2069d09710561a8401d801b136a217421294810c7e268c4d6807109a500ee00d89b50db6045c01d89af025a26f4092909710561fa4069812fa35a3b6ca5d813b05860532096c117007626bc42e812d130e154c8d68edb297604ec8ed830b07320cfc4d480f1138104b609689ad007626bc00d89b5065626a42348111136d04b608b803b135e0e8ca5d80d3930e0c9c4d3403b8076006c4da80d3136e17c407540d3807604944de846901a5049600d89b5023317f4075403b89761b7436d801b136a00ec4de811911ae13e44d8909710561fa410281270ca6349a08cc11913460c944d34119807626f4324801b136a03ac96589b88077034c25d86db003626d4a9186f7212211a44d889a5136e27a4253858d134e0c9419382b71346261c41c931511ad006e01d801b022f004c069c9a90646269a01dc01b01a600ec4de884113460cb41948987038e26a2087c54f278500ee308801b29d226a41958329130e23d44d1401b821e006c4d8803b137a034c42e84f9135e223c1d392e5023212b44678120821f00ec4de80eb1082004c51886e7137100ee08789ad01a6006c4d886ab01d61bd401d85ef0c1626dc32a80d30c8a03ac80d91c5134626a43fb89a68077034c08b86f5024a00ec44941259362008c07589b7078217e432a865f2009045e308872f234223b2087c0d301d61bd400d89b10c76045c4d7869d09ee14f401188092132184442589b720d21b3432a86b9134a5124087411781a603ac31d84190d561bd40d1802308fe045c39689b7023b1ad43059074822f034c2a58557216a21cc2378e5c8037034c07581171312083c01189ad08fe18ec00d89bd2cb617bc30589b70caa1aa416989a720e6) (ReplayFast.packedGroup 6 0x197c049808d000a3b0c76984c5149105360a683b480af0524001854f00ae0554a728159031a024c0468005038a188c6ee816510b5056637a852706f251942c441558292015cb2a800329e256042a7808d02aa06640029263011a056473e816110b5056626288b0801b02e4006808d0122375c39a8ea282ab05e405c800d011e024405a818d029e4c4476e8f390e6a380a0a7c0b9001a023c049815480af426400195810a9e05e405c800d011e024c2488e5f2c62071402b814f031a110404081559c0a3b7c39a8f52829f0664293845080af197c049808d087611343118ecf1da600146ee8eaf0ce205948744003ab02015c00181910876062c747414d8dea16cc2dc965b103a5b74367405780ae4ebc0c8818b011e02347458dd307d6008a02bd12f0006124420040038dea424c8978583031602e400180c3017e023c0468dd3239639c40b180571d19052e46a86ad2b1d052601288d082874d9c9524137812602340488ded25464a92015c02b0066134c1ea4111a016206cb0a40d386462d2205bc11101a6092469580b701a60924067882b0fd2123c088864107d207cc08dcab10b5502de0698111016e046c0099203132d046e06982491a560442069c1110c821b0c08d8137091e033c41587e90276561c0f980d2826f046c088823d0d860c34997411b84c61904350848f047a1cac21280b714ce098c0678829202a02dc5388a650ae64faa069c0d30b55044608d82490d82044208dc26f02220ca44cc4111891e00bc076c641130102de0bc82630c8202dc196848f03e6260429d961316c2033c41987a311be03aa05bc17904c6123c1968641089214ec84b882b0fd250145d540b38d2e167426640878682324202cc087061a4b1404b8087056a21f41a38c2d1f7a01641eb92b31f7d027e84381ce812f421c0884087812e0ae404392d70d7e12a482a8bf726e605449b78eac812f421cb098d13039d021e15c92bf05724e4c3238203137e3542038c863012a026404b82f710f6236a032c1af04a1013630892cc809703448a440258616009201ec5b7262d009637b86d500261844368868f0d1a01940e38025231a427402540258536197c37b91cf007a424436a80130c221dbc0f980ed004a01340328b9f11e21b4434782cd038e01c48d086550bde134c80d95ab1aa6021c197919305a5021e37b91cf21222f5c0e3876f0536088c1b68f170392096c26d857d150d012e37b91cf007a0a6c84882230daa004c308876f03e603b4012804d00ca2e7c8d08bd70caa0f34368868f059a23c42f7868d0096152c97290ad28e6050c2ab9433109e1c3433b829506da47e409b814504aa3802038c035025a2912032c76f03e600f437b80ed004a1b540098611239e2e7c3b781f3007a1bdc07680250caa1b5400986110da21a7c84880650dda593437740658ede07cc01e86f701da009436a80130c221b442f7868d239e01944e58ba680cb1954009909d174e213c38683d31a8101363b781f3007a1bdc07680250daa004c30890911671010e9ad880912ed00f637b86d50bde0a6c01e80130ede18440f980431aea0134a028d7c809b010c14d803d0dee1b546bf85ef0da21a7c3f480ef1af9010e3b781f30dee1b5400986110da21a3c1669091053623c402681c7008617bc34f868d25ca152c032804b213a0e0c0a19473016e155c043807118ee2c0c5278c13013e353a038c2a50fce4054038408798fa35645858a59013e3072038c2230de20cbc1b68295151a546c82c8071189e150455140719e460b5c2148ca280cb1bdc8e79091095d013614d8ba90086140400d403d807a010e37b91cf05362e8201ec4bb007a1bdc36a85ef0536129c009876f0c2207cc27a804d1b4e36bc0218c3900ca3562026c29b009a1bdc36a80130c222ec2026c6f705361b542f7803d0ede07cc2538639009a019427d8a2480cb0e34a8980fa809b0a6c27a84bb008613ec52340438dee1b5400986110da21a3c0e385d1231900f637b86d10d1e446a013d155007a009c9b792c525ae0e0c1a48115009a292c350804313b604841d088ce809b5954088403d804e558c51f92d714960e9c01e8d8d0a0e294201ec291212e20ac3f4965525ae4b1402f936f07320d2408a8037074e0e0c14883e903f602ca013c03d0522013436182731be212440138a2f0c8a0e94032402780e21a8436180270522098c319858f212e49ac80f883103e6021c32487ed14bd021eb0985d480e31a843618273004e0a440e39097141a20ac41887e9217a1c340388a2f0c66267c08f89d680e31b0c13981c7141a12847b5927313ad013625592d725b25ab41c18a4b2ae6276a01ed563147e4b645254027809a046c01e86c32ac63dac32881c7056a283401389f4809b595401ec6c3007a013454292d700e2021c2818d8d15ee0eb42a08d42810f2dd456b83ad1a1501c613186c3007a013454292d707064b1402f84ab0b521b6414886a1019e20ac3f485a30b56162c0f983e900e2052461b850714ad013601e804d0d42010c1c192d70ff1013601e87f925ae0abc2a0829f075a214a01ec14b0a0e1a9401e92d725b20e0c1d3899d008647ba01ec14b009a450427c86a5010e0f3436e814d029e2534575894b007a47d20a7c3cd287a35fc4a78aed117e00f20a6c11b092214d436c82910cb616440a682b52562)) (q (ReplayFast.packedGroup 6 0x14fc09392c51161000e3ac87a10006225ca3780a080070284195800511a2000c0a4808f011a024435c80eb0532036c15687790f3e0d4c197830705723d1492f82fc8143000c442409da1c20272006c69b28210016002897f000a0524006808b811e024448b92c112550036002809301221e4c40192890c5a22fc46880a112f50016001809301220014006888b028602aa006c08f0126024429d800d25061d5c3a98803220a4a94007d2c1122500360a488d1012602444868929064e19f4957833d015201d449340058126024400792a5100e1d6c3ca808b0156003400240ab800605240478091110e4b04444408b811623440a4891b0ba22492045c09301224a94403879511a2023c9608b4d0ba2243a007c14911a2000c04780911116244c494896f25821e4c3ca87c510a255d445f90991262003c2e8893a801f024c046854127e50036047808d065615040c340058292000c44485410c6a2344049808d01224a943288137100a24943e386f50a861fec94b93c3124211ec49386ab0b12163c3ff400391a20524001800d060e0034002808f0126023475a80b91e8d0036002800d012602340488347001e022c46c88f9066e3e7475e891705323ea4140914281170034002800f068e023c049808d066a3d3c0c68ebc801f023c46e890d124a23ec192833d222a1e5442890891e4e155cacc8920800b003404780050aae003c04588dd121a23ec192911522623c8a045c00f000a155c006808f011a0244045889f2582563c3c986ad0ef2036c484408b811e02440a588d8801f003c00285270d72022c047808d29e204c418382b90ee63a1c9d088cf1cd9003e0028527011e024400780ab060e3cd2055c90d011e02441a388fb067a3cda007c0050a4e227c2ab808f0122563c19a86a90d5a1aac79b834703760d2c1478f351e5a0b949798ef8800b00340478091000a237446c92c10f1e1e6cadc4005800a024c0468091001e243448b80db0eea40543fe8dfd1225003e002808f01220c9418e878f0f361e4c401800e80ef0234048897f01b624a2007c09301220d5449592a512510016002800f015601dc05480b9831e53c203bc0ab00ee02a2055c337229902a647d833511f101de0468091060e3a7a002c00f001a023470a9021036608dc07081750a52409c35b86b90d6a057445f8077000a02a43758e990b9e3aea054cec11d9a3a04271845a80ef00340c780b480af1954075400f801a015c810800d00ae385404782370472039401a81ef2672514c45f8077015242dc0478f51001e156406040a9a16e385404780a90b9e1bac79840a9a16e023c3758f4c80ef3d5c79985cf1ea9015e04780911e82396c0068e671e7e15dc047808d012224945a688e925821e4c3bc80db12e5003e0478093012224945a688e912de4b0431b93670c5100360068057001e152404581991d1e01b420980be801f022c03495d10c924c540b98a5d001e14a420982df0d8e1eac82a8ada801f024c0468ebd1da61bac374800f0ca202e4495400f811e0244489958f1251003603b8057011e023404880ab0186003c74295eb001a3a22007c0770156030c02b8093011a02440b980a91d4e4a7475e800d801a003c05c40c3805e023c0488937169a2e444b9863b06464b0434e91e4815724ac05589248183248419a8910817f0b2416f407780ae421c05f817309561524049808d012201dc7538e5d2246434c14e8e6f1d3649a407288bf0d6a583205fce4d035e151203bc0a900ed02e619a89168157003c48d4057811e024c0488057015e0034007892b122e023c04892c10f261e543e288510e8a02ac942896b210e2564286887e815702bc00640a9801a149c04780910a52003c495891728624b0419a896b0f2a27b203bc08f0126024402bc92512de25cc95288070f2a4b045a6400f811e024c04680911bda1f0c882813712264b04494400d811e024c048891b128224ec95288070f2a4b0448740038292023c0498091000656040068257001e063479e400f8dea4c54ac0825710d2023c0488df9001e149429396610aca15840ab8ef91e7602440478f3900ae426497288bf0cbe3d0c26e8a490b8e258c49a8965098a12fc1184057811e0244b678f3f27360f3c701816310cd003e37a854f04be02a404581bf21c60634482803506bd00364348093011a02440068e5b1f2e3a94294852728623aa40d88e7709c624844b1891112d6259419183350cfa194450e400d801a024c04686f50a9e003c7688589037e360476284d900ae448c74d40578126023476280b9018602fc060926901ed003e0468093001a3a3cac082531d5e06d40e28581053a3b3c769867101d5003637a9315001e023c046800d1d1a06fc0e291231d06015c14e96611d225a5c74540578dea4c542a7858928ca12dc4d0400d82e614a4293929d286206c492686f5262a50c4732912310d221c400680e5082a03c411d400d811a105c1c09453117e0014006805704fa3a0202bc08d09c63b343758eba801b24844b18911126a25ac4a2838d0a7a2162002ce9d1daa173c76440038dea05e4ac0800300ae01dc05a800508824e6c22680ab274a053a002c179011a00149d7800c816b572c11c82bb05a100367cb932b001901deac080030046192c187814d0dea01dc05a93af259236c205ac17902aa02d40c6814e82ab) (q (ReplayFast.packedGroup 6 0x1b843728109007a3862018c021144236c40158307002600c416493fd0dc21b940848fb1007b187409093c313b100c6015803100420c1c1ef803c80630084510803900560c1c2a680310c3a16d42d7899500bd01060108a21007200ac18383d100823c4402d80530a9a18742da85af00bf57e43ae8df080a700ac010830707a2010401eca211b62004c30e80a303aa023401e4041944236c400982c900624ff430e80a30c8e04844ec803d9f62386a01cc02b060e008401c82c9019a4ad4a5f403980420ae401c807b1b6100e601583070042040c510849900630f1430e402b804215fc041922a8043008415c801300821af4015859300620c1c17493bf0b6e532489f812100724a7c2648a9d0942234c03782d9066500e601580410d7a0084009803105d237ac9df40318b261af415c94c90fc60ae489f8a2d09922a749158c990b6e3764aea80708057010435e80210572004c018802b00724aac02f81130cc6132434b807f139d00e601c8030805700ac01cc3070c3900ae03086bd057244fc01e85d700565244054803680630104b7180f30d7a573c01082b91eba0fb417495ed0bce496c4088473222601f406b80930c0a00e498b803080731a4415c80388083010430b8053060e1b4c51440538572014c16882b90082008403b82ed227e014c030931701520ee42a880e300c2004c05540778fc6014e020861701fe573c1f680210082185cae782b900260bb4164913f0cc6522409d84c909962044222920b01fa1bec2468495016617a40f680c900a50106ae780210026010403b809105ca028416480b08143573c020802100ee024417280130172028440840b98b6202c6090865f10be17cc1f040a18082024415c82d10042443c47185b90b0d0246ae78041004201dc04883ec80ef0c1c50f8a0b11c6044ca7840418c3616dc3b94039aa5a0b42010c041060e008430d80210072010418382b900261af403b958701425af410d85d90161024e89f80928163017c15c801318ce315a050c30700261af4171861d0ace164c88685ec81273444331407780ee010401c802101260ae494686bd0bde0c1c009913f0cc6532409088d30c4201bca4884a30c9a0cbc4ec80eb16d63084178409380be1af40098093153204fc2c9957e8127017c35e82b9026a132404983031bb2273a049c6bd0572176434b402180720ae401086bd01e644fc168801300be408c94696e91a2100c689f80132d66561c33194891a2219244df40218072010418395cf0572004c408802105ce00c46f88ed909e100c6864928d00263764168805f026a395c1be80b08043573c408803900820c1c15c807701420c0c14b868b017e00b40188035004202e494680d101ca024c05840bf9be2004c94682b1131a0fa450440b9805a00d401081f1251a02c4af482368163004ca448445246d028602082b905d60284110802d006a07ac86480208143010403b82eb00be0c1c15c80d7042e3c7489f8d111be101de6f0803980820c1cae782c900721a3435e82a900ee204400985970b0e21c48b440778b72010418380390d7a0aa4ae78013102201dc2c389f1093101de0099237102100e615c80a10b621a5c0508013007237640208077060e02c46de8df08073004cae7804100ee0c1c15480a1016207fc2d8806105920ae4181934301ae1a5c01c923502462044221844703321c02058c1ff0b62018415c83a101620c0c9a180d71192121a058c1ff05723764464869681430ae403b8041060e4c5c03082c900260284055d1e10952009c4fc40a185724c5c030913f0772154405480e280ef018415c80a123fa0284020807700c20c1c104861d01e501de02080a101520b2415c81fb00ee59e47564077857201dc8f640a980c2004c016902d041219243e940a18b6216dc2f185b10b6e57b410e95cf1022449433240418572004c05086bd28f60bf410d8dd90596010405580a911421352055c21b0d7a0ae402080a909aa04346f840a98572449c01540a1ab9e0ae400980a905fa0be435c96dd00c20aa49a181df1416035c06880e50142469c049803323321c02054c0a90c360ae405540a9857202a4055c6b905fe428c3b940a985720b2c15c80612b9e282c0098dd923ce159c05080a903fe024c0199199238d02a60098a972cb2471a050d5cf028e001c1f640938a1e1272048c48f13fd014e30c80b0804300c401080532995023e2a78588811b276428d8a308117294c921407782022322033c2e100cd003e34e91fa800b0e0c06f400380ee000c0468351056a0014001808d06a20ad40478091019e20ac3c7800e80ef000c0468351056a022c4bc80cf10561ddc03b884111dd022e001808d06a20ad40508003011a0d4415a80cf10561e3c045408d8006023404986c50522000a049c6a100050236452882b217a024c8388917000620ac0548777011a0244420961303e623cc192824f0c6e25fa054c00310821e3c48b80ab01522352055c08f01220c9418f82b7121102a604780910641024e41590bd0126024495288c48143000c049809127fe033a002c0cf250e4a22001c149114a000c00280a10656023c04680a911aa51bc3cd8755030e060c29f8127258a2382054c0050006234418380a913fa23a2054c00500060284047809125061d4c88292c111b1000e050832b011e023400181870306) (ReplayFast.packedGroup 6 0x2be201ec005155100b60028b9a802f183400b4029800a2f02013c0dd021e2e4200ec99b03be461a00aca2100450016002851900350016002801d002a2e9c42080eb29b61b9c5d54015856a017c01480eb024207fc10388410d32033c41590bd002a229c58a8b430cf218f41928b5d101214f45ad8d31287a2d9c204937f16c9005606788330f4620c4386848f00be03ac420802d007a50f4013860d23aa0054611864d288e101a01ec0e3226a2d42016c0cf10524054418870d091e55d432a8f07162500a6002802914e6006c361802d019e2fea016c0eb000a1a845b18829202a2d3c19a8d04805300145b1805f0656130459c80cf105600a496c8b93147633d2014c0050d322e149698bb2803b017c00280eb003a2e9c42086a1163e18f4014802d14e208bc1968291084900b600e8005174e032483d4029a5b241ea00ec01b000a0074420923f000a210402f801b012e345a00ec0270522017c075801b000a00745908c31212e20ac416802914e6421468b4029800a1a64196805519ea2e1496c8b92803b22b40e386a100be262400d8c23228210942899250800b014c01e863f04de123c067882b0fd2007400283e903e650140168059095a1a54014806d111a58ec48a406d860a134a002c00503e601b2002c03d04de033c016802910561fa4247863f000a16aa036c05910de00b202cc26f007a18fc016801d091e033c41587e900b2017c03683e903e616ac1c1823e80db154c8d692912cb101660168d2b007a18fc24780cf10561fa400e81c103e650142d2858b25d6123c02c8b092c76331a02cc2b925f500f60168053049234ac0298249005a58fc09a801d062e00f41f4802903f617f4067882b0fd207cca028d57127a326a029c02d0b3e1b0c0148059004d00f608c909710561fa400e802d0052356c9c59405070607cc06f83e8805b09bc00e802d0a2601e2016c02d003a2dfa016c02d003a00f415c8029062602cc067882b0fd2123c02981c72c262e440f981fb280a16942c589551c1e13fa029c0d316b900f615c802d00520c4c00e80b3019e20ac85e87e9091e1a6448f88091722071c6fc8b972716501421081f325025554633822914920ccc64d402d803a02cc067882b0fd2123c34c83e903e6501401691df101100b600e83e9091e033c41587e903e6501436e803c803b007402f80290c9200b42488df2805b00a4137848f019e20ac3f490bd0572017c96c801d072e014c0388a452c7e1a64017802c80a718cc2c7940503e60b449028a44805b2b2441987a3105a20ac2cf8703026633fcadc8cc8803b017c01492d904de0074029806d015a00b4014406d8052017c96c826f003a014c06b864925f200a4100802d805a009a029c2b9015e0b7c18983052ba20964164806c803b017c96c8029019e20ac3f4848f0c92167c4df801d03e650144b8403d99622bbc8188d82805b359409f8258805300f412480cf10561fa42478029016e5012014c0f10c7200b401e8249019e20ac3f4848f05aa167c36196132c7e0c5c18281f32cd6082473f93210b5600040eb81e500a63e6430a86bd017e43941a180f70ed61ee407c864d28a200a207cc0cf10621c3407c84df1f2903de067882b0fd24c8416a821081e300b401e8249019e20ac3f4848f016e501460f40b783e6584a016c0b7007a09240678829202a167c02f9613062e02841ea8209065e0d0c1a0802d092e4aa4076c3050df2071c85a90ba81431be4b09830505720db4b3583d505f24574422403d81ee040408c826f019e20c4386803d1e0e03aa01ec26f019e20cc3d188310e1a03dc05b857101da106402f83cd0232040407880fd01d6403414c86590cae41e424280a10f92226c01e410181ee09bc067882b217a2d9c0758a19168503de07b8b1481ff536c60740f781e22c4c08c900881db03b41379655019e20cc3d1882b02320ae407b8b5d022e2d6a07bc11901d603dc46f8b1881ef045c58d8efd06ad03b6131805f01da4b641f481f320ce033c41587e9091e046a076c0ed14ce03b4530826301fa2992076c263019e20ac07680f7023e14fc5a480fd819e20cc3d1833506ae029207bc26301ee14fc58d40f7819e20ac078859f0d3203ce60a880881db033c4158b5d0a7e03b45e7903117c903b624780ed01e303c45ee8513003503c6350811900be1b6c362882b0fd204bc39540e390822c8a070c03501e1036e010817c81af07ec79040d19b62100401140cd97422e7c5c08765171d0326162805e818b42645d040c3a5b20082060c07b021502fe15c83172c260c148d3947a81731a441b240b38c72309a058c6b90d9d02ae35a86f5018902a6286801a8147145c01140a186720d62049c021007d024623f8022811b0e2c01140838d361e2a03fc69b0d3a2edc5cd807d9042008203dd529004101de191886c80e3152432480af08260e5c22b40038caa1aa4381935b02664dac8bc87f3102a069c227867704f6000a030c2992bf5017e0098021056900762a6801d0922115202dc47d0045010606a8ba10082250a029c1dd1fed0106500831a802b183400a4003800642c201ec0030fc900e6915860d070a00e4239910a807318348d08406806313ec00d402b82622792010c02300560c1c009932700560c1c0108db114420104018803d1e4a00841d88038807b016c16493fd0026)))) (q (q (ReplayFast.packedGroup 6 0x44006812d098600d425580a10031003637c8003012e550c0098821000a218c08b80c91166046400680ee8023004c2a5882125b25522006c58f0d361fa43a892392715000e00b807f002203ac00b800d00260c14019803902aa195435483172c7e000c00e8135002a033c9ad917900860cbc2ab86e320864934119852c8023005c0068013060a00cc2f7802d002200c2019c00d002e0ae41828003003a463200bc05901d602dc001801d026a005400b80050266212c356833d25be00a200bc0eb01a602dc01b833d001a000c01981550036004c00b9543003a04d400a80cf00764d6c426869d0f1228440894037801a00cc0aa801b0026005c09580f0806703ac32a803c803b00cc05b80eb002a000c0148651003a012401b8004809300344e683052c26004c00180390cbe3e6c0a6810c803b03ac014865100660034009803d02aa01240028017803a005a024c0eb0052194405b8015000600de01b806c807b1aa405b80150006033c036802d00b20c9434e8ac4806f0c941e3403384e6071c0064031806201e200ac00d005e071c00340038066003400a80e3241a000a019c00d00f200dc0028033009209ca01bc02d001a014427a80e2806700b4253803700b200cc05980dd00aa003406780fb0fa21f5480a883f029602dc0e38f2701c500de016803301660034b098203000a0e340f980dd019e006c042814b0a1a071c071403380aa00f4204806901ae151c03880c7012a01dc01b8033096e3ca201bc03706be12e486d407780d2151c01e8409000e033c0f98203000a01dc8dc8383015d01de101800503e6031c0538095001a01a406b8649159e00a4003801301d611ec24592f1016e5a5407c802d126601dc071805909ea0c14043807926ea0c42063c547007a1024006806901ae001c32480cf2bfa49740f9820307060014057c14b010901c632482010bc100f60758069000e003406780710052194405b8327104a4e64401800526fe00f203bc0eb019e0c9c19e80de80e303e4034c649001a004c98a836900d201c416f406986d614ba031d4451f124dca028c39f00050036016800d01f2017c0678c450f36053c1958354801b003406e805f019e00b434e8077016d003605b80eb001a00a403180e709420014b4a805080c700a4010943d000a03b432480af00a21f4c2f7806900c64be44f881f309220a2c063838308124e02076c02901cf04dc02f806d0ca2013a006c0b7001a017a06fc6ad26b6034e3288028801b016400680d301bb02cc29e802c81a70c8c1a3811f019e0c346e49156801b0d1c08f80cf01a6003409782ad1409003619180cf047a12840028fa30d5a03ac099800d26b654f43c387950ca20442069c347023e00bc069864909421f4c18682df15c218747ae8fc281a704bc075832328fa00a2067c0eb0c6200a2065c53129ae14b204fc097184902160428028812f025c3dd809e812f025c00940a1822a05dc63292e080ab1a7401640198956393429892e50ac652aa00ac0a90059000e0018647159d000e00191bd2d2a18540aa80290242028402c806d003202da001c143000a5a5400a81c701d6037c003823d0d3605541a8814b00050056b4a861502aa00142c6869b01d602cc03680551ffe0d3c1c1802d1e2244bc00a40558fd601540e380f88143584c050830507aa0d047f0926523f203b2024c025009200b401281c7003604a407c4049824e01242a58127002622cc96c888f09865522061c5ef2d2a41d435c80bf967603ac2f88b3880470f7c01140b987de008a056c48300450276284802280d702e49c24061804a03d2029c69b0a45013e03083350cf61a0c027403f8042047a01ec39f02a9001e01f803d01f2150408080cb000e1b74029801b02061c2c05f4053895600846f18ac6807f032c96c8013004200f400d80b700f2017c1988058807b032c3dd803c800f032c01e84ab0f6e001c0598007007a00fc06180cb0956289c01181550a82014c3a188170fe621dc014403f82aa001400380cb007a1b6406184ab0be24b941c193fb08961f9c2ab87fd1cba10249bf8028800f032c01e87bb019e032c96c802302aa00fc00285f5013a12ac0148121000e0f040568109103e0f3c03540cf807e032c96c802302aa043c1e080078242197c003403f807e032a003c613000e4012061c0f70a8203f204ec0cb013a10b205fc0cf0a8202fa04ec03d0196192497380c3068e047c96c81550db200a407390bf08120272061c0c3019703e429f802c807f4b64010820f075a4b6400988a9007e0d1c097811f019500f606e80290ca2046c01792d90026008409f953f007a034a06ec0f70a76037201ec53b007900562028014800b00145db407f800a01fa0aac0051779053e00285f2829b0014475414b800a27ba0a4c0051595050e002878281cf0014073413f800a33ea09bc0050c4104d60028362825f00144ec4121800a217a08fc0051859046e0028b00823300144854117800a2612089c0051ad1043e0028d9c8213001465e4103800a3152080c0051a8903f60028d5e81f3001453d40f7800a2c3a078c00518c5038e0028bae81bf001446640dd800a36b2069c00518e9033e0028ca88193001448c40bf800a2aea05bc00516ad02ce0028b8c815b00146054079800a2e92036c0051651017e0028b6a80b300145a04053800a) (ReplayFast.packedGroup 6 0x21c01c9315017601849d785ef00f6264c01988b9204a0b4405a862f10ca155c00a84531d4203940094019801a01a49d780d100230034034903b00f6011c006806900650036000801100f6022c04286e1000a037c00c819100190066014807b01160214078801101c2087c05286650bcd004603d808b010a006404b80a52afa4b140088e4c803f021400286e30191006600f8019015201d200cc07b011600640428005016e00fc014802f0112009658d8b33004a0a0c8e8408980f6022c00c8085000a00a40178db700f6022c04280b7007e022460a869d2bbe455a044c69d01ee0d6c079879a807f000437186e100f602cc2c980fb017a233c164809d0c11007e03d808b010a03c40828029007e00bc5c8869d015a02e404480ab00f6022c042801f23a102ae60780ab293a0cdca42866b1f5902e61948b1e815b01ec045808500bd02266398bcd0c7a305a025c07501ee2c6a00cc02900f6022c04280892876012c23980190bcd0226014807b01160184042803f015a02247d680b91f5502b601d80eb015a03b207dc059214103e6591805d01ef0a6407540c9a396032201fd0a9007d0276091907e8113022404e809e8047021c0004017802e008a055c01701fd000e055800281eb005c20e40f1802e579a077c017242903b600b94da81cf005c09c40898112000a072c01714610026004800281c7005c35340df802e1c1206ec5d10005036e00b817081af005c53540d3802e2e0a067c0171d6d032600b8f86818f21a400140c5802e0b72060c017178d02de00b95e0816759cc00140b1802e3b62057d0750005029eb2d8002814b005c9d640a1802e565204fc0171245025684c8002812746fc001408b8d9a000a043c6cb0005021637a800280ff1b24001407d8d6e000a03dc6b5000501e600b8b6280ef005c5af4075802e2d72038c01716b501be00b8a6680db005c1a3406b8c16000a034c60f0005018600b82ac80bf005c5b0405d802e2d9202cc6110005015600b8b1480a3005c5a1404d85920002024c0030012596c5d340438006596c0624021804229b2008c017002100fe00b9244807b005c01483468077005c00d8029068e454c01d8f1b0052405c8e58e3502ca3bb201dc16102c63bb48978e3480731134ac2403781d2028c5c84035812e00ce04980008063000c000809725b22072016c0171659008600b8b5d004200a40168b911a322cca016c0291666005c001802d0d362d7419b802109ae0cac0008093024a2bec8ab85571cbe4502016c003002e008426b8b5d06562e4c075811d005648540b78b948057000c32386f50002024c101804c8043008401784eb171d00a60018307000100865c78003005600a45c9800900422cca015c01b00522e4c0758b8f002e000c5ae832b066e51bc8478799172a405430594492cb619345c891d5014500a600b800316ba1a6c2cf8001060e00a4630802b15cd00a600b8b5d0d3618e4014402ba7ae360a014cae71665009658d864117250066001822527521a44a17401393a61bcc4ea40018006000401080130da6183c3b980190036009401480a503e60024286801d920e2e4a009c00300020ae401587730fc604c400e80210d72004c4f284f30072183c83e91a111320a247569505080500ae001800100f600ac0018001003a28b401482270dc21f4c285810a8057000c014800100420ae435c802b005a1c6c3c0402d800200a42cc402b800601ec000402980060004010809703460302012c003000202940098025174e00643b981f32c8201ec5d440258006004c000801d16c20294010801900ea068c1568b1f29b600bc6e28ee880472d94b208b628003008c00080131752009400d80970a1a2e52012c0130046000400d8ba10a022ea2011c0032a4e006445c8fbd117200649d780231c45000600180252a460d1c2e2865f0052089400080192c35009600185c50052006401680250056199c5298479139100ae0168003004a00a42e2822500020064009961b0cc2022c015402d8b8a00b400180290032004c0128667173a499452984791bbe3f02016c0290b8a089400080192156586a015c001279e136c6a34029802e004caf340198006009400c401da122000a00cc00322a601ec001915305720cbc35c82fd05f6000c9a680190026042c04b91cf02a2054c3b986e10dc642ec9a581df26865784a7880e500ba41f4037806b04ca37ec0c791b48033000c01082b90d7200e438d8611034602c43708ee329e200ac4fb4015802e454a009c013002e00548a940138026005e0128002802700541a38013002b55c400140138006004c9ca801b002a0b342ad8016802b000c00d93952cbe005200bd1a10459005689791e88027000c37a87668023062c0e7400d859209a2003c5530a9600160018025039d000e0018097000a001c9ae882111520ecc0498146800f000c002882100fa003409782ad061a00443bd4005800e0014b2a8002800f001c009800325b2025c0088f5d0c3a036c7e14007801a000c96c80068027000c96c809726f204ec73580930599001e0108346800b004c05b800d0292050c002869b000e21b2009c00d00bd004601f800d801a0c1400180131042004425695e32d2a185432f81211fc10046006830500065964b1f801325b243d2006c00d013e000a006c00300264b64030854b0052)) (q (ReplayFast.packedGroup 5 0xe4130402f803e03ac0158299000a00a4001812709a219bc339803b020e00c40178337162212cc05f403190c600a4093877d00e60594018402f803e0ebc001401f8052007a015c00501d600a400a83590f324054a0a80d91675007e00f80931f8900460028029002243b41684025800e000c0938025096600a407582831726001c31c807516662d24198813d171e029c0174025800e000c09380610096009405380af0d1e00cc986802a806700a47e2402b824e00aa012c007009601840148003024e009403e868f05a246847e2802b82ca24b2012c02b0006049c012808101ae022a015c00700410096003804b00c200a4001812702ca24b400f808a803b001c0264009808a07d470f40038066001c01480eb004a002405380030056037400a8037008613ec00e8b95172616843884037800e029c01b84fb00ee03341918b4a806f001c036809f0cbe29247f84009800e017c0148009169a034c01280eb006e001c5c884fb173900de0038b910d3a0c8c017802901261b8459b8049056e020c31c8ba915fa0f9c0314009800e00bc075850d006e00240038065064656e43cd8133172501960038b48806f001c01b8501195500de0038891171d00960758037006600a40308025014e025403280670186010c0a284fb000e0184014807b1dae06dc04f8ee480f7001c03a809501860184014965f007a0cdc7844043814e010c2f88b9e80cf3b9cb2f8f0b02c644bc7104065800e0094053806500950096012800700bf01d4023c50d00bd0096003802f006e009434e80670c7201ec14c804680f700942868b1e80cf1a740718b21000e00bc31e80478652525a012c007005e00a401b80248067001c0194037800e011c019c033014e00da023c047000e0024026c07709f601d2023c007001200a40758db7009a18f414c804700ce551c0b78043005e521434e8d6680cf002459a4047800e03ac02680610052011c27d8b32808f0a640048fc5008d0136003800901d60134077806589f603d2026cdb70012018401480eb00ca2f2c356804c80cb03ac01480611b6e1aac026c00700da03041a98fad1dca371c9e6879b009a194433588090e5e300429e8bf8808f001c03681451e1213ec04f4007800e4b5a01fc0eb0ca22cf201cc099000a46ec14691a501b6019493280cf010a023a01ac0792a822d3a003c007258900c66f781611c0100060338000803303140004011a2da0002006c07f0001001e01a839909924b64003924d019500160068069006a0014008800d00d24ebc03583b501a1004e01488b8800b00340348013006613ac0024013800200c4006806900d6006426a80292386) (q (ReplayFast.packedGroup 4 0x38e2007c0290003472c00082d0801b0014003801b0006008c30b80e90146009c01040098012003419b86ad01d6000c0078011002e015cb208034802f0cdc03486ad0bde2ec4b5c8bb88023000c0028616801f001c00d800300b2003c0748020801f001c004800d066e000c02c806b0d5a03ac01185ef03f200445ca8b51170e1a74191853d0c76003c0488ee90e1e1e5480381108023000c01181f90012003419b80eb00221b6c847401180ae000c02c8009001a0cdc07585ef05a6026c02d8091018e039a006c00901d6000c01185ef001a01bc0508011002e0164035805d05a607e40488070802f001c00d8075002e01a4074400d800e01d429f801b0d3a1ab400680a100a20c9c15b80110dbe440427d870f0aae01dc16d84b1028213b2008c007003601d431c801100f10026075801d00121b74014802d16222cac01f804f1679007600380030046002429a8029166614f481e8b308013001c07580030052006c59980091672004602c80e8801300a4016800906462caa004c007166617bc029905b167601a404640038036000c0128047014e0072001c0eb0052000c093801100560a6400f802f01024684405806d002a00c401d86731d7e3e147b38a3303b20022018c0290006049c8d0806d01020a540088005016213c406a804101ea) (ReplayFast.packedGroup 3 0x600a400481f30001000e0148015000a006c0018007007a004402b800b00c203e47848163225e385a001c02900060034009877d052601a4333400d800e19340058061005200240f98039215a3a8402a8b1116261ab4aa040078016018400d8029001207cc075800300da00542298081275e13842e680690076001c00e82d10052005403682bb0ca627a45578ea100aa55045894007800e015c3388ad91729002e00d8029001207cc001800d00d2002c32f800f002e0b4400c8015003b3c7c0b08eee802f006c014803d002a004678f8163225e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33803 : (runProg 6 (evenMask 217) (s33803,get4 s33803 0) p33803).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4181 := (m.poolC true [19, 59] [2] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4573 := (m.poolC true [41, 52] [2] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6533 := (m.poolC false [27, 30] [57] 0 0 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h20 h28 h44 h63 h64 h76 h80 h84 h90 h93 h94 h99 h108 h109 h117 h120 h127
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u26 := (R u90 Z1288 90)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s33803 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3805,(R Z7826 u99 99),(R u1 Z3 1)⟩,⟨(R u90 Z907 90),(R Z4828 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5273 u117 117),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2680,Z6763,Z2680,Z2680⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4042 u76 76),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u71 Z1158 71),Z4924,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2044,(R Z5509 u93 93),Z2044,Z2044⟩,⟨(R u57 Z2939 57),Z6916,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u71 Z366 71),Z4334,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1392,Z5040,Z1392,Z1392⟩,⟨(R u44 Z2249 44),(R Z5643 u117 117),(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3319,(R Z7217 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z670,(R (R Z4712 u117 117) u120 120),Z670,Z670⟩,⟨(R u65 Z1704 65),(R (R Z5139 u20 20) u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u80 Z2489 80),Z5781,(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3550,(R Z7596 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z966 u84 84),(R Z4852 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1929,(R Z5308 u117 117),Z1929,Z1929⟩,⟨Z2735,Z6837,Z2735,Z2735⟩⟩,⟨⟨Z268,(R (R (R Z4136 u20 20) u84 84) u93 93),Z268,Z268⟩,⟨Z1206,Z4960,Z1206,Z1206⟩,⟨(R Z2081 u120 120),(R Z5536 u93 93),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6973,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨(R u65 Z430 65),Z4435,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1473 u61 61),(R (R Z5067 u20 20) u84 84),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u44 Z2267 44),Z5678,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨Z3373,(R Z7265 u99 99),Z3373,Z3373⟩⟩,⟨⟨(R u7 Z720 7),(R Z4749 u76 76),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1746,(R (R Z5160 u20 20) u84 84),Z1746,Z1746⟩,⟨Z2576,(R Z5840 u120 120),Z2576,Z2576⟩,⟨Z3618,(R Z7688 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3877,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1078,(R (R Z4873 u76 76) u120 120),Z1078,Z1078⟩,⟨Z1960,Z5448,Z1960,Z1960⟩,⟨(R u62 Z2790 62),Z6861,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4172 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u121 Z1277 121),Z4981,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2141,(R (R Z5568 u93 93) u117 117),Z2141,Z2141⟩,⟨(R Z3069 u127 127),Z7008,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z493,(R Z4543 u120 120),Z493,Z493⟩,⟨Z1584,(R (R Z5100 u20 20) u84 84),Z1584,Z1584⟩,⟨(R u62 Z2368 62),Z5719,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3425,Z7340,Z3425,Z3425⟩⟩,⟨⟨(R u80 Z794 80),(R (R Z4770 u76 76) u93 93),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨Z1773,(R (R (R Z5188 u20 20) u84 84) u117 117),Z1773,Z1773⟩,⟨(R Z2611 u122 122),Z6245,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3670,(R Z7738 u28 28),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z3990 u76 76),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1123 u94 94),(R (R Z4904 u20 20) u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1986 7),(R Z5470 u120 120),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),Z6892,(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z330 71),Z4215,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1370,Z5006,Z1370,Z1370⟩,⟨Z2206,(R Z5604 u117 117),Z2206,Z2206⟩,⟨(R u126 Z3201 126),(R Z7097 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u44 Z550 44),Z4594,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R u80 Z1640 80),(R (R Z5120 u20 20) u84 84),(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u109 Z2428 109),Z5754,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨Z3498,Z7513,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z843 65),(R Z4803 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1828,Z5240,Z1828,Z1828⟩,⟨Z2657,Z6737,Z2657,Z2657⟩,⟨Z3756,(R Z7768 u28 28),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3818,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z913 u84 84),(R (R Z4834 u76 76) u117 117),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1871,Z5279,Z1871,Z1871⟩,⟨(R Z2691 u20 20),Z6795,(R Z2691 u20 20),(R Z2691 u20 20)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z4071,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u71 Z1167 71),Z4930,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,(R Z5515 u93 93),Z2055,Z2055⟩,⟨(R (R u57 Z2948 57) u61 61),Z6923,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4359 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1427,(R Z5047 u117 117),Z1427,Z1427⟩,⟨(R u44 Z2253 44),Z5656,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3328,Z7239,Z3328,Z3328⟩⟩,⟨⟨(R Z678 u16 16),(R Z4734 u76 76),(R Z678 u16 16),(R Z678 u16 16)⟩,⟨Z1724,(R (R (R Z5144 u20 20) u84 84) u117 117),Z1724,Z1724⟩,⟨(R Z2501 u108 108),(R Z5799 u120 120),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3575,(R Z7613 u99 99),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1023,(R Z4857 u76 76),Z1023,Z1023⟩,⟨Z1939,(R Z5422 u93 93),Z1939,Z1939⟩,⟨(R Z2743 u61 61),(R Z6843 u28 28),(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨Z290,(R (R Z4142 u20 20) u84 84),Z290,Z290⟩,⟨Z1222,Z4964,Z1222,Z1222⟩,⟨(R u121 Z2112 121),(R Z5540 u93 93),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6979,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z453,(R Z4455 u117 117),Z453,Z453⟩,⟨(R u62 Z1515 62),(R (R Z5071 u20 20) u84 84),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u109 Z2339 109),(R Z5695 u120 120),(R u109 Z2339 109),(R u109 Z2339 109)⟩,⟨Z3384,(R Z7277 u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R (R (R Z4755 u20 20) u76 76) u84 84),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1753,(R (R Z5173 u20 20) u84 84),Z1753,Z1753⟩,⟨Z2585,(R (R Z5847 u117 117) u120 120),Z2585,Z2585⟩,⟨Z3633,Z7699,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3881,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1087,(R (R Z4885 u76 76) u117 117),Z1087,Z1087⟩,⟨Z1965,Z5455,Z1965,Z1965⟩,⟨(R u126 Z2818 126),(R Z6867 u99 99),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4178 u20 20) u84 84) u120 120),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u90 Z1328 90),(R Z4987 u117 117),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2171,(R (R (R Z5581 u93 93) u117 117) u120 120),Z2171,Z2171⟩,⟨Z3106,(R Z7019 u99 99),Z3106,Z3106⟩⟩,⟨⟨Z515,Z4564,Z515,Z515⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5105 u20 20) u84 84) u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u126 (R u109 Z2384 109) 126),(R Z5734 u117 117),(R u126 (R u109 Z2384 109) 126),(R u126 (R u109 Z2384 109) 126)⟩,⟨Z3441,(R Z7357 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u80 Z804 80),(R Z4774 u76 76),(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1790,Z5212,Z1790,Z1790⟩,⟨Z2620,(R Z6533 u28 28),Z2620,Z2620⟩,⟨Z3689,(R Z7742 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4006 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1128 u94 94),(R (R Z4909 u20 20) u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u7 Z1993 7),(R Z5477 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R Z2877 u117 117) u127 127),Z6896,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z334,Z4227,Z334,Z334⟩,⟨Z1375,Z5014,Z1375,Z1375⟩,⟨(R (R Z2236 u99 99) u108 108),Z5612,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨(R u63 Z3229 63),(R Z7128 u28 28),(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z605,(R Z4610 u120 120),Z605,Z605⟩,⟨(R u80 Z1651 80),(R (R (R Z5124 u20 20) u84 84) u120 120),(R u80 Z1651 80),(R u80 Z1651 80)⟩,⟨Z2434,Z5759,Z2434,Z2434⟩,⟨Z3505,Z7538,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4809 u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u44 Z1832 44),Z5248,(R u44 Z1832 44),(R u44 Z1832 44)⟩,⟨(R Z2663 u99 99),(R Z6741 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3776,(R Z7779 u99 99),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z941 u20 20),(R Z4839 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u109 Z1899 109),Z5296,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨Z2706,Z6813,Z2706,Z2706⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4122 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1174 71),(R Z4934 u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2067,(R Z5523 u93 93),Z2067,Z2067⟩,⟨(R u121 Z2961 121),Z6931,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4387 u93 93),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1455,(R (R Z5058 u20 20) u84 84),Z1455,Z1455⟩,⟨(R u44 Z2257 44),Z5666,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨Z3341,(R Z7252 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u80 Z689 80),(R Z4739 u76 76),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1735,(R (R Z5150 u20 20) u84 84),Z1735,Z1735⟩,⟨(R u57 Z2518 57),Z5805,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3593,Z7641,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3862,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1047,(R Z4863 u76 76),Z1047,Z1047⟩,⟨Z1950,Z5433,Z1950,Z1950⟩,⟨(R u62 Z2774 62),Z6848,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z294,(R (R Z4151 u20 20) u84 84),Z294,Z294⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z4970 u93 93),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R (R Z5547 u93 93) u117 117),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u57 Z3033 57),Z6990,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4499 u117 117),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨Z1554,(R (R Z5091 u20 20) u84 84),Z1554,Z1554⟩,⟨(R (R u109 Z2346 109) u125 125),Z5700,(R (R u109 Z2346 109) u125 125),(R (R u109 Z2346 109) u125 125)⟩,⟨Z3390,Z7323,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z4759 u20 20) u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1757,(R (R Z5178 u20 20) u84 84),Z1757,Z1757⟩,⟨Z2596,Z5855,Z2596,Z2596⟩,⟨Z3644,(R Z7705 u99 99),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3886,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1103,(R (R Z4890 u76 76) u117 117),Z1103,Z1103⟩,⟨Z1972,(R Z5460 u117 117),Z1972,Z1972⟩,⟨(R u63 Z2827 63),Z6877,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4183 u20 20) u84 84),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),Z4993,(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R (R Z2186 u108 108) u122 122),Z5591,(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R (R Z3120 u108 108) u122 122),Z7024,(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩,⟨⟨Z535,(R Z4573 u117 117),Z535,Z535⟩,⟨Z1606,(R (R (R Z5110 u20 20) u84 84) u93 93),Z1606,Z1606⟩,⟨(R u126 Z2391 126),(R Z5739 u117 117),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3447,Z7369,Z3447,Z3447⟩⟩,⟨⟨(R u80 Z808 80),(R Z4779 u76 76),(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u44 Z1820 44),(R Z5225 u93 93),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2633,Z6713,Z2633,Z2633⟩,⟨Z3707,(R (R Z7751 u28 28) u99 99),Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4016 u76 76),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1137 7),(R (R Z4914 u20 20) u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2012 71),(R Z5490 u117 117),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2888,Z6901,Z2888,Z2888⟩⟩,⟨⟨(R u7 Z340 7),(R Z4240 u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1381,(R Z5018 u120 120),Z1381,Z1381⟩,⟨(R (R Z2240 u99 99) u108 108),Z5619,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),(R Z7145 u99 99),(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z626,(R Z4660 u117 117),Z626,Z626⟩,⟨(R u1 Z1663 1),(R (R Z5129 u20 20) u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2454,(R Z5771 u120 120),Z2454,Z2454⟩,⟨Z3521,(R Z7578 u28 28),Z3521,Z3521⟩⟩,⟨⟨Z859,(R (R Z4814 u76 76) u93 93),Z859,Z859⟩,⟨(R u44 Z1836 44),(R Z5254 u117 117),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2667,Z6753,Z2667,Z2667⟩,⟨Z3784,Z7796,Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3829,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z956,(R (R Z4845 u76 76) u117 117),Z956,Z956⟩,⟨Z1924,Z5301,Z1924,Z1924⟩,⟨(R Z2716 u84 84),Z6831,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4132 u20 20) u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1197,Z4955,Z1197,Z1197⟩,⟨(R Z2077 u120 120),(R (R Z5529 u93 93) u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z6962,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4416 u93 93),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1469 u61 61),(R (R Z5062 u20 20) u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R u44 Z2261 44),Z5673,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3355,(R Z7258 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R Z703 u94 94),(R Z4744 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1740,(R (R (R Z5154 u20 20) u84 84) u120 120),Z1740,Z1740⟩,⟨(R u121 Z2547 121),(R (R Z5811 u117 117) u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3614,(R Z7650 u28 28),Z3614,Z3614⟩⟩⟩,⟨⟨⟨Z35,Z3873,Z35,Z35⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4869 u76 76),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1954,Z5443,Z1954,Z1954⟩,⟨(R u62 Z2783 62),Z6855,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4162 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R Z4975 u93 93) u117 117),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R (R Z5555 u93 93) u117 117),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z3048 121),(R Z6999 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z484,Z4530,Z484,Z484⟩,⟨(R u63 Z1563 63),(R (R Z5096 u20 20) u84 84),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u62 Z2362 62),Z5710,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3417,Z7335,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z749 71),(R (R (R (R Z4764 u20 20) u76 76) u84 84) u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1761,(R (R (R Z5183 u20 20) u84 84) u117 117),Z1761,Z1761⟩,⟨Z2605,(R Z5864 u117 117),Z2605,Z2605⟩,⟨Z3651,Z7730,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z3978 u20 20) u76 76) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1114,(R (R Z4895 u76 76) u120 120),Z1114,Z1114⟩,⟨Z1976,Z5466,Z1976,Z1976⟩,⟨(R u63 Z2834 63),Z6888,(R u63 Z2834 63),(R u63 Z2834 63)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4199 u93 93),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1363 u28 28),(R Z4999 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u44 Z2194 44),Z5598,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨(R u62 Z3191 62),(R Z7043 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R Z543 u76 76),(R Z4579 u120 120),(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R Z5115 u20 20) u84 84),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R u63 Z2407 63),(R Z5744 u120 120),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3456,(R Z7491 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z4799 u76 76) u93 93),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1824,(R Z5233 u93 93),Z1824,Z1824⟩,⟨Z2643,Z6720,Z2643,Z2643⟩,⟨Z3729,(R Z7757 u28 28),Z3729,Z3729⟩⟩⟩,⟨⟨⟨Z163,(R Z4030 u76 76),Z163,Z163⟩,⟨(R u7 Z1145 7),(R (R (R Z4918 u20 20) u84 84) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2023 71),(R Z5495 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2904 u64 64),Z6906,(R Z2904 u64 64),(R Z2904 u64 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4315 u93 93),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1388,Z5027,Z1388,Z1388⟩,⟨(R u44 Z2245 44),(R Z5634 u117 117),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u126 Z3306 126),Z7176,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z652,(R Z4679 u117 117),Z652,Z652⟩,⟨(R u65 Z1692 65),(R (R (R Z5134 u20 20) u84 84) u117 117),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2478 u16 16) u64 64),(R Z5776 u120 120),(R (R Z2478 u16 16) u64 64),(R (R Z2478 u16 16) u64 64)⟩,⟨Z3531,(R Z7591 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R (R Z4822 u76 76) u93 93) u117 117),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z1857,(R Z5264 u117 117),Z1857,Z1857⟩,⟨Z2672,(R Z6757 u99 99),Z2672,Z2672⟩,⟨Z3799,Z7810,Z3799,Z3799⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R Z7830 u99 99),(R u1 Z4 1)⟩,⟨(R u90 Z908 90),(R Z4829 u76 76),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1867 u99 99),(R Z5274 u120 120),(R Z1867 u99 99),(R Z1867 u99 99)⟩,⟨Z2683,Z6767,Z2683,Z2683⟩⟩,⟨⟨(R Z189 u76 76),(R Z4044 u76 76),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1161 71),Z4925,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2047,(R Z5511 u93 93),Z2047,Z2047⟩,⟨(R u57 Z2941 57),Z6919,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u71 Z367 71),Z4336,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1393,Z5042,Z1393,Z1393⟩,⟨(R u44 Z2250 44),(R (R Z5647 u117 117) u120 120),(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3321,(R Z7220 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R Z673 u16 16),(R Z4716 u117 117),(R Z673 u16 16),(R Z673 u16 16)⟩,⟨Z1712,(R (R Z5141 u20 20) u84 84),Z1712,Z1712⟩,⟨(R u80 Z2490 80),(R (R Z5783 u117 117) u120 120),(R u80 Z2490 80),(R u80 Z2490 80)⟩,⟨Z3551,(R Z7598 u99 99),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z967 u84 84),(R Z4853 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1931,(R Z5310 u120 120),Z1931,Z1931⟩,⟨Z2738,(R Z6839 u28 28),Z2738,Z2738⟩⟩,⟨⟨Z269,(R (R Z4138 u20 20) u84 84),Z269,Z269⟩,⟨(R Z1207 u20 20),Z4961,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R Z2082 u120 120),(R Z5537 u93 93),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u57 Z3020 57),Z6974,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4436,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u62 Z1504 62),(R (R Z5068 u20 20) u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u109 Z2323 109),(R Z5690 u120 120),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3375,(R Z7273 u99 99),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z722 7),(R (R (R Z4751 u20 20) u76 76) u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1749,(R (R (R Z5162 u20 20) u84 84) u120 120),Z1749,Z1749⟩,⟨Z2581,Z5841,Z2581,Z2581⟩,⟨Z3619,(R Z7692 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1079,(R Z4874 u76 76),Z1079,Z1079⟩,⟨Z1961,(R Z5450 u117 117),Z1961,Z1961⟩,⟨(R u62 Z2792 62),(R Z6863 u99 99),(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z310 7),(R (R (R Z4174 u20 20) u84 84) u117 117),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u90 Z1316 90),Z4982,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2147 44),(R Z5570 u93 93),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨Z3071,Z7010,Z3071,Z3071⟩⟩,⟨⟨Z500,Z4554,Z500,Z500⟩,⟨Z1585,(R (R (R Z5102 u20 20) u84 84) u93 93),Z1585,Z1585⟩,⟨(R u126 (R u109 Z2377 109) 126),(R Z5721 u117 117),(R u126 (R u109 Z2377 109) 126),(R u126 (R u109 Z2377 109) 126)⟩,⟨Z3427,Z7342,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z798 80),(R Z4771 u76 76),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨Z1787,(R (R (R Z5190 u20 20) u84 84) u120 120),Z1787,Z1787⟩,⟨(R Z2612 u122 122),(R Z6409 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3671,(R Z7739 u28 28),Z3671,Z3671⟩⟩⟩,⟨⟨⟨Z88,(R Z4000 u76 76),Z88,Z88⟩,⟨(R Z1124 u94 94),(R (R Z4906 u20 20) u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u7 Z1987 7),Z5471,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z2874 u117 117) u120 120),Z6893,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z331 71),Z4216,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1372,(R Z5008 u117 117),Z1372,Z1372⟩,⟨Z2207,Z5608,Z2207,Z2207⟩,⟨(R u126 Z3202 126),(R Z7108 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u44 Z555 44),Z4599,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u80 Z1642 80),(R (R Z5121 u20 20) u84 84),(R u80 Z1642 80),(R u80 Z1642 80)⟩,⟨(R u109 Z2429 109),Z5755,(R u109 Z2429 109),(R u109 Z2429 109)⟩,⟨Z3500,Z7520,Z3500,Z3500⟩⟩,⟨⟨(R u65 Z845 65),(R Z4804 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u44 Z1829 44),Z5241,(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R Z2660 u99 99),(R Z6738 u28 28),(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3759,(R Z7769 u99 99),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3821,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z917,(R (R Z4835 u76 76) u120 120),Z917,Z917⟩,⟨(R Z1893 u45 45),Z5283,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2694,(R Z6799 u99 99),Z2694,Z2694⟩⟩,⟨⟨Z194,(R Z4107 u117 117),Z194,Z194⟩,⟨(R u71 Z1169 71),Z4931,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2057,(R (R Z5517 u93 93) u117 117),Z2057,Z2057⟩,⟨(R u121 Z2955 121),Z6924,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z387,Z4364,Z387,Z387⟩,⟨(R u90 Z1433 90),(R Z5048 u120 120),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u44 Z2254 44),(R Z5659 u117 117),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨Z3333,Z7246,Z3333,Z3333⟩⟩,⟨⟨(R u80 Z679 80),(R Z4736 u76 76),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨Z1726,(R (R (R Z5145 u20 20) u84 84) u120 120),Z1726,Z1726⟩,⟨Z2507,Z5800,Z2507,Z2507⟩,⟨Z3579,(R Z7615 u99 99),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3859,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1032,(R Z4859 u76 76),Z1032,Z1032⟩,⟨Z1943,(R Z5424 u93 93),Z1943,Z1943⟩,⟨(R Z2744 u61 61),(R Z6845 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨Z291,(R (R Z4144 u20 20) u84 84),Z291,Z291⟩,⟨(R Z1229 u84 84),(R Z4966 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5542 u93 93),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6980,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4459 u120 120),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨(R u62 Z1516 62),(R (R (R Z5088 u20 20) u84 84) u93 93),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R (R u109 Z2342 109) u125 125),Z5696,(R (R u109 Z2342 109) u125 125),(R (R u109 Z2342 109) u125 125)⟩,⟨Z3385,Z7292,Z3385,Z3385⟩⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R (R (R Z4756 u20 20) u76 76) u84 84),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1754,(R (R (R Z5174 u20 20) u84 84) u117 117),Z1754,Z1754⟩,⟨Z2586,(R Z5848 u117 117),Z2586,Z2586⟩,⟨Z3635,Z7700,Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1088,(R (R Z4886 u76 76) u120 120),Z1088,Z1088⟩,⟨Z1966,Z5457,Z1966,Z1966⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z6868 u99 99),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4180 u20 20) u84 84) u120 120),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z4989,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2180,Z5587,Z2180,Z2180⟩,⟨Z3115,(R Z7020 u99 99),Z3115,Z3115⟩⟩,⟨⟨Z517,Z4565,Z517,Z517⟩,⟨(R (R Z1603 u93 93) u127 127),(R (R (R Z5106 u20 20) u84 84) u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2386 126),(R Z5735 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3443,(R Z7360 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z4775 u76 76),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1791,Z5213,Z1791,Z1791⟩,⟨Z2623,(R Z6549 u28 28),Z2623,Z2623⟩,⟨Z3690,(R Z7743 u28 28),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4010 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1129,(R (R Z4910 u20 20) u84 84),Z1129,Z1129⟩,⟨(R u7 Z1995 7),Z5479,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2879,Z6898,Z2879,Z2879⟩⟩,⟨⟨(R u7 Z335 7),Z4228,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1376,Z5015,Z1376,Z1376⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5613 u117 117),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨(R u63 Z3231 63),(R Z7132 u28 28),(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z620,(R Z4611 u120 120),Z620,Z620⟩,⟨(R u80 Z1652 80),(R (R Z5125 u20 20) u84 84),(R u80 Z1652 80),(R u80 Z1652 80)⟩,⟨(R u109 Z2438 109),Z5768,(R u109 Z2438 109),(R u109 Z2438 109)⟩,⟨Z3506,(R Z7547 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4810 u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1833 44),Z5249,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R Z2664 u99 99),Z6743,(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3778,(R Z7780 u99 99),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3826,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z942 u20 20),(R Z4840 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u109 Z1902 109),Z5298,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R Z2713 u120 120),Z6818,(R Z2713 u120 120),(R Z2713 u120 120)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4124 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1175 71),Z4935,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2069,(R Z5525 u93 93),Z2069,Z2069⟩,⟨(R u121 Z2962 121),Z6950,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4407 u93 93) u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1458,(R (R (R Z5059 u20 20) u84 84) u93 93),Z1458,Z1458⟩,⟨(R u44 Z2258 44),(R Z5668 u117 117),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3351,(R Z7254 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u80 Z691 80),(R Z4740 u76 76),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1736,(R (R Z5151 u20 20) u84 84),Z1736,Z1736⟩,⟨(R u121 Z2535 121),(R Z5807 u117 117),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3594,(R Z7643 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3864,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1049,(R (R Z4864 u76 76) u117 117),Z1049,Z1049⟩,⟨Z1951,Z5434,Z1951,Z1951⟩,⟨(R u62 Z2777 62),(R Z6849 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z295,(R (R Z4152 u20 20) u84 84),Z295,Z295⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z4972 u93 93),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2123 121),(R (R Z5548 u93 93) u120 120),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3034 57),(R Z6993 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z473,(R Z4500 u117 117),Z473,Z473⟩,⟨Z1556,(R (R Z5092 u20 20) u84 84),Z1556,Z1556⟩,⟨(R (R u109 Z2347 109) u125 125),(R (R Z5702 u117 117) u120 120),(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩,⟨Z3412,Z7329,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z745 71),(R (R (R Z4761 u20 20) u76 76) u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1758,(R (R (R Z5179 u20 20) u84 84) u117 117),Z1758,Z1758⟩,⟨Z2598,(R (R Z5857 u117 117) u120 120),Z2598,Z2598⟩,⟨Z3645,(R Z7713 u99 99),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z3903 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1106,(R (R Z4891 u76 76) u120 120),Z1106,Z1106⟩,⟨Z1973,(R Z5461 u120 120),Z1973,Z1973⟩,⟨Z2828,Z6884,Z2828,Z2828⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4184 u20 20) u84 84),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),Z4995,(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨(R Z2187 u122 122),Z5592,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R (R Z3121 u108 108) u122 122),Z7026,(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z538,(R Z4575 u117 117),Z538,Z538⟩,⟨(R (R Z1628 u28 28) u64 64),(R (R (R (R Z5111 u20 20) u84 84) u93 93) u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨(R u126 Z2393 126),(R Z5740 u120 120),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3451,Z7371,Z3451,Z3451⟩⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z4780 u76 76) u117 117),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1821,(R Z5228 u93 93),Z1821,Z1821⟩,⟨Z2634,Z6715,Z2634,Z2634⟩,⟨Z3708,(R (R Z7752 u28 28) u99 99),Z3708,Z3708⟩⟩⟩,⟨⟨⟨Z141,(R Z4022 u76 76),Z141,Z141⟩,⟨(R u7 Z1139 7),(R (R Z4915 u20 20) u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u71 Z2013 71),(R Z5491 u120 120),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2897,Z6903,Z2897,Z2897⟩⟩,⟨⟨(R u7 Z341 7),(R Z4243 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,Z5019,Z1384,Z1384⟩,⟨(R Z2241 u99 99),(R Z5621 u117 117),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),(R Z7153 u99 99),(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u109 Z629 109),(R Z4663 u120 120),(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R u1 Z1666 1),(R (R Z5131 u20 20) u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u44 Z2455 44),Z5772,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3524,(R Z7588 u28 28),Z3524,Z3524⟩⟩,⟨⟨Z864,(R (R Z4816 u76 76) u93 93),Z864,Z864⟩,⟨Z1837,(R Z5255 u120 120),Z1837,Z1837⟩,⟨Z2668,(R Z6754 u28 28),Z2668,Z2668⟩,⟨Z3787,(R Z7798 u99 99),Z3787,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z958,(R Z4847 u76 76),Z958,Z958⟩,⟨Z1925,(R Z5303 u117 117),Z1925,Z1925⟩,⟨(R (R Z2717 u84 84) u120 120),(R Z6832 u99 99),(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4133 u20 20) u84 84) u93 93),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1202,Z4956,Z1202,Z1202⟩,⟨Z2078,(R Z5530 u93 93),Z2078,Z2078⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6965,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4427,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1470 u61 61),(R (R Z5063 u20 20) u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R u44 Z2262 44),Z5674,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3357,Z7260,Z3357,Z3357⟩⟩,⟨⟨Z705,(R Z4745 u76 76),Z705,Z705⟩,⟨Z1741,(R (R Z5155 u20 20) u84 84),Z1741,Z1741⟩,⟨(R u121 Z2548 121),(R Z5812 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3615,(R Z7651 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3874,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R Z1075 u93 93) u117 117),(R Z4870 u76 76),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1956,Z5444,Z1956,Z1956⟩,⟨(R u62 Z2786 62),(R Z6856 u99 99),(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4166 u20 20) u84 84),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u121 (R u90 Z1270 90) 121),(R Z4977 u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨Z2136,(R (R Z5556 u93 93) u120 120),Z2136,Z2136⟩,⟨(R u121 Z3058 121),(R Z7002 u99 99),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u90 Z485 90),(R Z4539 u117 117),(R u90 Z485 90),(R u90 Z485 90)⟩,⟨Z1564,(R (R Z5097 u20 20) u84 84),Z1564,Z1564⟩,⟨(R u62 Z2364 62),(R Z5713 u117 117),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3420,(R Z7336 u99 99),Z3420,Z3420⟩⟩,⟨⟨(R u71 Z751 71),(R (R (R (R Z4765 u20 20) u76 76) u84 84) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1762,(R (R (R Z5184 u20 20) u84 84) u120 120),Z1762,Z1762⟩,⟨(R Z2607 u122 122),(R Z5866 u120 120),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3661,Z7732,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z3979 u20 20) u76 76) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1115,(R Z4896 u76 76),Z1115,Z1115⟩,⟨Z1977,Z5467,Z1977,Z1977⟩,⟨(R u63 Z2836 63),Z6889,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4200 u93 93),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1364 u28 28),Z5000,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u44 Z2196 44),Z5599,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨(R u62 Z3192 62),Z7044,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R Z544 u76 76),(R Z4580 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R Z5116 u20 20) u84 84),(R (R (R Z1632 u16 16) u28 28) u64 64),(R (R (R Z1632 u16 16) u28 28) u64 64)⟩,⟨Z2408,(R (R Z5747 u117 117) u120 120),Z2408,Z2408⟩,⟨Z3458,Z7503,Z3458,Z3458⟩⟩,⟨⟨(R u1 Z817 1),(R Z4800 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1825,Z5235,Z1825,Z1825⟩,⟨Z2646,(R Z6724 u99 99),Z2646,Z2646⟩,⟨Z3732,(R Z7761 u28 28),Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4036 u76 76) u117 117),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1146 7),(R (R Z4919 u20 20) u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2030,(R Z5499 u117 117),Z2030,Z2030⟩,⟨(R u57 Z2933 57),(R Z6907 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u71 Z363 71),Z4319,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1389,Z5036,Z1389,Z1389⟩,⟨(R u44 Z2246 44),Z5636,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R (R Z3315 u120 120) u127 127),Z7203,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨Z657,(R Z4683 u120 120),Z657,Z657⟩,⟨(R u65 Z1694 65),(R (R (R Z5135 u20 20) u84 84) u120 120),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,Z5777,Z2482,Z2482⟩,⟨Z3545,(R Z7592 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u90 Z895 90),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1860,(R Z5265 u120 120),Z1860,Z1860⟩,⟨Z2674,Z6759,Z2674,Z2674⟩,⟨Z3800,(R Z7821 u99 99),Z3800,Z3800⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3808,(R Z7832 u99 99),(R u1 Z5 1)⟩,⟨Z909,(R Z4831 u76 76),Z909,Z909⟩,⟨(R (R Z1868 u99 99) u108 108),Z5275,(R (R Z1868 u99 99) u108 108),(R (R Z1868 u99 99) u108 108)⟩,⟨(R Z2689 u20 20),Z6773,(R Z2689 u20 20),(R Z2689 u20 20)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4051 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u71 Z1163 71),Z4927,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2052,(R Z5512 u93 93),Z2052,Z2052⟩,⟨(R u57 Z2945 57),Z6920,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4344,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u90 Z1421 90),(R Z5043 u117 117),(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u44 Z2251 44),Z5653,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3322,Z7225,Z3322,Z3322⟩⟩,⟨⟨(R Z675 u16 16),(R Z4724 u120 120),(R Z675 u16 16),(R Z675 u16 16)⟩,⟨Z1713,(R (R Z5142 u20 20) u84 84),Z1713,Z1713⟩,⟨(R u80 Z2495 80),(R Z5784 u117 117),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3572,Z7603,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z968 u84 84),(R Z4854 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1936,(R Z5419 u93 93),Z1936,Z1936⟩,⟨(R Z2740 u61 61),(R Z6840 u28 28),(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z270,(R (R Z4139 u20 20) u84 84),Z270,Z270⟩,⟨(R Z1208 u20 20),(R Z4962 u117 117),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2083,(R (R Z5538 u93 93) u117 117),Z2083,Z2083⟩,⟨(R u57 Z3021 57),(R Z6975 u99 99),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z436,Z4443,Z436,Z436⟩,⟨(R u62 Z1509 62),(R (R (R Z5069 u20 20) u84 84) u117 117),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u109 Z2332 109),Z5691,(R u109 Z2332 109),(R u109 Z2332 109)⟩,⟨Z3380,(R Z7275 u99 99),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z723 7),(R (R (R Z4753 u20 20) u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1750,(R (R Z5163 u20 20) u84 84),Z1750,Z1750⟩,⟨Z2582,(R Z5843 u117 117),Z2582,Z2582⟩,⟨Z3620,(R Z7695 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1081,(R Z4883 u76 76),Z1081,Z1081⟩,⟨Z1962,Z5452,Z1962,Z1962⟩,⟨(R u126 Z2815 126),(R Z6864 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4175 u20 20) u84 84) u117 117),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u90 Z1317 90),Z4984,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2151 44),(R (R Z5574 u93 93) u120 120),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7016 u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z503,Z4555,Z503,Z503⟩,⟨(R Z1600 u93 93),(R (R (R Z5103 u20 20) u84 84) u93 93),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u126 (R u109 Z2380 109) 126),Z5723,(R u126 (R u109 Z2380 109) 126),(R u126 (R u109 Z2380 109) 126)⟩,⟨Z3428,(R Z7343 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u80 Z799 80),(R Z4772 u76 76),(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1788,(R Z5208 u93 93),Z1788,Z1788⟩,⟨Z2613,(R Z6493 u28 28),Z2613,Z2613⟩,⟨Z3675,(R Z7740 u28 28),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4002 u76 76),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1126 u94 94),(R (R (R Z4907 u20 20) u84 84) u93 93),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u7 Z1990 7),Z5474,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R Z6894 u99 99),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z332 71),Z4218,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1373,(R Z5009 u120 120),Z1373,Z1373⟩,⟨Z2228,Z5610,Z2228,Z2228⟩,⟨(R u126 Z3207 126),Z7119,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u44 Z561 44),(R Z4607 u117 117),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u80 Z1649 80),(R (R Z5122 u20 20) u84 84),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u109 Z2431 109),Z5756,(R u109 Z2431 109),(R u109 Z2431 109)⟩,⟨Z3501,(R Z7532 u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z847 65),(R Z4806 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1830,(R Z5244 u120 120),Z1830,Z1830⟩,⟨Z2661,Z6739,Z2661,Z2661⟩,⟨Z3763,Z7774,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z938 u20 20),(R Z4836 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,(R Z5294 u117 117),Z1894,Z1894⟩,⟨Z2695,(R Z6808 u28 28),Z2695,Z2695⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4108 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1171 71),Z4932,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2058,(R Z5519 u93 93),Z2058,Z2058⟩,⟨(R u121 Z2956 121),(R Z6925 u99 99),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4371 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R (R Z5051 u117 117) u120 120),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u44 Z2255 44),Z5663,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3335,(R Z7248 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u80 Z680 80),(R (R Z4737 u76 76) u93 93),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1729,(R (R Z5146 u20 20) u84 84),Z1729,Z1729⟩,⟨(R u57 Z2509 57),(R Z5803 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3589,(R Z7616 u99 99),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1044,(R Z4861 u76 76),Z1044,Z1044⟩,⟨Z1948,(R Z5429 u93 93),Z1948,Z1948⟩,⟨(R Z2745 u61 61),(R Z6846 u28 28),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z292,(R (R Z4146 u20 20) u84 84),Z292,Z292⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z4967 u93 93),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u121 Z2117 121),(R Z5544 u93 93),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),Z6983,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z462,Z4478,Z462,Z462⟩,⟨(R u62 Z1520 62),(R (R Z5089 u20 20) u84 84),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R (R u109 Z2344 109) u125 125),(R Z5698 u117 117),(R (R u109 Z2344 109) u125 125),(R (R u109 Z2344 109) u125 125)⟩,⟨Z3386,Z7320,Z3386,Z3386⟩⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z4757 u20 20) u76 76) u84 84),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨Z1755,(R (R (R Z5175 u20 20) u84 84) u120 120),Z1755,Z1755⟩,⟨Z2589,(R Z5850 u120 120),Z2589,Z2589⟩,⟨Z3641,Z7703,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3883,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1100,(R Z4887 u76 76),Z1100,Z1100⟩,⟨Z1969,Z5458,Z1969,Z1969⟩,⟨Z2825,Z6875,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4181 u20 20) u84 84),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),Z4991,(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R (R Z2183 u108 108) u122 122),Z5588,(R (R Z2183 u108 108) u122 122),(R (R Z2183 u108 108) u122 122)⟩,⟨(R (R Z3118 u108 108) u122 122),(R Z7021 u99 99),(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩,⟨⟨Z518,Z4567,Z518,Z518⟩,⟨(R Z1604 u127 127),(R (R (R Z5108 u20 20) u84 84) u93 93),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2388 126),Z5736,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3445,(R Z7363 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z4777 u76 76),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨Z1818,Z5215,Z1818,Z1818⟩,⟨Z2629,(R Z6557 u28 28),Z2629,Z2629⟩,⟨Z3691,(R Z7746 u28 28),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4012 u76 76),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1132 7),(R (R Z4911 u20 20) u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u7 Z1996 7),Z5488,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2884,Z6899,Z2884,Z2884⟩⟩,⟨⟨(R u7 Z337 7),Z4236,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1377,Z5016,Z1377,Z1377⟩,⟨(R Z2238 u108 108),Z5615,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7140,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z621 u45 45),Z4614,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨(R Z1654 u94 94),(R (R Z5127 u20 20) u84 84),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u109 Z2440 109),Z5769,(R u109 Z2440 109),(R u109 Z2440 109)⟩,⟨Z3517,Z7566,Z3517,Z3517⟩⟩,⟨⟨(R u65 Z854 65),(R Z4811 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1834,Z5251,Z1834,Z1834⟩,⟨(R Z2665 u99 99),Z6745,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3780,(R Z7781 u99 99),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3827,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z943,(R Z4842 u76 76),Z943,Z943⟩,⟨(R u109 Z1908 109),(R Z5299 u117 117),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6824,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4130 u20 20) u84 84),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1182,(R Z4952 u93 93),Z1182,Z1182⟩,⟨Z2071,(R Z5526 u93 93),Z2071,Z2071⟩,⟨(R u121 Z2963 121),Z6957,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4408 u93 93) u117 117),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1461,(R (R Z5060 u20 20) u84 84),Z1461,Z1461⟩,⟨(R u44 Z2259 44),(R Z5669 u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨Z3352,(R Z7255 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u80 Z693 80),(R Z4741 u76 76),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1738,(R (R Z5152 u20 20) u84 84),Z1738,Z1738⟩,⟨(R u121 Z2541 121),(R Z5808 u120 120),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3596,(R (R Z7645 u28 28) u99 99),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1072 u117 117),(R (R Z4865 u76 76) u120 120),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z1952,Z5436,Z1952,Z1952⟩,⟨(R u62 Z2780 62),Z6851,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z296,(R (R Z4154 u20 20) u84 84),Z296,Z296⟩,⟨Z1235,(R Z4973 u93 93),Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R Z5549 u93 93),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3046 121),(R Z6995 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u90 Z476 90),Z4519,(R u90 Z476 90),(R u90 Z476 90)⟩,⟨(R u63 Z1557 63),(R (R Z5093 u20 20) u84 84),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2348,(R Z5703 u117 117),Z2348,Z2348⟩,⟨Z3413,(R Z7333 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z4762 u20 20) u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1759,(R (R (R Z5180 u20 20) u84 84) u120 120),Z1759,Z1759⟩,⟨Z2599,(R Z5860 u120 120),Z2599,Z2599⟩,⟨Z3647,(R Z7715 u99 99),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3974 u76 76),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1108,(R Z4892 u76 76),Z1108,Z1108⟩,⟨Z1974,Z5462,Z1974,Z1974⟩,⟨(R u63 Z2830 63),Z6885,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z324 71),Z4195,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1341,Z4996,Z1341,Z1341⟩,⟨(R (R Z2188 u108 108) u122 122),(R Z5594 u117 117),(R (R Z2188 u108 108) u122 122),(R (R Z2188 u108 108) u122 122)⟩,⟨(R (R Z3123 u108 108) u122 122),Z7035,(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩,⟨⟨(R Z540 u76 76),(R Z4576 u117 117),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R (R Z5112 u20 20) u84 84) u93 93) u120 120),(R (R (R Z1629 u16 16) u28 28) u64 64),(R (R (R Z1629 u16 16) u28 28) u64 64)⟩,⟨(R u126 Z2394 126),Z5741,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3452,(R Z7380 u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R (R Z4781 u76 76) u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1822,(R Z5230 u93 93),Z1822,Z1822⟩,⟨Z2635,Z6717,Z2635,Z2635⟩,⟨Z3713,(R (R Z7753 u28 28) u99 99),Z3713,Z3713⟩⟩⟩,⟨⟨⟨Z156,(R Z4024 u76 76),Z156,Z156⟩,⟨(R u7 Z1141 7),(R (R Z4916 u20 20) u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2018 71),Z5492,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2899 u64 64),Z6904,(R Z2899 u64 64),(R Z2899 u64 64)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4244 u120 120),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1386,Z5022,Z1386,Z1386⟩,⟨(R u44 Z2243 44),(R Z5622 u120 120),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u126 Z3302 126),(R Z7155 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u109 Z632 109),Z4666,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R u1 Z1672 1),(R (R Z5132 u20 20) u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2456,Z5774,Z2456,Z2456⟩,⟨Z3527,(R Z7589 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R (R Z4817 u76 76) u93 93),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨(R u44 Z1838 44),Z5261,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2669,Z6755,Z2669,Z2669⟩,⟨Z3789,(R Z7800 u99 99),Z3789,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3832,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,(R Z4849 u76 76),Z961,Z961⟩,⟨Z1926,(R Z5304 u120 120),Z1926,Z1926⟩,⟨(R (R Z2718 u84 84) u120 120),Z6834,(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩⟩,⟨⟨Z247,(R (R (R Z4134 u20 20) u84 84) u93 93),Z247,Z247⟩,⟨(R Z1203 u20 20),Z4957,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2079 u120 120),(R Z5532 u93 93),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6968,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u65 Z427 65),Z4430,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1471 u61 61),(R (R Z5064 u20 20) u84 84),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R u44 Z2264 44),(R Z5676 u117 117),(R u44 Z2264 44),(R u44 Z2264 44)⟩,⟨Z3359,Z7262,Z3359,Z3359⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4747 u76 76) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1743,(R (R Z5158 u20 20) u84 84),Z1743,Z1743⟩,⟨(R Z2556 u117 117),(R Z5814 u120 120),(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3616,Z7654,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3875,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1076,(R Z4871 u76 76),Z1076,Z1076⟩,⟨Z1957,Z5445,Z1957,Z1957⟩,⟨(R u62 Z2787 62),Z6858,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4170 u20 20) u84 84),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z4979,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 Z2137 44),(R Z5557 u93 93),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u121 Z3059 121),Z7003,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u90 Z486 90),(R Z4540 u117 117),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨(R u63 Z1566 63),(R (R (R Z5098 u20 20) u84 84) u117 117),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u62 Z2365 62),(R Z5714 u120 120),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3422,Z7337,Z3422,Z3422⟩⟩,⟨⟨(R u80 Z787 80),(R (R (R Z4766 u20 20) u76 76) u84 84),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨Z1763,(R (R Z5185 u20 20) u84 84),Z1763,Z1763⟩,⟨(R Z2608 u122 122),(R (R Z5869 u117 117) u120 120),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3663,(R (R Z7734 u28 28) u99 99),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z3980 u20 20) u76 76) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1118,(R (R (R Z4898 u76 76) u117 117) u120 120),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z5468,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2848,Z6890,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z328 71),Z4203,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1368,Z5002,Z1368,Z1368⟩,⟨(R u44 Z2198 44),Z5601,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u62 Z3193 62),Z7056,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z545,Z4582,Z545,Z545⟩,⟨Z1637,(R (R Z5117 u20 20) u84 84),Z1637,Z1637⟩,⟨(R u63 Z2411 63),(R Z5748 u117 117),(R u63 Z2411 63),(R u63 Z2411 63)⟩,⟨Z3489,(R Z7505 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u1 Z823 1),(R Z4801 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u44 Z1826 44),Z5237,(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2648,Z6725,Z2648,Z2648⟩,⟨Z3750,(R Z7762 u28 28),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z4038 u76 76) u120 120),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u7 Z1148 7),Z4922,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2041,(R Z5500 u120 120),Z2041,Z2041⟩,⟨(R u57 Z2935 57),Z6909,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u71 Z364 71),Z4330,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1390,(R Z5038 u117 117),Z1390,Z1390⟩,⟨(R u44 Z2247 44),(R Z5639 u117 117),(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨Z3317,Z7204,Z3317,Z3317⟩⟩,⟨⟨Z659,(R Z4696 u117 117),Z659,Z659⟩,⟨(R u65 Z1695 65),(R (R Z5136 u20 20) u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u80 Z2484 80),(R Z5779 u117 117),(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3546,(R Z7594 u28 28),Z3546,Z3546⟩⟩,⟨⟨Z897,(R (R Z4824 u76 76) u93 93),Z897,Z897⟩,⟨Z1863,Z5266,Z1863,Z1863⟩,⟨Z2677,Z6761,Z2677,Z2677⟩,⟨Z3801,(R Z7824 u99 99),Z3801,Z3801⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3809,Z7846,(R u1 Z6 1)⟩,⟨(R u90 Z910 90),(R Z4832 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R (R Z1869 u99 99) u108 108),Z5278,(R (R Z1869 u99 99) u108 108),(R (R Z1869 u99 99) u108 108)⟩,⟨(R Z2690 u20 20),Z6794,(R Z2690 u20 20),(R Z2690 u20 20)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z4067 u93 93),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u71 Z1165 71),Z4928,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2053,(R Z5514 u93 93),Z2053,Z2053⟩,⟨(R u57 Z2946 57),(R Z6922 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z4356 u117 117),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨(R u90 Z1424 90),(R Z5044 u120 120),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2252 44),Z5654,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3326,Z7227,Z3326,Z3326⟩⟩,⟨⟨(R Z676 u16 16),(R (R (R Z4733 u20 20) u76 76) u84 84),(R Z676 u16 16),(R Z676 u16 16)⟩,⟨Z1723,(R (R Z5143 u20 20) u84 84),Z1723,Z1723⟩,⟨(R u80 Z2500 80),(R Z5786 u120 120),(R u80 Z2500 80),(R u80 Z2500 80)⟩,⟨Z3574,Z7604,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z969,(R (R Z4855 u76 76) u117 117),Z969,Z969⟩,⟨Z1937,(R Z5421 u93 93),Z1937,Z1937⟩,⟨(R Z2741 u61 61),(R (R Z6841 u28 28) u99 99),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z289,(R (R Z4140 u20 20) u84 84),Z289,Z289⟩,⟨Z1210,(R Z4963 u120 120),Z1210,Z1210⟩,⟨(R u57 Z2086 57),(R (R Z5539 u93 93) u120 120),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z3022 57),Z6976,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z440,Z4447,Z440,Z440⟩,⟨(R u62 Z1510 62),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u109 Z2336 109),Z5693,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨Z3382,(R Z7276 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z725 7),(R (R (R (R Z4754 u20 20) u76 76) u84 84) u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1752,(R (R Z5172 u20 20) u84 84),Z1752,Z1752⟩,⟨Z2584,(R Z5844 u120 120),Z2584,Z2584⟩,⟨Z3632,Z7697,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3880,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1082,(R Z4884 u76 76),Z1082,Z1082⟩,⟨Z1963,Z5454,Z1963,Z1963⟩,⟨(R u126 Z2816 126),(R Z6866 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4176 u20 20) u84 84) u117 117),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u90 Z1322 90),Z4985,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2161,(R (R Z5577 u93 93) u117 117),Z2161,Z2161⟩,⟨Z3104,(R Z7017 u99 99),Z3104,Z3104⟩⟩,⟨⟨Z514,Z4562,Z514,Z514⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R (R Z5104 u20 20) u84 84) u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u126 (R u109 Z2382 109) 126),Z5732,(R u126 (R u109 Z2382 109) 126),(R u126 (R u109 Z2382 109) 126)⟩,⟨Z3430,(R Z7356 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u80 Z800 80),(R Z4773 u76 76),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1789,Z5209,Z1789,Z1789⟩,⟨Z2619,Z6497,Z2619,Z2619⟩,⟨Z3677,(R (R Z7741 u28 28) u99 99),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4003 u76 76),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1127 u94 94),(R (R Z4908 u20 20) u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u7 Z1992 7),Z5475,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z2876 u120 120) u127 127),Z6895,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z333 71),Z4220,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1374,Z5010,Z1374,Z1374⟩,⟨Z2234,Z5611,Z2234,Z2234⟩,⟨(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),Z7126,(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126)⟩⟩,⟨⟨Z599,(R Z4608 u117 117),Z599,Z599⟩,⟨Z1650,(R (R (R Z5123 u20 20) u84 84) u117 117),Z1650,Z1650⟩,⟨Z2432,(R Z5757 u117 117),Z2432,Z2432⟩,⟨Z3503,Z7537,Z3503,Z3503⟩⟩,⟨⟨(R u65 Z849 65),(R Z4807 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1831,Z5245,Z1831,Z1831⟩,⟨(R Z2662 u99 99),Z6740,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3775,Z7775,Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R Z940 u20 20),(R Z4838 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1897 u45 45),(R Z5295 u120 120),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2700,(R Z6811 u99 99),Z2700,Z2700⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4112 u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1172 71),(R Z4933 u117 117),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2061,(R Z5522 u93 93),Z2061,Z2061⟩,⟨(R u121 Z2957 121),Z6926,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4379 u93 93),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1449,(R Z5054 u120 120),Z1449,Z1449⟩,⟨(R u44 Z2256 44),Z5665,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3339,(R (R Z7250 u28 28) u99 99),Z3339,Z3339⟩⟩,⟨⟨Z683,(R Z4738 u76 76),Z683,Z683⟩,⟨Z1734,(R (R Z5148 u20 20) u84 84),Z1734,Z1734⟩,⟨(R u57 Z2512 57),(R Z5804 u120 120),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3591,Z7634,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1046,(R Z4862 u76 76),Z1046,Z1046⟩,⟨Z1949,Z5431,Z1949,Z1949⟩,⟨Z2772,(R Z6847 u28 28),Z2772,Z2772⟩⟩,⟨⟨Z293,(R (R Z4150 u20 20) u84 84),Z293,Z293⟩,⟨(R (R Z1231 u84 84) u120 120),(R Z4969 u93 93),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R Z5545 u93 93),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3032 57),Z6986,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z464 u26 26),Z4486,(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1553,(R (R Z5090 u20 20) u84 84),Z1553,Z1553⟩,⟨(R (R u109 Z2345 109) u125 125),(R Z5699 u120 120),(R (R u109 Z2345 109) u125 125),(R (R u109 Z2345 109) u125 125)⟩,⟨Z3388,(R Z7322 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R (R Z4758 u20 20) u76 76) u84 84),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1756,(R (R Z5176 u20 20) u84 84),Z1756,Z1756⟩,⟨Z2590,(R Z5854 u120 120),Z2590,Z2590⟩,⟨Z3642,Z7704,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3884,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1101,(R Z4889 u76 76),Z1101,Z1101⟩,⟨Z1971,Z5459,Z1971,Z1971⟩,⟨Z2826,Z6876,Z2826,Z2826⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4182 u20 20) u84 84),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u90 Z1338 90) u122 122),Z4992,(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5589,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩,⟨(R Z3119 u122 122),Z7022,(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩,⟨⟨Z519,Z4569,Z519,Z519⟩,⟨(R (R Z1605 u93 93) u127 127),(R (R (R Z5109 u20 20) u84 84) u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2390 126),Z5738,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3446,Z7364,Z3446,Z3446⟩⟩,⟨⟨(R u80 (R Z807 u76 76) 80),(R Z4778 u76 76),(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1819,(R Z5222 u93 93),Z1819,Z1819⟩,⟨Z2632,Z6597,Z2632,Z2632⟩,⟨Z3696,(R (R Z7749 u28 28) u99 99),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4014 u76 76),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1135 7),(R (R Z4912 u20 20) u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2007 71),Z5489,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2885,Z6900,Z2885,Z2885⟩⟩,⟨⟨(R u7 Z338 7),(R Z4239 u117 117),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1379,(R Z5017 u117 117),Z1379,Z1379⟩,⟨(R (R Z2239 u99 99) u108 108),Z5618,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7144,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R Z625 u45 45),(R Z4659 u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1659,(R (R Z5128 u20 20) u84 84),Z1659,Z1659⟩,⟨(R Z2452 u127 127),(R Z5770 u117 117),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3519,(R Z7568 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4813 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u44 Z1835 44),Z5252,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2666,Z6747,Z2666,Z2666⟩,⟨Z3782,Z7789,Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3828,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z954,(R Z4843 u76 76),Z954,Z954⟩,⟨(R Z1920 u117 117),(R Z5300 u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6830,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4131 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1191,Z4954,Z1191,Z1191⟩,⟨Z2074,(R (R Z5528 u93 93) u117 117),Z2074,Z2074⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z6961 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4411 u93 93) u120 120),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1464,(R (R Z5061 u20 20) u84 84),Z1464,Z1464⟩,⟨(R u44 Z2260 44),Z5670,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨Z3353,(R Z7256 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z696,(R Z4742 u76 76),Z696,Z696⟩,⟨Z1739,(R (R (R Z5153 u20 20) u84 84) u117 117),Z1739,Z1739⟩,⟨(R u121 Z2542 121),Z5809,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3613,(R Z7647 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1073 u93 93) u117 117),(R Z4866 u76 76),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z1953,Z5441,Z1953,Z1953⟩,⟨(R u62 Z2781 62),Z6854,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z298,(R (R Z4156 u20 20) u84 84),Z298,Z298⟩,⟨(R u57 Z1248 57),(R Z4974 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5552 u93 93),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z3047 121),(R Z6996 u28 28),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u90 Z483 90),Z4527,(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u63 Z1560 63),(R (R Z5095 u20 20) u84 84),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u62 Z2360 62),(R Z5705 u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3415,Z7334,Z3415,Z3415⟩⟩,⟨⟨(R u71 Z748 71),(R (R (R Z4763 u20 20) u76 76) u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1760,(R (R Z5181 u20 20) u84 84),Z1760,Z1760⟩,⟨Z2602,(R (R Z5863 u117 117) u120 120),Z2602,Z2602⟩,⟨Z3649,Z7724,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3976 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1112,(R (R Z4894 u76 76) u117 117),Z1112,Z1112⟩,⟨Z1975,Z5464,Z1975,Z1975⟩,⟨(R u63 Z2833 63),Z6887,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4197 u93 93),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1358,(R Z4998 u117 117),Z1358,Z1358⟩,⟨Z2189,Z5596,Z2189,Z2189⟩,⟨(R u62 Z3189 62),Z7042,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z541 u76 76),(R Z4578 u120 120),(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R Z1630 u16 16) u64 64),(R (R (R Z5113 u20 20) u84 84) u93 93),(R (R Z1630 u16 16) u64 64),(R (R Z1630 u16 16) u64 64)⟩,⟨Z2401,(R Z5743 u117 117),Z2401,Z2401⟩,⟨Z3455,Z7396,Z3455,Z3455⟩⟩,⟨⟨Z811,(R Z4782 u76 76),Z811,Z811⟩,⟨(R u44 Z1823 44),(R (R Z5231 u93 93) u117 117),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2640,Z6719,Z2640,Z2640⟩,⟨Z3725,(R Z7754 u28 28),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4026 u76 76),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u7 Z1143 7),(R (R (R Z4917 u20 20) u84 84) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2019 71),Z5494,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2900 u64 64),Z6905,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨(R u71 Z361 71),Z4248,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1387,(R Z5025 u117 117),Z1387,Z1387⟩,⟨(R u44 Z2244 44),Z5623,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨(R u126 Z3303 126),Z7158,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z646 u93 93),Z4668,(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u1 Z1675 1),(R (R Z5133 u20 20) u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u44 Z2459 44),(R Z5775 u117 117),(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3528,(R (R Z7590 u28 28) u99 99),Z3528,Z3528⟩⟩,⟨⟨(R Z887 u20 20),(R (R Z4820 u76 76) u93 93),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1856,Z5262,Z1856,Z1856⟩,⟨Z2671,Z6756,Z2671,Z2671⟩,⟨Z3795,(R Z7801 u99 99),Z3795,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z964 u84 84),(R Z4850 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1928,(R (R Z5307 u117 117) u120 120),Z1928,Z1928⟩,⟨Z2729,Z6836,Z2729,Z2729⟩⟩,⟨⟨Z267,(R (R (R Z4135 u20 20) u84 84) u93 93),Z267,Z267⟩,⟨(R Z1205 u20 20),Z4959,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2080 u120 120),(R Z5535 u93 93),(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨Z3018,(R Z6972 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z428 65),Z4434,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1472 u61 61),(R (R Z5066 u20 20) u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u44 Z2266 44),(R Z5677 u120 120),(R u44 Z2266 44),(R u44 Z2266 44)⟩,⟨Z3372,Z7264,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4748 u76 76) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1744,(R (R Z5159 u20 20) u84 84),Z1744,Z1744⟩,⟨Z2560,(R Z5839 u117 117),Z2560,Z2560⟩,⟨Z3617,Z7659,Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3876,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1077,(R (R Z4872 u76 76) u117 117),Z1077,Z1077⟩,⟨Z1959,Z5447,Z1959,Z1959⟩,⟨(R u62 Z2789 62),Z6860,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4171 u20 20) u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u121 Z1276 121),Z4980,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2138 44),(R Z5566 u93 93),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u121 Z3060 121),Z7007,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z488 u76 76),(R Z4542 u120 120),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u63 Z1569 63),(R (R (R Z5099 u20 20) u84 84) u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R u62 Z2367 62),Z5715,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3424,Z7338,Z3424,Z3424⟩⟩,⟨⟨(R u80 Z788 80),(R Z4769 u76 76),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1764,(R (R (R (R Z5187 u20 20) u84 84) u117 117) u120 120),Z1764,Z1764⟩,⟨(R Z2610 u122 122),Z6029,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3665,(R Z7736 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3982 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1121,(R (R Z4901 u76 76) u120 120),Z1121,Z1121⟩,⟨(R u7 Z1984 7),(R Z5469 u117 117),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),(R Z6891 u28 28),(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z329 71),Z4214,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1369,Z5005,Z1369,Z1369⟩,⟨Z2200,Z5602,Z2200,Z2200⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7062,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z548,Z4584,Z548,Z548⟩,⟨(R u80 Z1638 80),(R (R Z5118 u20 20) u84 84),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R Z2423 u45 45),(R Z5750 u120 120),(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨Z3491,Z7510,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z840 65),(R Z4802 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u44 Z1827 44),Z5238,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2652,Z6726,Z2652,Z2652⟩,⟨Z3752,(R Z7767 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z4039 u76 76) u120 120),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u7 Z1149 7),(R Z4923 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2042,Z5501,Z2042,Z2042⟩,⟨(R u57 Z2937 57),(R Z6910 u99 99),(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4332,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1391,(R Z5039 u120 120),Z1391,Z1391⟩,⟨(R u44 Z2248 44),(R Z5640 u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨Z3318,(R Z7208 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z669,(R (R Z4711 u117 117) u120 120),Z669,Z669⟩,⟨(R u65 Z1703 65),(R (R Z5138 u20 20) u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2488,(R Z5780 u120 120),Z2488,Z2488⟩,⟨Z3547,(R Z7595 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u90 Z899 90),(R Z4826 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R (R Z1865 u99 99) u108 108),Z5268,(R (R Z1865 u99 99) u108 108),(R (R Z1865 u99 99) u108 108)⟩,⟨Z2678,Z6762,Z2678,Z2678⟩,⟨Z3803,(R Z7825 u99 99),Z3803,Z3803⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33803 ok33803)
