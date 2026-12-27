import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s24532 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 15033491552) (lf 155653) (lf 155653)) (node (lf 8486322024707295297670) (lf 136350985551916) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8707800064226900869260) (lf 87971265249306) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 132507192074417)) (node (node (lf 95117487743109) (lf 8043681219631762702360) (lf 95117487743109) (lf 95117487743109)) (node (lf 62125695672361) (lf 8412724206189379584058) (lf 62125695672361) (lf 62125695672361)) (node (lf 981902380672499858) (lf 111062083518506) (lf 981902380672499858) (lf 981902380672499858)) (lf 3293463)) (node (node (lf 84022336846697872777953286) (lf 8412634117704157593628) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1564735) (lf 136353133035596) (lf 1564735) (lf 1564735)) (lf 123710025212065) (lf 3424613)) (node (node (lf 14966595743) (lf 1035937872303685672) (lf 14966595743) (lf 14966595743)) (node (lf 118211393167559) (lf 96766150443016) (lf 118211393167559) (lf 118211393167559)) (lf 136905372803273) (lf 900805696441352220))) (node (node (node (lf 1335435) (lf 1117012563415990362) (lf 1335435) (lf 1335435)) (node (lf 129204361715875) (lf 8634112148975479734316) (lf 129204361715875) (lf 129204361715875)) (node (lf 14966989007) (lf 93469226123296) (lf 14966989007) (lf 14966989007)) (lf 1666396739890462770)) (node (node (lf 1302667) (lf 9150566928849641881624) (lf 1302667) (lf 1302667)) (node (lf 1080969475564880044) (lf 8043699256020504772672) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1558297154224275530) (lf 7305793463174249873470) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3326247)) (node (node (lf 153933305790472) (lf 8634103132980131954716) (lf 153933305790472) (lf 153933305790472)) (node (lf 35738356162593) (lf 136354072559706) (lf 35738356162593) (lf 35738356162593)) (lf 15772475619) (lf 3342703)) (node (node (lf 87045020344130017658339344) (lf 1053959967663112232) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 128106595147973) (lf 1044957168468213768) (lf 128106595147973) (lf 128106595147973)) (lf 131407411765419) (lf 117656804573224))) (node (node (node (lf 13221601413) (lf 864774695634141208) (lf 13221601413) (lf 13221601413)) (node (lf 97318390292621) (lf 119858981978166) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 127554757672996) (lf 53331750363153) (lf 53331750363153)) (lf 1933532)) (node (node (lf 3288473609) (lf 1035913683047612444) (lf 3288473609) (lf 3288473609)) (node (lf 12819292311) (lf 8855419045659984740416) (lf 12819292311) (lf 12819292311)) (node (lf 15101305051) (lf 111063962566726) (lf 15101305051) (lf 15101305051)) (lf 3178821)) (node (node (lf 120407060603027) (lf 1053936877918584872) (lf 120407060603027) (lf 120407060603027)) (node (lf 14161600707) (lf 9150566962934502342742) (lf 14161600707) (lf 14161600707)) (lf 127558718603460) (lf 3424633)) (node (node (lf 8264866511433774596240) (lf 7084387488397454164012) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 120410282221763) (lf 1044931879968833548) (lf 120410282221763) (lf 120410282221763)) (lf 15906480301) (lf 864791193073483830))) (node (node (node (lf 684626317392527492) (lf 7527091320773662916632) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 7449468971) (lf 109963645616186) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353681) (lf 8781442903887011250214) (lf 132506252353681) (lf 132506252353681)) (lf 3178761)) (node (node (lf 1812127763) (lf 8264961085922410414108) (lf 1812127763) (lf 1812127763)) (node (lf 3959840795) (lf 126457259802696) (lf 3959840795) (lf 3959840795)) (lf 15101321423) (lf 3359067)) (node (node (lf 14832378013) (lf 1008908577555300392) (lf 14832378013) (lf 14832378013)) (node (lf 125907840311429) (lf 1044917586049024008) (lf 125907840311429) (lf 125907840311429)) (lf 127008828350631) (lf 819738704125280280)) (node (node (lf 55528357404677) (lf 9150449846254446313516) (lf 55528357404677) (lf 55528357404677)) (node (lf 1495239061920104460) (lf 1044926383081701398) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 16175194287) (lf 963875882433953856)))) (node (node (node (node (lf 286739) (lf 16107044871) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 8634040091381441675308) (lf 26940786647049) (lf 26940786647049)) (node (lf 5436465227) (lf 7305793443383040573466) (lf 5436465227) (lf 5436465227)) (lf 132507057660081)) (node (node (lf 112711552835717) (lf 8855337958876459368472) (lf 112711552835717) (lf 112711552835717)) (node (lf 62125695639569) (lf 8486529196882861523002) (lf 62125695639569) (lf 62125695639569)) (node (lf 12618104422856248672278) (lf 15570649130) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3522841)) (node (node (lf 118207768879251) (lf 123155772080156) (lf 118207768879251) (lf 118207768879251)) (node (lf 106115691405471) (lf 9150593979034708475980) (lf 106115691405471) (lf 106115691405471)) (lf 123709958095008) (lf 3359079)) (node (node (lf 12819095703) (lf 1008918473160097832) (lf 12819095703) (lf 12819095703)) (node (lf 8486430125394151096454) (lf 104462731952136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1117020816129425608) (lf 10469212171))) (node (node (node (lf 1597603) (lf 1117019160485757030) (lf 1597603) (lf 1597603)) (node (lf 8633859947400709554314) (lf 102266795671606) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 16040714443) (lf 104464342564896) (lf 16040714443) (lf 16040714443)) (lf 8121147479)) (node (node (lf 1433735) (lf 9150638986443679940632) (lf 1433735) (lf 1433735)) (node (lf 1080969475564863632) (lf 9150503900445091135552) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 122610379350219) (lf 1044949475510583358) (lf 122610379350219) (lf 122610379350219)) (lf 3309867)) (node (node (lf 1253527) (lf 9150638988642703196188) (lf 1253527) (lf 1253527)) (node (lf 12953575585) (lf 131956428636256) (lf 12953575585) (lf 12953575585)) (lf 15772442787) (lf 3457393)) (node (node (lf 106113677910173) (lf 1080987063388209192) (lf 106113677910173) (lf 106113677910173)) (node (lf 128106595131529) (lf 7453160222693544607756) (lf 128106595131529) (lf 128106595131529)) (lf 1071986469458493610) (lf 136348502523944))) (node (node (node (lf 188423) (lf 1053925882802274328) (lf 188423) (lf 188423)) (node (lf 96768634470540) (lf 128655075131446) (lf 96768634470540) (lf 96768634470540)) (node (lf 123709085573321) (lf 127556502716452) (lf 123709085573321) (lf 123709085573321)) (lf 1818814)) (node (node (lf 5436219409) (lf 6862963500321660567580) (lf 5436219409) (lf 5436219409)) (node (lf 1499289) (lf 9150593972437638709312) (lf 1499289) (lf 1499289)) (node (lf 15101304989) (lf 15570878534) (lf 15101304989) (lf 15101304989)) (lf 3211591)) (node (node (lf 8043492070650799079562) (lf 900819985864507432) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8338874188302428700867) (lf 8412724223781565628506) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029808136231) (lf 3539321)) (node (node (lf 1335331) (lf 8412553061706957799468) (lf 1335331) (lf 1335331)) (node (lf 129207314768067) (lf 111060070252556) (lf 129207314768067) (lf 129207314768067)) (lf 62129856929871) (lf 1008906381149601846))) (node (node (node (lf 900803498022609030) (lf 102264782405656) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 11879702695) (lf 8633995063081749282874) (lf 11879702695) (lf 11879702695)) (node (lf 8855446076609906966672) (lf 111061815083046) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3293449)) (node (node (lf 10403111059) (lf 8855256896282189807644) (lf 10403111059) (lf 10403111059)) (node (lf 12752216234) (lf 9150548940839411433544) (lf 12752216234) (lf 12752216234)) (lf 14967070927) (lf 3490139)) (node (node (lf 1302559) (lf 1116994970222805032) (lf 1302559) (lf 1302559)) (node (lf 1026930679425286276) (lf 6493974564656153624584) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1044962122311188646) (lf 918817895927611416)) (node (node (lf 1368103) (lf 112161729380396) (lf 1368103) (lf 1368103)) (node (lf 121509793849541) (lf 1044931880639922198) (lf 121509793849541) (lf 121509793849541)) (lf 16040911055) (lf 1116998269764829248)))) (node (node (node (node (lf 1138821) (lf 16644104312) (lf 1138821) (lf 1138821)) (node (lf 90067113590792198824411146) (lf 8412697176895033917484) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5302214727) (lf 747685501624156192) (lf 5302214727) (lf 5302214727)) (lf 1085498367919390896)) (node (node (lf 7527046280383705464964) (lf 8633995044390051610648) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751783085) (lf 9150639005135377612858) (lf 106114751783085) (lf 106114751783085)) (node (lf 122060220809366) (lf 108863462883376) (lf 122060220809366) (lf 122060220809366)) (lf 3277089)) (node (node (lf 6715326495144419672198) (lf 131951865233436) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12953575583) (lf 125358687682646) (lf 12953575583) (lf 12953575583)) (lf 1859683) (lf 3359083)) (node (node (lf 1318945) (lf 14630469672) (lf 1318945) (lf 1318945)) (node (lf 1646665) (lf 108860778528776) (lf 1646665) (lf 1646665)) (lf 1630363545429098570) (lf 94567328481320))) (node (node (node (lf 4630585349) (lf 6862891440528599253016) (lf 4630585349) (lf 4630585349)) (node (lf 1417261) (lf 9150422830154240180278) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297862) (lf 111061412429856) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 7986667575)) (node (node (lf 1695919) (lf 837755296490520604) (lf 1695919) (lf 1695919)) (node (lf 1499191) (lf 125357211287616) (lf 1499191) (lf 1499191)) (node (lf 122610245066907) (lf 7674755369545411149892) (lf 122610245066907) (lf 122610245066907)) (lf 3244337)) (node (node (lf 1253513) (lf 864785690750451752) (lf 1253513) (lf 1253513)) (node (lf 4765294659) (lf 131956697071716) (lf 4765294659) (lf 4765294659)) (lf 195719848542244) (lf 3391859)) (node (node (lf 123705863938201) (lf 6863008545114027376684) (lf 123705863938201) (lf 123705863938201)) (node (lf 1044945627757707400) (lf 7010456379322219577356) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 15906726117) (lf 11543830572))) (node (node (node (lf 1237127) (lf 94568200896536) (lf 1237127) (lf 1237127)) (node (lf 129754184654988) (lf 9150548930943806783542) (lf 129754184654988) (lf 129754184654988)) (node (lf 132505178579145) (lf 127557308121124) (lf 132505178579145) (lf 132505178579145)) (lf 3187075)) (node (node (lf 14026940557) (lf 8486276978811053899804) (lf 14026940557) (lf 14026940557)) (node (lf 1581209) (lf 9150639008433912496192) (lf 1581209) (lf 1581209)) (node (lf 53332690034775) (lf 122059750096976) (lf 53332690034775) (lf 53332690034775)) (lf 3490121)) (node (node (lf 18143888236557) (lf 1008906378532012072) (lf 18143888236557) (lf 18143888236557)) (node (lf 55530505150469) (lf 8486529217773582450784) (lf 55530505150469) (lf 55530505150469)) (lf 131407277777123) (lf 3383707)) (node (node (lf 11476983971) (lf 9150422824656682041388) (lf 11476983971) (lf 11476983971)) (node (lf 8634058123378647646346) (lf 84672461881366) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 13503521126143398363182) (lf 1026922976333217799))) (node (node (node (lf 614411) (lf 7379562404179991855128) (lf 614411) (lf 614411)) (node (lf 12819226795) (lf 123157785346106) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 122056931524646) (lf 6107619411) (lf 6107619411)) (lf 3293453)) (node (node (lf 1286297) (lf 8633913981795782049820) (lf 1286297) (lf 1286297)) (node (lf 104466155389082) (lf 9150666034429723279432) (lf 104466155389082) (lf 104466155389082)) (lf 8265145767599913156766) (lf 3408225)) (node (node (lf 6375612447) (lf 963875879145439272) (lf 6375612447) (lf 6375612447)) (node (lf 56630151028807) (lf 882780298319003656) (lf 56630151028807) (lf 56630151028807)) (lf 136904835916005) (lf 981868290710913048)) (node (node (lf 88858040197222780681601030) (lf 8855355984270085161004) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 130306155323589) (lf 7674728322658879438870) (lf 130306155323589) (lf 130306155323589)) (lf 62129856716849) (lf 13422911560)))) (node (node (node (node (lf 1204359) (lf 1035945571099918422) (lf 1204359) (lf 1204359)) (node (lf 102815948431523) (lf 8634085127377715462188) (lf 102815948431523) (lf 102815948431523)) (node (lf 7449731143) (lf 6494001599448057430048) (lf 7449731143) (lf 7449731143)) (lf 974899)) (node (node (lf 1187975) (lf 126454038577176) (lf 1187975) (lf 1187975)) (node (lf 132504104607917) (lf 8043681241621995257920) (lf 132504104607917) (lf 132504104607917)) (node (lf 1794139) (lf 1044946176036126768) (lf 1794139) (lf 1794139)) (lf 3162407)) (node (node (lf 7896026205551422750854) (lf 8412697168098940895260) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12819292335) (lf 123159932829786) (lf 12819292335) (lf 12819292335)) (lf 15504023779) (lf 3506539)) (node (node (lf 53328528777241) (lf 15704342568) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120437257) (lf 1044949471886704648) (lf 44535120437257) (lf 44535120437257)) (lf 131407546245323) (lf 109955994943499))) (node (node (node (lf 9463472261) (lf 8412417942723020161048) (lf 9463472261) (lf 9463472261)) (node (lf 3020251173) (lf 9150485880549023481910) (lf 3020251173) (lf 3020251173)) (node (lf 53331750395977) (lf 130852622024736) (lf 53331750395977) (lf 53331750395977)) (lf 25233924214)) (node (node (lf 2214731789) (lf 10469310492) (lf 2214731789) (lf 2214731789)) (node (lf 11437512784544503578646) (lf 136352327729216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999920078253867162) (lf 1044949475913236548) (lf 999920078253867162) (lf 999920078253867162)) (lf 3195197)) (node (node (lf 85232590831888008332066826) (lf 963864884028997672) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 13624713411) (lf 136354877866086) (lf 13624713411) (lf 13624713411)) (lf 128108474425541) (lf 3539315)) (node (node (lf 123705863905425) (lf 8412535047308448284716) (lf 123705863905425) (lf 123705863905425)) (node (lf 58829979623499) (lf 127552744357900) (lf 58829979623499) (lf 58829979623499)) (lf 16175177933) (lf 1053936879865249836))) (node (node (node (lf 40134926082057) (lf 8486276976612030644248) (lf 40134926082057) (lf 40134926082057)) (node (lf 4228259887) (lf 9150620988537844842550) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579089) (lf 127558247759908) (lf 132505178579089) (lf 132505178579089)) (lf 3326211)) (node (node (lf 11879587985) (lf 6863008536317934354460) (lf 11879587985) (lf 11879587985)) (node (lf 136352328237208) (lf 117661166649416) (lf 136352328237208) (lf 136352328237208)) (lf 123710025195735) (lf 3490125)) (node (node (lf 121506840682651) (lf 900822184887795752) (lf 121506840682651) (lf 121506840682651)) (node (lf 125907571876035) (lf 9150666053121420951658) (lf 125907571876035) (lf 125907571876035)) (lf 131407277777063) (lf 126452897726475)) (node (node (lf 55528088969251) (lf 8265006130714777223212) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535388921869) (lf 10066624534) (lf 44535388921869) (lf 44535388921869)) (lf 132507192090799) (lf 12885426183))) (node (node (node (lf 1663115) (lf 8855301930079440338968) (lf 1663115) (lf 1663115)) (node (lf 16040583343) (lf 131953878499386) (lf 16040583343) (lf 16040583343)) (node (lf 14430134467) (lf 1044931881982099498) (lf 14430134467) (lf 14430134467)) (lf 3244303)) (node (node (lf 30238650343447) (lf 8412580074508629049372) (lf 30238650343447) (lf 30238650343447)) (node (lf 532525) (lf 125358016593996) (lf 532525) (lf 532525)) (lf 193520556818464) (lf 3514795)) (node (node (lf 6375596055) (lf 1116998268757737512) (lf 6375596055) (lf 6375596055)) (node (lf 98530627489893313900199942) (lf 91268592222216) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 136904835915977) (lf 1053925884748972056)) (node (node (lf 819750800901554310) (lf 125355869110316) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 121509793800333) (lf 111060741341206) (lf 121509793800333) (lf 121509793800333)) (lf 202317723467824) (lf 13690830855))))) (node (node (node (node (node (lf 286725) (lf 15033171979) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 8265105209906579554348) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707854109071898132620) (lf 91269800181786) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 132507191877809)) (node (node (lf 95118293082253) (lf 8265042148516679974936) (lf 95118293082253) (lf 95118293082253)) (node (lf 62126769446957) (lf 8486511182484352008250) (lf 62126769446957) (lf 62126769446957)) (node (lf 1761367) (lf 1044946175633473578) (lf 1761367) (lf 1761367)) (lf 3424537)) (node (node (lf 84023517438318590189256710) (lf 9150503880653881835548) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 35738356244535) (lf 9150548943038434689100) (lf 35738356244535) (lf 35738356244535)) (lf 123710025113761) (lf 3457381)) (node (node (lf 10671579287) (lf 1053952271081603112) (lf 10671579287) (lf 10671579287)) (node (lf 127007486189767) (lf 8191147077034557440008) (lf 127007486189767) (lf 127007486189767)) (lf 9150666052579048063176) (lf 918820095219302428))) (node (node (node (lf 1597579) (lf 1035951068658057312) (lf 1597579) (lf 1597579)) (node (lf 129205167055019) (lf 8855491092258906521644) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040730831) (lf 7453277327278972731424) (lf 16040730831) (lf 16040730831)) (lf 1859795)) (node (node (lf 1433739) (lf 8412724187497681911832) (lf 1433739) (lf 1433739)) (node (lf 1080961229026328720) (lf 8265060184905422045248) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1558297154224275482) (lf 107764890763326) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3457321)) (node (node (lf 1261025489527685128) (lf 9150611967044938924060) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 4362477601) (lf 125359358771296) (lf 4362477601) (lf 4362477601)) (lf 15504007363) (lf 3375473)) (node (node (lf 87046200935750735069642768) (lf 1117010363385823272) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128107132035271) (lf 1071984263790706696) (lf 128107132035271) (lf 128107132035271)) (lf 129207851638955) (lf 123154362794024))) (node (node (node (lf 1613957) (lf 900803493189976088) (lf 1613957) (lf 1613957)) (node (lf 130304007577771) (lf 123157516910646) (lf 130304007577771) (lf 130304007577771)) (node (lf 114912858317001) (lf 11811553316) (lf 114912858317001) (lf 114912858317001)) (lf 16040845503)) (node (node (lf 5435957257) (lf 1080949679992406044) (lf 5435957257) (lf 5435957257)) (node (lf 12282290327) (lf 9150566950839874437184) (lf 12282290327) (lf 12282290327)) (node (lf 14832853197) (lf 114362497499206) (lf 14832853197) (lf 14832853197)) (lf 3227973)) (node (node (lf 120409073885339) (lf 1080958476085461032) (lf 120409073885339) (lf 120409073885339)) (node (lf 15235342531) (lf 8412724221582542372950) (lf 15235342531) (lf 15235342531)) (lf 129757741859012) (lf 3449251)) (node (node (lf 8265006124671624773784) (lf 7527109346167288709164) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 129206375243971) (lf 7453340366678639755276) (lf 129206375243971) (lf 129206375243971)) (lf 8855504637150434525356) (lf 900819990092513334))) (node (node (node (lf 7379382255801213173892) (lf 100065759117336) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4228243495) (lf 112162668904506) (lf 4228243495) (lf 4228243495)) (node (lf 8855446076609906966728) (lf 7305793449980110340134) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3211529)) (node (node (lf 1237139) (lf 8412535038512355262492) (lf 1237139) (lf 1237139)) (node (lf 3959775259) (lf 128656283091016) (lf 3959775259) (lf 3959775259)) (lf 15101321375) (lf 3391835)) (node (node (lf 121506840682637) (lf 1035930175722176552) (lf 121506840682637) (lf 121506840682637)) (node (lf 1026932878649893058) (lf 84671522357256) (lf 1026932878649893058) (lf 1026932878649893058)) (lf 131407143297191) (lf 837753102634795032)) (node (node (lf 10773096719422698307588) (lf 109962706092076) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 121510062301387) (lf 93468555034646) (lf 121510062301387) (lf 121510062301387)) (lf 16040943847) (lf 981890280943468608)))) (node (node (node (node (lf 548899) (lf 16107233392) (lf 548899) (lf 548899)) (node (lf 1333091880732508168) (lf 8855401020266358947884) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 5436465223) (lf 108861986488346) (lf 5436465223) (lf 5436465223)) (lf 132506789224625)) (node (node (lf 112711552966797) (lf 9150485864056349065240) (lf 112711552966797) (lf 112711552966797)) (node (lf 91880723694654925561987088) (lf 9150611983537613340730) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 122609976631495) (lf 7453367408067613327408) (lf 122609976631495) (lf 122609976631495)) (lf 3277083)) (node (node (lf 118209782161559) (lf 125354795368476) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953575611) (lf 9150621000632472748108) (lf 12953575611) (lf 12953575611)) (lf 1013431976714698912) (lf 3408231)) (node (node (lf 14966579351) (lf 1080976068271767592) (lf 14966579351) (lf 14966579351)) (node (lf 8486466154191170060422) (lf 1044939576281907208) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 1117024664621465800) (lf 1026906486276390940))) (node (node (node (lf 7158066364012550996100) (lf 1080992562489983082) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8633913991695816810634) (lf 8043618185729653817398) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 14966972615) (lf 1044939577892519968) (lf 14966972615) (lf 14966972615)) (lf 8121147447)) (node (node (lf 1695879) (lf 9150666008041444212760) (lf 1695879) (lf 1695879)) (node (lf 3959873587) (lf 117660629778496) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350171) (lf 15570812990) (lf 122610379350171) (lf 122610379350171)) (lf 3326251)) (node (node (lf 10805780631) (lf 9150666010240467468316) (lf 10805780631) (lf 10805780631)) (node (lf 106115691323553) (lf 136354475212896) (lf 106115691323553) (lf 106115691323553)) (lf 8634112179769926238370) (lf 3482023)) (node (node (lf 123705863954589) (lf 1117019159478976552) (lf 123705863954589) (lf 123705863954589)) (node (lf 128107132035209) (lf 7674521151578461880332) (lf 128107132035209) (lf 128107132035209)) (lf 1062978719843958954) (lf 837764098019508268))) (node (node (node (lf 319495) (lf 1116976278524985368) (lf 319495) (lf 319495)) (node (lf 129754184655018) (lf 131953610063926) (lf 129754184655018) (lf 129754184655018)) (node (lf 132505178595529) (lf 13288128548) (lf 132505178595529) (lf 132505178595529)) (lf 15973728446)) (node (node (lf 9731940489) (lf 7084324429206577840156) (lf 9731940489) (lf 9731940489)) (node (lf 2039991) (lf 9150611986836148224064) (lf 2039991) (lf 2039991)) (node (lf 14832738461) (lf 130855172161606) (lf 14832738461) (lf 14832738461)) (lf 3293511)) (node (node (lf 8043618171440365453450) (lf 918834384642424872) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 8855446081551400173658) (lf 1613893) (lf 1613893)) (lf 13208400242012121219142) (lf 3187075)) (node (node (lf 2617548835) (lf 8486340038001930223660) (lf 2617548835) (lf 2617548835)) (node (lf 8043708269824413548682) (lf 114358605185036) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 62129856929839) (lf 1080963975187660854))) (node (node (node (lf 106507) (lf 8412553050711841521688) (lf 106507) (lf 106507)) (node (lf 12819243183) (lf 9150503897146556252218) (lf 12819243183) (lf 12819243183)) (node (lf 8855446076609906933904) (lf 1044946175365038118) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3178765)) (node (node (lf 14161240211) (lf 7084387479601361141788) (lf 14161240211) (lf 14161240211)) (node (lf 12752216218) (lf 8265123239698251857992) (lf 12752216218) (lf 12752216218)) (lf 14967070879) (lf 3211615)) (node (node (lf 2214846491) (lf 900825483422728232) (lf 2214846491) (lf 2214846491)) (node (lf 1026932878448541828) (lf 87970057289736) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1071984270166769830) (lf 10201653272)) (node (node (lf 30239724216359) (lf 8043699245025388494892) (lf 30239724216359) (lf 30239724216359)) (node (lf 130305886871749) (lf 104463671476246) (lf 130305886871749) (lf 130305886871749)) (lf 16040911023) (lf 13422362631)))) (node (node (node (node (lf 1204357) (lf 16644137080) (lf 1204357) (lf 1204357)) (node (lf 90068884478223274941366282) (lf 8855419034664868462636) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6375989323) (lf 792721498568949792) (lf 6375989323) (lf 6375989323)) (lf 1085498367650955440)) (node (node (lf 7527046286980775231620) (lf 9150503878454858579992) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030849709) (lf 9150666026733141884986) (lf 132503030849709) (lf 132503030849709)) (node (lf 118211594469526) (lf 7674755358550294872112) (lf 118211594469526) (lf 118211594469526)) (lf 3178789)) (node (node (lf 7895918115861830975622) (lf 136349911810076) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819325111) (lf 128657222615126) (lf 12819325111) (lf 12819325111)) (lf 6913040483) (lf 3391851)) (node (node (lf 18144022470681) (lf 15033172008) (lf 18144022470681) (lf 18144022470681)) (node (lf 44535120453701) (lf 111059801817096) (lf 44535120453701) (lf 44535120453701)) (lf 1630363545429098538) (lf 100064618266664))) (node (node (node (lf 2483134469) (lf 7084252369413516525592) (lf 2483134469) (lf 2483134469)) (node (lf 26941055131685) (lf 105565330604086) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712209) (lf 114359947362336) (lf 1712209) (lf 1712209)) (lf 2039929)) (node (node (lf 7600842271574581133446) (lf 864776894657396764) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 34638307581975) (lf 126456722931776) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 111063828348996) (lf 122610245001371) (lf 122610245001371)) (lf 3260721)) (node (node (lf 10805780617) (lf 900814488306286632) (lf 10805780617) (lf 10805780617)) (node (lf 5033730115) (lf 136354743648356) (lf 5033730115) (lf 5033730115)) (lf 1603336999258325028) (lf 3424627)) (node (node (lf 106113677893777) (lf 7527091331768779194412) (lf 106113677893777) (lf 106113677893777)) (node (lf 1044949476249747592) (lf 7453178237092054122508) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 15906726093) (lf 11543863340))) (node (node (node (lf 1368199) (lf 8043555118842196099096) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 8412724203990356328502) (lf 1433647) (lf 1433647)) (node (lf 114912724066449) (lf 14898937892) (lf 114912724066449) (lf 114912724066449)) (lf 3195139)) (node (node (lf 10805715081) (lf 8633850931400998748188) (lf 10805715081) (lf 10805715081)) (node (lf 2040001) (lf 9150666030031676768320) (lf 2040001) (lf 2040001)) (node (lf 53332690034767) (lf 15570960464) (lf 53332690034767) (lf 53332690034767)) (lf 3195211)) (node (node (lf 2214830107) (lf 1026920777309929512) (lf 2214830107) (lf 2214830107)) (node (lf 11953832472922519257092) (lf 9150612004428334268512) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 128108608643271) (lf 9060024331)) (node (node (lf 15235080355) (lf 105564659515436) (lf 15235080355) (lf 15235080355)) (node (lf 8634058124478159274122) (lf 87970996813846) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 132507192090855) (lf 1026922976333217803))) (node (node (node (lf 1155211) (lf 105563317338136) (lf 1155211) (lf 1155211)) (node (lf 16040452267) (lf 125356808634426) (lf 16040452267) (lf 16040452267)) (node (lf 6107586627) (lf 15570616358) (lf 6107586627) (lf 6107586627)) (lf 3326221)) (node (node (lf 1253509) (lf 8855274910680699322396) (lf 1253509) (lf 1253509)) (node (lf 532539) (lf 117661435084876) (lf 532539) (lf 532539)) (lf 1843297) (lf 3440993)) (node (node (lf 2080595991) (lf 981890277923356712) (lf 2080595991) (lf 2080595991)) (node (lf 56630687899719) (lf 9127100424) (lf 56630687899719) (lf 56630687899719)) (lf 128108608659657) (lf 1008889888475185176)) (node (node (lf 88859811084653856798556166) (lf 117659287601196) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724033677) (lf 107762206408726) (lf 114912724033677) (lf 114912724033677)) (lf 202317723713616) (lf 1008916276754251848)))) (node (node (node (node (lf 1335431) (lf 1053959969609433174) (lf 1335431) (lf 1335431)) (node (lf 129204227498147) (lf 8855446056262632734764) (lf 129204227498147) (lf 129204227498147)) (node (lf 7449862223) (lf 7674593220167616217120) (lf 7449862223) (lf 7449862223)) (lf 811091)) (node (node (lf 1302673) (lf 128653061865496) (lf 1302673) (lf 1302673)) (node (lf 132503030833297) (lf 8265042170506912530496) (lf 132503030833297) (lf 132503030833297)) (node (lf 52232909905995) (lf 114361021104176) (lf 52232909905995) (lf 52232909905995)) (lf 3211559)) (node (node (lf 1253401) (lf 8634058096983858167836) (lf 1253401) (lf 1253401)) (node (lf 12819292319) (lf 125358956118106) (lf 12819292319) (lf 12819292319)) (lf 15772459235) (lf 3539307)) (node (node (lf 53330676293661) (lf 16107044904) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477224663142154308) (lf 122054918258696) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 131407546245291) (lf 109960491499560))) (node (node (node (lf 1122437) (lf 8633778871607937433624) (lf 1122437) (lf 1122437)) (node (lf 24741897609229) (lf 112162400469046) (lf 24741897609229) (lf 24741897609229)) (node (lf 62127843418185) (lf 11140382756) (lf 62127843418185) (lf 62127843418185)) (lf 3080313)) (node (node (lf 3288473613) (lf 981870486713860124) (lf 3288473613) (lf 3288473613)) (node (lf 11437512780695877238806) (lf 8486466149786613104704) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 999920078253801626) (lf 122058944790596) (lf 999920078253801626) (lf 999920078253801626)) (lf 3350935)) (node (node (lf 102815008792731) (lf 981879282806915112) (lf 102815008792731) (lf 102815008792731)) (node (lf 14161584323) (lf 131957099724906) (lf 14161584323) (lf 14161584323)) (lf 130307766132933) (lf 3252619)) (node (node (lf 123708011454617) (lf 8486322023603420708908) (lf 123708011454617) (lf 123708011454617)) (node (lf 99739700883462732043010058) (lf 93467883945996) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 16175177901) (lf 1080958477629521964))) (node (node (node (lf 79790579942186610048679940) (lf 8633850929201975492632) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 7449485359) (lf 105565599039546) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353737) (lf 7305703377987562766374) (lf 132506252353737) (lf 132506252353737)) (lf 3482023)) (node (node (lf 14027071633) (lf 7527091322972686172188) (lf 14027071633) (lf 14027071633)) (node (lf 1531963) (lf 119860189937736) (lf 1531963) (lf 1531963)) (lf 15101321435) (lf 3359063)) (node (node (lf 10537361549) (lf 918836583665713192) (lf 10537361549) (lf 10537361549)) (node (lf 125907840311491) (lf 5903588682303826657288) (lf 125907840311491) (lf 125907840311491)) (lf 128108608413863) (lf 702645113813434392)) (node (node (lf 55528357404707) (lf 8412580083304722071596) (lf 55528357404707) (lf 55528357404707)) (node (lf 42336231399437) (lf 127553415446550) (lf 42336231399437) (lf 42336231399437)) (lf 16175194343) (lf 12886007872))) (node (node (node (lf 80999653353768227677749252) (lf 7527172385566955733016) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1450033) (lf 136351925076026) (lf 1450033) (lf 1450033)) (node (lf 14430134419) (lf 107763548586026) (lf 14430134419) (lf 14430134419)) (lf 3293455)) (node (node (lf 47832447000599) (lf 9150449837458353291292) (lf 47832447000599) (lf 47832447000599)) (node (lf 532509) (lf 126457528238156) (lf 532509) (lf 532509)) (lf 1585320401457250336) (lf 3539297)) (node (node (lf 10805829787) (lf 918844280247222312) (lf 10805829787) (lf 10805829787)) (node (lf 98531217785703672605851654) (lf 1044926382142177288) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 136905372803301) (lf 1080947482513244184)) (node (node (lf 1035923583015338118) (lf 126455380754476) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 130305886822541) (lf 114359276273686) (lf 130305886822541) (lf 130305886822541)) (lf 132507192107241) (lf 13690830859))))) (node (node (node (node (node (lf 548869) (lf 15033524320) (lf 548869) (lf 548869)) (node (lf 22542605918217) (lf 8412679162496524402732) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 1044926383350136858) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 132507057856721)) (node (node (lf 112710479126669) (lf 8486403077401597247512) (lf 112710479126669) (lf 112710479126669)) (node (lf 62125695672337) (lf 8634085135074296856634) (lf 62125695672337) (lf 62125695672337)) (node (lf 52232641372183) (lf 114360618450986) (lf 52232641372183) (lf 52232641372183)) (lf 3473689)) (node (node (lf 84023517546408279848181766) (lf 117658213859356) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 34638576148527) (lf 8265123241897275113548) (lf 34638576148527) (lf 34638576148527)) (lf 123709890896033) (lf 3506533)) (node (node (lf 12819095707) (lf 13690830888) (lf 12819095707) (lf 12819095707)) (node (lf 127008023060679) (lf 1044931879700398088) (lf 127008023060679) (lf 127008023060679)) (lf 1117024664621465828) (lf 10469212167))) (node (node (node (lf 1335443) (lf 1080989263955099748) (lf 1335443) (lf 1335443)) (node (lf 129205167022243) (lf 9150638997438796218412) (lf 129205167022243) (lf 129205167022243)) (node (lf 13893198023) (lf 96767761055776) (lf 13893198023) (lf 13893198023)) (lf 1851602)) (node (node (lf 1695883) (lf 9150593950447406153752) (lf 1695883) (lf 1695883)) (node (lf 8855301943827497320592) (lf 8633995066380284166208) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1558297154224209946) (lf 108864402407486) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195179)) (node (node (lf 153933775577096) (lf 8855473069064303984668) (lf 153933775577096) (lf 153933775577096)) (node (lf 1441187619047604256) (lf 126458870415456) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 15504007331) (lf 3408241)) (node (node (lf 87046201075363972919820304) (lf 1008926169741606952) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 128106595147913) (lf 5682272791614206427148) (lf 128106595147913) (lf 128106595147913)) (lf 1071986469458690250) (lf 126452897726504))) (node (node (node (lf 1105927) (lf 10200875032) (lf 1105927) (lf 1105927)) (node (lf 130303739125901) (lf 125356540198966) (lf 130303739125901) (lf 130303739125901)) (node (lf 123709085573325) (lf 127555160375332) (lf 123709085573325) (lf 123709085573325)) (lf 1949918)) (node (node (lf 3288604689) (lf 1116978477548240924) (lf 3288604689) (lf 3288604689)) (node (lf 104465886920854) (lf 8634085138372831739968) (lf 104465886920854) (lf 104465886920854)) (node (lf 14832853149) (lf 1044949476047454278) (lf 14832853149) (lf 14832853149)) (lf 3342661)) (node (node (lf 120409073868947) (lf 837769590141796392) (lf 120409073868947) (lf 120409073868947)) (node (lf 14161633475) (lf 9150621006130030886998) (lf 14161633475) (lf 14161633475)) (lf 129757943210180) (lf 3473785)) (node (node (lf 8265006124671624741008) (lf 102266124582956) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 129207314784459) (lf 107761535320076) (lf 129207314784459) (lf 129207314784459)) (lf 1957999) (lf 12214919222))) (node (node (node (lf 900799099506311300) (lf 9150404799263056248856) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449468967) (lf 8412634134196832010298) (lf 7449468967) (lf 7449468967)) (node (lf 8265082710607389065360) (lf 107763280150566) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3227913)) (node (node (lf 1269907) (lf 8486322014807327686684) (lf 1269907) (lf 1269907)) (node (lf 34638576050203) (lf 131954818023496) (lf 34638576050203) (lf 34638576050203)) (lf 14967070935) (lf 3440987)) (node (node (lf 14832345229) (lf 1053944574500093992) (lf 14832345229) (lf 14832345229)) (node (lf 918844288368394372) (lf 720650709586149384) (lf 918844288368394372) (lf 918844288368394372)) (lf 1071984270166999238) (lf 864774700399067160)) (node (node (lf 88255274378863047984037892) (lf 8265042159511796252716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 130306155323595) (lf 7674638250666331865110) (lf 130306155323595) (lf 130306155323595)) (lf 16040943823) (lf 1035933476472012864)))) (node (node (node (node (lf 77978150488493595035746308) (lf 16107044875) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1400875) (lf 9150548925446248644652) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 1044949473094664218) (lf 6376005711) (lf 6376005711)) (lf 1085498367919587536)) (node (node (lf 6346382602072256233604) (lf 112160387203096) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494582086001678942224) (lf 8855473085556978401338) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 122609976631447) (lf 107763951239216) (lf 122609976631447) (lf 122609976631447)) (lf 3178785)) (node (node (lf 118209782145171) (lf 126454307012636) (lf 118209782145171) (lf 118209782145171)) (node (lf 12953575607) (lf 9150639015030982262860) (lf 12953575607) (lf 12953575607)) (lf 123709957996704) (lf 3424615)) (node (node (lf 14966841503) (lf 1117004865827602472) (lf 14966841503) (lf 14966841503)) (node (lf 8486466157489772093574) (lf 107761266884616) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1117024664621449416) (lf 1053928084040663068))) (node (node (node (lf 872488965) (lf 1117024658043895920) (lf 872488965) (lf 872488965)) (node (lf 8633913990596238000266) (lf 8264979114614571089974) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16040714439) (lf 107762877497376) (lf 16040714439) (lf 16040714439)) (lf 7986798679)) (node (node (lf 1433759) (lf 774704900767809564) (lf 1433759) (lf 1433759)) (node (lf 3691405347) (lf 119859653066816) (lf 3691405347) (lf 3691405347)) (node (lf 121510733439131) (lf 108864805060676) (lf 121510733439131) (lf 121510733439131)) (lf 3178801)) (node (node (lf 10805780617) (lf 819749693805658152) (lf 10805780617) (lf 10805780617)) (node (lf 12953460897) (lf 126459138850916) (lf 12953460897) (lf 12953460897)) (lf 1876069) (lf 3506545)) (node (node (lf 123705863954585) (lf 1080992560946429992) (lf 123705863954585) (lf 123705863954585)) (node (lf 1044949476249747652) (lf 82472767504396) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 1071985919098699946) (lf 900814492534374444))) (node (node (node (lf 581639) (lf 6715389545532692463640) (lf 581639) (lf 581639)) (node (lf 1062946280693907596) (lf 136351656640566) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 132506252353743) (lf 13556596772) (lf 132506252353743) (lf 132506252353743)) (lf 15973728446)) (node (node (lf 10805715085) (lf 94568469331996) (lf 10805715085) (lf 10805715085)) (node (lf 16711688375) (lf 9150620994035402981440) (lf 16711688375) (lf 16711688375)) (node (lf 1008927827197264028) (lf 1044949476315889738) (lf 1008927827197264028) (lf 1008927827197264028)) (lf 3342663)) (node (node (lf 8043618172539877081226) (lf 12214255656) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 55530505150531) (lf 9150621008329054142554) (lf 55530505150531) (lf 55530505150531)) (lf 13208400242012121219110) (lf 3219847)) (node (node (lf 2885984291) (lf 8633913990591875072044) (lf 2885984291) (lf 2885984291)) (node (lf 8634004080183119200394) (lf 15570403340) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 62129856897071) (lf 12482723847))) (node (node (node (lf 221195) (lf 8486340027006813945880) (lf 221195) (lf 221195)) (node (lf 16040468655) (lf 117660227125306) (lf 16040468655) (lf 16040468655)) (node (lf 8855446076609772716176) (lf 114360350015526) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3195149)) (node (node (lf 1253523) (lf 102265050841116) (lf 1253523) (lf 1253523)) (node (lf 104466155389082) (lf 9150566955237920948296) (lf 104466155389082) (lf 104466155389082)) (lf 14967038159) (lf 3318163)) (node (node (lf 2214846487) (lf 918839882200645672) (lf 2214846487) (lf 2214846487)) (node (lf 1026932878649892996) (lf 1044923083607244808) (lf 1026932878649892996) (lf 1026932878649892996)) (lf 1071983720075411622) (lf 10200743947)) (node (node (lf 56628540153895) (lf 8265060173910305767468) (lf 56628540153895) (lf 56628540153895)) (node (lf 112713566560397) (lf 7305793441184017317910) (lf 112713566560397) (lf 112713566560397)) (lf 8855513644349823500462) (lf 13422878792)))) (node (node (node (node (lf 1335429) (lf 1008923973335646294) (lf 1335429) (lf 1335429)) (node (lf 102816082665643) (lf 9150566939844758159404) (lf 102816082665643) (lf 102816082665643)) (node (lf 7449731147) (lf 10737713184) (lf 7449731147) (lf 7449731147)) (lf 1085497268139327664)) (node (node (lf 81605370723245044590002182) (lf 123155503644696) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 132504104607919) (lf 7527172407557188288576) (lf 132504104607919) (lf 132504104607919)) (node (lf 122060220711062) (lf 111062486171696) (lf 122060220711062) (lf 122060220711062)) (lf 3195173)) (node (node (lf 7896026202252887867526) (lf 8412679153700431380508) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819325103) (lf 131955757547606) (lf 12819325103) (lf 12819325103)) (lf 7181475939) (lf 3441003)) (node (node (lf 53328528793625) (lf 15301640232) (lf 53328528793625) (lf 53328528793625)) (node (lf 40136939708425) (lf 114358336749576) (lf 40136939708425) (lf 40136939708425)) (lf 1630363545428901930) (lf 105562176487464))) (node (node (node (lf 4630618117) (lf 7379400274593406222360) (lf 4630618117) (lf 4630618117)) (node (lf 3288703019) (lf 9150449851752004452406) (lf 3288703019) (lf 3288703019)) (node (lf 53331750412361) (lf 122056528871456) (lf 53331750412361) (lf 53331750412361)) (lf 25233924214)) (node (node (lf 1187857) (lf 900805692213231644) (lf 1187857) (lf 1187857)) (node (lf 11437260579116744491030) (lf 128655746220096) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120410684874907) (lf 1044946177378304068) (lf 120410684874907) (lf 120410684874907)) (lf 3359031)) (node (node (lf 1269787) (lf 918828887084204072) (lf 1269787) (lf 1269787)) (node (lf 5033746499) (lf 128658296356966) (lf 5033746499) (lf 5033746499)) (lf 195719848296484) (lf 3473779)) (node (node (lf 123705863938193) (lf 100067101294636) (lf 123705863938193) (lf 123705863938193)) (node (lf 1044949476249731208) (lf 87970325725196) (lf 1044949476249731208) (lf 1044949476249731208)) (lf 15906726061) (lf 963864887317676076))) (node (node (node (lf 1630343) (lf 8264916047727113371672) (lf 1630343) (lf 1630343)) (node (lf 3288719403) (lf 8634103147273783115830) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353741) (lf 1900580) (lf 132506252353741) (lf 132506252353741)) (lf 3227907)) (node (node (lf 11879456905) (lf 8855211860285916020764) (lf 11879456905) (lf 11879456905)) (node (lf 2039961) (lf 112163608428616) (lf 2039961) (lf 2039961)) (node (lf 53332690034719) (lf 1071984268622544976) (lf 53332690034719) (lf 53332690034719)) (lf 3244363)) (node (node (lf 10805813403) (lf 1053942375476805672) (lf 10805813403) (lf 10805813403)) (node (lf 97926681079912863791333380) (lf 9150666047623862812768) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 128108608643239) (lf 117656804573195)) (node (node (lf 15235113123) (lf 7896071249239915102252) (lf 15235113123) (lf 15235113123)) (node (lf 1679437) (lf 1044923084546768918) (lf 1679437) (lf 1679437)) (lf 16175194347) (lf 1116994971498381370))) (node (node (node (lf 1269899) (lf 8043645190834743672856) (lf 1269899) (lf 1269899)) (node (lf 12819226791) (lf 126456320278586) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1044957170481479718) (lf 6107586579) (lf 6107586579)) (lf 3162383)) (node (node (lf 1286277) (lf 9150422815860589019164) (lf 1286277) (lf 1286277)) (node (lf 483373) (lf 119860458373196) (lf 483373) (lf 483373)) (lf 53332689952801) (lf 3473761)) (node (node (lf 4228112411) (lf 1008911876090232872) (lf 4228112411) (lf 4228112411)) (node (lf 56630687883331) (lf 127552475922440) (lf 56630687883331) (lf 56630687883331)) (lf 136905372803303) (lf 1026904286984699928)) (node (node (lf 127005875298467) (lf 119858310889516) (lf 127005875298467) (lf 127005875298467)) (node (lf 121510062301325) (lf 108861718052886) (lf 121510062301325) (lf 121510062301325)) (lf 202317723713584) (lf 1035937874518523976)))) (node (node (node (node (lf 1597575) (lf 1080981567373705302) (lf 1597575) (lf 1597575)) (node (lf 129205167038635) (lf 9150593961442522431532) (lf 129205167038635) (lf 129205167038635)) (node (lf 14027448523) (lf 91270202834976) (lf 14027448523) (lf 14027448523)) (lf 811059)) (node (node (lf 1433745) (lf 131951596797976) (lf 1433745) (lf 1433745)) (node (lf 132504104607889) (lf 8633977051981774651456) (lf 132504104607889) (lf 132504104607889)) (node (lf 52232909905947) (lf 122057602613296) (lf 52232909905947) (lf 52232909905947)) (lf 3227943)) (node (node (lf 18143619768329) (lf 8634085118581622439964) (lf 18143619768329) (lf 18143619768329)) (node (lf 7084410014100092207262) (lf 128657491050586) (lf 7084410014100092207262) (lf 7084410014100092207262)) (lf 15369789635) (lf 3285391)) (node (node (lf 53328528744465) (lf 16643981352) (lf 53328528744465) (lf 53328528744465)) (node (lf 1477224663142137864) (lf 15570370568) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 131407411962059) (lf 112159246352424))) (node (node (node (lf 13221568645) (lf 774702701744554008) (lf 13221568645) (lf 13221568645)) (node (lf 3288703013) (lf 8412634131997808754742) (lf 3288703013) (lf 3288703013)) (node (lf 62128917192781) (lf 127554489204772) (lf 62128917192781) (lf 62128917192781)) (lf 2040040)) (node (node (lf 5435957261) (lf 1008892084880736284) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503480342) (lf 8855401031261475225664) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990912328639266970) (lf 15570862148) (lf 990912328639266970) (lf 990912328639266970)) (lf 3522881)) (node (node (lf 120407194837147) (lf 1008900880973791272) (lf 120407194837147) (lf 120407194837147)) (node (lf 15235326147) (lf 136355146301546) (lf 15235326147) (lf 15235326147)) (lf 1062977070778040516) (lf 3375481)) (node (node (lf 123708011454609) (lf 8633895976193365557292) (lf 123708011454609) (lf 123708011454609)) (node (lf 120410416455883) (lf 1044928581433901068) (lf 120410416455883) (lf 120410416455883)) (lf 15906676941) (lf 1116987274648551468))) (node (node (node (lf 79791760533807327459983364) (lf 8855211858086892765208) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 3154468903) (lf 8412580091001303466042) (lf 3154468903) (lf 3154468903)) (node (lf 123709085524113) (lf 96768163708966) (lf 123709085524113) (lf 123709085524113)) (lf 3514795)) (node (node (lf 14027202705) (lf 100066027552796) (lf 14027202705) (lf 14027202705)) (node (lf 4228341803) (lf 123158724870216) (lf 4228341803) (lf 4228341803)) (lf 15101321431) (lf 3424599)) (node (node (lf 14832345243) (lf 12482723880) (lf 14832345243) (lf 14832345243)) (node (lf 125907840344261) (lf 76974940848136) (lf 125907840344261) (lf 125907840344261)) (lf 131407143526599) (lf 83571943735320)) (node (node (lf 55528357437477) (lf 8633941012189639344172) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 6494001593950499291158) (lf 44535388872717) (lf 44535388872717)) (lf 132507192058063) (lf 12885426187))) (node (node (node (lf 81000833945388945089052676) (lf 109961363914776) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 35737416605737) (lf 8412679170193105797178) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698569923) (lf 1044942877098541098) (lf 14698569923) (lf 14698569923)) (lf 3162391)) (node (node (lf 47832446984211) (lf 109961632350236) (lf 47832446984211) (lf 47832446984211)) (node (lf 368669) (lf 128656551526476) (lf 368669) (lf 368669)) (lf 193520556703776) (lf 3375461)) (node (node (lf 10805829783) (lf 13422362664) (lf 10805829783) (lf 10805829783)) (node (lf 113812943986883) (lf 93467615510536) (lf 113812943986883) (lf 113812943986883)) (lf 132506789388489) (lf 1116976279532273688)) (node (node (lf 1035927981061849222) (lf 128654404042796) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8707854109071898132676) (lf 122055857782806) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 132507192107185) (lf 1080976069815566412))))) (node (node (node (node (node (lf 155659) (lf 15436144742) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 8486466138791496826924) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898083468) (lf 96767358402586) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 132507057856689)) (node (node (lf 112711552868493) (lf 8633977029991542095896) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446953) (lf 9150593969139103825978) (lf 62126769446953) (lf 62126769446953)) (node (lf 12618104422856248672326) (lf 1044949474168406058) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3490073)) (node (node (lf 84023517546408279781031942) (lf 119857237147676) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 106115691405487) (lf 9150566957436944203852) (lf 106115691405487) (lf 106115691405487)) (lf 123709958095056) (lf 3539301)) (node (node (lf 14966579355) (lf 963882476215304232) (lf 14966579355) (lf 14966579355)) (node (lf 7896134315035445444742) (lf 8781442887394336833544) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1080992019110461640) (lf 10470088732))) (node (node (node (lf 1597587) (lf 1080990363466727526) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 7527109351664846848054) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14966972619) (lf 1044931881311010848) (lf 14966972619) (lf 14966972619)) (lf 8121147495)) (node (node (lf 1302663) (lf 9150620972045170425880) (lf 1302663) (lf 1302663)) (node (lf 1080969475564880016) (lf 8855355995265201438784) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 1558295504352788506) (lf 114361960628286) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3244331)) (node (node (lf 10805780631) (lf 9150620974244193681436) (lf 10805780631) (lf 10805780631)) (node (lf 12953575601) (lf 128657893703776) (lf 12953575601) (lf 12953575601)) (lf 15772442819) (lf 3441009)) (node (node (lf 87046201075363972919787536) (lf 1117012562409111592) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128107132035269) (lf 7231799293808627335180) (lf 128107132035269) (lf 128107132035269)) (lf 1071986469458690218) (lf 131950455947304))) (node (node (node (lf 73735) (lf 1008889885857480728) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 126456051843126) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595533) (lf 13153894436) (lf 132505178595533) (lf 132505178595533)) (lf 1949886)) (node (node (lf 5436088337) (lf 6715389547731715719196) (lf 5436088337) (lf 5436088337)) (node (lf 1581239) (lf 8855446067257749012544) (lf 1581239) (lf 1581239)) (node (lf 15101305037) (lf 122059079008326) (lf 15101305037) (lf 15101305037)) (lf 3162439)) (node (node (lf 6862900449933387776138) (lf 864791188308672552) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 15235375299) (lf 9150639020528540401750) (lf 15235375299) (lf 15235375299)) (lf 1892455) (lf 3506553)) (node (node (lf 8265006124671490523280) (lf 8264979109117012951084) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 120410416439491) (lf 108861046964236) (lf 120410416439491) (lf 120410416439491)) (lf 62129856929895) (lf 963870384875814966))) (node (node (node (lf 900803497552822404) (lf 7084387477402337886232) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879702699) (lf 8486421110491804434490) (lf 11879702699) (lf 11879702699)) (node (lf 8855378520966094717072) (lf 108862791794726) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 3260681)) (node (node (lf 1728659) (lf 8633895967397272535068) (lf 1728659) (lf 1728659)) (node (lf 105015911211163) (lf 136352864600136) (lf 105015911211163) (lf 105015911211163)) (lf 122610245099679) (lf 3473755)) (node (node (lf 990879889489084556) (lf 1080966172666970152) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 8412634141899923931268) (lf 6125039683181291503624) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1071984270166999206) (lf 900803497418096664)) (node (node (lf 10773348921001831055364) (lf 8633977040986658373676) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912724082829) (lf 96767089967126) (lf 114912724082829) (lf 114912724082829)) (lf 16040943791) (lf 1080969472745799744)))) (node (node (node (node (lf 1106053) (lf 16107266160) (lf 1106053) (lf 1106053)) (node (lf 58827831877675) (lf 8265123224305089069100) (lf 58827831877675) (lf 58827831877675)) (node (lf 7449747535) (lf 15570518042) (lf 7449747535) (lf 7449747535)) (lf 1085498367919587504)) (node (node (lf 7526974222789667537028) (lf 8486421091800106762264) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91882494649641645491159056) (lf 9150620990736868098106) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 122060220809414) (lf 1044942877501194288) (lf 122060220809414) (lf 122060220809414)) (lf 3244321)) (node (node (lf 118209782210711) (lf 128653330300956) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953575599) (lf 123159664394326) (lf 12953575599) (lf 12953575599)) (lf 123709823778976) (lf 3457383)) (node (node (lf 8191210140627843104918) (lf 14362001448) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8486466157489704943750) (lf 1044942874816839688) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 61030076604459) (lf 1080949681804935196))) (node (node (node (lf 2483101701) (lf 702645107438092312) (lf 2483101701) (lf 2483101701)) (node (lf 8633913991695749628042) (lf 8633913996089433210934) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 16040845519) (lf 108862389141536) (lf 16040845519) (lf 16040845519)) (lf 7986798647)) (node (node (lf 1695903) (lf 819740897712603164) (lf 1695903) (lf 1695903)) (node (lf 3691405331) (lf 123158187999296) (lf 3691405331) (lf 3691405331)) (node (lf 122610245066955) (lf 1044943978355015748) (lf 122610245066955) (lf 122610245066955)) (lf 3211569)) (node (node (lf 1319065) (lf 837764092583575592) (lf 1319065) (lf 1319065)) (node (lf 106115624206496) (lf 128658162139236) (lf 106115624206496) (lf 106115624206496)) (lf 195719848542276) (lf 3359091)) (node (node (lf 123708011454623) (lf 1117021358502264872) (lf 123708011454623) (lf 123708011454623)) (node (lf 936859236700815496) (lf 6125012663782550487052) (lf 936859236700815496) (lf 936859236700815496)) (lf 16175177963) (lf 11543085063))) (node (node (node (lf 1122439) (lf 7379472332187444281368) (lf 1122439) (lf 1122439)) (node (lf 129753983303820) (lf 8486466144289054965814) (lf 129753983303820) (lf 129753983303820)) (node (lf 123709085556937) (lf 13959299108) (lf 123709085556937) (lf 123709085556937)) (lf 3162371)) (node (node (lf 11879456909) (lf 8412490002516081475612) (lf 11879456909) (lf 11879456909)) (node (lf 16711606425) (lf 8855491103254022799424) (lf 16711606425) (lf 16711606425)) (node (lf 1826911) (lf 15570911306) (lf 1826911) (lf 1826911)) (lf 3457353)) (node (node (lf 1286173) (lf 963870381587218472) (lf 1286173) (lf 1286173)) (node (lf 55530505183301) (lf 9150666044325327929434) (lf 55530505183301) (lf 55530505183301)) (lf 13208400238163494748198) (lf 3416479)) (node (node (lf 2886000675) (lf 8855274919476792344620) (lf 2886000675) (lf 2886000675)) (node (lf 8634058124478226456714) (lf 7453178242589612261398) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 110620845065368920025317422) (lf 12483387450))) (node (node (node (lf 352267) (lf 9150422813661565763608) (lf 352267) (lf 352267)) (node (lf 11745452199) (lf 119859250413626) (lf 11745452199) (lf 11745452199)) (node (lf 1728595) (lf 1044949473899970598) (lf 1728595) (lf 1728595)) (lf 3244301)) (node (node (lf 1286291) (lf 8486340029205837201436) (lf 1286291) (lf 1286291)) (node (lf 12550750362) (lf 9150593976835685220424) (lf 12550750362) (lf 12550750362)) (lf 14967038111) (lf 3375457)) (node (node (lf 4228128799) (lf 12885426216) (lf 4228128799) (lf 4228128799)) (node (lf 1630279) (lf 765686706262540296) (lf 1630279) (lf 1630279)) (lf 132506789404901) (lf 963853892201398296)) (node (node (lf 56628540137507) (lf 8633995055385167888428) (lf 56628540137507) (lf 56628540137507)) (node (lf 121510062301381) (lf 7453367393773962166294) (lf 121510062301381) (lf 121510062301381)) (lf 1974385) (lf 13422362635)))) (node (node (node (node (lf 1597573) (lf 1026938371845161046) (lf 1597573) (lf 1597573)) (node (lf 129204361732267) (lf 8486511174787770613804) (lf 129204361732267) (lf 129204361732267)) (node (lf 6375989319) (lf 127554086535200) (lf 6375989319) (lf 6375989319)) (lf 974947)) (node (node (lf 1187979) (lf 125354526933016) (lf 1187979) (lf 1187979)) (node (lf 106114751766673) (lf 109964048269376) (lf 106114751766673) (lf 106114751766673)) (node (lf 999917328870719638) (lf 8191264192615101841456) (lf 999917328870719638) (lf 999917328870719638)) (lf 3227941)) (node (node (lf 7896026205551489900678) (lf 8634040082585348653084) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12819325087) (lf 136353804124246) (lf 12819325087) (lf 12819325087)) (lf 7181492323) (lf 3457387)) (node (node (lf 35736342732825) (lf 15435874344) (lf 35736342732825) (lf 35736342732825)) (node (lf 44535120453641) (lf 8191291192222633558024) (lf 44535120453641) (lf 44535120453641)) (lf 1630361895557480490) (lf 109960223064104))) (node (node (node (lf 4630814725) (lf 85772107743256) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131661) (lf 109963377180726) (lf 26941055131661) (lf 26941055131661)) (node (lf 62127843434569) (lf 15570567200) (lf 62127843434569) (lf 62127843434569)) (lf 25233924214)) (node (node (lf 1140957193) (lf 918820090991149084) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503578662) (lf 131954281152576) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 999920078253867210) (lf 114362363281476) (lf 999920078253867210) (lf 999920078253867210)) (lf 3522871)) (node (node (lf 50031738724379) (lf 11543085096) (lf 50031738724379) (lf 50031738724379)) (node (lf 13356277955) (lf 131956831289446) (lf 13356277955) (lf 13356277955)) (lf 130307766132963) (lf 3506547)) (node (node (lf 123708011454621) (lf 8264961094718503436332) (lf 123708011454621) (lf 123708011454621)) (node (lf 1663051) (lf 9395535884) (lf 1663051) (lf 1663051)) (lf 16175177957) (lf 981879285827190828))) (node (node (node (lf 1122313) (lf 8412490000317058220056) (lf 1122313) (lf 1122313)) (node (lf 3288719399) (lf 8855464076158700388406) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556881) (lf 15972810788) (lf 123709085556881) (lf 123709085556881)) (lf 3318163)) (node (node (lf 14026940553) (lf 9150359765465805717532) (lf 14026940553) (lf 14026940553)) (node (lf 16711688345) (lf 9150503904843137646664) (lf 16711688345) (lf 16711688345)) (node (lf 12913153249393488019486) (lf 15571075166) (lf 12913153249393488019486) (lf 12913153249393488019486)) (lf 3260747)) (node (node (lf 88521223397517) (lf 1116992771199516712) (lf 88521223397517) (lf 88521223397517)) (node (lf 112713432342723) (lf 9150639029324633423974) (lf 112713432342723) (lf 112713432342723)) (lf 131407277777095) (lf 123154362793995)) (node (node (lf 124256223805603) (lf 8043645201829859950636) (lf 124256223805603) (lf 124256223805603)) (node (lf 44535388921925) (lf 792716001010810902) (lf 44535388921925) (lf 44535388921925)) (lf 132507192090831) (lf 900825487650652224))) (node (node (node (lf 1400971) (lf 8633941001194523066392) (lf 1400971) (lf 1400971)) (node (lf 16040452263) (lf 128655343566906) (lf 16040452263) (lf 16040452263)) (node (lf 14698602707) (lf 96768432144426) (lf 14698602707) (lf 14698602707)) (lf 3211535)) (node (node (lf 85772108710020) (lf 105563585773596) (lf 85772108710020) (lf 85772108710020)) (node (lf 483357) (lf 123158993305676) (lf 483357) (lf 483357)) (lf 193520556818512) (lf 3490145)) (node (node (lf 4228112407) (lf 1053947873035026472) (lf 4228112407) (lf 4228112407)) (node (lf 56630687948871) (lf 6272640657369000624136) (lf 56630687948871) (lf 56630687948871)) (lf 132506789404873) (lf 1035911486239457304)) (node (node (lf 127005875364007) (lf 123156845821996) (lf 127005875364007) (lf 127005875364007)) (node (lf 130306155323533) (lf 7674755344256643710998) (lf 130306155323533) (lf 130306155323533)) (lf 1657386792661942320) (lf 1080973870792310856)))) (node (node (node (node (lf 1204363) (lf 1117010364392734806) (lf 1204363) (lf 1204363)) (node (lf 102816082649251) (lf 9150611975841031946284) (lf 102816082649251) (lf 102816082649251)) (node (lf 14027448519) (lf 1044926383752790048) (lf 14027448519) (lf 14027448519)) (lf 679987)) (node (node (lf 1695889) (lf 136349643374616) (lf 1695889) (lf 1695889)) (node (lf 864788446912544912) (lf 112163071557696) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 50033349713947) (lf 15570698288) (lf 50033349713947) (lf 50033349713947)) (lf 3309863)) (node (node (lf 153933775577110) (lf 8486529180390187106332) (lf 153933775577110) (lf 153933775577110)) (node (lf 1581121) (lf 131956025983066) (lf 1581121) (lf 1581121)) (lf 15369789603) (lf 3309935)) (node (node (lf 53330676293657) (lf 1008923970718318632) (lf 53330676293657) (lf 53330676293657)) (node (lf 114912455614661) (lf 130851011411976) (lf 114912455614661) (lf 114912455614661)) (lf 131407411962027) (lf 1105960))) (node (node (node (lf 1155205) (lf 837753097467265048) (lf 1155205) (lf 1155205)) (node (lf 26941055082509) (lf 117659958689846) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192777) (lf 11408850980) (lf 62128917192777) (lf 62128917192777)) (lf 1941725)) (node (node (lf 2214731785) (lf 1026906483658653724) (lf 2214731785) (lf 2214731785)) (node (lf 12819292327) (lf 8265123235300205346880) (lf 12819292327) (lf 12819292327)) (node (lf 999919527894007962) (lf 130855037943876) (lf 999919527894007962) (lf 999919527894007962)) (lf 3547567)) (node (node (lf 102814874558611) (lf 1035922479140667432) (lf 102814874558611) (lf 102814874558611)) (node (lf 13624729795) (lf 136355548954736) (lf 13624729795) (lf 13624729795)) (lf 129757943210210) (lf 3408249)) (node (node (lf 7084274890716363292816) (lf 9150404810258172526636) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 129206509478091) (lf 96766418878476) (lf 129206509478091) (lf 129206509478091)) (lf 15906676909) (lf 1116987274916986924))) (node (node (node (lf 79791760605864921497911300) (lf 9150359763266782461976) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 4228243499) (lf 9150449853951027707962) (lf 4228243499) (lf 4228243499)) (node (lf 132505178546321) (lf 1044931881713664038) (lf 132505178546321) (lf 132505178546321)) (lf 3547567)) (node (node (lf 7674638256168252833928) (lf 8043600157037493141532) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4228341787) (lf 125357748158536) (lf 4228341787) (lf 4228341787)) (lf 123710025162911) (lf 3490135)) (node (node (lf 10805813389) (lf 981886979388424232) (lf 10805813389) (lf 10805813389)) (node (lf 125907571875973) (lf 82472499068936) (lf 125907571875973) (lf 125907571875973)) (lf 131407143526567) (lf 774702707851493400)) (node (node (lf 55528088969221) (lf 8855301941074556616748) (lf 55528088969221) (lf 55528088969221)) (node (lf 1495239061920104516) (lf 91269531746326) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 16175194319) (lf 12886040640))) (node (node (node (lf 81000834017446539126980612) (lf 7896107267041817853976) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941055115281) (lf 8412697184591615311930) (lf 26941055115281) (lf 26941055115281)) (node (lf 14698569875) (lf 108863060230186) (lf 14698569875) (lf 14698569875)) (lf 3227927)) (node (node (lf 47832447049751) (lf 112160655638556) (lf 47832447049751) (lf 47832447049751)) (node (lf 1423172670513840156) (lf 131955086458956) (lf 1423172670513840156) (lf 1423172670513840156)) (lf 123710025212113) (lf 3391845)) (node (node (lf 12819112095) (lf 963880277192015912) (lf 12819112095) (lf 12819112095)) (node (lf 127007083520195) (lf 7674638242969750470664) (lf 127007083520195) (lf 127007083520195)) (lf 136904835899593) (lf 819740903416971292)) (node (node (lf 1035927981531652230) (lf 131952938975276) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 8117504253868195217548) (lf 15570485270) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 132507192074449) (lf 14362402902))))))
set_option maxRecDepth 524288 in
private def p24532 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35b2328c06b0ca1193e0258d1a88e711cc327471f80aa3452002c04d00091c760b68d64842301bc108410784c6041a386c16d1aa91a6612e869880bf011c02f405b808e016a02ec04700b907c602581f080ff01ac03f421380de084a09cc06d02710dee026837a80f701ac03d4379809a0de20f9c04b03e5041602481048203012408043bb80e20eea03ec06b00f91c063a187328df31d0c38646dd8e861b72341c7430d051afe3a187008cab1cec32a46978e761a5a33ac74b0ce91af635f86bc8d131afc34446f78df21bda374c6f90dd11b7e37c86de8db31be436c46d18df21b4238bc72b0e2d1c3e395870e8d9f1cac36747038e561c0a32cc7510cb11c463a887108e131d4438446bb8d761c82362c6bb0d891bb6376871e8d231c7434842ff8e9a0bfa329c74d0ca51a563a686948c431ce4310472f8e6e188235cc7350c411966397862085ff1ae417f400d8cb2003232ac6550019194e329800c834302fc02381a09b2f032c01c8d629aeb014c6ba4d3180ee34c2694c0771a5134ae03b8d2a9a0f036c68343cb80f20f2a049c07301250246039809083f3014c0fc43cd80f20f321e8c07907a107f602981fc83f7014c0fd41ff80a607fa117c077045d089e03b8226845301dc114422b80ee08aa678c07719e108b603b822c99eb01dc67a438980aa0e22088c0510221045e02881168233014408c4063809e018a034c04f00d1023e039808e811b01cc046411580a20452089c05102250196027806499c701d4671414980ea05220a3c075028d052e03a814a871701541c5438d80aa0e321c3c055070d35ee0948d7a9a1f0cfc687420180a608026cac2790d49364e2de86409abb01440be812b022106860d0805a824f05f402881271ab93646293802a9b1f0fdc67f4d8d819a01cc047808d19d607026c5c5c10495096612c80c506420a2a1c7c055071d36262ea864a9b0f036c2334d85870a124a679c07719e5360e06e8d81884202ca328c65100fd35fe36386608da71b243a686d29acf01dc13380b2879f01e41e74103853602ca04ac0951ace040a1e9c07907a535be02982690165041e0ba806d020d00261598008820f038415981069ab7027c15346798cf202526accd59012919e633c866500bd3556023811d020519d633a80949a3735540f9474f9a360a3a398c74f0e62188234fc60b054d1a060238205005e016a334c6650d61002602386690dda1a7c0f880090006356a334c0470cd21a046b74d61801a02546b086528d531bb435446c38e761b0a6bec6011a0535ee071869c8d9b1aec366468f8c020a9a328c651012919de33b809485cb09b430641a18d1e0682108c2e5042135e623884d1094535de03782108ce31aa43768670837706ec2874d7584d207e2351c72b0d45018604d80a700c135c623684f88dc71d3c37147418e861d0233dc67b012929a621e8a688e5306dc19746cb819a1ca2352c42301651a7602881890582044234dc73b0d391a3e34786658e761992083c049012a359c083466d8e9a19b234cc06f0096073c6b882130d36195e3a686a48ca319d43a5866a851b02ec11f828c800b1a6434f86510cae198436580049ae719e404a4005800a017a6b8c1cf03e526b64d6820f12cd35be02d8001020135b603d828b1ad719b43a686ae80c300ec0304d699ace025233fc73b0cfd359e33f873b0cf10016002837a8e5301cc0af87288cfb1d2c33e4d65809200bc05f811d1aa3016c04a8d510cc11a2e38e868a9ac7013c03046c78e961b1a6b0c74d0ced1a36062868c9ab3356433d468d834202546a8868c9abf026c14f4d5d81c604426adc10100b619f43a586609aa701dc6a94d5983e2355e32b869e8e271d3c3894d558d3e025432b867a9aa709c411546ad851602543568d518e9619d2394c03f0119019e02780668cb7196c394414d80ea05326a7c5db0c8d1ade21f8d268cbf197c35b41d383a61892697c4cb1a5d35362bc863c9a97066427c4d498c4e18d235ac7510d69351e26186409a8b03ec15c47338e6618826a1c4e11a6d1a1e07d811e8cbb19743434d4180b22d7a370c7510dc134fe2ba863c9a7b160431e4d3b8946188437287430e651b6e3a886da9a7334d43124d37853a0a540594d35804a009c2954d33899602140da81669a63075413982289a5f06cc04281669a5b18c407d84889a5709c41134d2984de08a2327c47506a60034360874b0c9d349e31a8d2589ee11b63a087430de5118e231809f08d9348e009802706c934865e2823f1919347e18582ea9a030cfc6804d1d80f2109419f83d29a371a643a586ac9a33026c04f849309e1345e04f80af038134561c48d138aa61892688c0a5015600aa687c055084a0e1a686c0e70901342e31184908267034c027813300c1071e26384068387071c04d81c29a1317043204d078a063416210846a9a07036419682a69a0301e421283ca99ff14143204cfd89fe1902280c181038214043204cfb883e01541cf8337071133e62e08cf78996190267ac59b19e709cc1154cf183a2089a677c3b90b2918de31b853119db1cfc37fc74f0dfd33ae2e08ce9898e1902673c3b9094d3396224845d016518e6314863899c703ac0a44ce18c4615a42b2827703f1337e315863899bb2adc66dc2f913fd08060e8826f04013366268847109412c2621d843f1611) (q (ReplayFast.packedGroup 6 0x84c35586570d7619dc14485ce84ff0a0413f86ed0b9d3b662838e6519c93b5e06d85089dab059c769c0e502993b4670e8ec29d9f1c5c3734ecd80a607ec01080b28a5f1cfc37f852e9a770aac09b8d3a9d97191c2fd863c9d93176c3224d8d876236341da4ec78076019a762c5150a5d3b0e264850a9d830c343244ebf869e14ba75ec17f1cbd3aee0b3803f012110161e2840487bf144c29783df0db21c12757c5c70a2e1642756c35906be00aa6e1c53117e31afc3934bc383ba14d25d5c5ed0c892e9e5e18bab07ae2e9a5e1c3d907b62fc20d0c16b03412e962ff846a8f9f00840fc47bf889e143a3d5c4cf0b8a192a3c7c5af1b851e362db86408807132c201478b8a42178c2d647838b8a0c04323477f9bd60b4c3df87cf0f561ecc3c18ead0efd1e0e757878f014600840fc832704f63acc7568eb50b8216d417b862b00f201cc03a878b0f061e3431a85150e7e1d1437f865b0a5e17e41ee8bc305be2e9275ac07300ee093a759c07300ee16fc127478f80e601dc1278e9f065a01cc03a863f02ce0bdc3c74eaf80e601dc1244e9f80e601dc14c8e9e8f571f3c3d58ead1d5d1f3e17a87ce976301cc03a8eb2975f130475a45d18ba21bb6376867a974b2e945d782b317613ae626081c09d6f077474b4eb580f201d426d84ba9d3704dc74d4eb3899206dc0b34eb1899e19226a2c3b909411f563188d448f7f1f543df8eaf803e004416880f68f7f3ab417a87be9d5b01cc03b80750492093c1968eab8c7e059a754c47119cd3a9e26784a29d4b15ec31e4ea38aa21892750c5b50c813a7e2dd824c9d3b07747254e9b83da301274cc24d0146025c1534e639cc618d2742c07900ea3a126e1c07900ee370a74bc5150a613a563a0863a9d270c043244e9185563a3e31582b90c6a3a3632f87488eff0bdc3bf4e8b89ba1422744c07900ea11dc25e4e878baa18426f5c01f014237aa742c47709ca12fa741c26f03a207ea740c995130a0d3c4be4e7f83aa189266cccd909a21b8c37884f89cfb01bc12a867a9cf70cec1b5857306c939e606e84689ba70cdc6e94b5b817603145ad4e77840a072c0f14bc387ae0f745e14e7581b205fc0594e73885a0e32738c02701ed39be28a86369cdb33b431a4e6580a23992735c4771c6539a672f80b300ea0bba731c5f51baf196c3a24a558a26145c52a46198c32398c0bf81c5037e13241778075027e35746eb4e678b5a16cc1e54dd7862a13743228507092a108c6eb461982fe07140df84c900ee137432285071b2a1864732c055092918660bf81c51cbe137424a82bd885a191215ac2b50c320af2731c17f063a1cec04e81c49cc309ac18e4e5f80ee09c40594e5d84ea07e272dc4dd092139663298662812b012404a4e578a46189272ac2970b82021c1264e53830603a408c4d6982da35a40824e51830a0b9c138831c9c9f0b9c69542a9848e033c04842a1855202741504e4d91da0bec52d4e4b8a2614c2724c4c90a11391e23b84b89c8b03940a34e438b5e1902720c6bf0e290db62db861486c70d8c00b836c9c7f03440484e3d88b6143a71dc21d05dd38e628d85a49c6f130c1e284b69c6b1314719c143097138c628f802a9c5f1d1c31a4e2d8e7e18d2715c51f0a3a00aa714c6170c69389e2e286449c4b13043204e23898e3452081c293020538862f085df01663874230850a9c3f17840594e1d836a06ac0594e1b8e82337a70cc2790bd9385e2f68e1584f21922709c299065d384610e85a69c1f0a643084e0d80e201bc7024e0b8616192432382e904e610bc2f64e098c6a1d0438a4e07884211840594e058a2a165a701c071082a19d26bfc4cb1a5e02cc03981668d93130c25e466d8082023a0e3c3cf07a60ce40e3437b8cda1b2202fc37b1afe017a6c0c18101b63602700c5210b4937fe05d83db006a19426fecc911bf70e546464df984d60c9c34f4df78072023a6fac26d0c06108c2f64df380ea138426d80b3003205226f8c18301d2051a6f7c5c10809338e2588ce29bdb060c6f5c129022137a623b84c109b212da6d5c5b11b55379e15180b108cd36462948d908abb15743124de58c060a9a6f1c4dd0a0d37861a183410c49377e19e83649bbb107c1c44ddb8e021b942504dd98bbe19126ebc05501651a7e06e869e9bab10ac1c74dd387420e226e8c5030389373e26e86489b9b062c0884dcb8b6633da6e4c5e50c89371e06a8d9c9b8b16bc6e1c5d50b51367601d8d9c9b8309b430082a29b7f0fd432046098c1219026dec0b108c936ee06c846508ce182467f4db9831a0c726dbc5b90c8136d62dd824e9b670c240594db184d606346c14daf8b7233da2ebc5d7016536560c480511b2936b619e8368834300b40a881a09b57146c2d54da98b5e16aa6d3c6e10dde13da6d2c41f070d1cce6d087329b47107c2324733819a1cca6d0c6050c811cae0bf872a9b3f03440b283f5011d36760988d629b370cdc1c74d99863a09e4322474385821d0a6c7c33106f5363620f838e9adb06246b2c0e30221355622d86149a3710b40594d158b6619023a8c5bd19ed1d3636f872e8e97036c0e0433d867a0cec312472b825e1caa3a1c11705de1cee18e82790e731374322412d81a604b401d8d628e6f095c1018721817600cc11f87208e6b036c232473388d6363c233472b807e057c6c6472180d6) (ReplayFast.packedGroup 6 0x26415347e582860baa3e1c0ab013218141f284668f83007400783690b7a0d923d4c36906ca16f433547a3800e20023cec0a70132015409781c1038a053c0af831f0e6e2f1a390c72118951dce02a805318cd1c8610287a28203054408041078cb21cf2003c4f3000e041c0278b72800f041c00387928e1b146429f467f8c46124a33ecee316f519ae00c800f19ee03da003c0ab01320e44083800708d6182c029804f16f22e04101879e8cc71b443a34007800e013c5ca452f8b1a162c28c8542888302a404c86070b1a16fc151425d815602646d0846a820f001c0838007072207bc055809900a609742358c6d189e08143d4443580a631b412b820500a22fec05380990236047461981c1038a053c0af831f0e422f2a12ec25d000e07bc02987a906eb0dd4102820918da182c62e43759876313c103860b1885097612e836780aa332212ec395197a0e440558099000e334c2328ee71db9041e692863a820301ac016807d0cde19ac332867f0cea016c0f58100800f001c05580a70f822e5c278843f08720dd41cc8107098607bc1b3825d0c810d9e05580a709e2130c297410780aa014c6338c4b040a1e72003c7c107320dd421a8439088210fc1c88483000e046c41381ef014e026402a805300a2007400781c1038a05540b083290a5e190412e836717da318c6508107181114be32085bd0b6e1ff212ec5b90ee620b441285150a5e18ea003c7c107320dd421a84410722001c3b541058566098c6b440078906015400e800f025e32b4617836900a201545fa816d00a6319c00d852d18960814017868103961984331867d0d2a1c3408281e5000e038415982310e3a302c652825d1c9e31fa3e0c3750f4f013c02a8b908f2f1704045840686eb10fc1ba880a8f2b0ca40e24793809e2e721bac397009e0dd45ce47598c821d4e00e800f0b7216dc1b3437587260e5c027837517190eee19a83ba8ba3029c00c8cf702910dd600e800f07220da42b78397086a110421f81ef009e2e5c5b9804f00a62de40288b5f0ea6190c1ba87591052174431d816d1ae11d4e029804f16f2072c0288b5f008a2e2432381770566098c3008b8104061d4c6ac45d180a6013c5bc8045173e0dd413285d080bf16e42d783cc80bb396402e400b8016000c02f47738b7216cc415468f8d1e1e7a1bdc37b00f91d762df864083df0b4c0f743a7840a081c5c1832d188507be1d382d503de10cc05480a701320154028804f038a0b2c3b9875d0f261e5c3e48795076616045e98c35054e1e9c1598c250be230a43218c388ee70b2c05382d5013207143b983a70c7a1f043b387c30f911f06054809900a216042bc82a70f821f241038be7023a30923e0c09901520a9c029876510321f943bd4773874e0b5405480a70132014c0278b790c7a0b4c0e28b6b0fe616042bc82a717020b2c40c8ee50f821e521d3c2d503de18f416982cb014e02640e2839100aa014c027801d001e2ff45c88b7916d60e4c5c687730f2a0e9c1b44bfd80aa014c1cb882718ce1dce3b98d3f10312e5e02a804f17360e5c663482780aa01441cb8bf5023a30ba3b9c773087e1dea3f2c28718b91f0e0548099040a081c62187c3054d1f2e2bc83b2874f15c42bd87e5074e10fc3e581ed104d1f0e69f8d3d0f851f962b8857f0f851f0641382870fc907be16a81ee8ec3080c1028b8086eb01540278b9f0a922e420f7c2d303de1f0402982cb0ec20dd46368c7300a61d74054869f18ba082461d43758eba02a404c8819040e34fc1538c9f06ea326a3b0c76100aa014c028804f16be2e545bc82b310322e241ba86430ad51f0605382d301320714028804f05961f245cb8b5f172a2dac3ca87c105662e245c18203170237e45ce4b97814e02640e287c9170608143cf4b8380a2013c411cbd916e6047460a47c980a601440278b790f4b2f7c08e8c1c8d1f201c0f687c4874f1f240f6882286eb02ac04c8d3f0af211aa0f7c2d300a22ff466886c3014e02640f781c5186a04740298c7101522e0c3ae41ef80aa331c0298c7100a22ff4668868f0d8602a402282cf17061d4c3c980ff01fa2e5c322863d1bca15e41d38c9d0f4a32ec12b80c103de0ddc1ba80311ac12e5e02a8cc70d1e3bac69f879706e61e925c1c20719ae1a7c64e48198eba3b7c3b046c3809e2e6a347c05318e2014402a84950f42192436188190c7a19140548099040e1a3c64e481980a2015424a83270f421f1e1038c9c8d8718f4324864500a2015424a804f172e1b0c2ff8df90af220745c187a110320a1c0f687e1059a1f1a775c0ab013211ac6684ee9815602642328d471dcf02ac04c846b0b721192772c7c103da1e563d1819f0f293b8e1018b848f831f240cf87c08fe71fcc3b3819f0fad30ae1598c2a9dc3015402985db0ad53b7e0f687769dbb0fbc3204de5815202646f246578cae2db276dc30b065d2e9626286408feb014c028831305891f0e3e181ed0fe91bb61028b988dab14642b446c3815602645d24005800a07ca35dc62303ad1aae175822e8d43072c13281f28d3310241eb83bb06a61b0c36a467b885a0e2232bcc27040e307a1f6c3ed06720f2a327c4b10299173e02481790cf50a2619482e8850b11e413fc3470c4901960658064809b01342a4821380e2163c0e782130c9e07cc34c86a1050a1aec2e7421384fe))) (q (q (ReplayFast.packedGroup 6 0x9bc11747c183362b4a026c25500991ea62648ed48d330ccc34c43df869e0f7a0acc17b02b10b5e2da82d6808b00cc0224105820a3322202c4c308091e9e0d88e488f4709ac73a421184be08423a9c4c50ea50fc613483f08f2f132c3cb47a184da35f23cec0c116b51e562628e6a8f2703a46f642a58b6238e2075c18701d501962aa82a4807300e40324773830e338a3b2c03f1b3d1d662cf8d308eab09bc67840918e421d540484757879e0f3401483451c6608b23aac015002e08a405883cc800b15240024753828612ea399c14305dd1c8604e809f045200a41e6471d885e09cc05946df887a13da361c1b71d851abe18686468d5309a40ff46978a3616c429f468f9cce169a340c5f91bae18ea337c0c10009186619486188cd70cb41b8400b885209cc2d085ec800b002c002466789ca391a331ce4d05e60bdc47b466181ba0364286464f81aa0a9a0d1cb9d0346332229ac5350ba32fc42fa40eb81d6193a065c0cb1bed173e0c38e4489ff189419e84878a4a00aa220c3371b4910d62ab867a8827074469443f18ab207fa1f3c0e90d390f0e2d98527078616921cdc29f0b760a9a0acc1591d7205221b8c0d9037e071414f82a706cf132432842d7843a092a152c62303a609a40fd41e58cde1a5c0f2425d8b7a33a20f8cd770d5239f20d3c3f51b4105e6240862482031bdc27e40b9847e02e433786971ced02e611f807a812b121c36f8e2e80ff178c2b64045847e01fa004c7450c75001e331839a800300240008007099e39941c880ab013201540298019001e011426384c908ce03dc16487ff1d921a3c403837318cd0116000863f07220024055809908ca3ba42e883e307ea0fbc1ea8007099e3994028804f012a19ac08d80450ffe12145af839517e5011602a805300a2013c0228b9117ea319c6178bc71982302c0bc80bf0826038408040098002001c26780550012025405c87a70ee6330c61784f50e4102e62678009012a133c732805300a20a941cb8c6d17f6121462782050f410256053809902c204bc0e040098032003c28684c9025e03da000c007099e39940298051009e02e400480010f4e105c5c08b9516be2de40648257090a1d542e78b731aae072c10181f105662e2428380a701320a9409787948003000402a8773099e01446618c9117ea103410382571896141c3ce8c2f09ea1d5c38e4001899e39940298051072e31b45fd8c9b0002313c2838434801302e40038391015602640288045034e0254004839504ba0b5c5f38bf317fe030410383f11b4233fc5ec846717a600bc1ea83f302e20dc45d642d7800e00241c880b9034e0e5412e84850722133c732875305ae37ea12ec0530ea63192004c05500a6319c02a805117ea02e40d3839100aa00243a98dfc8013001c0bc80b9034e02541c880ab0152026402a80450036095c004811d185e33fc1f88cc9195a368439987c308ce37bc5e38cc10b66104c1148dff046e31fa004c257034e081c060800702f202e404a84cf00120e4402a8ca50a12190409783290eca09743028cc884bb02ac04c84670b8220a43bd4095872209741b34001882e01140bc84850eaa030410382570cea0254330800100b50d9e2678e6500a601441b38c9f18e62ffc24282d7840e1e820d3c0b9000e133c7328391015602a404c805500a2013c00d8b8117222d7c24287931b42119c32085c10b660fdc3da8229104e2d7205cc0b9000d04161ca8cbc8173133c1c880550c8202e42848ee7020a1ff43038cc903460a92082c3911dce0c9c0d38105054b133c7328051009e2dac5ca8b5f09ea121440a4105882e133c732805300a201141cb8c3318da2fec65380bf023a12143aa8104834f0e4477380550f4e332422082d7059a2ff466141a3872e334a05cc641015602a40538099025e0cb40e285071b7618242e082a4800f0e4405487a30172001c1cb8395034e068c1f38cb70a1e1d6468143e787220e5c1ca81a70ea602ac0548099197a182c4158466834f1abc65d84ff196d068e05c80070f46068c1ca8391015602a404c805300a2011400d864107e232ec5f98cbd18ca37ec2818da10f86030412b8c2d08ce32cc0b683d50b8216cc1fb841104522f144058c7a83470e541cb8391196e1f0432040078f4602e400380550722330c1cc86c31959001e02a8cc90172014402a8bf50f461ea42818c2f023a02fc0298c67000e068c3408c4a8347014402a8bf50a0630bc0b6811d017e014c63380ab0152029c04c8045003a198433386910346069c0a7831f0d3e324412b8321194a190c26d8df31996302c701815119822f1c1f383ca8ea719041f8c0ab01320fc43a9846690573424151480b805a202a414c2830ebd1ea602a8cc681731e8c02a804f01722e440278391172a0e4c5c686c38d5e143c097801d001e1ea2357c01d001e131c1b240b98f461b0c05c88288d2b1a54357482981320e44055846709fe013c6d08b9c8ca316ec32040b98f461b0c41480b886e3095c0e5823f0ca201fc1b8866f0d3607ca05cc45507aa140c27f83910152026402a8051009e011400d8b9116be2dac5b98b8d02da00dc5ce86410f8617042d983f717260a8c1148b5d08222e0441580b9104e1942415c053009e095c12a8b7690530fc43d18cfd0d85209e11b823f16dd20962f18646901708dc32847fd8152) (ReplayFast.packedGroup 6 0x1c840578ee4891b1d442464617815e1192246c48d0f1a057430b47e78616269c17446178b6e38242be8ef88bef1714781448d8bee123430b8d1f061604d417484131daa08a401481d502aa0cbc151809f0c8e17b45f686251cfa133c245846f0ad215cc3f387bb09451f9e5078b0516962694575843b1e31185e450848d8bee123468f830b026a0ba41068ed5045207540aa832f04f6191c2e28bed0c4a133c23787e709461b9c30b865b0bea2cea3f3cb1f13ea264478d8af48c2f1b9437387410e2e18d430b8592891b17dc2468a230fce27744f7843d104225023f3c2f9154a3c6c4bb448d891a17dc3f3885d93d20be454f47e7887a1f9c4e9893710430a1c34047e785f23c6c4b747bb9d2a1b92246ca13091a2a9c4f8448d8bee0ee424680f110ba3bd407a87bb1df6277c319811b033e3364505862508f20b641e88e6702aa30c2246c48d05f203c443c448d8bee18cc07a8ef502360be43f38efb104238cc7748625091a33c2410c11b05b117de2fb882105a62caa410c5f7127a2b144108a0f05f22afa49eca1d05f22b22410cef3104122864fb885385f22aba410c82113da0be455148218772286c150882113b224f41438ac708c6279421d8c9290430ee450d82a11e220be441083910876118c6494821958e2a6a2fbc5f701ea3bd442980f11a3e0c2c16982e9160e20845a78413087a3bec4508155065e099c1518229013e00a432385ed0ae62fb43128e7d091615a24d3ced50451228645089a708c6019c6eb8aec90a717dc42989af942a0be4561487793ea0be4556485393d603c443b887505f2214a43bca13087a21dc4eb8b7f127521de0788a13087a0a8407a8ac105f22b1c4b9846300ce2b3c54c45f7952a21dc18582d3135e2d645128b0d050210f43238bed0b8a133c2fb8f1709ed21de43b8a2505f22b4243bc0f501e221dc5114c2393fa2a7617c8ab490ef21dc21e89ef05f22a9243bca9d10b60be443b4a9d85422a744ee894116ff067c14384fd0dea1bec32d86bd0bee1e0c1924a9d85f225dc1408ac712ee118c0338a9d159f01645bf4a2394460be45674a95952a0b4c59f8c231601375e02c8b949847347c09a83b9087a3bbc3774a9599ba2a544e989e91de603c41dc8851054224dc0cf82871846375c793c0db038a02bc2344a95952a03c417c8872952b337407a8a951e4b0be455c4a959de60a845638f230236118c0338dd7152a2612791c283050225ba4b6c2f912d92a561408dd705f22a5402c843f16fd375e1dc843d19252b1e2bf863c954f0be45534aa19bae17e24f5c9eb05f22a82560c283050225ca509ca1305f22b0250dcac705f2286a6d3cda709413c8621383ce9e3f11e43124f1d883a0f3a78dc43d1e330a043404ac5958a0be450c46e18dc2128a78bc6f70e593c5614389369e2710f421c8ae49d27133c7494d2d88e213446964eff9d5a14f265dc5c7197539161af85408e470c4c7198e5919e2191c72287591dfd1c2638487229e230a0c14089749e1f109c1e64e0985de0bac1388e089e1b08342c94f0b8a323c12784c5651aef09dc0fc410b821638ca353c1cd0caa1a9c6bb4f078a321502782c3850ac934962db8d249e07133c3224e099c1208a4780c01500520d9277fc48d0c493be677c853e9dfb14643124efb8a3e1474776479589ca1e52083c1071a91291e3158627148d3be628f8e308ecf00043b34ef799a630dc27a8cd69cfb00942408e7c843f006c0eb821f01653bd603a80211c613bce1e78d7d884e35f2778c5170b8e164a377c4f70dde1292777c4cf17d90bb603a807705d93bb60158eeb827e38c2774ce67027e399c719813b02253b9e04f84f09dcb07140b34ee38162027c1514edf84ce08a2735c1871cd53b5613986469c670c4c71982c49d730ba43ac86249cfb147c3124b0b87722c2a73bc1b3065d39d609a8ce69cdb10b41c34e6b831a0baa722c2e905d6104c09d813f1c89399e18982ea9cb30c4c1744e4f8b7a150a36ec6e50dba34b2726c6dd0dc9392608884969c8b0b1416781129c731d046a44e3388260ba2718c2ef05d609c41144e2f887213da707c5b70a3215bc29e4e099be608a2701c47113e537fe2dd8e0e9bf739b47624df783f215b26f9c51f0a85379620e8de49bdb0834177463783ba18da6f2c455079d36ee22d86129b3f18fc39987571afb10a43224d71862e19226b4c7090e7935662a2853f06c238c2172c2e50c29355e25a86249a8302b40df427f868a09fa698c5430a7e15f41b24d2981a2023a692c5190ade14fa5adc41d16b50f7e21c83de9a0710741e64cf186261922671c33f084a0f32668c3ad007a0eca614c09d013e30a2665c715198f1afc76247d780021f5a660c267045d32ee21f85f29967114c0594ca788f200aa652c34707a53286189864c98ff036c0b34c6382061842627c4330be5312e28c856c986b10a41398c28894f3b3c2534c29845e00a41e94c0b8c4e38247574c098c46123a5fec18301d205225f8c0db08d52fb61858648850b0a141e94bcb8e261c942f94bc781ba0a9a5cbc0fb1a812e0e686862496ef00ac5b7c47b0c491bbe37086ee96b710a4308482d852e0942415c4fd08db11b431d48298e021c542cb48278ada159c2bc8386902b0d742a1480b9c8214c2403c267054d1ffe00087808fdb00043f647c383a2)) (q (ReplayFast.packedGroup 6 0x360c2e183ff0696073c4fe8b3b08a626620e7cccb076d042e37e87110f2a02440e783130216399c72c8135041a308c43b82ad05f221440cf81e10c750ab64e9896f03e307740edc7210c75073e3ca81cf05d60ba409a820d03b627f44fa89d3136a03c4428819f19be078639f87470e2607c437b8e05093613e20edc879153a1e5417c862b05d2083417581350fba1f645568cdf0e7e1c4c0f88e050772126c54f8daf156e1c6c35b81e103b611cc6fd41f18dc61c4c25187ab076d073e3ca82db060221dc43a89fd0f5e274c4da85150c5603c4428819f19be1c1439e87470e921ad437b86bd09fa13e419284d301920ab430f82b9056e03e424d8597039e07c2156c62b13a614543d782db033e337c382873f0e8e1d2439886f70d7a0ab427e84f9064a135426980c903e238141db83b90be227a46d78cdc83e309540f8487590ea21e617c8a3290eb0be4315871b05f207744b746fd8e2202443ca8b21167a1bf468f830b17da04d432382e9099e171475c820d08de0edc76784a290173ae432347118e22347c09f814306160ba443c87e68f6f117c309472199da3a5a388c0f10e211c6e7378ab48e233ba404882d88e0f03c416c47058e2a1d0466f86fd9e4a280237dc0fb08851bbe2f08d371cee02ca221c44309451a261a78adc8ba30a1c2e88e968d0f009477546838c92164e36e84f081230b4c04888a087bf144c398423d8a2a17d411a823d10160ede28a859281230b4c0788090824703ec02c812309fa1a2437d4091876e1a1c0488cf70b72336c1ef809119ee16e43438c230d0604d438286470c8a0c0417384cf054221dc37e869d087e13dc37786fb0b1e1af463b83230e211c161ef86870b8a1bf634e843f05f217cc42881018e5a067c080469d85f2278a343c3df091a024467b85b9152e2ac455b89d3156a10fc28a896f1e4607746e185f88d070f7c0488cf70b72123417589771c620bbc0778029082639fc0ea869d0c7a161c3418643086a1252341c6450b2b122c2b643b787be1e5431e80910996050c1de8cf70b721c8c24686fd05d638c41778301062e161c00d8029041a104c0ea8e5f104e02142e2864302ce12ec0c883b70b2a1c5438d86830d7a1a1c3888cdc87bf0f7c61146fd81e2024467b85b90e46050c3ca82eb1af60a842468b13165e2ad459d89fd1492226c4cc828703ba03ec5eb46e58a2e18bc2e386e183da153236ec6470da310bc324453589e22eaa1dec4e9077a12ea229c1dd0a690f7e24683df13b1110e726848887bf1c8c1ef813b01e204fc0888143026a14cc77a809119ee16e4221863d0af2277c1c088770bda191426781ef12e602cc4ee834b07423b1468c86fd08de1b82221c3df0276050c09a85331dea03c40488443069603c439188770dba114c6bc8cc70dc9114e17c89f28887114c32284f1088610ac213872088a7269443a84530f6e25cc26881ee87bf14cc77a809119ee12341758e3105de0c5c00d8029082639fc0ea8d7b07be25dc4ec8973041a0c042dc84cb0da2133c27486430e0e209c1a583fb02ce064438246d18b72132c36846878d0e2aaa388c2f91e2a0c92343ca330d0e21ca383c4cb09d212bc059808507fd0f7e67b85b905420bbc209820d1c6200a400d82eb062e0c042998ef509961c8c31e87950af20e0405983df0bda02141a5864502ce133c0c88705156227e45228b31132a2cb414181ed0b8e3182382c5151d8a1bf438287070e221bdc35e859309f633742f885c7064a2aca1c0c4ed070212524efcd1d050a13b424a49dd899621d41ff8645010a133c27681ef01651ede4b987e305f21eda4d2c42904fe0f4a4b9c44319651f86767859088a7110c22980b30f6a0be43f0487589960ffc042872100aa346a3abc02909011c8626583ff1b2e0eba368c645097635340054533862a191c13982e887bf132c1e98e5f010a114c1ff409185a61c84391848d01e20f7c0488ab10a66050c3ca82eb1c620c5c0128ec702222654522889715be2e5c588453385f22842048c3df01e21c843918091163a050c3ca82eb1c620c5c0128ec70222226c5718a4913322e5c589409187be03c439087230a2a024443b81430f2a0bac7188317004a3b1c08882f910a226d449b89e3172e27ca048ca9f152e3bd41a784390a66050c26282eb1c620bbc18a8015003600a404883650eae32da299c439069e21d44d289730a66016438286d107390f7e1ef8c2290bb03ec50243df89323bcc390848d10ba0ee41ef89d993f20be455843df93b234fc4ee82f913c60f7c4fd49dd952e0f7c55949d986c6118c1508f131962324c1a78e8115ca0a1c54b4721891a34f439049d7948a225c07d8b10934f134427c46dd946621cc55584710db926964eb81dd12e525de71882ef004a21e236ec4d10dba35e249ecde1071d21e601484811cfd1c862e1864102ba170c32084c51de6053c68f82ef082605840b282a110ba21dc3908c2290a70be44fe4721877231a464a8c4d179230c419187368ccf00a473e448d8cce12340a189f71a3e214a333c48d098a1e340a186671a3e399c07882eb1af60bbc1388e31003603d477a875101221c843abce3f1b02059a390c2a10e42336c17c89e910a226d44f98937087a03ec1438be48e430a8454f8ab713a628cc4398aab087a3c8c07d8be48123131425d87570122) (ReplayFast.packedGroup 6 0x387a5a5c311061e02ca5a3c30f0c8e09b43944b41837a0cba597c4db0a152c762118644961b09441278291045d20b6041882c807b00f40334b078b4e2a963aa856c80eb01d40398aa4820b04145ce4b05821a19fa581c5450a7e14741b24465883a1192576c51f0a7d27c628f89f095d700ac09f82ea959f31545ce820518e52b261278251052608ba55fc16701de2afa562c4d91c8d2b062e985a6957f01d40154aa780ea01dc17749f18b6e27c2552c09701423b9219cc07906712a8e5518c77177e08ec6214aa3954608cc11f8bba95472edc11b8c3e953b0dd41ce471b812e028c14f414182821c6a54dc26704552a6623b8624943702c450d4a9584ce089a30bc09b0c2d060e0c18112944702b46af4a1b813e0a7a509c18301d20442508c18502991f1e5cd87c718e1055e5a08157168d28166348b93040e325219cc339005527ce19c8b5b079527c600a80291a6127ae4c981ed1649279614c825093bf0a64125832f13bb09c411749d9868a0f2a4d7c27503f52696215838892ef0f041fe467b9bba19ec30948a1898a11fc0a088a11e1e12f2450c4c50f5612e41e681411a211bf637e8b2090f304f425c48778b6e08b415285ab0bb2089a43ac53f0a3a147c429c0ef005521460578388901711dc3d547e9884211923f3cc5b090a2f723f1c27703f5084e13282128807022c20147dd8086377a3e5c10f092d1ec607386248f5f027c05781c48f57131425b47599b5e190426283ca8ea7020c0b347499c3a02cc04187a88e3711fc25c471184da0a9a183c3071b650076007801d009e01541b583ae8e0b11f41e64687892637342474637876633446b145fd8a2a3afa298cc3f189a163c62b444d8a0e143c2708e1c88870cdc1c543bd889a118473442db8a2a164215cc30b05d1073e22d83b282af0ee4581411f836e13242fe86408037047c0ab8091176206dc264813b06160ba419782950c1208a4361801b1a85055e1de811f0122132432085c30d0e02445d887b90e21047e08f844302ae024429883bd1dea214c6d781cf05f214544f489b50772337c39f86ff0dc61c4c75f8e0513c608343d782ef1c0639d20e7c9f5148218ac16d899082af024429883bd1dea36bc5568ab5153e28cc3158e2d0772145437f86e30e263afc7028a97041a1ebc1778aab026a3aa208fc443012213241de8759184614c40e785310276024477a89f50f6226d43158cdf057237ec39f873d0e8e0d2c38986db0cba047c26e87390ea617144d283b702ae37b208fc9b50f6204ec2648e0313e603ec244811f099e064438287cb02cd14c604883131b9e14c20e7c0910e36073c2e287390c6d1c6e17c8ab68c6f024477a868712ee18dc40583150c4a04ec0e785c50c8a138465287ab0e36055c3a4834b148e37ea2fec30b065e17f432347d789ba3b223e5c4c90c820fdc76147bd83623a2a0dac4dd036a373a3dcc30b1b9d1ebe26484dd02761d4c76c47598b861902221c75908851eb60db84c90a1d1e9e6908c468eb3024430cc4dd1b9e33c40dac4c90f4e14240da86188e471324320413b862e04ec17547058ea6187c0aa8ec28d7b0c542f0c5e10c8d110e0488ef509921af422181b71a3e0c2c197813b05d2099c114801b0c82170c2fe8d370df7138432544438d7a1c142218a010e0a1af479284438122132432085c31a7a1c8c1de89771ca604ec09a8ef50886380c3d687b9137a282407887590c62216c26786fa8f5b0d8c39183bd1de626d44f989e313d203c41a783b910a203ec5f74443888611c417c8aaa8887024426486410b860ef44bb813b026a1c8c77a8443099e1d643d5c2f90fb5110e17c8a33155603c4318844301f621ca382c6bd077a26bc1de89f5077a1c141de89770276024426486410b863bd43ac84e10c7a3b2c6d083151c3a143a3acc4c91c4219123a9c31505d209cc3254749812204ec30f85251dda1d242708ca50086055a3a4c6451d8617a470e46bd877a02443438ef50d7a1c463888d1e8dfb11c458b46bd81220ef43438ef512ee18dc35e86fd0fd20be43de46fd81223bd434383bd12ee18dc405831501ea189409d8daf0e363bb459f86fd14011c6e19e834702ad1bf6312852505f22b4437e8acc8d7b189404886bd0036007402780550a561c6c390c0010f5a0be43eb471b889e1f2a388c6370616202a382c2f90fc51bf62e381ce8d7b04ec77a80910a66187c26481550a1d18de09d8481003a0cf41a2853302af132430f83ff02ae021476184e10165187e22b844501650ef60488ef50992050c26d82eb1c6235c43a98641062a006c6cf8d33077a02ca298c0f11dd1126e2c88ecf0949123631284878a46121a229c62b05b50c96267864a85b7145431b4009801214c215cc0f110a1042e23c8e568123123408582b91a3e050c58d81350616024417487e703aa0b1c5228cdf0e7e1b8c3128bed08de3a9a15cc10b091a2762048c10b0122123459942ad88123582085c71102162c9c400880513ee0ab468f830b17da191c09d84ed0b8a1bbc0e78b28855b042c450423d8bb63b243078db10c19087e31d87470cba047a004c703001107862768644839f08f439286ff0e263a5c11c83b682171c443ca848d1dea042c68f830b17da04ec32382e909da1f9c2e289a504e61d6410684130036087c37781b302ba056c197864104f6)))) (q (q (ReplayFast.packedGroup 6 0x36e26a0c09d1a813d9601280291e0235641b44f6381ea03bc2434f61808636b2203c40709860f4c0f94f5f8baa1aba7aecd990c913d6e6e681291af638240884ef18746368a722c263040a030a6b9c09d063934a61078ef0994f039c6534d1d883e125263cce2b080531d60728148983300fc6944c1381ca05ec0a44c11819a2e5e01f808e96d337841c54b678aea2e5a5b2cb6516ce2da41028c1896cf08241018b6696cb304c5b28207182131660c68d4e98a338ac2a04bc18b6a08741274ba1887a17ca4f7c9ef0c811bb62dc8ce889eb1bb460b8c5909ea3142376c6ed1742081460f84f518e92e865b684f517411bb63768c6e977b175432345d98b760a6430a45d78bb2175a5dcc5190ae6391236ac3850da906e60dc850c8f9713bc3e54237846e2f045dc8233177931160c3814c98833cf41cc8b90885f148428d85828837037468244038b7e150a1f8c5c10805019606780730c0209b46b7806506220a9a1f6c0c51ae508de11b8c790476311211bc23f046e3102166c1f30b823474261840680cb09a4067805300e601941f885590c021c446e08247085e3b0405784eb0da20b342d5858507da106a3e1cf4f0f853d6604e81f89eaf12ac0a447118c021c426b9c25b1ae5363e20583931b1d3d5628d85429ea7155c6e984350bda160c1a185b10a853d4623384c708d53d3e2da82508d4b03743524f4d8ac218927a5c55f0c493d261d18da4885f09b45a780b3054e10bc76046a584da1a927a3ce7f045d19e629085a10acd030e06186789e8b10b41c744159bc20e22190c0171cd9084e20a821281ab013c06a80b284b305fc1b84069875601a20d2c259064205bc0d24f438ae63d062df852e9e7f02cc5a78dd90842184279ecf3d171a0e5c65b4f3d87260e545ca4f399a9235a479c4f3b8412315279cc5130a9d21e626288789e6f2ab454f8d4515552b162168ac50ac600a41c74f3589c23762615c2ef030a0ba20d6c1ad0a1925d60d68508908f25d44234bd597aa30ac60f497592ea067c0cc88b292eb25d40cb88bc908f211c420819b105d3cce1698a969e6303540344f2b8b6e14642ed8f2b0ac93cbe21e84fc9b6b01cc03b8db49e5b33fc30a47e187721f842504f2b814a008c2ed87390c1a116c1c34f29814602843bf831c9d4f14847534f2588ee12fa6acc5bd1ab114f62de853c9e33090413582ef030a02ca0a2c14504320ba20a2c02b028a0baa6d5c07700f236aa78ac21d05ae3c461278f0f819e023a363c4e50c891b060db850887b31b1c360437b817a0cd41ec837a9e0713b46ec4efb88be185230dc1b90a1d129e24d83b919de186c253449b8772126a77cc5670ada0e142c64ef58b6a14842d346e18c5e1b8275cc7731d713bb62f185a69dd7020c1284ee9831a13c2772c27b18ed3b662b68ed7857e191a767c4bf1be2125a2e7c7b1005512de36485cf096d3b2e2ab86449d8714843124ea984320bba753c5e30ac93a5601f809293cb16ec4f24e7d8b7e1c3273ac5bf0a7d2e6e2ed856f0b6e2e6c3064e5f8bc61912704c4ef0c91329621784271c0130f62f185668d2b11dc4ec467d83da329212ac2550cfa2dd212ac255040e08146224255987a082462f41e3818209540e6802f04660824145869503c51a4634882091c11395e3228db10c8d393631484d11a4d27be26084c902910f6e1ed823b13dd35162388d449aaf355c1774ac18a422b02719c5bd0a8938b62e98e0087830f041a4400588320012368c6d10bd909ce139822e9c43107c1c647cf96961922362ced70a0d0796019823f03ca0112359c7cf01651a4601786c4834b069434886b299b7336c5b94e1f97ce04745c0413981c204e270ace7f044d384673f8d2a9c1319a41454d678c6616325e8cb63023a2f42362c20900b5110606e8466873f0e7c2204673813602bc23344f79ace0ba20c5c18b022d09be362867283a316d4391418383a209bc0fc40e981d2060a069c0d30389018e08b81150136004c0314425884a0cfc1c7441b80ca150a207c41b081e13da68dc5b11a3537b6024804b0575375e2dd824a8973130426d84b89b9b04a46e1c0e3022936ce13b81fe9b3f062408b44bd81da00aa1a3c623097212f41a38f0e9b07109c1e54007800e18d2356c47b092510362b183b08193032420686ac98ef1c5c63b459197961642405c4e5101519be12b866e8447088c10a80909abf16e42e082a09a87122c73f4679808e19e20e9c1d303f91e4603b807304921e4219ac411066a0de2690c22b044e07542d24d1b8a36169a68cc5d50c1d33762ea85a699b704745ec4ccb86521922663c521186932ce5f38485192132c609b8d78815702ac05485b50b7617b2652c2ab056d324e3898c77876e08341254c698baa0a9262dc5bb0532183a62bc0fb17c130d62da8e10838f0f3c2dc8de5038d2b162b187e2958316bc56047bf898e1efa05dc5a11869011605d8044880b16cc202474389822b120a0c4c5028110062df8aec817302dc05c43ff83121d0a0f9c4010c7e0ffa001c05b000607ca626c297052202ca597c4c1165d30fe0218d2301ed308e70a864497cb17ac3234bdd850e2a86550863497af08341244bbb9bea192a5cdcec90bb6353c2b78db10c1d2e5e11e8d4e86cb010c1b24b7f87ae30ca5adc17f04f2141c06d86a496b306f45a54b4f8bbe) (q (ReplayFast.packedGroup 6 0x2a4000811b0132015402783a700a206dc281850107660ebc1a5853b1f3e207c40b8cdf19da0a7a028c05300a2013c5b28e1f1f4e336a1d3c00100a2013c19683270f920e9c5af82b317110dc6000805300a2013c2e840a980021b040548e650002014c028804f06e2174607d8b5f074e2f7a1b8c81d06e2337c3a2865b0866389c2f943718236000400c800f0d8603da14fcec51786206c2da87b483df0b1c00041cf899a1902054c0ab01521df2055c2d1000102a600c800f023603da000c79f0f0e02a4053804f01562dcc7d38001170102ae055879f0f0e02a4053820703de00063358000815702ac3cf87870152029c02987c918760dc47d38c5c80030a7c00081cf01521ff434f857d1f5e38f214fc7db015620040cf80a70f0e02640e2879f009e1742000c0ab0f3e1e1c00080a70132013c14f81c50fe617465b587c90737081460a429f8f0e00640078721053e1ff41b380f6853f1e7c3c3804f053e1c8405580010fb6029c04c8b81050e1fdc1b381bf0f02065c5b5429f83de1e7c0298fa7040e30ea0f7c79f00a6310c1028c5c839f1e7c054809900a6013c0e7829f04a9073e054878707361e7c0538371039e014c0278c1716da081460f41cf8fb602ac0cf8801032e07bc2dd8723039e1ffa1cdc1ef0b7602ac3cf80010fb6014c027839b1aaa185467f8657032e1c8c3c0439b81561e7c3c387db014e0264029804f100207140cf865683df014c027879f01520264153825481571e7c054809900a6013c0f7839b04aa1e1c3ed87c70fb61e7c3c387670fea16043bd82870af21ddc054809903de0e6c7d5877500a6013c05585b50ef2171c2e88c61040a2e1a0f7c7870fb607bc3e3c2f90ebd07be3fa87871f561d9c3ed8fad0ede1f1c40081ef09a219043b884c505f61d6a3e3c7870ece3eac3fa8fad0ede1e7c3ed805500a601446a68d3d0f8e1ff43bd82870fce0b2c40c47c78f0e1d9c3fa879f1a7a1ff43e387870ece3eac3208cfd1f5f131c00e4fad9cca133c0f78cfd19d600723fac78705b21fd43b182f30fb53eae3ed87870ece2b1c16c87f505e61d8a7d4c40b06f1073e02a804f039d3e9e029804f0412080c5bc4fa58c4e171c73147878fb603c43c34fa3811617041284fa180aa013c1d9857d003911b623684f88f0f0bec3c347c780a6013c3e34f9f89ba39927cec05500a63e6e290807e9ee308245bc475383661d4a746c1431c75390623f822505dd363e17a82f711ad23664d882fd11b11c2637287090be935ae6b584929a930c6c7044bf79ee22d2c3234303860619f47468d4897673b1472082da8f871f0c12443d9997a33241c98cd286ab0bec464433187ba00d41c983311b1e0f641aa407180d601c45d94a5f8c4a12be257842713b1031e47d82f714bd02f605e80c7176926be78f8b768fc726bc3f1864697df189423fc47f08fa00aa5d4c5590c8d2e9e5d38bef17520f745fb4c8180de01c46404f99978e02c43694f97899e1b7a5ccc5170b8e1f825adc64916b614225c2cdd5075d19b61fc866c8833047420c45f1970a17c45cc4d518b6a14a410d85a68e3b01dc38e44198182011c12d84191aa102de05b80049f2b026c057846a934b269468545cf809e00ec2e74f9388ee12427c8c2fd13891b4e06e846a866b0eec36983349f1f16fc2be854508023ab27c5cca509e13d6e26d86489eaf086c0eb4f3d8d2e0d742c54d6b866e0af41c4428d887a17e2022c0451ad60a3279cc57704793cae26787409dff178c7004ee18ae61c324d2c9a50cfd2fae2008efe82eb05d40b98bea80d3035c0344ed58c4e3ce25aac2a70491051e69c8146925719240c28f5c8f832d543e0892a9d7f175436342bd89da0af2347c5e30d1d0256314847109a2025225bc521096d38be6e58f8a9c5b038c7ad4dd18ade3caa450c1811ba1104601288a0803714b400d423d847a353a1ddc4110775375e22e81b89a6317046a34c3d8a4230f266ec2991bad304e2d78cdc9823057c608415582aa304a564c5af1c59277e2dd89de8eb316ec564405f80be1d621ffc5b71a610f9e1f383fe9143004c450423d9dc208f2109c30f1da9013620c804c8097012c1094977898625da6b8c4eb1ae138a6263850e9a972de45b98b5d0e6e2e0243cc18701ca05747ab482b9e7a21e4656474188da352a379ce2f0de21bcc37f87411c523afa191c32310553e3632d8ba09f1733e40484f8983da153a10fc0fb043d3e1e07d8bfa9df718bc33e4d9b853a16dc2be8efa9af313a46ec49a7870a0eba0a9cd7902a6269a661c3b51b360eca3eac1f503ad0b3e15587d48233044c16781188d8313243604c418a261b8243ccc4119851d5626d86448d8b1b142338506897b03cc25e44e789ce21e225bc5e31c0216b42da8754880b1484292822e878b0f1425b847f01ee010c01f84049f0b03640e24f838926038c3434f8183da3dfe07d82ba9efb08940eb4f7b8af63de62db853e9eef09d43234f758b8a1b1a7aac5b11ea938de155873086a7139423b8e3684df1c9c37c86e080fb00d41a9826f00f936a66c88da89ee704745ae46218a2618b43104f71969638245a74f6f8ab236ca475c4e1119717a432248c991d6232c17988c891d70be417a88ea9edb0bf417b89d097df2e9c5f74b71805a00cc01a8b709ed737841c34f69802a009407b4f6784ea) (ReplayFast.packedGroup 6 0x31323b5c00116951da60008b588ecf00045a7476380022baa3afc00110e90ce600083388eb7000455f430780020c1a30fc0010c3d1d2600087488eaf00044b947378002356227fc00109fd1cce0008eac8e5f000475e472d800239a2390c0010f45040e00081028e33000470e4715800235fa385c0011b011c160008d3681670004059469d80023392015c001005518660008ce089731c2c37044618e261c2a0dcc00103710ef61898dce803713241b38e43003506e626e8dcf0e720c5c5a78461037107be0008f0309ba373c35e8317077a06e47344119952e04640e88ae5001a03c456e8e2f15aa21f40cf897d087a0a1c2fc872d0dee3cba08cc119152e074617d88fc82332a5c38280f1001a2b7c34e84c909721fc408c84db03dd04660e88ae30e0221f456a861915b22b6c77983b901de04641658a3701f62fe2382c001001a132456f84b915aa04ec3208ae7152e2b943f882f913c603d42da8ae301de25f41438fa515c223ac24385330166189470e808308de059c09a814315b61eec6734703850e0a32380c3171cd6192232bc0010cad1bbe2938f1e8c3b03d455385b5043a38ec746813f0a2218742d546c58a2230d225dc73909ba378c21186c4889b000422644b99a12372c00d43cd99c60f3424b80270221014626d84b90e0a12ea006c05114c2003437782f711f91bbe26282f50c8216ec4f146e99a1e15b236cc4c51c850b061608d9e80a31ba416980508d9b000405786731da10f8628a8e3680a30f843748ae515aa2b9c3668add058e28dc31580508d9b11b400646bf800223ac3e7405180a218d235cc5b91a8d1abe0008e9f053216e42ea861108b2111c5a58bbc8a9708bc13982710c8d126e2908b06882f16cc776400d801a0f8653082f505ee278c67c88fc86f3138436142e18b82022c12742018cb63b942fa400d84020032158c0011e6a381c631413784e2348424f8e10801f37141588c12801b2b540078a610dd22b7c00685db1d92353c357830f026e2b6c0008ec9099e176c3578ae30fe22b9c51b83b90a2a0aac3158ddb08e22b647818bf705ea278c6ff80d113c904de2d7852115923294680872f0795003656d8adf0d722b9c5708627001a0bd439089e2801b0004571851507721fac3f887ef063e17142ef870105b60f3c1a683510e2a1c6435f86f90db2392c2a5854d03960b84238847515b200345fb86cd01360a741bc8fa9082e0f8424d813711fa1cdc3778643192d0b8617087e08d7300043c786b908e22b647818bf7053a162414f46b99ebe28dc1558ae715c2144c52385d50d721c0c725858912fa316c0ee89e28e5f00a46fb47218b12316a380c3b917651ba653082f3152d19c600085af0baa183414f878f0c8a36c45de466b8a422b2430ec49f0c490b8638084cf05563b0451b400f801e08061708a60820f3c4c56e400f95aa003c5308adb15c62b7c57382f3152e145417b88fd058e28dc155862b020e11c456c866b0b8a080430e466b95ca2b6c57183b90c8a1ce4790846315ba10f42c68ccc8c3b0ee45728591093610cc78984cf0d862b72100ca97058e28dc1dc82e31c0a386c38a41078a2a0ee435c872f0e2e1ba470282e319cd01ee2e28738801f003c53082f70cd6057447e400f8402188c083849f00f6397c2f18eff096e20943c5800f0b6a34ac6f08d430856209a03dc07b020d16860128756820f041c2c685839d4e30f468084b6893f27642578dc884033b0c10042e185e63cca100c07b1d86041e56a85830c3a298456f8ae105e62a5c0838d0115c22b9417b88fd0992118c56e843d181a331417182df190e32a42d0830d19aa08042a48c6e820f2b9c56d85130c4e2b9417b88fd0992118c56e843d199a303424f82e1020d19ae17a86410b6a278a30ecea10c39195e26e8b5b0e71166e2cd86408c3b298417a89e288db130423645d18b1614fa2d6c6250a2300046c8446d8002136c5d78b5b0ea90e9e2728f9286e311dc72d432b8bc6331a0f7c0f503dd0c162f386468563149c6c1429f8b5e346204cc4c1013109662d98d4684233c5c5d0405d806202fc02e40e78432132c04580e706760d146f740e78002039c01541ef80021ccc71a821908fd01ee2c3863c806700cc11d81cd00f619c410841eb8656096205bc00101ea214a055c0d9100d02a606e8d6e801f14842da8aa50b59000600082d3001d029e13280b6801f003c3cf409989b6142202ac3b91815003e00787ec80a31d1c37b87450cb6007636f85f71741006607d8ba6801f007400c800f015603da00ec811000201440c8801d0652200432484cf08d90146078876b03de1f141d38050809f0aac0f58305056d0076027845b003a131c7d0401d809e116c376878d0039013e00082c70f8a0004168804e80a70a04550404f809e02a47cf877b0efa1dbc66f862b0e7e1d1439e865b0d6a0a7c26d877108e2029c2e280530eee191c000830106160262029c00100aa014c2b686470a220c2c71b8762814f337c39e86b50e8a1c3c39f86e30c563e7c3b780a71f3a1de46a28e630ed20a042638d090ebd029e15880a700a600643bb88190dca1b843bc861d0a260adc3ba83010b6219044f784c905d6300c3ad81370ec50a7e3bd86450b8a00043248329189e1432054c001099e1b04055875b0c920c2c17b8762813319f43b1404f86e2))) (q (q (ReplayFast.packedGroup 6 0x2e21e2c4c3078910b62168f528f8b383c7a1477d80e61df200ac0150f891f1e2da8f148d230304348400584ca0012337c2070cdd0bb675987c6828b0bb40a248cd919a0bdc7c848cd91da0bd4466486790ce0bf417a88f090cf273417b88d2906720cc4e982f514b520ce17c82f3138920c641982fb05e620c2419c83305ee219a643cc6318f3274c17e88f698c70be417d88cc98c329e41798ab698b723fc17d8a9e834b328c64681a51859316619e836b80860daa628ce8908ee1232396c4711c6d0c5e18b83150e592c4e58980fb1135313e3998f06989b251417a892c96972d2c45882fd125d30f64c88d2d131d30d60db84c901ca059a609c91105f62ada4e7c90b05f62ac242bc85705ea21aa464c091119123564e788f305ea23524e7c2f705fa273a1e0c52306fe0d5c23e83c089cf026c2734c0d8daa35dc78547b583621324745461989b623ac32285eb0f690d0601483410c310a0e49b828312dd253e315894e980713746e783290a192fde3b9862497df06f45f280b297d724dc17c896e974f11245d38bb297772eec1974bc3889211743b586bf09c62f9434e4bb39b9e386439c4ba788ba0e146e784dd0e72365424a4b9b870a100428c8f090da906260c4864894ff13bc322408181020942527c3b3076a0dfc1b549db81da1f824e4cf37156923e6382861291932724464418f831e13947ae48ef862e382208fc643023d23463138a4e919f233c4ed88f8916722cc46882f7139522ce17e82f511dd15ae2b588b305f222b253eca6514fa351453f4141831e11dc0a08e48970f009c23c868696ff1eec7c14b77831a062424a410982123612184c0ad04520c241744b67870613c2084c10909192076155881c949f18a43158a4e96b70c2c68f8bed1d72191a4edc2fd13b52d6607a8dde827b201c09e84db1eb92d3e2de8d468ad70bf417d8930873f18341cf856a96970bdc17a88ac93930bcc17c89c8968338fc7554b079e8a3754322453d86b614f2575c24f0496033c5cb4ae38bca0f2a0fdce8303f527661898e591d062762570c7b101ed2b7e270817a95b7177c3064ad9857e075a13bc6d10c8e09dc16245e186321782285c4dd0a1526b64d6894284d316fc12841fb83f609a41254a5d813a02c42344637885a18da4d2c10d0589111e28e89a48827116422380b285e3396420982f0938334d43d8480186362002467c2f905f6233a464c9db05ea29721aac8c906aa0bdc17e89c089cf06a4262813d1d75063e23b84e6821f043c0c74abf8b5e174c306444b8896117c0594aa5802a00fc3ac4a61802e39c251bc1a3001915863118561092d183e31f860e93df107c7b5444d8d3a1134059481981ca052a178c31319e20b1427180e902260bc401286aa8c37206434e861a93b325d417549af9cce0c4c4bac0e9058925ce18987e4919711fc246487d88f2123243ac0e501ed214e5ce8acf1e7635d464f4107820e2b52362c0f51c7604fc362445588aa38a2414ce4708ee20a2428c3c90b4920a65098490904f060c2b346e98dd2380240fc4d11a7504de2ea85af026e2ef2007c5d5177a19140c6831d04e2003a40ec20f1051206e2158f6a9033138c4ba47839d9231647c54137826e003a33ec5130c5e19f2368c6d10c8d19f633e87830dc1186e30d80b28c9b178c326417d82fa045a0dfc09f015e06fa276c4ed01650cd62428334902f205c08e8b8d172a0f5c5c94817985a2dfc618481197f62fcc1eb8bf8861b0c34794876a8d9b138c366480794220534400c4e30c911ffe27688ca8b33202c2cc86c68ffb2844704814c8fef38fc50881668c3f187c08c47f59c3e30923f8c31917c91fae6798d530c991d9e4288d648d9b17b4326461d819e0a9a0d7c0a1015a02bc0c2817f0d9a1ed41fb8eaa82f71fac322401b815e17b2006c01b05a6003208fc4e30c3a2d043b3400d801a006c0bd811f001a006c0d7817b80360b4400d800d02f62fb426787b915ba2b9c43e87410c7623f43a38e2f0dee1fc20bdc01b05a205ec56c47f195ba2b9400d800d15aa3bbc36f417b90fa003400d830b0b1a0b1c1758a3701f6284c5ff411f823e0c2c6a782b905d60b442c487f5015a39ac0bd8d891c261fc23fac30b05d60ae417687f5053a1c143b38c7509d2192a3fac32f053e070406d809d0bb21fc67b482288c3b0a7430e41af83a2047c18582eb18ea06bc271832f0a1a180c325411f8616047c37d8299177a02423c3cf030f0d1bee18582ed065e39dc0d487670c8d187638287670df5164e185859317d911360de850e83a3136c5f641198992113200dca970036046400687f515ba074456a87010d7a1fc4078887d033e0be44f185bb0c3a2e945718adb0772336456c8f030fdf1fbc05947f59c5e074200dc00d02322b7c54b801b03a11fce04382508fdf040c77540018002390238ec0010e391fb60008bee88ff000423f47eb80022d6a3f3c001135d1f860008f8e8fb700045f544bd800212f23e7c0011b511f260008c508f8f000463c47c580023d923ddc001194d1ed60008ed0890f000424347a380023d8a3cfc00116cd1236000848c8baf00042eb478780022fda352c0010d491e060008f3e8efb000478c4145800205123bdc0011c551de60008b7689ef000427b477780021f3a3bac00117351dc60008e568d670004359476f8002) (ReplayFast.packedGroup 6 0x162a0fdc73909ba17142fa85f304f610cc1348c110a19023e03d8eb301fa001c0048ced13e206e46e7873b0eb22a9404d808e825713745d38bb30a1a04ac1c041098e8637a426c8ce30f26125203dc009000e18ac31a81090e7e1c4c5588ccd00f60b6a084cde909b211dc671848e81fb33b400387b50011035617d88b90c5637ec1a5813101aa0ebc6bf843317ba304a06ac36f070a3604486405d843214ac3bc40098012017463182e500bb002466f87450d9e18ac6768abb00ba0bec4848c5b05f6035460985bf1a4a27c40fd80fd0b7e03cc58180ed117223f4176843906962a7202ecabb000e0024676839d0cc60bec66f873f0dfe042402e832282130bec1fe405d88ee03cc5538453117e042466f87450e1e017448f445381e62a9c3158dfb069622e40768131091a35fc486836f1b010ff648582b5856a23f2004c009157631e21a8c77b1e3d002667680090c5618d43a2865b000e18cc1a88a9f07fa32ec73e87c501e6377a1fecd2513e207f469285bf155e25bc5598a9701e607b421c8b0302620dd45bc43518c5618d43a2870f01fa2e6c10042619b6a1fba004c00908a6232446740099576001c67680091561017628b8f750dc100264b78131025218ac6fd834b0c6a1d1c37b873f0dfe2abc62d8d35001235fc24a8f97156d00261b783851b022aca003c00715760ff2003cabb0012001c130805d04ba16fc31586350e8a1c3c52d82fb18b622e441086e50876243477088fc80bb001c1308abb19da03f402e4261801233ac118800715760024236862b0c6a1cfc38982fb05e6316c48589050f0a241c28a8dfb1cde11c41dc8731069a0d4415781b0801333b40038261157600241c983fd98c6001a1c9c663012b3acc07980ed05da0d6c0158d311ab100266318663072603cc55380ed0262170431586350e8a1c3c17d89cf1826242445c8dfb00121b9404a834b0866243426183fd12ee121c01582191aad0e4e098862b05f6273c6fd8651098602561a58909120a241c04a8e4d06de0e4c21983af00190fb628c87ec84c333b400382611576318c75980ed07da0e7617d8c5b121222e41ce8a5a87db1f8402ecd2500b90e7621e882084c3098464382e5812220ca130cabb0cc62aec4e78ced01e62aec31580070c6a1cfc37f8dfb06960bec0768131056a003413082e48647133432842e585f623fc48480d514b50ad62fe88fe84c316ec5538d7f1e7209840148219071e093c04f8b9684c32a9c6f0802a8363383416d8e0504c21a9a08dc1b108a903fe04e86aa80bb18ac31a87450e1e0bec48688b900ba2414486837311f9035621e800986462a82003cabb000e002406a8ced18f203fc3158635023616fc28c854301e609746ef411b8e8a1c3c08d8abd0aba25c2100cab715661b944b740d599da001c00480d511e218ac31a8aab02371d14387862b023503562db845b0afa03f46aa82e514461c6c50d80d511e2330a02ec5171f11002655884530c5618d439f8007001233ac69b400999da18ac003812f08da1efc31a873f0e261b8c66689c90bee0b6a003cabb18f22aac0048abb0c56017467682010c6a1d1436780f301da0bb454b8aaf18260d2c21f86b7000e2a841ce896f1b9a12141048bd884030024315805d0c6a1d143878d2502372a5c559854f12dd002655d8c790c56017431a873f155618cc67682b5001a2adc69b85c10b1a2ac411886350e8a046c28a800904022abc2e5843f154204c43488b9c856b2aec02e862b11ee18d439f8d370c6a1d1c37b873f0dc62abc0a98aad0986194202ec05d157633b407fc62b0c6a1d143878c7901e603b43ed40fd9d66276a02ecabb19da017455588f7156e2ac431586350e8e1bdc39e86b50e8a196c387873f0e261b8c28a8e0d1bf639bc1a58037155e1f7c3ec8c790cc6054c0798aad01da25bc37281d91566121c3f6862500520864237814518561aec1778d570e620c0418a81e9095a0abc15a80ff01fa2a7c2e0875707f903f621e8ba11e5e0d3455085c90caa0fb202ecabb19da2aac47b8ab10c5618d43a386f70e7e1c4c37186ff02363b1474b8e0d06962abc63c81530b762ab44b7812f1b9a04c40ec805d08a2130c1da83fd075e15dc212405d8fb20d2c1c88a9f069a35fc1b78d81156615dc61b8bff173a03f402e4d8183da3b526bfc5bb075e0ec46bbc60b183209426acc2191a870bbc6158c7488a7274c229896e9a7716f42978e328fb716fc3ef877b0fc21f6c55b896f0ae61b945594d3795621bfc69aca9f0bfa2a5a55dc0f119d915763728aba892f157424b493981f624e2505c27d1415275614089d481573e8c05582e0973715cc5cd4cc1849e33041284d2195f210f45914d1994c610f45384ced8c660b622a7c51703da0dcc2a74ce585563e02670c2f3107d3366265878c99ab0bec48549c1938203da666ca9f07722ab265dcaaf156e2acc65d8a96998f132432b4cc58cae02945d94ca98b8e2e82276c4ef09d9329e75985bf0e6d329607d875e992f16dc3c680f509962c0a52dc2fb12211d7e6e68bfe8e6f03d43af4619975e1862223c519088d1b1655386c4861b0c2c18643038c4e0c0a00ac021002914f629e87368dab15cc36a433b86763432478cdd10ee9228606d88a08823009c208453d8a3a14f2038c06d00e113de18384f691a700bc72240b9805a)) (q (ReplayFast.packedGroup 6 0x79e0f3876116e6081c62141e798ba3dc461d41cd81be20aa0dcc04103271804193864681bf14e4037404b805a0b4c0208589001a012c197819306c616e4320861107f2177406f830c832701044158f6b08563762025c2d30b12012c0204159808629841b4402d8082182c197830b02b20b1c1688f690082182c1978e5d058236842ff860508660334116804d0a8600b428e81e70eca2a8c49989e706ea114a026c3ef187d00b66928e211b42182c2ff8605058e0c7c2a181b90a3a079c3b28aa3009a182c016884d03da20f20acc2c705a23da4020860b065e397416082d31b42033418f85890a8e064c2e58e31002e29843b282e7154605644f1419385a2005c16982c7001a03341688f69045a16242a380410c160cbc72e82c11b420c7c530876502b2010c1b441598c162a8c0f385ff005a06e4026c93700b22d9402681931a9503361688f69008233742dd89e50bfa03341948651039a37fc13982eb01ca05620e6c3c719fe07322fec04105a23da44ef830b1c2517e6082800c8be31e341e38cff07de185a2aece6d1ce60cdc7074501801a11961b1882a809b01645028b8116fa2e7c0268b90886f18141e343e3905600321e3ccff0e950d2e280864a839b0fd430b404b864e353a016c5ef0bfe36846d281cd037200b45b58b8116be2df45cf8b9302da012a147c83505fa213a12fc3c7097d087e031800c84030f8c232405b84022de2018c3ef06c500b66fe825700b600b4018420198ca0e6463641e79b4207361f18d02837315745bc405b8182081c147866900b50106020816f85a23b1a020c041063e0b441638f6902de2e740dc8853109225544d0875f023a087a0b7c04102de243c17e89fc82df0b4c2c6858b0a32100c05fc2d100df010c570404185a23b1c0204063997a2e7408283991c42334a020c06305a208045ce831f069614b47b485f1058e315402085cb00de08b464481e3193e0cb46ba8c37159e210c08e875e808339f42df875d1c160102037cb9d18aa00bc1638047063e172c1168c8900de078c0e68c9f064e0cb46ba8cab186e2b3c0b7825f017e079c4d686930d0210dc33a45f7866e068a2f8c2d106963da410082c70a8a3c1c2df81fd1c162b3c5a5434b80c60b44100800d058e17dc1a5863b0e7e1bfc76285f08bef2e7465e81050732334c00bce211b4a148c00b8ae08be337344eb8bfe8b1f0e646d28cd28403018c6b3820116b62fb468f85bf10f21902100c0630c660b442c7858b1ace097428c8f690be230fc2c588eb07fa14bc31f817b09c608041fe817b11d60b1c287839308ce0cbc04e864303f23dac2b645f1880616fc02086408b9738c402188748b1f018c6b386330b16163c5ad88cc8b1f14641688f69080616fc320804117da347c38084ab0b250106586804107f2377a2aecc65072a319a0e0c09d015a07022a7c18318e50a2e55387ec8007030412b828b0d62199434d8002895b0e1c41544858aae20aa22acde11a223daa229cb7d173e163c5c9438d871a20aa018c03117890ff616383d7954e1dfa1cec9a306e626aa1c9c0dd1bcd006642589a312ae00644c6436f8be22e8a191cf6b0856141a031c2d105a6018c5734123962e03ec526406382460b4c163836f11d611b4191858d04ba0f3c44f8b17133a29345808b2100b203ec1dc8bf900c62e4a1b7c58b0647227c58b8ca51499048e1698ae705a62cfc1638913113e2cac0cc889f16562c5c526899d087e048a172c2f712d106060c08648856b083c500426f92460bdc545425b81b611a2126c3810ed108061948bee83f709b42f641ef949226640f68b3483732ad41698b3c831f345c5f8417184de2e82095cfa305c2099c7a3411b87ae0f745e440fd8f2a063a003cabb000e28cc17d88dc801301cc74c40078012001c55d82fb121d023e09483a680f716ec79c405d887a2e8479786df0bf2103c12d81710d19002655a800780f601746318ced000e002402e883309961ef4048405d801233b402e8abb0725017655d80090b82001c02e807b19da33a431586350e8a1c3c17d8c1319aa242445c8dfb050e1b941a58aa1121a10cc21f8131134e003202ec08f0012017466c8662811f002403d805d011e3364631408f99da002402e8cd90129017603d800919da017407e808f06a903f6631811b0121017602e800919f2198a02ecced000e00240798aa70b723c0c32888ef01fa36b4081835707f23ce402e824c80f72aec03d8c78811f36bc004407b99da0024078839319da001c078807b0fbe18ac31a87450cc61c3c079820101da042c047407b99da001c00480f10c5618d403d873e81fb34c478188ef0d7a0a140598413010e07ca03dc7130fbe2ac428a807b0cc5023e246802b08ee356203dcf0311de1af42dc81030f02104c30880870b8a3c341264009800e33b4004807b0f6a318c04740d58ae63032047cced000e002403d87b518f101ee0038ced001201ec06a80f1011e18ac31a82f30e8a196c31982fb021207ec09582e511e5035603d800719da03f406a408f800e33b4047800881ab18ac31a873f0dfe0bec48580d5056904ae7598b9b0255023e26e81b9014206b422d808e837313740f78f5c811f3cd43eb8dcf09ba06e46cc841516ed01ee00380090c5601ec04786350e8a196c0fd8ab685cb3acc2df80f3160603b46ac87bb091a) (ReplayFast.packedGroup 6 0x1ae4d4843b1311011e0d082d11a2e1cd460882c7024e070419482d3063e3da461f837703ce011c1348f5504520332023c1e71d022e345e287a7196e328c5f98c8d18ca011c035826302ee0acc0648949129625444ab86f312a506861978d7b05a20b1c00a831f1ed230fc1bb81e7034200fc0498231035e3a042238402835f2fcc5c68c65191a06bc61641a185a2079c61f8d7b002a0c7c0d0820f1d02111c2a0420f97e62e346328c8d185a1e9c0d7cc4704ae047434841a185a60b440f38c3f1ed235ec00a831f0006111c7aa84030c4a11dc1848d2b0199000e0f385891d02151c5f98b8d18ca323461687a7023a000a0c9cb9d17fe30dc5e68c0f023a068200ac015002e03c476340c1831a06ba00ac2d3002e03c40c980c1002a0b1c10f8853173a37341448c37065a057c7d1820e843f005c5ac81928183005c060858d0ea2087a1edcb9503c632121ebcbad1ee62ed210fc017018216340c9853b0c821314691858b07fa03d419d84fe8327005c10f819307fa15041cfc51f073d064e00b80f1058e005c10f8751043e0f5c21783db0eba005c3d680c1086e37342298ae91472064c7c3445392fa2b9456e8ad51e36278a1edc0c107b510de43d88891116220c4218f1b109d10be10f80c10b16146400b83d70f5a20ac2ad804107b61d7404880ef01ea0fbe7b58455016208ac0eb43db8c7e14ba1ebc21f002e03041eb81b709921b04210825d0eba0e4c23380d1186a059c2368edb100d0f5e00b80c108c6132c6c9821f802e030407883d70996342467b821f036e2ec436087ad058e10840c583f708ae16340b38b9d186e061c144820f1ade2b3a10fc21f040203047ca83d7002e03c467b83f7043e132c68482c7001a045c082841f0da6083a1ebc01701820f5c36087ad0842119c2c680dd173a32f464f8f3b1d010f5e06084630402087e060858c83272bc456b843d15dd03060c9878d018236dc1b141938182005c31f84c509963c041b18193053233744f986fb042631a41174193802e03042658363192e005c06082c707ae064c10f42658c02191a10fc63f098a132c78083630eea14e40fe89f30df6079c43b893702ca2a8a060c0c1043e1e341638641001a04142dc89ef197a3a041328613064e2b3c6a786a884cb2b1456740c1843e17bc18f82d30f1a19046d086070bf616e402dc00d105616242a3855b03ce016c7408c47171a32fc64686a104ca03043a7421f802e087c1e3c4cb0c7e27c42a183fd073f147405b421f873e18fc1fe821e873f0b4c2c483fd002e03c426280ef0f460e7c006882b1bc205e21cfc16513ca05842c484c90996131431f85ff0c160cbc3c180911e3a00346a98aa3126e079c2ad820886ef012c0e081f8843f08f410f43758ba6209c5604155865e055417543099c620c2463a436d902e204219bc3371ede191a19bc1d70e3a15b2107cbcd193e31545ce8bff047e3cec1074331997a04142c78b9c86431dac5dd4209954608245c68b7d08a62e4c5ae83db16e508266fe8059041214c442d42c1929603ec4c3428f96c20acc5bd420182fa00320e6c589043d068e0c18f6f1a3505f665e8b9d0732334a0b4c549173d005e0b7801680632c2459f4017802e05f40e6829f02fa0b440e683fd1ed2005c34b82c70b5e0a746ba83270062183455f8e730bae068c0b48b9d10a631546648cd318e632ac4bf879913020ddc4694031806200320e6c01702fa0a3c10082d303990a3e0be80170baa0b4400b817d1ed2080419782d31c8616bc308828f0eca27941858d2a84030b4400b817d1ed20b4c72182990c020c9c1478a9505d621e46c441cd8baa390c2d7861101b633fc0e68201054a162214acd4f0b110a3e5608d1b0b1107362d785d315920804308417d863e0b1c1688f69039a2e744298c55051e30dc194832d1956327c0f18c89030631cc4a682b302fa2ffa147c2d1039a2e747b482c710a60a266e1820797fe047442241cd85a20b4c00b858d085e06e60378f54809b2e345ca8b9106622d72020cd0f0aae0a92016c5a70b5201e4288401785a23b1c02682d1005a010410380170b6e0db42f88544802f00b402082d1058e3da40dc820704aa07340068041002e0d8c2dc8edc802f00b41688016841f24b449c883c840f0cb402641b983fa39746a7404d85a200b47b482c70082012c026808d1c6206e4072832f04aa03dc173803f019b2a8c49b408d8bb227943b28650809b010416382d11ed2012c01689df019a2b3c046804d039b18542dc83631d0232f2026c2d1008200b47b489df019a07341b1804d1b6d07361688041005a3da44ef80cd002e0032046c02d05a2010414e808c819b0b4416380410b6e34942a28f790f1a110c28e83651b9a0fbc0d1828f186e2e7408e8bfe811b00345678031034602341b18337088616e4736839e811b068c6878cbd1d0216e40f9860d06420232018c6090062005e00b8104805b0b447b480cd005a0734718828902aa08a40e881c0839b00b406682d11ed20b1c020822d065a07340f389370d962a8a0e6c1fd03f2156c2b780ad0382003421b86ed08c900b606682d11ed201040168edb03730a54193822905d1012e6ba8e5d065d00b601682d1019a3da41638041045a012c2db8d2503fa06e41978611058215740e681e712922564421898312fe24cc10780fb17c5))))) (q (q (q (ReplayFast.packedGroup 6 0x309461c8c1d185e30b43ce83950009078e0be81e2852b02b41148c2a851329ec1798ab884cb2b4417d8928847f0f5c411823f0fe900be5b88bb7005e2d72131cc2d18660e645b540318062063c65b425f9ce63884306423d88ba143a02dc05b0a1108b604d814c843f0bac174815d0b35083e59e82b514f508260788074840f093c0b2864083c70bec46b41ad9cd606b20f0c43b197106ce1e4834883532cac59f843d1601064e788824a831f2ccc1a78b00830b2a2c17a8a1e82fb0bf417c88fa82df284c6b682ea82971dac34e837882132cec0ed8b30820f13a412f40eb927a0eba066c5e503c1032627286c708fe3c942ce8624806b00d41bd400382de000a060c24904a216d47a340bd9bc2124a05cc34f15ed024e434819911d9011e45782f7128900ce6c78f6d11e9009e2318e8100d632da00ac463146d000e01983fd002a000c2658db7004e33a467580471dc606dc265850f0a12037410384df09b213dc61a8092808f000c01984cb1b6e009c67483fd002a1ca40608046812705347554047836e132c287850907ee115c22284d9186a3aac183814c804f000c0198751000600cc2658db705a616340138cf9001a3b8c369817d01ea17dc1b440279ec20b4c0018033099636dc2c682c7063e327c2c68b9d029e31540f1800d191205f40828183083e31cc23580b9010a2f32001c01507fa00cc0138047002a0b4c1fe80330006009c0c280bd07261eb404940bd9e82329a049c015058e0b4c16883fd0066000c1968027030a03bc07a82ed0f921dec7aa858b0a5e024454d80bd021218fc15481d702ce156c50980eb0929009e0198003004e0cb4264850f0a120374304805b8842119a013c00305a60054107858d0191000e013800300660ff400a80479a4603d41a88364804f00cc001804707fa0b4416982c7002a03bc07a87c90ef60bb47aa85430b1618fc084887d00b61eb40198729036e03bc00a80f505a6162c62887b9004d016e02d81a9065206cc6ae8093086a191a049c58b066e125202dc09108c6162c18f832f1aa635ec0eb855b105610dc3fa8823020e0f6a023c3c70f19000e1b18002804f03bc07a87f68007000c04982d30b1a17bc0018589063e0f8c2ab805a8007005401983fd198e00cc1fe82d3058e00540018e77065e368c3f48c09092a35740128013011a00342c481048007118c30b8329004e000c0238da301a2279400a803305a20ff4163831f01de3594066809110161ff46f08eab047a19ea066c0f501de390c3e7815d0306064a023c5f900070ca4013846305a636842c485ff0c0a011c2ad8ef101a20b4c1688617058e0c7c6b28002808f118c564803305a20c7c3b282510122354c006818f04123a02013c46300660b441638015083a009c023833f0712338c56085a306e9011e00a82c705a200cc23185f9004f107434a8da1098a0f2c68080270d0d00ce16882c7002a00cc0a580470b7a0332023c04705a20562107c3fd0309011e0a580331c66011a103c3f71b7d011e0198201008e00cc2fc841f064e005410386091b9e1b4a0c9cacf0325081e20f804701ba0ff400a87871ea106be08e8be08297052c1688c3e819b14fc38680cc829700cc00a82c705a2052c2a08f070199061614e878682970d8c01982010066011c193801501ba17e46e78da2817b18942a98686806706bc023832707fa0b4416980151ed200cc1328184806706bc168801505a60ff40238c3f1eaa0b1c1968f6900960c9c103858b0a5e1f1428c810902ee18fc1c98edf0f6200fc23b850f05d2052c019864704da3704216809b1056359421b81a1169500ce5b18b89172a2d745be8b7316d602f40a88032840f349430380cd0a8506be023832705a616246a7858c8343208c10287a482ef344c7c141558e72108c5d941098a320232064c46301270d8c100408d96de21f40154047808e023412e8047002a032400a808d01260b441978d7b088e30fc2a0409385a2011c00a82c7011a024c169858b0a3230fc2a1863f0975024e69285b7019a30fc2a1408d808e0b4c046858d012633ac6748e2305a20b1c00a8f6902120ca409386cb02ee0dc40aa4177845a08dc42989368213131c2c6831f065e012c284850f1af6095426f84d907ee31d40c940c98652373a049c2d3011a163402382d1058e00547b48363012606f4093800d02fa341c68e846681270d8c2c6831f065e012c6bd8092811b011c37680c905a23da402382c7002a0c7c0468177065e3cb42d78109061208b442983631d022e3c6248c8f03c631f20c7cb8d191a311c0f18c7a82ef03241b182d11ed20b1c18f83291af63974049c2551d02024a064c01505a616243eb80468127083c0d7803f0462024a023c3fd05a20b4c00a804701923da40bb81859a760d6c1b0802b01c6111c5b741778b7a0b441fe82c7002a3494066854306b60d84015847b01c635aa066c6230a3a111c3b38f8281930b440ac82d105a60324066818f0b1a0802066c2c701920b440e0832905a63da41bb81e7008e16e46a38155052a023436582270199032616982d1058e3da41bb81e7065e35ec064858d186e081c5ce40c9865e35ec16982d1058e3da41bb81e7008e0ff400a831f0b721904064860f0c2a09e43b28413030a064a064c5b90b12003406484850c21032622c878680d701ac21c843f1315) (q (ReplayFast.packedGroup 6 0x39f42978017000e178c02081a3189506c646680bf06f6000c0d88baf178606f20d8c0bf119a0dec16888cd19d602fc21188eb079e20641bd80030a5e370c675853103620bdc157853b0c5618d448783e10e7d0abe4828471120d06c6675895d14da18a431a873f145218a453b8a6f1cde37ec0ef87130a2a08c423887310f9a298c15783b9069a06c2298ca7305ee240448c88e31242245441c83b9055603ec74782df179d14be2b98e7c884733ac211437b86f6001a25cc5150e591166314894e837b136c59781bd0d7d0dfe1688f688697346c1528573030619e20c3c5e30a420d2a025c5e30c8e397c290877f000623ac3b484db030e00a41bf804b0ad908862bb8dba830f14843478187044238540128480808301042c643df85ee0bd4463434b8706109c25b856c857725844588741107d02fe46680bf08b21dfc25c86510b760a64297826f0b8a0aec4ce8b33149a2cf41f48b38857711643bf88cd0972194414c826f05a2171429785bb017e0f7c2a288d10c6a1d1415d8a4918ee14c215dc8d1055618d43a2873d0d6a0aec63b834a8577234415d454594ee194429782990b761dfc5398a2914ea0fa42e2826f85a209ba297c2990b76000c6cd857d04d219b42a242bb857618d225cc4b90a4f0d7c53d44619d5e118437244b98a4e02fc1ef84b911a218d43a282f70a761c3c48686e51221149e05f83df0a3a12e2148c291064f0c9c368451d85ee243a27eccdf1ad21b9215dc73d0d6a07be0f78b13057512e646886350e8a1c3c53b849794f228a43728a7488cb259c4b0896512c632a44ad43df87be257222cc0bf018f001c06343eb951e2a445438a9314d6144c24b43e98a2a324c25c434b85ee149a137c5bb000637fc1f5845f0696384a05fc8cd04de1e3c2ea8bbd07d6031c1378bbd017e0fa429d43eb884a000a1f4c30111a20f7c31a873d0d6a3bec17b890c87bf0bdc45c43039df62cb205fc8cd0b6a02fc712826f0baa29b453886390e8e1bdc3318dff05a210cc04984fc84df0c0c137835f85ee244a181ca7b04df09bc29d826f11a2233405f85b51c4a34c415586350e7a1ad46f687470dee1d1432d82f7117223fc4848905121a1e24488830303da3dfc02e426f9452233405f826f11a218d43a2870f0b0a29cc4ae8a7503da144c2a685c51aa207f4639426f8b6a3acc28d851d1eaa1a5c2c5835f0326086c3f641cf94c629e453880931e5d02fe46680bf07d2073c1ef826f14f60fac37e8b391656244c5268b1708b22c821efc8cd017e0fa40e7852f08ca23441ef446591a218d439f86e316462c6c4858cb11621073e2da851d039d0fa605f88cd0b6a19442ea84cd0d5e19c41f4858908a211921f4c2a507d23d52297c0bf11a218d439f87470dc61bdc0a9ca6f14da23b40a98a708a3b3cf47aa40bf817e147429782d114f62ccc52682ab0abb1bf42a0c541113d152617b89268a830fac59c8b17133a048c31081ed0cbe0aea297c0c70a3b02fc46688d10cc6000c3bf84df0b0a147429783df87be14ee17b88dc87bf18d439f82ab05ee241c48283df121914c617b88e28a5f147c28e4527923e24547c088388a3f0bdc485451d94e628a446886350e8a1c3c4ae8a7514da144c0f686e10b8a0b446a88e2d10d207f462b44658c220a4c1b040bf8a363d5405f84648a131ccc2c5446585b203b4097846489ff1d3469644f985ee238227bc96105ee22f21efc47107bd137e5de85d5084b0c3c188844b1bfd0fae1f58a510c5a29621f5c62f0c622d121f2c3eb084a0f941d643258b6207f40d18aec83230644194832509f1136642a8a17140626dc67289c6898331cc62a8acf0406371c64f443f8d5207fc13a843e865b305c5ed811d16e9070619681c103fe0952254cb531246066c565423d825a08f46b144978b8e05c2249c2810b8e17d439287270e261be469486e5146106e628d81b8892307fc6d98f76890b001c0be44658132146c0bc8f5485cb0b9446244598a26207a22ac2811cc5114e44988ab1096229c43288a50b8e145c0b8443f83820cba21cc0ad015e0c44366443796760ee457f401b9b3e062c00d421184223cba217c73909ba125a216c4c510510dee2f18ef51cbe191c10b837a80a323ac02844238b6a148472f8a5f1dfd014626d84c11256014220ec21d1a850c16091889e818f0c1406343fd82f2150a087c0b309da0c6c08743e7837e35045d5418f831e2b9a1b0c5d506c22ef20d9c1b3005500c61b1800d08c600c2016c02d15c616aa1f1c3811cf20ed20a0cce302810f6e31187391b9e13742cf83e709210f5e23d8d38822f1a5c65380908037045c32580ad00350f266ef82ec878f19442dd816504a10e66759877a87270bec489437b89c60c721bcccf31aa6191a1bbc31d0da10c1617d82f311e9061e1138d2b060902ee70880bb0c8d0536508814d030e192a1bac2710b4e16a429383ca81c700ac3dd80e309210dc671d815b17810da63e3803f17810d9632383619b7219120bcc33d02f10d6e01f80f686a318d439f86ff1cde392c59a434f876217e20d9c47f03650d2601680770a222144015433f8952191219bcd830c890c267b38646831313941d381891eb904de2ea81370c890c1e2898e3685fb178c29087391705078e42e89b882fb05f40f189e0856b350c0ea82959c620a5463a400596d6) (ReplayFast.packedGroup 6 0x14c28c85730a5e1dfc312834100aa08d42e2858307a211bc1bc80bf05220a9431d874505ea196c4db8ba113650a96312846f0c56337c22a873f0e8a1b8c389865b054a2e844f442a59432283c4f68ce705c633ba148c291145a289c78d89b0852318ac66f84550e8a271c7c689c2846b191478286470aca06345b340bf817e08d43158c4c846b18d439f82f50dc624d449d894119ce0ee41718c82817f24bc4b08965128a256c4af862b087a0ee455082351905015631280bf0f621202029c0170006003c3bf805300aa16fc32080ef04271f840b2820704d2084c193426f964e10f457e40c7931e26644c28d451321015602980c7001e005c3bf805502a609e43bf815300aa29e20a9c0030b6e15f439b405580aa051c0de82f502a502ee2e380ba82a727f427e89b480ab0324137805509fa054c14089cc80ab28ac5138055145d054e31384fd154229a45424137826e29d2064c96512c6256c4b0895f0a2e054a05dc3b90b21014e00780170006031c3bf83250422032402980bb04f30bd44ff40bb85ea27dc4f489b519be1d1432d8ba10b8a346c152849f0175014e0e780030192014c546826f9506272c78d8a6680a7000c0648627138a29e468c8052849b27145318a791e3629c2108c51b000603bc7aa8f570e65073e4ae814785ea24da064c57d0ce1031e00780170efe02fc39185b111a216dc2df80c7028e03240de41c185ea28820dec2f513f503260648a3b15fe13f457e40c9819206c617a89b48193062427e8517162a2c7c06489fe83130bd44fe41478efe02fc39185b10b7e16dc0638a750e4616dc2d8813794ee29e427e8a28818f031c0a3813705ea24d20a3c2f5127d04de4688999126e25344c8898f0a2e03261dc84711039031e4b2896312b6259c02a895e802f1c1c007401384fe1692007c01701920b440c480c700260d845de800f04e22b02064c013002e3c0c064847709ca3a1475f8ec90c9204dc00187870d720c446cd8147079a3c9209bc0170312032600b80131e0604dc76485db09de03240d880030f0e1c142bb87b68363005c00981371d9213bc6a7831d04e22b040634137826e1dfc09b80030026005c3c3829d08be06c406a81bd1caa23320dec013026e005c09384cd0ca223320d8c5af1d0d04de00780c681ab3da42a5400f802616bc1b08bbd0baa003c13582711a360a7c30884510b1103263bf82d88127137c09b40419cfe152a009c66305a2004c019c011003e03da009c0170cc6000c02083850026011c3ff803309de13b446685c10ede1fca023c30f17c9010633182d1002e004c0208353052501060208585002e198c3bf8127087e206402380930a92244c526899d1d362c82049ca8f12d228c447a8a8710de07b40cc8c1f025a0702023c0170cc61dfc09388190082161421f8047148e18d439e853b0d6a0bdc12688b8808f10fc4ae8a7511da29c44348093145207b43a08c1f099e332a020c66300260dfc020854b008e23541488d8a808f149c023851d0c761d1417b870f1172243437288dc808f29dc31d87450e1e125c4ae40418cc6000c009835d1ea9004e0098526804b14842f184b71df1004e33182d10082005c331800300260e1401280470a7618ac31a87450e8e0bdc32d86f70379011e0018385004a28a466f87470dee073a019c649181212541888b6f0221009626e81271bd61252009c013167e198c00b877f024e00cc2c282d1087e004c172835f151e28c447a8a8714d62a2c43781ed033210f41f58c6f183e033412d4013802e004c137863b0e7a1ad453c802509ca192418082df1df60aea012c033002e198c3bf8127002629e4168863b0e7a1ad4137843f10320b7c2c282f701aa2492009c0170cc61dfc168804709ca0a4c3248311074e37c4088802500260322023c663002e00cc2c2877f024e13343208819087e011c46685b504f228a40d8821084f3337c39e87470d6a1bdc0e782f7049b035448640478efe011c093c0030e72373c26e827906221a74286812704990b7e17b88e885770bdc492426f92ce0bdc461421185ee23920d8ca55036213e417b88df11ce054c46d41b1945e28ac5168a2702a7171c1dc843d0b2103560f68efb05be3012023c047103218ac27b80d505ee230445f88bb116e144c66f843d1a4e303c39f849d1c6d0356458895b057620fc26781990c8a171410840338cc6000c00b815306fe03540d88293099a1d741378032855f0ee4230426f8cc6005c001837f01aa054c0d88293099a1d7446a80170cc6054c0d88293099a09bc3ae88b310ce13f41ef88d8852711dc27286c70c9209e42f682bd08523b3a137c0170cc6054c266875d169506c62d8851b0c822a6426641539b9e3ca405fcdcf06221ce413c80030d3a300a00bc0bf119a005c7648d4f0bb606340a9831d0efe09ba0a9c5bb052609c412540178a4e005c020c91105ee29e200bc8cd0082005c69881b1055e001c31586350e8a1d1c32d86f702a60bdc0dec8ff003a24220a9c6350e8e1bdc16881ce808302fc46680170b6a178c77f833f0c81005e05f88cd002e06c40208007037a0b440a982af8a7628a20a9c62b0c6a1cfc39e87470dc61b6c37b815305ee0aac15786590a2a247441d89171a5a246a0dec51f14e501060d888cd017e14842da85e30b4e060c374856d070619147748646802f))) (q (q (ReplayFast.packedGroup 6 0x14a025c04f001e009467c84cb1a2a36bc05f804a819b0bd451240bf85ea2802025c96901f22742012c017000602fc08480250efe01ea012c00f002e012c05f804f004a042440980cd023e000a0a6c63109fd047e0238b21166606a45958b01167e2cf428a83b90b2217143228647099e0c4408f87ff070a13b43b78083029a12842378f82829b1454373871717ae165a08fc6fd1b4d04260078017009e02fc01280cd00061dfc4ce8109053216ec5268b3316722cf41f485c5084a191a084c99d16022c845268b3f16720abc59e40cd800616fc3ae8eb301de14bc1094025817e012c00b8003001e042406681630cd60092066c04f1602005c027804b001e02fc2da810900061dfc26f8a7b133a16145268b3303522cac59f8b39055607b428981710b8a35440fe8c6f023e03344168468823f1574526410980063acc2978325042103e65498a8f09262a4205fc04f14020bd40278a7a80ab03bc08a404b809e005c001800f1762012c4ce8055008e23ac5e1874909c61b0a02ac017001e1c8c2da83670b7e06dc2c284390375012e0278a4d001e005c001809309c613840278bb1198e1bf42648a7b0556012c3c6811f0e0a2ccc11085408097003c027801700062ec46638093099e1c8c02585c3017e14642b986250682015205fc6fd16422cfc59c8b0117322cf2025c00f009e005c5d88cc714f60aac37e87230b62012c2a08b3281272ec40db86c31786117422d844906420c34394864b0bce0a8a027c00f009e132c68a8cf9012602fc626863b0e7e1bfc0d889b11d6e28ba05fc093002e003c02784cb1a2a33e41ea8003039e02fc0c48515055618ac1c8863b03b61cfc39e81dd03be076437f87131c6e1ad47628e0d1bda11cc4fa40bf839e29dc0f889c48127003c027875119f229cc02ec2f513f1014e7698714809f005c001800f017e024c078804f0efe176c2bb87a30469013e07c804f0c761d143a3865b0dee0b7a027c0f900a6024c02e8025002e02fc0a687ff00060e4431586350e7e0a940278a630ff22bd43fd8afd0a2a076c6fd8e37006e0764239404f8c5618d43a386f70e7a1ad43a2865b0e7e1c4c371801d14f220244068b1f16760424407804f086e14546fd803703b2381471b834d05c611d417284a481f302fc52180bf01262254029805d004a05342418a710c5618ec39e86b5055637b439f87130dc61bfc4c98b2915ee2c644018b270a2a076c76283b91c6e00dc0ec834d1c0a0b6c23a865305ba0b8c2e486eb1d22129407c84d6829b18ec3a287470cb61bdc5918b31003a2be2012c01700060e143ff8025170e0f2a02ec0bf001e005c02980930006058c31d87450e8e196c37b814d05fe18ec3a386f70e7a1b6c35a87450cb61cfc0a7862b030e0c9c1558ded063e062c02e801d15e634b457a418b962a22746968b1e830f18ac5388b0f163212e4593414d8c761d1c37b873d0db61d1432d819d060e05320b1c5e31cbe191c0c38ee8829b18ac44a8b4315022d2431a80fb08e21cf474886db06023ac4244409380a6005c001800f0efe0654078818b029a3c0c3c38093013a026c0b18a49148a07c415d89b482c7003c00b81950efe05343c3829d1cee0c0404e80030126026c781805301e2062c31586350e7e1bfc0b181ef0c5618d439e86b51df60bd415d89fa83df29dc75b82bb1389058e31586350e7a1ad41818a72829b003c00b8053032a02fc46880030efe18d439f86e3029a28a452182f5136a290451d8a3f09be13446a28a48829b234407880030efe18d439e86db0d6a1cfc3a28291060e0c9c15582f5029a16ec32884df053207bc63b85c513ca10940b18e12864f29bc5368d2d10d10c1e44b8b1b1a5a2c42148ca7105560a42123c2ab048d062e05f895d002e1dfc0ca800f03163c0c3c3809d01360bd449b82bb8b7609820cac017017e014c007814f0576065431d87450e8e196c37b82ff94860b7e525801d1475067652b8a53003a28f20cac2d10c5618d43a2873d0e8e1c3c32d86b50dee06540ce867d05be2c92172c4cf09aa134c3bb80b51ac10b7e59b801d15f5067653c8a71003a298a0cac7470dee1cf435a87450cb60c7c0ca8b2316622cb457c8efb1d261b7a0caca7910d62a2453287d10fa62a0478d8ba11e5e0bfc20785cd033a065433b42bb929a18ac31a8993054b1d1c37b87450cb6266c00e898480bb1db402e888c8523225458789eb1efd091e5a18b511f02228a0c5c94d11a218d439e86db132630f442240bf80a6005c001800f0e462ec466380bf008e2f0c47586c309c61d2402585c30bb615dc47c40bf801e005c39181b700a602fc0c582d106ce16d42c28439133606ee3d482471b2e0954394830f03fd062e007801700a602fc0dd8bb1198e062a0ddc0031762331c46884c914f2116c72186c314ee18d4267873f0dfe1b8c4ae8a7d02973adc4e240bf802e003c5d88723036e000c2f780bf0b6a10e43d48083048e1ca4187814a817f014c2f78585002e003c5d88cc70e4602fc0c5c1b111a2337c39f82f5029b27e44fa89fb1c060c1a05fca2912ba27145d88cc711a213240db828108aa2a842e284330d8606ec0c584e109c602fc6cb8b4703fe02cc0678c5f17d2309c1b781ed023a21b205fc1b7186a05347554053802e000c00780530a5e1dfc0a980bf04f229e205fc0170006) (ReplayFast.packedGroup 6 0x7203fc00f002616f455382d901da03cc29e877b00a320542c5404f918a0bec4bc401b87262ae2009c00f154e004c0288d43042a006c3288d4f1d921c0406584cc8037003c00980510656001c02e8d5918b2350c10a8183154e0b64097813101da03cc01584871bc215a42b6858d0b8a17a41d7899d0866306434f825116ca18fc30d8265009e1f0428a8b210036164202ec5bf0a321ec41fe404f95960bec491401b80360ee40274051802600a60078d4303062a9c16c80ed01e6121c3128d0d0052378403f8294803b003c28c86250676199c7aa82948027003c55382d9002603cc6a180ed1ab2060c10e802b000e007432885bb099a02fc62c80cd0b12003412f818f195e0e74028805d196a379456d81c6819b350c10a845b035a31d417580cb1bae1434059812d06fa0eba065c5bb0c860ac205fc5bb01da03cc1cc83fc803b004c0078d43043a001c4ce8393003901760658f0f04a9014e2df82ed07320d642e8405182ae0dcc5a68b0b16ad013e17d890280270b6400780471a86060c00984cd0c821e347218295000e00a4097813106d626740f38a231436182430384f1071e0f6427a8cc315dd004e16c800f008e004c14a802913e204bc098836b009e1624006838b0209013e22d8b850a19004e0078d4305b203cc0768047154e16bc2ea82250a22004c0154047801e0b640be8d43030603cc07682a1154e001c112802b0ad62a9c07680f30a2204c412a85850b1616c41ac8542803b001c5668ad315a228d4230801b95522b441dc8ac2802f0bac43c8648801f003c0788017001e006c272842c8037003c078801d002e34c4007801700360b643bf8003009e00741bc83c10722011c1ea87a3016e18940eb80510bd23dbc2b1805d0eee014c25a8d2e80bb13ac2588d2f0165014e6e1849917fe3324667833519ad0146322864709d212c4697830c8037007400b8d31001e03c40078017003a36bc16c8003169e1614262864107ca003c00e8daf002e0b645a78585009e006c5ff80f50efe0f5424c814f199e01442748379191224f466483bb0dae1a2c029862308fe12c40eb8c0f03fe09d40ba813880a7315436481d302b613045e6823b126d01463bf87ab0c4611fc3f586451b66075a027c01d04b2005a00ec00f01e20072012c5e70bca02ca00ec017001e007402e804f017e1dfc012800f002e007402e8411022a01441828bfe80a3003c00b801d00ba104405f802501f2267408a8f6f060a04da012c0bf0efe007402e8051001e005c2628411017e009402981150ca203e42e2863b0e7e1d143a3865b0cba04245ff8111019a050444e40cd8b8a000c2fa85f304f603342198183158a09246cb83b28223266c42281110be5042638985c50822151c08a8f6f0aae0424091889d026e050658a80fb149504de5ef8bd9040a080c5af8dc717cd048e2fa85f304f6079c6cb8249041a047e13783b71a4104260018411022a11644cd88450be6398c0848111932610f4160410987222f7c5fa840b0cde048205fc01d00ba001c144405380a2003c00b801d00ba104408a8025098a19442c282d90efe2ffc07c80bf0246014a07cc4c50c8a191c27584e9061e1dbc3b580830ea612c406040bf882204545ff8003098a19446d980bf019a327c14b81fb1bea18da066cc730406315205fcdb318e6171446886350e8a196c4a6899b056617cc4c98cab0866190c1948ef680a3007402e8017001e2ebc05f861900a22f0c00140bf802e2ebc26d801d00ba003c16c8003036e1b0c22e844906410176007801700ab16d45d24025801e005c262875d003b005c0078025003a139472f804e803b009400b800f00ba007416c84c5000619043bf84e7008e170c22585db0aee35e447c401d80aa005c01285e30eaa003c2628e43017e06c431586350e8a1d1c32d86f705ea27fc4fb801d13d102fe126895c80bb009402e80bf05b20de40018573041e322205fc02500ba003c28c8017098a1e3455d80030efe15cc5dc83790fda189435d81e9017e322462a863b0e8a1cf43a380cd0cb61ad437b824d05fe18ac15582dd056d033611c8936817f2f0c30c405d8b62178c77f834b1a1e126a012c02500ab02fc53d405388a622a2012c2d9001e005c262864109ce009402980550db210440278111039e03e446886350e8e1bdc39e86b50e7e1bfc066805d06a207744da811f06020b740848bff19120acc2a741098bf6181c084411f9df621641678a068213064419740f991a218d439f86ff14ee052c539405580a60b640078017098a190401285850b86166402a8bff039e093407c858511a218d439f81cf0e8e1bdc39e86b50e8a1c3c37f80cd05ea06f44da8c4103da3bec2e28c7306020644354832e81f3215c17a81e2819b234426c80cd1d3a2c92066c24714a5014e00782d90efe009400b84c50c8216c4027815300a604dc13c805311a218d439e86b50e8a196c17a80cd01f204244dd8ca91365042627e81bc81f323444de885b0382339450440cd91a21362029c8d10c6a1d1432d814708c9013e40584e50281012e23289631c721c9a012c46d002f003c078804f002e000c007802509961d4467c8d150efe012c02980f90dfa061453d80cd0a2a0bd44df8a1d142a217c50682ab029903e602387ff01f213b43bb40f99a5e03bc3fe4053808e06dc04988eb09c6)) (q (ReplayFast.packedGroup 6 0x14a072c0a101c9035e00780f101ea03bc31281790902014c6f083b1075a035c6ce40e580ee025c05180a51d9a358c04a40d58eaa3d6c3f68cf515b1032e00382c71065031e37180c6801f001c164800e817f04142ff882a812701cc0f380be8113148420b8092803b01dc04a401b92d6005617c8932801f00540038e67001e039400e801b05861c040a48a9909ca158200dc015000e399c00783130035007672c8e6706263a0c00dc2c517fa13946784015800e006c00e81110196001c007801b003a022416182bf1b9e035406680f3007e010c3e1824f0b82191c2ac856307c60052079cae10abe191a06ac007057e07d40fb8825045d022628c806f1e0e156476b401d8036003c00380cb1ed200746a485e11e061f5c76485db0ca2139407c84cd0a4210146c580890eb1007600380cb058e3da400e801b001e03b407980d501fe0e142a580cd020e04243118b0502061f2c07b85510d4a3342084c00f070a3be403785eb178e0eba083cd8b049231645cb80d1075d040e3118d851af6191a07fc1c31d8e163461b8acf108d035616380ed1ed2373c3f880d51af610bc3dd803f049e092431f81eb178e142a07cc5950c4903ce29085e31df102fe5518790812b01cc05f401d8036041c065401b80363da43f1401b801e006c78180070bc2352400e8f69045e032c2dd824f01e602260398102800b211c002401d800e0b1c007801b1e0617846a4878f0b5e02cc0dc801d05360d5200acec70029006e065801b1ed202244e0803f012a17046604095800e006c04489c100763da453082c70196003c04a803114ba011c11780f281133da400d80cb000e0b1c076800f0b7e0a4c40c80ff00a20454084824f0112021c3bd810d01f104567b4826901e602244ee89a50ef503fe2df8f6901fe2bac084c9dd04ce1aaa07fcf6904d203cc5cb89dd01fd006e00382c7019603b40dc801b001e16d400388010e7213741ed802515c2198404040e99b2e01a40f9409589ba055404a400f800e042455389d914c20c4c73380e9058a07d472c81f7001e08a408380e50056010c01d8d4f00fe045465087730c4a3d342aa83b0822b15642064111857e353a049c52101261892084c007058e198a083c5bf0a3201bc2a140f9858a0c64153401b83861614260801a80630dac2c283b5006103ce12582490b7e00fc4e040ed80ee01cc04b80a316a903366cb8dc70491004e0098d8c8197001c1638354817f08dc12a8790803f007c011848080a316f4028853e8133176c76485670ada15dc40d409587ce1432049ce5f095e1e2a047c937182a30841198c2480ff00342c6833080bb12b4006405380ce0732027c09b1dcd011e52e8bc68027358c04f80d70025006e4238c36802724f41d6400f8a422fdc3264007802603c40078013000e0ae438340078036004c0078aa7000e03d410c87bb016e378407786868037004c003800f154e0b64093830b0122087c3234013800e003c00984e517da023c16c4013801e350c0098007001e2a9c10c801b01e612f43dd81290179006e007801b05b1004e0038013011e003c6a1801305a212140098007001e2a9c11286ef097900c62c5800d020a37741004013801e2d6c16c4007801e001c15c830b002604ec3f280310b261c8c12187288063003c003801306161f9409d8593001e001c009830b02760ae40018aa70992024c39484e104ce1132014c6e3086e129200ccbd500320a3c5c54019840a06ba009c00f000e004c5ad8d310035004e00780070572004c10a8d1f1ca6060c168830b154e006c6b88875007e00ec0218bed09d212cc3b7832f03ce1c2c00c81d103ce22e44228bed1e56264a00dcd1f0e0231d2009c00f16b6001e3838047002634c4029800f05b203b40798047002635c455380070b76064c10c82e7005611fc083810304a23064308864304fe12fa003c00f00a60c5400d8029000e004c16c812f0132013c07680f30262011c018807f03fe017203fcaa7090e123462c828b04320bbc0eb87730c8a3dbc2064053801e2a9c16c80f301da004c023814508fa12341748183003600a4003804f026235c403f865100a6177c08181e680ff001c027818300bb1614260405385d612ac3254047890a00a6009800f190e09641b4401d8baa0a7c308844b0b11006e00780131ae22a9c16c813101da03cc3bd801b012a16fc1b482ed1cea064c003818304320fb401583390e66110c029804f03ce040c300860b09d210c200dc2d901e603b4009801b0f1a16dc26189f1090a17541a4401b801e2a9c16c80f301da1dec24286971eaa068c7be801b0a11004e38380128037146c2d885e306961ba2009c00f154e004c6a1801b0dda16e400e8047042a00a476485db0e023ce47b0841309e21844213824103e500a60078013003600746a18029000e013c0238d5903062a9c16c813101da03cc01581e7048201742288357059a0eba02ec589159d011e009800f0036350c2428029801e2a9c2ea8225078612f416c401d8026003c00e809505b10076242801b0026175428d83c31705006e00e800f003600a46ac80130b8233a419580071a8608540c1820d154e0b64097813101da03cc243802b0c4a05e46f083410ada16342e283af08661a7c4ce826516ca12a43e08bcb076d00a6014801b801e011c6a1821d000e006a00ec07f00ba) (ReplayFast.packedGroup 6 0x21c2043ca611d8e18f4053808701aa0a9c388826b0c8d035641581e7019f22d417d896a814f07cc6be84068037070c150801b03ce211a00dc2a10035005e0648f5500060b6431e857b08da005c5308d0d0c4a14dc67e80a6819b079c063405192762e6449f401b96ca006a00bc00305b212445b48ec7019220ac12e8f5508da3bcc31e857b1b8629847b48d0d0c4a14dc320801705420a541bc8e951546278a00bcf6904ba11b47aa80030012005c028872b037e1c8413440519d8e20ac7aa852d00061434267864300a2013401f8f0f03ce0db44bd404d905601340d088b500e6065c4b5404d96f22e440b4804c812b079c415809480a3221c442887f11022224028887a81973d740278d048193000c16c863d0a72010c3ee87b10ea203da063c83d05f2210205cc287141502ae450850502f5029e58e808a8133251c07d8970812b25ac1798958811b286c305838c8117385c322407f8b7e37ca03dc25b075d01ce5b58c39183a2ed40538c2e80cb16cc10e8bc1010e01cc1748c2b062e00941df85a8801300246604055833223da028c471173101062948f7c80630b2c003402d85aa001a014c2d3000d007e067877c80270044072400181ea050c00085ac801f02e45914009807e064c5cb809d045d001e003800f01e2004c0148009154e0c4c7338e59027e007c07a82190ec6121c246808d01ce378419e89af005a00c44b98d9d009e33c2018c31317520d3a00fc313104a0242004c029000e003c07880090996007c1638074803f003c00484cb1b5e004c00382c70196022c07780f5091a02ac7d182e1003e059c13382a718a208b200fc08b099602ac7d182e102ce099c5e3879707e212d419d40098052001c00780f10196007c26286510012007c00780ef0062001c00f8013001e032c07a80ef091a03c426287a3119607d47ab80510266365c0b384b10c8a17140148651005a1f54106804080a3001c009800f0196007c07780f5119607d4014802d18b21314328848d08fa01fc1c887a30faa08347ab82c709320a24028824517490146017863b0e7e1bfc389805104f6079c029c96f05e62572028cc610d0209bc6908ec50d323812016c52f0791007e0658007001e007c01685e11e0616ec6a48260805b032c0148007001e03c40168009858e01dc03a863f001100b600f8013001e1e8c00380cb005a042c05b81f51df217147ab87d5041a00a4020c2c7051218ec39f87450e26196c630811f0be500b607a85bf0059007e06580290026001c00780f1003e353c764866b0636013c2788aa51ac60294215842100f61dd40068ddf1055007e06580290026003c07880410022008c04b80a51d66007c1b58d6308d2189403f8a4f0aa60eba025c08318fd010600382c7019600a4009800f01e203bc07a87a3091a05e42d0848105da378476c85e90bd6178c13980cd069e16341d7869f08d203441244031801e131400980f518a100b677e85190a8639ec38640298026001c00780f109921fc401683131cce25cc72c83bd19e20b1c6a7864712ea04d410684cf0b8a178c0f48f4b0ab2158c178846f19d61d7462c834f00ae00a45908b01094e2cf2014c63b0e7e1d1406386a3041600c41438029163d00c637184a3155900b6007802d06ce004c47580070fe2200416380ed08da1d22016c007001e1c8c009802d006216cc1bc82c71abe36bc47587f11002132407780f50096201c0208d331b9e367405982bf012a16342278de280972ebc24380d48083001c007880101de1c8c009802d006216cc1bc82c71abe23ac3f888071a6636740598073003e189402082370f6501062aa809280630b1c4758723099203d462c80310b86353c76485db0fae0afc04c85250f46148c03980970e361d6c6ce82210a060172018c7f10a42178c04486250e721d542d08226805b003c39185b1000e16fc1bc80130a321ec477e87d5005a15cc6278f07175e0cec6e782bf0da900b600780070e4616fc009851904ba03d43d88efd11e223ac3f884c9097611b4403801f0e322d0408c4013800e003c07880131cce39644ec815d077a00b40488651000e003c0098e5901e227641de802d04460c4c368402d954e089437780b68027003c00380cb005a004c2f083c71b6a19442dd8207053613140ae81610a9601042d08f03021d004e01680cb000e0b1c0078051098a004c0558fa302560b84045826702ce2f1c25a83f08027014c0078051098a012c2c2802d0196001c1638c5900260d1c0ad80551b8e011c1a78de10061015612481d50a95004e3128a9908fa004a029c46d00a300b4065800f000e0b1c0298051001e001c16380cb005a03b407780f109922004662811304ee0c6456f874880a73e8c1708267054e2f1c61483f080a30a2431d87450cb6318407980c9050e2ad46668c0b156500b6065800f01ea03bc2da802d1b5e36d42ea8ba50a2216943128345066d00b600780cb00aa003c00380ef01ea032c16380ed0a22012c2c285b501ae1bbc3f3821b05c200b2025c007058e0a24003800f0196329c07a80ef073216fc75982ed067a00ac03280f90b160ea402882c70e4618ec3a2865b18c203cc13d824b1d06079c029804a80cb3d5c6a8821b0bca093c032824a81f336bc1ff40f38d0217d41378d190b8e0bcc55940c98192014e179896e8027003c07880f50026)))) (q (q (ReplayFast.packedGroup 6 0x373400285810afe15e416984910a661c0403a8021007e009407a8e2f18b2009c1d780471c7e032a023c53300a6056c0b2804705dd009601281e7105e0bec420402580ea00840e181e7108e009201fc0750e0214cc150808d007e0194698853480431a7408c83af18b2131c0104047848a1902012c1e7131e2f4c07d894c80433da45308c5900de34542954017800a16042bc82d3004203bc07a849100ea005c6e38d9d1b2e01841d4812d00ba025c04e80531eba0c741bb804f0c8e14440d98ba519ea075a00bc0211b9a00141698025002e011c6708840808f15fc2bc8581008e00be24881e6804f1ebc01340178af215fc2c0804700ea12440f38017005e132c67c8cf71a2a01341bc8aa307ee0fec1d7402f808e01d407a8c59005e0ebc038816500e6190203acde1160d01ce71f80d10b6a11a4057837680e308fc026805384a23d3c1248eab1ca21b4200bc04702c2057c3d7893d004e33e468a8017009900961698053000a15e401084c9004a03bc169813d0e46124407a857f00e21efc75582a903cd01c6391849101de057c03883af18b2357c0f3405d899208f2023c2a1011a33e449e803f98b2011c1d74025874237847a48024805f02c452e80ea804f316403d4025875e141c215893c80430b4c5308f69006600846e38d9d1b2e173c04e8623004d0086002857914c22c1c6e685810afe0b4c1c88021004a0ebc0418df91062070c5308b071ed207f40f3884700ba14ac2a58ae1007e0924017405d83ce017403a807281073da40fe86dd0c8e020c04481fb0da2152c52e8d8b019902262f3869f00ea3d3c066408383863da40fe8a6100ba14ac0fd86d10a962b840f38a5d007e362c017405d8bce1a7c0f3805d00eb30643b28d1480bb3d3c017c23f009900960e18a611ed207f462c806f0a560f1468a83f9005e009402dce6104d6012e04d82a6805f188c3418647015a026c388802781820d52010c0050af2298458380331ed207f46e6857f05a611b468686250a56388c62c83af08ba02ac60c80211bf200967a780cd03ce08fc45682f7125d0086324864709c6009200dc0b913aa2af2002c00305b218f400182d9000a34fc00d8ec70ae23d8401080d9004e3dbc2ad882b005e118c7ca8e2f06123d72017cec71ec220ac0c180ef00061c8c01783f7088a115c03883170c8d00be69f802f0112170a013c0d90ae23d8469f80f501de3b1c001804b03ce009c2658cf919ee38bc68a80750f460fbc415856d07ee33cc551804c80973d840778ec700061c8c264805b0096111422b83f719f20174038831705d101c609e8eab035622847ae405d8992345403b837902f639ac299861e80973b1c7b084c900b627bc39184f31a7e053c00188eb1f36361c23385c3016a012c118802f1ca2079c74081a480b70c8c415402f899209240af808300b5008600d800305b200142b88f611a7e3b1c150808d19f23dac07284411055006e763800500060b6400d8021014607e404b80771a7e0a9c049401b80060b6431e800305b200142b88d3f1d8e37347b48a611ec2006c01781c301ca035c6d28063108e3e640f381831cba0ba2017c00305b200146e6801b0ae23d845308f691d8e039423685330e0223ac68682fd18ea0f4c0fc80b3070e017475180d101b6037422b807103ce00bc0318e8117e62e346568c8d197e05b420c40e580060b6400280d98ae2003200dc5711ec229847b48d3f1d8e000c00d81c3001a035c6d28f9500c6211c7ae841b1a0a3d640f340d7838620ac131855b070e211c0f3808d8162356a00dc5711ec2298469f8ec70006003404684c71a121904150801b07ee02ac2368d0d0c4a1554065c0cd03ce029e11f8936803720ac00d8d0f03e502367b08a611d8e000c23688eb1a1a01747518673011a119a002c003000a032c05380128197028c04b871b1b6a0a9a053c0050006028455380a3063a032c0028003014e0284051801100ce00840fe80a500ee0aec38d80928197161c6d586d0814f00cc0024063985a30bc1ca8b6a809b24c4179892e8013180c3b840058196029c00480051b5e3b1c1b18063009a388405f81051b421314322804f0fd1018e00480a7000a36bc1b18ec701961c8c026860500c502366b98646800b032c053800900063b1c0ac8a611ed20e2c0fe80d701b2070c082804d017e02346d0876503ce001206cc0a7019600240ac8a6107163b1c082804d017e181467e864481af29841c58ec70b76041402680d9034e035a06cc5bb020a35dc02640d78c16094204fcf85015a027a06ac1830d520922065c009001903264a880fb133d029e0048587000618f416c409f81b20a9a04ac7af17e1021e02187511bbd014604e8dbc809b2da4415401b8d9638a474a400980060b645b484910c7a15ec0648ec71eaa00243a880ef01ea0e7c17685430c4a0a8431f801b0122118c04a401b88de000c15080f51d8e11b40bd85a1099e138400d8e3f08ce027411481e7154624d44a180511281006e00182a11d8e2da408c882b0a1e14cc4f18c11002f0de4551400981923d5400182d90c7a15ec6e180170012118c7ca85bd0a8619041fa84c30d0637e412882b5019500267aa8ec70c7a15ec2488b69000620ac7b4801b0b7e021c0048533009a00fc78780d4809b20ac00181c31eaa14b413482a7013e07ec026883505f6) (q (ReplayFast.packedGroup 6 0x5c20e805b0c8e09b4352861d03e6002c127401780120a840fd82850c8e1dc40f9801f00b5005600382d31abe0b2c31e80030af200ba008c00719f20b4c6e58e2f06f2132c104800919ee357c00e82cb0c7a000c2bc8491072203bc07a8017002a019c1d3838100560a1404581c903ae1aec02384ef0cfe01bc00881f304a6057c011802503ce2112012c1e719b6387c5e880c5004a00fc63d4025806e05ac036802517f62d7c5fc8409018500960b5806d009204740708b9517260ccc156402396ca2114616882318662f4c5b58c311902300401b840902e6030a00ec007059618f4001857909220b4c1d08e2d008600740008f830d5a19fc07b8cf9099638bc6e5820906f2075c3dd401d800e000c5638c58802333e46e58012801b191c1ba83648007000c003863d0ae2003416580050ffe0b4c00880fd1d8e002471680ef1ec20074415849508c602542358cf71c5e02146228eaa803b042c3ff85570069000e00380110c7a00242c3875108c6000a009c00705a60b2c004809106ed000e00382cb000a002431e858709223b1c043801d004620ac0014011800e0b2c31e80090022004c2488587003a0024003863d0b0e001c06f863c80470af420a401d800e0b2c00282d3001238b476381e7088e100c15040138022001c16981c30596001431e80090ae21ffc00680131d8e3d847b4805704c63e642358f5916c9004e003863d0ae20034008805905a6070c7638b6b00aa003a008c00705a6070c16580050c7a211c02980110ae23b1c7b0817700c6122c7654011800e0b4c0e180091336211c02980110c7a161c29682cb0922004c2318f9900d216f40148c15183a309403181cb03ca0fcc5da4013800e0b4c0e18009108e014c31e8587059600140098e2d01be0092009c06b1865004600483d5087601da004c0070bde01d416a82cb001200c403f85810aea001400684911e0600740e18013108e00440118c33182a309460e8257009600e401e8bb5185a0f74022404b8096374c1314023800e0b5403a800900fe0b2c2c08005003a070c0098847002217fc323802306ca01441388d8b011d00fe11989368047001c16582d500fe160400285ff14fe1b1c302801d00121af455386410826133200ec58109ba1ce42ff804c802700c4003807f0b020034009801d0c1601f47b0882a803b001c165807f0aea12440f38013800e0b5403f85811d8d0046018800700fe160400682d50c163cc403e804a8013001c16a80750012004402e857b1a4a1c6c0094011801236bc00382cb05aa01d402f803f0022008c04b80a101460294553871b1ac61acc1b2801d0bfe160421a850080bf001c02f863c80cf03f43fe405f9b5e001c16a85810c0a3b1c041403f800e18f46d7800718b203d41658e2d00e21c8c00482d50b02000403e8067001a2e1c33f8f03017e140405b805f0b4a014401f81d6801336bc00385bb1d6a01741e380091b8e01fc2c0808380fa140202ac19f00a9015e02b887280fb001c16582d5000a3c0c6f08d3f071101de2318c32808f011c074407380ee024a00ac4790179000e006800312d60054029879b073e33e45ac840280a7000c067404f8b823e8c1ad825080633a9400340299bba33ec1a185428033131c32b400f800e0b2c014880500fa27dc0078b290b76001c3cf8b2500fa00c44fb400f955e001c03e89f7100a003c59182d505e60bec5388909022e33e407a80ef073e00040278f1f0055003e5578a4313260bcc53885ef00a601f44fb852d000e201404182d51b8e05bc44a809f065a003c00c83b518b233e417d89088033023400d8bc7015209ac00c400f8bde2abc4c9807d13ee2b740078f611f3201643cb807316d9020e046807d13ee14b4003803105aa2c946e380010af205dc23c8add1ec23e644158435006b00d4322405380fa27dc5578993050e0bcc538852d000e201416b8b2705f624247d180f500622bdc59287a300a6316458c8ef30772326464585790d1101fe31e8006801f17bc56e8af708c60d8c00781e080fb0be40148aae80eb34f40014073832e2422018caaf00620bcc538403180ea00c4521800706e22c9c4c98aaf0a8e01cc594807b8b8e0a1c38440758a8e242455780070a660b2c16a81ff148622540e189eb032e3072039caaf0b760b2c52189eb05f60bcc4848a711c5e03c45d2865106e22bdc58c816502ba2c9c1dc825101aa0bac14d83171de63c0c0008c6a80cb01941b8836880e31e7c248406f883e0e8c38f405d873e3dea02bc895033620da029c1431d520a2a027c07f080215fc780404d8a1a0b2c016863d000a0134247849508f63572026cde10869012e6178b6b072e30ca023c3a9007900fe048822a806b122c38f4027813a026c18e4025888e393a010c17f0301006e056804a800300142c0857f0af20b4c1c88dcd002e2a9c01080571b8e36746cb83ab074a0ea4096803b013a02d40ff803f029e03bc08c80531c5e024400085ad009e127c00d80c7004a1a1432d899b130a264c49b8f230519009609281210192067c04c401b803600940138cb28037006c6468c9519362efc01a8c90807f00ec0968d9714c23da443a8ae105de14ac16b85a317d6009c6038c25191a325464d8bbf0666046c0a8807c804f009c143828113a5009e4ff827d156d00966298c9d040631c2010c017154e) (ReplayFast.packedGroup 4 0x18f400d801d0022002c16580030af2124456382d314662ac428981710b8a171c3238645156a133c0c685b50046007c0cc88f70d8a2e9418e80b10019007e21e801f09f5008e0e181c50d8a009a00fc43d0de21bd437f865b1c960a34101827b16ca0eac60d401d800e18f4001857905a62aca00dc43d02021c0a00ac011000e18f40018579002a226200bc06510d1005600382cb05a621cc00a82f310d10056032889b00f6218a009c1e70ad500460078007059618f400185790922004416980090542079c005893712da001c1698009059618f400185790922004415081e71336211400a800b087a326c79383a314ba004a00ac011000e0b4c00482a1059618f400185790922079c141899a8027001c16980090596124415081e700e618f47168001092a13b406880a68023001c1698d9d013a0b2c030863d000615e404b83a5002a004c2488001170e02dc02088328017001c1658e2d000e002c31e82cb0022000c1d2804700f2005601d8f6916fe0002005c00705a600440e18015108e007431e80030af22b1c165803300020e0400580171849002e6af800a802f001c169863d0596000413d856b009e362c3d883d7043a085c2cf8364802b001c1698011003a0b2c31e80030af2124400a803300020e040f3800b8c82130c00482a10036))) (q (q (ReplayFast.packedGroup 3 0xc31e8579132e144c179895d05f622e400a8991017601944cc4015800e0b4c165863d01fa0002005c00b130a0036008800b000e18f400185790596003400a801b033e005a00dc015050e00340058007059618f4001857909220b4c004801f00420bcc00d8a268043002400382d3059618f4001857909220054143800b001a007c179801d14ce006e299801b184a193c1cd8b6a80371c0400382cb0c7a000c2bc849105a6002400d401d83da007200bc88f10c201ec17980171121007e60e809f18b9007600382cb0c7a000c2bc849105a6002460e80210037027c06981e6802b001c169800d00162a7a006c015000e) (ReplayFast.packedGroup 2 0x2040094001800e0b2c0168000800b001c1658003005a12447b78d4d0e720012001c00705aa003c00382cb0012002c525800b0012227400580070c7a000c2bc8009166e002400382d30016003400e899a801b067c55b400b801a004400382d3001625ba008c00700062b1c4ca400b801610f4008800d000e)) (q (ReplayFast.packedGroup 1 0xc016846d0012001400081b509ba373c39c8c231c5a3da453080331a1612542e780e30cae00642ab82bd086a340431f85ed074616ac286872f0f42) (ReplayFast.packedGroup 0 0xe18f400382d30596))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24532 : (runProg 6 (evenMask 217) (s24532,get4 s24532 0) p24532).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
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
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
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
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h42 h44 h46 h52 h54 h64 h74 h84 h90 h92 h94 h106 h108 h123 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u26 := (R u90 Z1288 90)
  have u89 := (R u92 (R u90 (R u74 Z1317 74) 90) 92)
  have u82 := (R u92 (R u90 (R u74 Z1328 74) 90) 92)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s24532 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4562 u42 42) u106 106),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z969,(R (R Z5275 u42 42) u106 106),Z969,Z969⟩,⟨Z1973,(R (R Z7303 u44 44) u108 108),Z1973,Z1973⟩,Z2911⟩,⟨⟨Z285,Z4841,Z285,Z285⟩,⟨Z1195,Z5566,Z1195,Z1195⟩,⟨(R Z2131 u106 106),(R (R Z7674 u44 44) u108 108),(R Z2131 u106 106),(R Z2131 u106 106)⟩,Z3428⟩,⟨⟨Z514,Z5006,Z514,Z514⟩,⟨Z1553,(R (R Z5715 u42 42) u106 106),Z1553,Z1553⟩,Z2484,Z3778⟩,⟨⟨(R u71 Z740 71),(R Z5133 u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1796,(R (R Z6835 u44 44) u108 108),Z1796,Z1796⟩,Z2709,Z4074⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4642,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1062,Z5303,Z1062,Z1062⟩,⟨(R u71 Z2012 71),(R (R Z7430 u44 44) u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u71 Z324 71),Z4881,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1230 u84 84),Z5600,(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2316 u46 46) u61 61),Z7769,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3506⟩,⟨⟨(R (R (R Z570 u10 10) u28 28) u44 44),Z5043,(R (R (R Z570 u10 10) u28 28) u44 44),(R (R (R Z570 u10 10) u28 28) u44 44)⟩,⟨Z1614,(R (R Z5766 u42 42) u106 106),Z1614,Z1614⟩,(R u121 Z2544 121),Z3825⟩,⟨⟨Z779,(R Z5161 u84 84),Z779,Z779⟩,⟨Z1847,(R Z6881 u52 52),Z1847,Z1847⟩,Z2761,(R Z4154 u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4755 u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1105,(R (R Z5465 u42 42) u106 106),Z1105,Z1105⟩,⟨Z2048,(R (R Z7510 u52 52) u82 82),Z2048,Z2048⟩,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩,⟨⟨(R u7 Z340 7),(R Z4916 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u92 Z1373 92),Z5629,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u126 Z2377 126),(R (R Z7819 u44 44) u108 108),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3632⟩,⟨⟨Z632,(R Z5069 u84 84),Z632,Z632⟩,⟨(R u65 Z1700 65),Z5794,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R (R Z2610 u82 82) u122 122),Z3860⟩,⟨⟨Z806,Z5222,Z806,Z806⟩,⟨Z1902,(R Z6990 u52 52),Z1902,Z1902⟩,(R u126 Z2818 126),Z4318⟩⟩,⟨⟨⟨(R Z188 u84 84),Z4802,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u7 Z1145 7),(R (R Z5522 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2076,Z7587,Z2076,Z2076⟩,Z3351⟩,⟨⟨(R u1 Z398 1),Z4959,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u30 Z1453 30),(R (R Z5667 u42 42) u106 106),(R u30 Z1453 30),(R u30 Z1453 30)⟩,(R u127 Z2435 127),Z3733⟩,⟨⟨(R u74 Z691 74),(R Z5108 u84 84),(R u74 Z691 74),(R u74 Z691 74)⟩,⟨Z1757,(R Z6762 u52 52),Z1757,Z1757⟩,Z2655,Z3990⟩,⟨⟨Z883,Z5245,Z883,Z883⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7225 u52 52),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R u127 Z2860 127),Z4434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4577 u42 42) u106 106),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,Z5281,Z982,Z982⟩,⟨(R u7 Z1981 7),Z7370,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2920⟩,⟨⟨Z292,Z4846,Z292,Z292⟩,⟨Z1201,Z5572,Z1201,Z1201⟩,⟨(R Z2212 u44 44),(R (R (R Z7683 u44 44) u52 52) u108 108),(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3439⟩,⟨⟨Z523,(R (R Z5014 u42 42) u106 106),Z523,Z523⟩,⟨Z1582,Z5736,Z1582,Z1582⟩,(R (R Z2503 u108 108) u128 128),Z3784⟩,⟨⟨(R u71 Z748 71),(R Z5141 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1814,(R (R Z6852 u44 44) u108 108),Z1814,Z1814⟩,(R Z2716 u84 84),(R (R Z4083 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4702,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1072,(R (R Z5421 u42 42) u106 106),Z1072,Z1072⟩,⟨(R u71 Z2019 71),(R (R Z7457 u44 44) u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u71 Z328 71),Z4899,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1234 u84 84),Z5606,(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2323,(R Z7789 u52 52),Z2323,Z2323⟩,Z3524⟩,⟨⟨(R u92 (R u74 Z575 74) 92),Z5052,(R u92 (R u74 Z575 74) 92),(R u92 (R u74 Z575 74) 92)⟩,⟨(R u92 Z1638 92),(R (R Z5771 u42 42) u106 106),(R u92 Z1638 92),(R u92 Z1638 92)⟩,(R u121 Z2551 121),Z3829⟩,⟨⟨Z787,(R Z5175 u84 84),Z787,Z787⟩,⟨Z1860,Z6911,Z1860,Z1860⟩,(R Z2769 u125 125),(R Z4182 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4764 u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z1123 u82 82) u94 94),(R (R Z5469 u42 42) u106 106),(R (R Z1123 u82 82) u94 94),(R (R Z1123 u82 82) u94 94)⟩,⟨Z2061,(R (R Z7544 u52 52) u82 82),Z2061,Z2061⟩,(R (R u127 (R (R Z3260 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z344 7),Z4923,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u92 (R u90 Z1423 90) 92),Z5636,(R u92 (R u90 Z1423 90) 92),(R u92 (R u90 Z1423 90) 92)⟩,⟨(R u126 Z2390 126),(R (R (R Z7828 u44 44) u52 52) u108 108),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3644⟩,⟨⟨Z647,(R Z5090 u84 84),Z647,Z647⟩,⟨Z1706,Z5817,Z1706,Z1706⟩,Z2632,Z3864⟩,⟨⟨Z811,Z5229,Z811,Z811⟩,⟨Z1914,(R (R Z7023 u44 44) u108 108),Z1914,Z1914⟩,Z2828,Z4342⟩⟩,⟨⟨⟨(R Z192 u84 84),(R (R Z4816 u42 42) u106 106),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u71 Z1161 71),Z5538,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2080,(R (R Z7619 u44 44) u108 108),Z2080,Z2080⟩,Z3357⟩,⟨⟨(R u65 Z424 65),Z4963,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1495 u89 89) u94 94) u125 125),Z5678,(R (R (R Z1495 u89 89) u94 94) u125 125),(R (R (R Z1495 u89 89) u94 94) u125 125)⟩,(R u127 Z2441 127),Z3739⟩,⟨⟨Z705,(R Z5113 u84 84),Z705,Z705⟩,⟨(R Z1762 u106 106),Z6782,(R Z1762 u106 106),(R Z1762 u106 106)⟩,(R Z2663 u123 123),Z4006⟩,⟨⟨Z917,(R (R Z5258 u42 42) u106 106),Z917,Z917⟩,⟨Z1955,(R Z7246 u52 52),Z1955,Z1955⟩,(R u127 Z2868 127),Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4582 u42 42) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1044,Z5286,Z1044,Z1044⟩,⟨(R u7 Z1990 7),(R Z7398 u82 82),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R Z2928 u128 128)⟩,⟨⟨Z296,Z4855,Z296,Z296⟩,⟨Z1210,Z5582,Z1210,Z1210⟩,⟨(R (R Z2238 u108 108) u123 123),(R (R Z7714 u44 44) u108 108),(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,Z3472⟩,⟨⟨Z540,(R (R Z5018 u42 42) u106 106),Z540,Z540⟩,⟨(R u127 Z1589 127),(R (R Z5755 u42 42) u106 106),(R u127 Z1589 127),(R u127 Z1589 127)⟩,Z2507,Z3801⟩,⟨⟨Z758,(R (R (R Z5149 u42 42) u84 84) u106 106),Z758,Z758⟩,⟨Z1818,(R (R Z6865 u44 44) u108 108),Z1818,Z1818⟩,(R (R Z2740 u54 54) u61 61),(R Z4124 u84 84)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4737,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1076,Z5429,Z1076,Z1076⟩,⟨Z2024,(R (R Z7475 u44 44) u108 108),Z2024,Z2024⟩,(R u57 Z3034 57)⟩,⟨⟨(R u71 Z332 71),(R Z4907 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1341,(R (R Z5611 u42 42) u106 106),Z1341,Z1341⟩,⟨Z2334,Z7803,Z2334,Z2334⟩,Z3547⟩,⟨⟨(R u92 (R u74 Z586 74) 92),(R Z5060 u84 84),(R u92 (R u74 Z586 74) 92),(R u92 (R u74 Z586 74) 92)⟩,⟨(R u1 Z1663 1),(R (R Z5776 u42 42) u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3835⟩,⟨⟨Z797,Z5208,Z797,Z797⟩,⟨(R Z1868 u108 108),Z6923,(R Z1868 u108 108),(R Z1868 u108 108)⟩,(R u126 Z2803 126),(R (R Z4214 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4774 u42 42) u106 106),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1128 u82 82) u94 94),Z5479,(R (R Z1128 u82 82) u94 94),(R (R Z1128 u82 82) u94 94)⟩,⟨Z2068,(R (R Z7559 u52 52) u82 82),Z2068,Z2068⟩,Z3318⟩,⟨⟨(R u71 Z364 71),Z4932,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u92 (R u90 Z1432 90) 92),Z5648,(R u92 (R u90 Z1432 90) 92),(R u92 (R u90 Z1432 90) 92)⟩,⟨Z2402,(R (R Z7843 u44 44) u108 108),Z2402,Z2402⟩,Z3658⟩,⟨⟨Z654,(R Z5095 u84 84),Z654,Z654⟩,⟨Z1731,Z5838,Z1731,Z1731⟩,Z2640,Z3881⟩,⟨⟨(R u65 Z849 65),Z5233,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1922,(R (R Z7184 u44 44) u108 108),Z1922,Z1922⟩,(R Z2850 u63 63),Z4397⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4826,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1169 71),(R (R Z5544 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R (R Z7627 u44 44) u108 108),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3378⟩,⟨⟨(R u90 (R u74 Z478 74) 90),Z4975,(R u90 (R u74 Z478 74) 90),(R u90 (R u74 Z478 74) 90)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5705,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,Z2449,Z3759⟩,⟨⟨(R u7 Z714 7),(R Z5118 u84 84),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1771,(R Z6798 u82 82),Z1771,Z1771⟩,Z2694,Z4018⟩,⟨⟨Z938,Z5265,Z938,Z938⟩,⟨Z1962,Z7267,Z1962,Z1962⟩,Z2888,(R (R Z4476 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4602,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1054,Z5294,Z1054,Z1054⟩,⟨(R u7 Z1996 7),Z7412,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u71 Z319 71),(R (R Z4863 u42 42) u106 106),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1223,Z5590,Z1223,Z1223⟩,⟨Z2295,(R Z7721 u52 52),Z2295,Z2295⟩,Z3498⟩,⟨⟨Z545,Z5030,Z545,Z545⟩,⟨(R u127 Z1597 127),(R (R Z5761 u42 42) u106 106),(R u127 Z1597 127),(R u127 Z1597 127)⟩,(R u121 Z2535 121),Z3808⟩,⟨⟨Z771,(R (R (R Z5153 u42 42) u84 84) u106 106),Z771,Z771⟩,⟨Z1831,(R Z6876 u52 52),Z1831,Z1831⟩,Z2748,(R Z4143 u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4745,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u30 Z1081 30),Z5452,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨Z2041,(R (R Z7485 u44 44) u108 108),Z2041,Z2041⟩,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4911 u42 42) u84 84) u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1364 u28 28),(R (R Z5615 u42 42) u106 106),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2344 u125 125),(R Z7810 u52 52),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3599⟩,⟨⟨Z621,(R Z5064 u84 84),Z621,Z621⟩,⟨(R u65 Z1692 65),(R (R Z5781 u42 42) u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2589,Z3841⟩,⟨⟨Z802,Z5216,Z802,Z802⟩,⟨Z1879,(R (R Z6957 u52 52) u82 82),Z1879,Z1879⟩,(R u126 Z2812 126),Z4238⟩⟩,⟨⟨⟨Z161,Z4779,Z161,Z161⟩,⟨(R u7 Z1137 7),Z5501,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2072,(R (R Z7564 u52 52) u82 82),Z2072,Z2072⟩,Z3327⟩,⟨⟨(R u71 Z368 71),Z4952,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u92 (R Z1445 u84 84) 92),(R (R Z5663 u42 42) u106 106),(R u92 (R Z1445 u84 84) 92),(R u92 (R Z1445 u84 84) 92)⟩,Z2428,Z3677⟩,⟨⟨Z682,(R Z5103 u84 84),Z682,Z682⟩,⟨Z1741,Z5869,Z1741,Z1741⟩,Z2646,Z3955⟩,⟨⟨Z868,Z5240,Z868,Z868⟩,⟨Z1928,(R (R (R Z7211 u44 44) u82 82) u108 108),Z1928,Z1928⟩,Z2855,(R (R Z4429 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4835,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1175 71),(R (R Z5548 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2123 121),(R Z7641 u52 52),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3385⟩,⟨⟨Z499,Z4985,Z499,Z499⟩,⟨(R u62 (R u30 Z1515 30) 62),(R (R Z5711 u42 42) u106 106),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,(R (R (R Z2477 u44 44) u46 46) u64 64),Z3763⟩,⟨⟨(R u7 Z723 7),(R Z5125 u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1787,(R (R Z6814 u44 44) u108 108),Z1787,Z1787⟩,Z2700,Z4034⟩,⟨⟨(R Z964 u84 84),(R (R Z5271 u42 42) u106 106),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1968,(R (R Z7279 u44 44) u108 108),Z1968,Z1968⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4513 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4563 u42 42) u106 106),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z971,Z5278,Z971,Z971⟩,⟨Z1974,(R (R Z7328 u44 44) u108 108),Z1974,Z1974⟩,Z2914⟩,⟨⟨Z287,Z4842,Z287,Z287⟩,⟨Z1197,Z5567,Z1197,Z1197⟩,⟨Z2189,(R Z7676 u52 52),Z2189,Z2189⟩,Z3434⟩,⟨⟨Z515,Z5010,Z515,Z515⟩,⟨Z1554,Z5723,Z1554,Z1554⟩,Z2489,Z3780⟩,⟨⟨(R u71 Z742 71),(R Z5134 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1797,Z6836,Z1797,Z1797⟩,Z2713,Z4080⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4654,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1064,Z5307,Z1064,Z1064⟩,⟨(R u71 Z2013 71),Z7438,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u71 Z325 71),Z4883,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1231 u84 84),Z5601,(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R (R Z2318 u46 46) u61 61),(R (R Z7772 u44 44) u108 108),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3512⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z5045,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨(R u30 Z1620 30),(R (R Z5768 u42 42) u106 106),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u121 Z2547 121),Z3826⟩,⟨⟨Z780,(R Z5163 u84 84),Z780,Z780⟩,⟨Z1850,(R Z6883 u52 52),Z1850,Z1850⟩,Z2764,(R Z4162 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R Z4756 u84 84),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨Z1106,(R (R Z5466 u42 42) u106 106),Z1106,Z1106⟩,⟨Z2057,(R (R (R Z7518 u44 44) u82 82) u108 108),Z2057,Z2057⟩,(R u127 Z3257 127)⟩,⟨⟨(R u7 Z341 7),(R Z4918 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u92 Z1375 92),Z5630,(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u126 Z2382 126),(R (R Z7823 u44 44) u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3635⟩,⟨⟨Z635,(R Z5070 u84 84),Z635,Z635⟩,⟨(R u65 Z1701 65),Z5796,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2611 u82 82) u122 122),Z3861⟩,⟨⟨Z807,Z5224,Z807,Z807⟩,⟨Z1903,Z7003,Z1903,Z1903⟩,Z2821,Z4322⟩⟩,⟨⟨⟨Z189,(R (R Z4803 u42 42) u106 106),Z189,Z189⟩,⟨(R u7 Z1146 7),(R (R Z5532 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2077,Z7605,Z2077,Z2077⟩,Z3352⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z4960,(R u74 (R u65 Z415 65) 74),(R u74 (R u65 Z415 65) 74)⟩,⟨(R u30 Z1455 30),(R (R Z5668 u42 42) u106 106),(R u30 Z1455 30),(R u30 Z1455 30)⟩,(R u127 Z2437 127),Z3735⟩,⟨⟨Z693,(R Z5110 u84 84),Z693,Z693⟩,⟨(R Z1759 u106 106),(R (R Z6775 u44 44) u108 108),(R Z1759 u106 106),(R Z1759 u106 106)⟩,Z2658,Z3994⟩,⟨⟨(R Z885 u26 26),(R (R Z5248 u42 42) u106 106),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1952,(R (R Z7234 u44 44) u108 108),Z1952,Z1952⟩,(R u127 Z2862 127),Z4438⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4578 u42 42) u106 106),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z5282,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R u7 Z1984 7),(R (R Z7379 u44 44) u108 108),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z2923⟩,⟨⟨Z293,Z4847,Z293,Z293⟩,⟨Z1203,Z5575,Z1203,Z1203⟩,⟨Z2226,Z7706,Z2226,Z2226⟩,Z3446⟩,⟨⟨Z529,(R (R Z5015 u42 42) u106 106),Z529,Z529⟩,⟨(R u127 Z1583 127),Z5745,(R u127 Z1583 127),(R u127 Z1583 127)⟩,(R Z2504 u128 128),Z3786⟩,⟨⟨(R u71 Z749 71),(R Z5145 u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1815,(R Z6854 u52 52),Z1815,Z1815⟩,(R Z2717 u84 84),Z4100⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1073,Z5423,Z1073,Z1073⟩,⟨(R u71 Z2021 71),(R Z7459 u52 52),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u71 Z329 71),Z4901,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1248 57),(R (R Z5608 u42 42) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2325,(R (R (R Z7792 u44 44) u52 52) u108 108),Z2325,Z2325⟩,Z3525⟩,⟨⟨(R u92 Z578 92),Z5054,(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1640,(R (R Z5772 u42 42) u106 106),Z1640,Z1640⟩,Z2556,Z3830⟩,⟨⟨Z788,(R Z5185 u84 84),Z788,Z788⟩,⟨Z1863,Z6912,Z1863,Z1863⟩,(R Z2770 u125 125),Z4200⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4766 u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z1124 u82 82) u94 94),(R (R Z5470 u42 42) u106 106),(R (R Z1124 u82 82) u94 94),(R (R Z1124 u82 82) u94 94)⟩,⟨Z2062,(R (R (R Z7548 u44 44) u82 82) u108 108),Z2062,Z2062⟩,(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z361 71),Z4924,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u92 (R u90 Z1424 90) 92),Z5641,(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u126 Z2394 126),(R (R Z7829 u44 44) u108 108),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3649⟩,⟨⟨Z650,(R Z5091 u84 84),Z650,Z650⟩,⟨Z1712,Z5820,Z1712,Z1712⟩,(R Z2634 u52 52),Z3866⟩,⟨⟨(R u1 Z814 1),Z5230,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1919,(R (R Z7027 u44 44) u108 108),Z1919,Z1919⟩,Z2829,Z4358⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4820,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1163 71),Z5540,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2081,(R Z7621 u52 52),Z2081,Z2081⟩,Z3372⟩,⟨⟨(R u65 Z431 65),Z4966,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1496 u89 89) u94 94) u125 125),Z5680,(R (R (R Z1496 u89 89) u94 94) u125 125),(R (R (R Z1496 u89 89) u94 94) u125 125)⟩,(R u127 Z2443 127),Z3752⟩,⟨⟨(R u7 Z707 7),(R Z5115 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1763 u106 106),(R (R Z6789 u44 44) u108 108),(R Z1763 u106 106),(R Z1763 u106 106)⟩,(R Z2664 u123 123),(R (R Z4010 u42 42) u106 106)⟩,⟨⟨Z922,Z5260,Z922,Z922⟩,⟨Z1956,(R (R Z7261 u44 44) u108 108),Z1956,Z1956⟩,(R u127 Z2869 127),(R (R Z4473 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4584 u42 42) u106 106),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1046,Z5289,Z1046,Z1046⟩,⟨(R u7 Z1992 7),(R Z7400 u82 82),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R Z2929 u128 128)⟩,⟨⟨Z298,Z4857,Z298,Z298⟩,⟨Z1212,Z5584,Z1212,Z1212⟩,⟨(R (R Z2239 u108 108) u123 123),Z7718,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,Z3488⟩,⟨⟨Z541,(R (R Z5019 u42 42) u106 106),Z541,Z541⟩,⟨(R u127 Z1592 127),(R (R Z5757 u42 42) u106 106),(R u127 Z1592 127),(R u127 Z1592 127)⟩,(R u57 Z2509 57),Z3803⟩,⟨⟨Z759,(R (R (R Z5150 u42 42) u84 84) u106 106),Z759,Z759⟩,⟨Z1819,(R (R Z6870 u44 44) u108 108),Z1819,Z1819⟩,(R (R Z2741 u54 54) u61 61),(R Z4130 u84 84)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4738,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1077,(R (R Z5433 u42 42) u106 106),Z1077,Z1077⟩,⟨Z2030,(R (R Z7479 u44 44) u108 108),Z2030,Z2030⟩,Z3071⟩,⟨⟨(R u71 Z333 71),(R Z4908 u84 84),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1358,(R (R Z5612 u42 42) u106 106),Z1358,Z1358⟩,⟨Z2336,(R (R Z7804 u44 44) u108 108),Z2336,Z2336⟩,Z3548⟩,⟨⟨(R u92 Z589 92),(R Z5061 u84 84),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨(R u1 Z1666 1),(R (R Z5777 u42 42) u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R Z2585 u54 54) u58 58),Z3837⟩,⟨⟨Z798,Z5211,Z798,Z798⟩,⟨(R Z1869 u108 108),Z6926,(R Z1869 u108 108),(R Z1869 u108 108)⟩,(R u126 Z2806 126),(R (R Z4216 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4776,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1129,Z5488,Z1129,Z1129⟩,⟨Z2069,(R (R (R Z7561 u44 44) u82 82) u108 108),Z2069,Z2069⟩,Z3319⟩,⟨⟨(R u71 Z365 71),Z4933,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u92 (R u90 Z1433 90) 92),Z5650,(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨Z2403,(R (R (R Z7844 u44 44) u52 52) u108 108),Z2403,Z2403⟩,Z3663⟩,⟨⟨(R u30 Z655 30),(R Z5096 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1734 u42 42),Z5841,(R Z1734 u42 42),(R Z1734 u42 42)⟩,Z2642,(R Z3903 u84 84)⟩,⟨⟨(R u65 Z853 65),(R (R Z5237 u42 42) u106 106),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1923,(R (R Z7198 u44 44) u108 108),Z1923,Z1923⟩,Z2852,Z4399⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4828 u42 42) u106 106),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1171 71),(R (R Z5545 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2100 57),(R (R (R Z7628 u44 44) u52 52) u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3380⟩,⟨⟨(R u90 (R u74 Z480 74) 90),Z4976,(R u90 (R u74 Z480 74) 90),(R u90 (R u74 Z480 74) 90)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R (R Z5708 u42 42) u106 106),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,Z2454,Z3760⟩,⟨⟨(R u7 Z716 7),(R Z5119 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1773,(R (R (R Z6802 u44 44) u82 82) u108 108),Z1773,Z1773⟩,Z2695,Z4022⟩,⟨⟨Z940,(R (R Z5268 u42 42) u106 106),Z940,Z940⟩,⟨Z1963,(R (R Z7268 u44 44) u108 108),Z1963,Z1963⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4606,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1056,Z5295,Z1056,Z1056⟩,⟨(R u7 Z1997 7),Z7418,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u71 Z320 71),(R (R Z4864 u42 42) u106 106),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1224,Z5591,Z1224,Z1224⟩,⟨Z2306,(R (R Z7723 u44 44) u108 108),Z2306,Z2306⟩,Z3500⟩,⟨⟨Z546,Z5032,Z546,Z546⟩,⟨(R u127 Z1598 127),(R (R Z5762 u42 42) u106 106),(R u127 Z1598 127),(R u127 Z1598 127)⟩,(R u121 Z2538 121),Z3809⟩,⟨⟨Z774,(R (R (R Z5154 u42 42) u84 84) u106 106),Z774,Z774⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z6878 u44 44) u108 108),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2749,(R Z4144 u84 84)⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z4747,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1082,(R (R Z5454 u42 42) u106 106),Z1082,Z1082⟩,⟨Z2042,(R (R (R Z7497 u44 44) u82 82) u108 108),Z2042,Z2042⟩,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z337 7),(R Z4913 u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1365 u28 28),Z5620,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2345 u125 125),(R (R Z7812 u44 44) u108 108),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3613⟩,⟨⟨Z628,(R Z5065 u84 84),Z628,Z628⟩,⟨(R u65 Z1694 65),(R (R Z5783 u42 42) u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2598,Z3854⟩,⟨⟨Z803,Z5217,Z803,Z803⟩,⟨Z1893,(R (R Z6978 u44 44) u108 108),Z1893,Z1893⟩,(R u126 Z2813 126),Z4242⟩⟩,⟨⟨⟨Z162,Z4780,Z162,Z162⟩,⟨(R u7 Z1139 7),(R (R Z5511 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2073,Z7581,Z2073,Z2073⟩,Z3335⟩,⟨⟨(R u71 Z369 71),Z4955,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1447,(R (R Z5664 u42 42) u106 106),Z1447,Z1447⟩,(R u127 Z2430 127),Z3716⟩,⟨⟨(R u74 Z683 74),(R Z5104 u84 84),(R u74 Z683 74),(R u74 Z683 74)⟩,⟨Z1744,Z6716,Z1744,Z1744⟩,Z2649,Z3974⟩,⟨⟨Z871,Z5241,Z871,Z871⟩,⟨Z1931,(R (R Z7213 u52 52) u82 82),Z1931,Z1931⟩,(R u127 Z2856 127),(R (R Z4430 u42 42) u106 106)⟩⟩,⟨⟨⟨Z268,Z4838,Z268,Z268⟩,⟨Z1182,(R (R Z5549 u42 42) u106 106),Z1182,Z1182⟩,⟨(R u121 Z2125 121),(R (R Z7663 u44 44) u108 108),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3388⟩,⟨⟨Z503,Z4989,Z503,Z503⟩,⟨(R u62 (R u30 Z1516 30) 62),(R (R Z5712 u42 42) u106 106),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,(R (R Z2478 u46 46) u64 64),Z3764⟩,⟨⟨(R u71 Z733 71),(R Z5127 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1788,(R Z6816 u52 52),Z1788,Z1788⟩,Z2703,Z4038⟩,⟨⟨(R Z966 u84 84),(R (R Z5272 u42 42) u106 106),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1969,(R (R Z7283 u44 44) u108 108),Z1969,Z1969⟩,Z2905,(R (R Z4515 u42 42) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4564 u42 42) u106 106),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z973,Z5279,Z973,Z973⟩,⟨Z1975,(R Z7330 u52 52),Z1975,Z1975⟩,Z2916⟩,⟨⟨Z288,Z4844,Z288,Z288⟩,⟨Z1198,Z5568,Z1198,Z1198⟩,⟨Z2207,(R (R Z7678 u44 44) u108 108),Z2207,Z2207⟩,Z3436⟩,⟨⟨Z518,(R (R Z5012 u42 42) u106 106),Z518,Z518⟩,⟨Z1564,Z5725,Z1564,Z1564⟩,Z2495,Z3782⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5138 u42 42) u84 84) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1799,(R Z6837 u52 52),Z1799,Z1799⟩,(R Z2714 u84 84),(R (R Z4081 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4682,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1067,Z5308,Z1067,Z1067⟩,⟨(R u71 Z2016 71),(R (R Z7440 u44 44) u108 108),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R (R (R u121 (R Z2964 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z326 71),Z4887,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1232,Z5604,Z1232,Z1232⟩,⟨(R (R Z2319 u46 46) u61 61),(R (R Z7778 u44 44) u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3519⟩,⟨⟨(R (R (R Z572 u10 10) u28 28) u44 44),Z5048,(R (R (R Z572 u10 10) u28 28) u44 44),(R (R (R Z572 u10 10) u28 28) u44 44)⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z5769 u42 42) u106 106),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R u121 Z2548 121),Z3827⟩,⟨⟨Z782,(R Z5165 u84 84),Z782,Z782⟩,⟨Z1854,Z6901,Z1854,Z1854⟩,(R Z2766 u125 125),(R Z4170 u84 84)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4758 u42 42) u84 84) u106 106),Z88,Z88⟩,⟨Z1112,(R (R Z5467 u42 42) u106 106),Z1112,Z1112⟩,⟨Z2058,(R (R Z7520 u52 52) u82 82),Z2058,Z2058⟩,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z342 7),(R Z4919 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R Z1393 u89 89) u123 123),Z5634,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨(R u126 Z2384 126),(R Z7825 u52 52),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3641⟩,⟨⟨Z644,(R Z5088 u84 84),Z644,Z644⟩,⟨(R u65 Z1703 65),Z5809,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2612 u82 82) u122 122),Z3862⟩,⟨⟨Z809,(R (R Z5225 u42 42) u106 106),Z809,Z809⟩,⟨Z1905,(R (R Z7012 u44 44) u108 108),Z1905,Z1905⟩,Z2825,(R (R Z4330 u42 42) u106 106)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z4811,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1148 7),Z5536,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2078,(R (R Z7608 u44 44) u108 108),Z2078,Z2078⟩,Z3353⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z4961,(R u74 (R u65 Z418 65) 74),(R u74 (R u65 Z418 65) 74)⟩,⟨Z1461,(R (R Z5669 u42 42) u106 106),Z1461,Z1461⟩,(R u127 Z2439 127),Z3737⟩,⟨⟨(R u74 Z696 74),(R Z5111 u84 84),(R u74 Z696 74),(R u74 Z696 74)⟩,⟨(R Z1760 u106 106),(R Z6779 u82 82),(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R Z2660 u123 123),Z3998⟩,⟨⟨Z887,Z5251,Z887,Z887⟩,⟨Z1953,Z7243,Z1953,Z1953⟩,(R u127 Z2865 127),Z4450⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4579 u42 42) u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1023,Z5283,Z1023,Z1023⟩,⟨(R u7 Z1986 7),(R Z7390 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R Z2925 u128 128)⟩,⟨⟨Z294,(R (R Z4849 u42 42) u106 106),Z294,Z294⟩,⟨Z1205,Z5578,Z1205,Z1205⟩,⟨Z2228,(R (R Z7708 u44 44) u108 108),Z2228,Z2228⟩,Z3469⟩,⟨⟨Z535,(R (R Z5016 u42 42) u106 106),Z535,Z535⟩,⟨(R u127 Z1586 127),Z5748,(R u127 Z1586 127),(R u127 Z1586 127)⟩,(R (R Z2505 u108 108) u128 128),Z3787⟩,⟨⟨(R u71 Z751 71),(R Z5146 u84 84),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1816,(R (R Z6859 u44 44) u108 108),Z1816,Z1816⟩,(R Z2718 u84 84),Z4108⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4722,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1074,Z5424,Z1074,Z1074⟩,⟨(R u71 Z2022 71),(R (R Z7464 u44 44) u108 108),(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3032 57)⟩,⟨⟨(R u71 Z330 71),(R Z4904 u84 84),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1250 57),(R (R Z5609 u42 42) u106 106),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2328,(R (R Z7799 u44 44) u108 108),Z2328,Z2328⟩,Z3545⟩,⟨⟨(R u74 Z583 74),(R Z5058 u84 84),(R u74 Z583 74),(R u74 Z583 74)⟩,⟨(R u92 Z1649 92),(R (R Z5774 u42 42) u106 106),(R u92 Z1649 92),(R u92 Z1649 92)⟩,Z2560,Z3831⟩,⟨⟨Z791,(R Z5187 u84 84),Z791,Z791⟩,⟨(R Z1865 u108 108),(R (R Z6913 u44 44) u108 108),(R Z1865 u108 108),(R Z1865 u108 108)⟩,(R Z2771 u125 125),Z4206⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4769,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1126 u94 94),(R (R Z5471 u42 42) u106 106),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2064,(R (R (R Z7553 u44 44) u82 82) u108 108),Z2064,Z2064⟩,(R u127 (R (R Z3263 u123 123) u125 125) 127)⟩,⟨⟨(R u71 Z362 71),(R (R Z4927 u42 42) u106 106),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u92 Z1427 92),Z5645,(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R Z2396 u106 106),(R Z7835 u52 52),(R Z2396 u106 106),(R Z2396 u106 106)⟩,Z3651⟩,⟨⟨Z651,(R (R (R Z5092 u42 42) u84 84) u106 106),Z651,Z651⟩,⟨Z1718,Z5830,Z1718,Z1718⟩,(R Z2635 u52 52),Z3868⟩,⟨⟨(R u1 Z817 1),Z5231,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1920,(R (R (R Z7032 u44 44) u52 52) u108 108),Z1920,Z1920⟩,Z2832,(R (R Z4381 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4821,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1165 71),(R (R Z5542 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2082,(R (R Z7623 u44 44) u108 108),Z2082,Z2082⟩,Z3373⟩,⟨⟨(R u90 (R u74 Z469 74) 90),(R (R Z4969 u42 42) u106 106),(R u90 (R u74 Z469 74) 90),(R u90 (R u74 Z469 74) 90)⟩,⟨(R (R Z1497 u94 94) u125 125),Z5685,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u127 Z2444 127),Z3756⟩,⟨⟨(R u7 Z710 7),(R Z5116 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1764 u106 106),(R Z6791 u52 52),(R Z1764 u106 106),(R Z1764 u106 106)⟩,(R Z2665 u123 123),(R (R Z4011 u42 42) u106 106)⟩,⟨⟨Z926,Z5261,Z926,Z926⟩,⟨Z1957,Z7265,Z1957,Z1957⟩,Z2874,(R (R Z4474 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4594,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1051,Z5290,Z1051,Z1051⟩,⟨(R u7 Z1993 7),(R (R (R Z7407 u44 44) u82 82) u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R Z2930 u128 128)⟩,⟨⟨(R u7 Z317 7),(R (R Z4861 u42 42) u106 106),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1217,Z5587,Z1217,Z1217⟩,⟨(R (R Z2240 u108 108) u123 123),(R (R Z7719 u44 44) u108 108),(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,Z3489⟩,⟨⟨Z543,Z5023,Z543,Z543⟩,⟨(R u127 Z1594 127),(R (R Z5758 u42 42) u106 106),(R u127 Z1594 127),(R u127 Z1594 127)⟩,(R u57 Z2512 57),Z3805⟩,⟨⟨Z765,(R (R (R Z5151 u42 42) u84 84) u106 106),Z765,Z765⟩,⟨Z1822,(R (R Z6874 u44 44) u108 108),Z1822,Z1822⟩,(R (R Z2743 u54 54) u61 61),(R Z4138 u84 84)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4739,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u30 Z1078 30),Z5441,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨Z2035,(R (R Z7483 u44 44) u108 108),Z2035,Z2035⟩,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z334,(R Z4909 u84 84),Z334,Z334⟩,⟨(R Z1362 u28 28),(R (R Z5613 u42 42) u106 106),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2339,(R Z7806 u52 52),Z2339,Z2339⟩,Z3572⟩,⟨⟨Z599,(R Z5062 u84 84),Z599,Z599⟩,⟨(R u1 Z1672 1),(R (R Z5779 u42 42) u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3839⟩,⟨⟨Z799,(R (R Z5212 u42 42) u106 106),Z799,Z799⟩,⟨(R Z1870 u108 108),(R (R Z6942 u44 44) u108 108),(R Z1870 u108 108),(R Z1870 u108 108)⟩,(R u126 Z2807 126),Z4218⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4777,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1132 7),Z5495,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2070,(R (R (R (R Z7562 u44 44) u52 52) u82 82) u108 108),Z2070,Z2070⟩,Z3321⟩,⟨⟨(R u71 Z366 71),Z4934,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u92 (R u90 Z1436 90) 92),(R (R Z5653 u42 42) u106 106),(R u92 (R u90 Z1436 90) 92),(R u92 (R u90 Z1436 90) 92)⟩,⟨Z2405,(R Z7848 u52 52),Z2405,Z2405⟩,Z3665⟩,⟨⟨(R u74 Z679 74),(R Z5098 u84 84),(R u74 Z679 74),(R u74 Z679 74)⟩,⟨Z1735,Z5850,Z1735,Z1735⟩,Z2643,Z3939⟩,⟨⟨(R u65 Z856 65),Z5238,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1924,(R Z7200 u52 52),Z1924,Z1924⟩,(R u127 Z2853 127),Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4830,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5546 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),(R Z7630 u52 52),(R u57 Z2102 57),(R u57 Z2102 57)⟩,Z3382⟩,⟨⟨(R u90 (R u74 Z483 74) 90),Z4977,(R u90 (R u74 Z483 74) 90),(R u90 (R u74 Z483 74) 90)⟩,⟨(R u62 (R u30 Z1509 30) 62),(R (R Z5709 u42 42) u106 106),(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,Z2463,Z3761⟩,⟨⟨(R u7 Z719 7),(R Z5120 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1779,(R (R Z6804 u52 52) u82 82),Z1779,Z1779⟩,Z2697,Z4026⟩,⟨⟨Z958,(R (R Z5269 u42 42) u106 106),Z958,Z958⟩,⟨Z1965,(R (R Z7274 u44 44) u108 108),Z1965,Z1965⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4494⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4610,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1058,Z5296,Z1058,Z1058⟩,⟨(R u71 Z2007 71),(R (R Z7419 u44 44) u108 108),(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u71 Z321 71),(R (R Z4865 u42 42) u106 106),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1228,Z5594,Z1228,Z1228⟩,⟨Z2308,(R (R Z7727 u44 44) u108 108),Z2308,Z2308⟩,Z3501⟩,⟨⟨Z551,Z5038,Z551,Z551⟩,⟨Z1600,(R (R Z5764 u42 42) u106 106),Z1600,Z1600⟩,(R u121 Z2541 121),Z3823⟩,⟨⟨Z776,(R (R (R Z5155 u42 42) u84 84) u106 106),Z776,Z776⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R (R Z6879 u44 44) u52 52) u108 108),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,Z2757,(R Z4146 u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4751 u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u30 Z1087 30),Z5458,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z2044,(R (R Z7499 u52 52) u82 82),Z2044,Z2044⟩,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩,⟨⟨(R u7 Z338 7),(R Z4914 u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1366 u28 28),Z5622,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2346 u125 125),(R (R (R Z7813 u44 44) u52 52) u108 108),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3619⟩,⟨⟨Z629,(R Z5066 u84 84),Z629,Z629⟩,⟨(R u65 Z1695 65),(R (R Z5784 u42 42) u106 106),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2607 u122 122),Z3858⟩,⟨⟨Z804,Z5218,Z804,Z804⟩,⟨Z1899,(R Z6980 u52 52),Z1899,Z1899⟩,(R u126 Z2815 126),Z4246⟩⟩,⟨⟨⟨Z163,Z4781,Z163,Z163⟩,⟨(R u7 Z1141 7),Z5515,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2074,(R (R Z7584 u44 44) u108 108),Z2074,Z2074⟩,Z3337⟩,⟨⟨(R u71 Z370 71),(R (R Z4956 u42 42) u106 106),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u30 Z1449 30),(R (R Z5665 u42 42) u106 106),(R u30 Z1449 30),(R u30 Z1449 30)⟩,(R u127 Z2433 127),Z3719⟩,⟨⟨(R u74 Z685 74),(R (R (R Z5105 u42 42) u84 84) u106 106),(R u74 Z685 74),(R u74 Z685 74)⟩,⟨Z1750,(R (R Z6727 u44 44) u108 108),Z1750,Z1750⟩,Z2651,(R Z3978 u84 84)⟩,⟨⟨Z877,Z5243,Z877,Z877⟩,⟨Z1937,Z7216,Z1937,Z1937⟩,Z2857,(R (R Z4431 u42 42) u106 106)⟩⟩,⟨⟨⟨Z269,(R (R Z4839 u42 42) u106 106),Z269,Z269⟩,⟨Z1193,Z5553,Z1193,Z1193⟩,⟨(R u121 Z2126 121),(R Z7665 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3422⟩,⟨⟨Z509,(R (R Z4992 u42 42) u106 106),Z509,Z509⟩,⟨(R u62 (R u30 Z1520 30) 62),(R (R Z5713 u42 42) u106 106),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,(R (R (R Z2480 u44 44) u46 46) u64 64),Z3775⟩,⟨⟨(R u71 Z736 71),(R (R (R Z5128 u42 42) u84 84) u106 106),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1792,(R (R Z6825 u44 44) u108 108),Z1792,Z1792⟩,Z2704,Z4042⟩,⟨⟨(R Z967 u84 84),(R (R Z5273 u42 42) u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1971,(R (R Z7287 u44 44) u108 108),Z1971,Z1971⟩,Z2908,Z4542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4570 u42 42) u106 106),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,Z5280,Z976,Z976⟩,⟨Z1976,(R (R Z7349 u44 44) u108 108),Z1976,Z1976⟩,Z2917⟩,⟨⟨Z289,Z4845,Z289,Z289⟩,⟨Z1200,Z5570,Z1200,Z1200⟩,⟨(R Z2210 u44 44),(R Z7680 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3437⟩,⟨⟨Z519,(R (R Z5013 u42 42) u106 106),Z519,Z519⟩,⟨Z1581,Z5730,Z1581,Z1581⟩,(R (R Z2501 u108 108) u128 128),Z3783⟩,⟨⟨(R u71 Z746 71),(R Z5139 u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1813,Z6838,Z1813,Z1813⟩,(R Z2715 u84 84),(R (R Z4082 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4698,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,Z5420,Z1070,Z1070⟩,⟨(R u71 Z2018 71),(R Z7442 u52 52),(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z327 71),Z4896,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1233 u84 84),Z5605,(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨(R (R Z2320 u46 46) u61 61),(R (R Z7787 u44 44) u108 108),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3521⟩,⟨⟨(R u74 Z573 74),Z5049,(R u74 Z573 74),(R u74 Z573 74)⟩,⟨(R u92 Z1637 92),(R (R Z5770 u42 42) u106 106),(R u92 Z1637 92),(R u92 Z1637 92)⟩,(R u121 Z2550 121),Z3828⟩,⟨⟨Z783,(R Z5170 u84 84),Z783,Z783⟩,⟨Z1856,Z6909,Z1856,Z1856⟩,(R Z2767 u125 125),(R Z4178 u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4761 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R (R Z5468 u42 42) u106 106),Z1118,Z1118⟩,⟨Z2059,(R (R (R Z7542 u44 44) u82 82) u108 108),Z2059,Z2059⟩,(R (R u127 (R (R Z3259 u123 123) u125 125) 127) u128 128)⟩,⟨⟨(R u7 Z343 7),Z4922,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5635,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u126 Z2388 126),(R (R Z7827 u44 44) u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3642⟩,⟨⟨Z646,(R Z5089 u84 84),Z646,Z646⟩,⟨(R u65 Z1704 65),Z5812,(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2613,Z3863⟩,⟨⟨Z810,Z5228,Z810,Z810⟩,⟨Z1908,(R (R Z7018 u44 44) u108 108),Z1908,Z1908⟩,Z2826,Z4334⟩⟩,⟨⟨⟨(R Z191 u84 84),Z4813,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u71 Z1158 71),Z5537,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2079,(R (R Z7614 u44 44) u108 108),Z2079,Z2079⟩,Z3355⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z4962,(R u74 (R u65 Z422 65) 74),(R u74 (R u65 Z422 65) 74)⟩,⟨Z1487,(R (R Z5670 u42 42) u106 106),Z1487,Z1487⟩,Z2440,Z3738⟩,⟨⟨(R Z702 u94 94),(R Z5112 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1761,Z6780,Z1761,Z1761⟩,(R Z2661 u123 123),Z4002⟩,⟨⟨(R Z888 u26 26),Z5254,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1954,(R (R Z7244 u44 44) u108 108),Z1954,Z1954⟩,(R u127 Z2866 127),Z4458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4580 u42 42) u106 106),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1032,Z5285,Z1032,Z1032⟩,⟨(R u7 Z1987 7),(R (R (R Z7393 u44 44) u52 52) u108 108),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2926 u128 128)⟩,⟨⟨Z295,Z4854,Z295,Z295⟩,⟨Z1207,Z5579,Z1207,Z1207⟩,⟨(R (R Z2236 u108 108) u123 123),(R Z7710 u52 52),(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,Z3471⟩,⟨⟨Z538,(R (R Z5017 u42 42) u106 106),Z538,Z538⟩,⟨(R u127 Z1588 127),(R (R Z5754 u42 42) u106 106),(R u127 Z1588 127),(R u127 Z1588 127)⟩,(R (R Z2506 u108 108) u128 128),Z3789⟩,⟨⟨Z754,(R (R (R Z5148 u42 42) u84 84) u106 106),Z754,Z754⟩,⟨Z1817,(R Z6861 u52 52),Z1817,Z1817⟩,Z2735,Z4112⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4733 u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1075,Z5427,Z1075,Z1075⟩,⟨(R u71 Z2023 71),(R (R Z7470 u44 44) u108 108),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u71 Z331 71),(R Z4906 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1251 57),(R (R Z5610 u42 42) u106 106),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2332,(R Z7801 u52 52),Z2332,Z2332⟩,Z3546⟩,⟨⟨(R u92 (R u74 Z584 74) 92),(R Z5059 u84 84),(R u92 (R u74 Z584 74) 92),(R u92 (R u74 Z584 74) 92)⟩,⟨(R (R Z1656 u94 94) u128 128),(R (R Z5775 u42 42) u106 106),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3833⟩,⟨⟨Z794,(R Z5188 u84 84),Z794,Z794⟩,⟨(R Z1866 u108 108),Z6919,(R Z1866 u108 108),(R Z1866 u108 108)⟩,(R u126 Z2800 126),(R (R Z4213 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4772,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z1127 u82 82) u94 94),Z5476,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2067,(R (R (R Z7557 u44 44) u82 82) u108 108),Z2067,Z2067⟩,Z3317⟩,⟨⟨(R u71 Z363 71),Z4931,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u92 Z1430 92),Z5647,(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2401,(R (R (R Z7838 u44 44) u52 52) u108 108),Z2401,Z2401⟩,Z3656⟩,⟨⟨Z652,(R Z5093 u84 84),Z652,Z652⟩,⟨Z1724,Z5835,Z1724,Z1724⟩,(R Z2637 u52 52),Z3875⟩,⟨⟨(R u1 Z823 1),Z5232,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1921,Z7182,Z1921,Z1921⟩,Z2848,(R (R Z4384 u42 42) u106 106)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4824,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1167 71),(R (R Z5543 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2083,(R Z7625 u52 52),Z2083,Z2083⟩,Z3375⟩,⟨⟨(R u90 (R u74 Z472 74) 90),Z4974,(R u90 (R u74 Z472 74) 90),(R u90 (R u74 Z472 74) 90)⟩,⟨(R (R (R Z1498 u89 89) u94 94) u125 125),Z5691,(R (R (R Z1498 u89 89) u94 94) u125 125),(R (R (R Z1498 u89 89) u94 94) u125 125)⟩,(R u127 Z2446 127),Z3758⟩,⟨⟨(R u7 Z713 7),(R (R (R Z5117 u42 42) u84 84) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1765,(R Z6794 u82 82),Z1765,Z1765⟩,Z2693,Z4014⟩,⟨⟨Z932,Z5264,Z932,Z932⟩,⟨Z1961,Z7266,Z1961,Z1961⟩,Z2878,(R (R Z4475 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4598,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1053,Z5293,Z1053,Z1053⟩,⟨(R u7 Z1995 7),(R (R Z7409 u52 52) u82 82),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u71 Z318 71),(R (R Z4862 u42 42) u106 106),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1222,(R (R Z5588 u42 42) u106 106),Z1222,Z1222⟩,⟨(R Z2241 u123 123),Z7720,(R Z2241 u123 123),(R Z2241 u123 123)⟩,Z3491⟩,⟨⟨Z544,Z5025,Z544,Z544⟩,⟨(R u127 Z1595 127),(R (R Z5759 u42 42) u106 106),(R u127 Z1595 127),(R u127 Z1595 127)⟩,(R u57 Z2518 57),Z3806⟩,⟨⟨Z770,(R (R (R Z5152 u42 42) u84 84) u106 106),Z770,Z770⟩,⟨Z1825,Z6875,Z1825,Z1825⟩,(R (R Z2744 u54 54) u61 61),(R Z4142 u84 84)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4741 u42 42) u106 106),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1079,(R (R Z5444 u42 42) u106 106),Z1079,Z1079⟩,⟨Z2036,(R (R (R Z7484 u44 44) u52 52) u108 108),Z2036,Z2036⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z335 7),(R Z4910 u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1363 u28 28),(R (R Z5614 u42 42) u106 106),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2342 u125 125),(R (R Z7808 u44 44) u108 108),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3579⟩,⟨⟨Z609,(R (R (R Z5063 u42 42) u84 84) u106 106),Z609,Z609⟩,⟨(R u65 Z1689 65),(R (R Z5780 u42 42) u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2587,Z3840⟩,⟨⟨Z800,Z5215,Z800,Z800⟩,⟨Z1871,(R (R (R Z6955 u44 44) u82 82) u108 108),Z1871,Z1871⟩,(R u126 Z2809 126),Z4222⟩⟩,⟨⟨⟨Z141,Z4778,Z141,Z141⟩,⟨(R u7 Z1135 7),Z5496,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2071,(R (R (R Z7563 u44 44) u82 82) u108 108),Z2071,Z2071⟩,Z3326⟩,⟨⟨(R u71 Z367 71),Z4935,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u92 Z1439 92),Z5661,(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R Z2426 u63 63),(R (R (R Z7849 u44 44) u52 52) u108 108),(R Z2426 u63 63),(R Z2426 u63 63)⟩,Z3666⟩,⟨⟨Z680,(R Z5100 u84 84),Z680,Z680⟩,⟨Z1739,Z5864,Z1739,Z1739⟩,Z2645,Z3947⟩,⟨⟨(R (R Z859 u82 82) u89 89),Z5239,(R (R Z859 u82 82) u89 89),(R (R Z859 u82 82) u89 89)⟩,⟨Z1925,(R Z7204 u82 82),Z1925,Z1925⟩,Z2854,Z4422⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4834,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1174 71),(R (R Z5547 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2121 121),(R (R Z7639 u44 44) u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3384⟩,⟨⟨(R (R u74 Z488 74) u106 106),(R (R Z4981 u42 42) u106 106),(R (R u74 Z488 74) u106 106),(R (R u74 Z488 74) u106 106)⟩,⟨(R u62 (R u30 Z1510 30) 62),(R (R Z5710 u42 42) u106 106),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,(R (R (R Z2475 u44 44) u46 46) u64 64),Z3762⟩,⟨⟨(R u7 Z722 7),(R Z5123 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1782,Z6806,Z1782,Z1782⟩,Z2698,Z4030⟩,⟨⟨Z961,(R (R Z5270 u42 42) u106 106),Z961,Z961⟩,⟨Z1966,Z7278,Z1966,Z1966⟩,(R (R Z2902 u54 54) u64 64),Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4614,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1060,Z5301,Z1060,Z1060⟩,⟨(R u71 Z2010 71),(R Z7421 u52 52),(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u71 Z322 71),(R (R Z4866 u42 42) u106 106),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1229 u84 84),(R (R Z5598 u42 42) u106 106),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2313,(R (R (R Z7728 u44 44) u52 52) u108 108),Z2313,Z2313⟩,Z3505⟩,⟨⟨(R (R (R Z569 u10 10) u28 28) u44 44),Z5042,(R (R (R Z569 u10 10) u28 28) u44 44),(R (R (R Z569 u10 10) u28 28) u44 44)⟩,⟨Z1606,(R (R Z5765 u42 42) u106 106),Z1606,Z1606⟩,(R u121 Z2542 121),Z3824⟩,⟨⟨Z777,(R Z5158 u84 84),Z777,Z777⟩,⟨Z1845,(R (R Z6880 u44 44) u108 108),Z1845,Z1845⟩,Z2758,(R (R (R Z4150 u42 42) u84 84) u106 106)⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),(R Z4754 u84 84),(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1088,(R (R Z5464 u42 42) u106 106),Z1088,Z1088⟩,⟨Z2047,(R (R (R Z7508 u44 44) u82 82) u108 108),Z2047,Z2047⟩,(R u126 Z3207 126)⟩,⟨⟨(R u7 Z339 7),(R Z4915 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u92 Z1372 92),Z5625,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R Z2347 u125 125),(R (R Z7814 u44 44) u108 108),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3620⟩,⟨⟨Z631,(R Z5068 u84 84),Z631,Z631⟩,⟨(R u65 Z1698 65),(R (R Z5786 u42 42) u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R (R Z2608 u82 82) u122 122),Z3859⟩,⟨⟨Z805,Z5220,Z805,Z805⟩,⟨Z1900,(R (R Z6988 u44 44) u108 108),Z1900,Z1900⟩,(R u126 Z2816 126),Z4248⟩⟩,⟨⟨⟨Z164,Z4782,Z164,Z164⟩,⟨(R u7 Z1143 7),Z5519,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2075,(R Z7586 u52 52),Z2075,Z2075⟩,Z3339⟩,⟨⟨Z386,Z4958,Z386,Z386⟩,⟨(R u30 Z1450 30),(R (R Z5666 u42 42) u106 106),(R u30 Z1450 30),(R u30 Z1450 30)⟩,Z2434,Z3722⟩,⟨⟨(R u74 Z689 74),(R Z5107 u84 84),(R u74 Z689 74),(R u74 Z689 74)⟩,⟨Z1754,(R (R Z6760 u44 44) u108 108),Z1754,Z1754⟩,Z2652,Z3982⟩,⟨⟨Z880,Z5244,Z880,Z880⟩,⟨(R (R Z1945 u46 46) u54 54),(R (R Z7223 u44 44) u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,(R u127 Z2859 127),(R (R Z4432 u42 42) u106 106)⟩⟩,⟨⟨⟨Z270,Z4840,Z270,Z270⟩,⟨Z1194,Z5560,Z1194,Z1194⟩,⟨(R u121 Z2128 121),(R (R Z7669 u44 44) u108 108),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3425⟩,⟨⟨Z512,(R (R Z5002 u42 42) u106 106),Z512,Z512⟩,⟨(R u30 (R Z1521 u26 26) 30),(R (R Z5714 u42 42) u106 106),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,Z2482,Z3776⟩,⟨⟨(R u71 Z739 71),(R Z5129 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1794,Z6834,Z1794,Z1794⟩,Z2706,Z4064⟩,⟨⟨(R Z968 u84 84),(R (R Z5274 u42 42) u106 106),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1972,(R (R (R Z7288 u44 44) u52 52) u108 108),Z1972,Z1972⟩,Z2910,(R (R Z4554 u42 42) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24532 ok24532)
