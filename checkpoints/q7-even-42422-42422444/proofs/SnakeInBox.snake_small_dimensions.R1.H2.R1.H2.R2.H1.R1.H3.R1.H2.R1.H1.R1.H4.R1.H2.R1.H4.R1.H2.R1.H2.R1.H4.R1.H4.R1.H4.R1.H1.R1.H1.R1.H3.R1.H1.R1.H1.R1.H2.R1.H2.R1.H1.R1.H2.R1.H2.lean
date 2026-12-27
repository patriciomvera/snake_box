import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s42160 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3162463) (lf 972891876104011856) (lf 90117)) (node (lf 12819095703) (lf 1117021359509012586) (lf 12819095703) (lf 12819095703)) (node (lf 12685058205) (lf 981901273039814740) (lf 12685058205) (lf 12685058205)) (node (lf 53332622901328) (lf 111063023042568) (lf 53332622901328) (lf 53332622901328))) (node (node (lf 1663115) (lf 1053936880133685292) (lf 1663115) (lf 1663115)) (node (lf 15369347237) (lf 9150638988642703196188) (lf 15369347237) (lf 15369347237)) (node (lf 14295801989) (lf 9150666047623862812768) (lf 14295801989) (lf 14295801989)) (node (lf 62129454243941) (lf 828755799320117260) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812127763) (lf 105558888153099) (lf 1812127763) (lf 1812127763)) (node (lf 103915460059301) (lf 8412580087702768582708) (lf 103915460059301) (lf 103915460059301)) (node (lf 7449862223) (lf 134700510019610) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 7453340372176197894166) (lf 2007219) (lf 2007219))) (node (node (lf 50031738707987) (lf 123154631229526) (lf 50031738707987) (lf 50031738707987)) (node (lf 483379) (lf 9150566947541339553850) (lf 483379) (lf 483379)) (node (lf 1777753) (lf 134703328641092) (lf 1777753) (lf 1777753)) (node (lf 3211535) (lf 909828290939273254) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1204359) (lf 94567328481287) (lf 1204359) (lf 1204359)) (node (lf 10805829789) (lf 7084360458003596869660) (lf 10805829789) (lf 10805829789)) (node (lf 864796144299262110) (lf 8486529211176512684116) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 1859683) (lf 5682263784414951669772) (lf 1859683) (lf 1859683))) (node (node (lf 774698310208405636) (lf 98965375336500) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879637157) (lf 8265006130714777223212) (lf 11879637157) (lf 11879637157)) (node (lf 1035941177349128326) (lf 134701583253512) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207851638955) (lf 101164465848332) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 29139004465157) (lf 1080969471201902603) (lf 29139004465157) (lf 29139004465157)) (node (lf 3288719403) (lf 8486457135990288580660) (lf 3288719403) (lf 3288719403)) (node (lf 16174948559) (lf 1103492970386636836) (lf 16174948559) (lf 16174948559)) (node (lf 7986798679) (lf 7010555466210603302938) (lf 7986798679) (lf 7986798679))) (node (node (lf 8043492070650799079562) (lf 1008926172627337306) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 103915996995749) (lf 8043735284817523802176) (lf 103915996995749) (lf 103915996995749)) (node (lf 1794139) (lf 16442572904) (lf 1794139) (lf 1794139)) (node (lf 3293467) (lf 792726999885283370) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483134469) (lf 1026906486276390940) (lf 2483134469) (lf 2483134469)) (node (lf 8265006124671624773776) (lf 8486367050803601473564) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869298094524989600) (lf 1035951066443415638) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15772442819) (lf 5903633720499123699724) (lf 15772442819) (lf 15772442819))) (node (node (lf 1695889) (lf 1116991671687872519) (lf 1695889) (lf 1695889)) (node (lf 58827831894059) (lf 8855392013067104190508) (lf 58827831894059) (lf 58827831894059)) (node (lf 58829979623499) (lf 1103478675124649996) (lf 58829979623499) (lf 58829979623499)) (node (lf 62129856897103) (lf 7453205263087864905748) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 14295670933) (lf 131950724382796) (lf 14295670933) (lf 14295670933)) (node (lf 855780697969082534) (lf 9150566944242804670516) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14295916739) (lf 134702523826218) (lf 14295916739) (lf 14295916739)) (node (lf 2007229) (lf 7453250305681208459296) (lf 2007229) (lf 2007229))) (node (node (lf 86322065875085) (lf 1035951068658057312) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953526453) (lf 9150593972437638709312) (lf 12953526453) (lf 12953526453)) (node (lf 999920078253801626) (lf 855766396733407240) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195179) (lf 7453340386469849055280) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1237127) (lf 94567060308012) (lf 1237127) (lf 1237127)) (node (lf 1351717) (lf 1080949679992782876) (lf 1351717) (lf 1351717)) (node (lf 14161633475) (lf 8486529214475047567450) (lf 14161633475) (lf 14161633475)) (node (lf 1099008066820014244) (lf 693631315811188748) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 3288473609) (lf 1035930175722176523) (lf 3288473609) (lf 3288473609)) (node (lf 8633859947400709554314) (lf 8634085127377715462188) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 42336231399437) (lf 1103472078725873686) (lf 42336231399437) (lf 42336231399437)) (node (lf 132507057660081) (lf 828747003898052630) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 14564139159) (lf 1026937272601968724) (lf 14564139159) (lf 14564139159)) (node (lf 12953460909) (lf 864793388808405050) (lf 12953460909) (lf 12953460909)) (node (lf 121510330671253) (lf 134703329247300) (lf 121510330671253) (lf 121510330671253)) (node (lf 3252619) (lf 7010528450110397169700) (lf 3252619) (lf 3252619))) (node (node (lf 2214846487) (lf 1080989264223535204) (lf 2214846487) (lf 2214846487)) (node (lf 105015911276715) (lf 125351037157452) (lf 105015911276715) (lf 105015911276715)) (node (lf 12913153249393756454942) (lf 765703198936973320) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3162439) (lf 108864000081990) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 286731) (lf 3309929) (lf 286731) (lf 286731)) (node (lf 1318945) (lf 1117024657037197323) (lf 1318945) (lf 1318945)) (node (lf 4362592315) (lf 1053958868151484500) (lf 4362592315) (lf 4362592315)) (node (lf 123710025212113) (lf 12348932104) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 42334217674757) (lf 1116987274916986924) (lf 42334217674757) (lf 42334217674757)) (node (lf 99517413499013) (lf 8264952087519248678956) (lf 99517413499013) (lf 99517413499013)) (node (lf 1630279) (lf 9150639028225121796196) (lf 1630279) (lf 1630279)) (node (lf 1621357445551800420) (lf 7453250294686092181516) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 10403094675) (lf 1008911876090232843) (lf 10403094675) (lf 10403094675)) (node (lf 97318390243469) (lf 954862082686812212) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 1103486373048336416) (lf 13893198023) (lf 13893198023)) (node (lf 1859795) (lf 828750302701420570) (lf 1859795) (lf 1859795))) (node (node (lf 85232590957989897410068490) (lf 126452897726550) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12148170915) (lf 9150593969139103825978) (lf 12148170915) (lf 12148170915)) (node (lf 66526963769429) (lf 134703462809670) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326223) (lf 7305766428382346068006) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1335435) (lf 136348502523915) (lf 1335435) (lf 1335435)) (node (lf 15100813471) (lf 8264952078723155656732) (lf 15100813471) (lf 15100813471)) (node (lf 4362584096) (lf 8634112170965712289876) (lf 4362584096) (lf 4362584096)) (node (lf 7181492323) (lf 6272559594774731063308) (lf 7181492323) (lf 7181492323))) (node (node (lf 253969) (lf 1008905281906409524) (lf 253969) (lf 253969)) (node (lf 101166882275492) (lf 954857684640301100) (lf 101166882275492) (lf 101166882275492)) (node (lf 14564335813) (lf 134703328296968) (lf 14564335813) (lf 14564335813)) (node (lf 1062978719843958954) (lf 7453376395475658784780) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 10182981046450943836164) (lf 1116998270033264704) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 3154468903) (lf 981883680853770292) (lf 3154468903) (lf 3154468903)) (node (lf 16174948497) (lf 134701181108260) (lf 16174948497) (lf 16174948497)) (node (lf 16712130791) (lf 936849887898239002) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 1035947770391609434) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759956) (lf 8855392024062220468288) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 51683154083866) (lf 738667307118723080) (lf 51683154083866) (lf 51683154083866)) (node (lf 3277089) (lf 101166479114282) (lf 3277089) (lf 3277089)))) (node (node (node (lf 4630814725) (lf 1080949681804935196) (lf 4630814725) (lf 4630814725)) (node (lf 6644080675) (lf 1053928081825824796) (lf 6644080675) (lf 6644080675)) (node (lf 5570601027) (lf 1035953265466703958) (lf 5570601027) (lf 5570601027)) (node (lf 57731139264581) (lf 7453160222693544607756) (lf 57731139264581) (lf 57731139264581))) (node (node (lf 1302663) (lf 864793392096739386) (lf 1302663) (lf 1302663)) (node (lf 90068884532267570048622602) (lf 1026915279752052780) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 99740291233317385788735498) (lf 1103492968776024076) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503521126143666798638) (lf 7453232284685629177876) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 117110136283269) (lf 136348770959436) (lf 117110136283269) (lf 117110136283269)) (node (lf 35737416605713) (lf 8855446060660679245876) (lf 35737416605713) (lf 35737416605713)) (node (lf 981901281160872082) (lf 1103500667370799146) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 134156258083004) (lf 909828290536620064) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 103914654638221) (lf 1053965467436007520) (lf 103914654638221) (lf 103914654638221)) (node (lf 16711622837) (lf 9150611986836148224064) (lf 16711622837) (lf 16711622837)) (node (lf 14832853205) (lf 855768595756695560) (lf 14832853205) (lf 14832853205)) (node (lf 3178801) (lf 909823888732012592) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1188959098322862084) (lf 954857684640038923) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 29140078338053) (lf 8486511165991677591580) (lf 29140078338053) (lf 29140078338053)) (node (lf 55530505150531) (lf 9150621008329054142554) (lf 55530505150531) (lf 55530505150531)) (node (lf 61029942616103) (lf 7231844329804901122060) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 5436219409) (lf 1080966174479351866) (lf 5436219409) (lf 5436219409)) (node (lf 1417261) (lf 9150611975841031946284) (lf 1417261) (lf 1417261)) (node (lf 42336164282380) (lf 1103486372377247766) (lf 42336164282380) (lf 42336164282380)) (node (lf 16174940336) (lf 7453223278585886048278) (lf 16174940336) (lf 16174940336))) (node (node (lf 14564139169) (lf 1053958868151468043) (lf 14564139169) (lf 14564139169)) (node (lf 132504104607917) (lf 954865381355978810) (lf 132504104607917) (lf 132504104607917)) (node (lf 9003002017000365523092) (lf 134704671424600) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3326211) (lf 7453277329477995986980) (lf 3326211) (lf 3326211))) (node (node (lf 4228112411) (lf 1117018061242564708) (lf 4228112411) (lf 4228112411)) (node (lf 855787295844221082) (lf 1117012562409111628) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101321435) (lf 91266847391752) (lf 15101321435) (lf 15101321435)) (node (lf 3293511) (lf 999917876880851032) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 548899) (lf 3260783) (lf 548899) (lf 548899)) (node (lf 53328528777233) (lf 7822194192156302082076) (lf 53328528777233) (lf 53328528777233)) (node (lf 4362592287) (lf 8412697198885266473044) (lf 4362592287) (lf 4362592287)) (node (lf 123710025113761) (lf 909834881834975240) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 81000834017446539126980612) (lf 864790093830291508) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1368103) (lf 8855247897879028072492) (lf 1368103) (lf 1368103)) (node (lf 56630687948871) (lf 9150666050922397696102) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925227) (lf 765688909446594572) (lf 1925227) (lf 1925227))) (node (node (lf 12013723795) (lf 1026926277485690944) (lf 12013723795) (lf 12013723795)) (node (lf 130303739076749) (lf 1035926877187440692) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 1103503965234642976) (lf 1712209) (lf 1712209)) (node (lf 2040053) (lf 7969714100451206758426) (lf 2040053) (lf 2040053))) (node (node (lf 102814874558611) (lf 131950455947350) (lf 102814874558611) (lf 102814874558611)) (node (lf 837768498751226002) (lf 8855473085556978401338) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 15101272277) (lf 134703731294282) (lf 15101272277) (lf 15101272277)) (node (lf 3277077) (lf 7674755353052736733222) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1597603) (lf 864776894657298443) (lf 1597603) (lf 1597603)) (node (lf 15100813469) (lf 8855247889082935050268) (lf 15100813469) (lf 15100813469)) (node (lf 106115691421857) (lf 9150639019429028773972) (lf 106115691421857) (lf 106115691421857)) (node (lf 7181459491) (lf 7231790286609372577804) (lf 7181459491) (lf 7181459491))) (node (node (lf 385035) (lf 1035926877187244043) (lf 385035) (lf 385035)) (node (lf 12349472934) (lf 1035922479140929580) (lf 12349472934) (lf 12349472934)) (node (lf 14497136836) (lf 134704670638088) (lf 14497136836) (lf 14497136836)) (node (lf 15906726061) (lf 5903633724897170210836) (lf 15906726061) (lf 15906726061))) (node (node (lf 14295408787) (lf 123154631229516) (lf 14295408787) (lf 14295408787)) (node (lf 7449468967) (lf 1053941275965440052) (lf 7449468967) (lf 7449468967)) (node (lf 5839167571) (lf 1103489671985922086) (lf 5839167571) (lf 5839167571)) (node (lf 8121139304) (lf 7674755346455666966554) (lf 8121139304) (lf 8121139304))) (node (node (lf 18143888187405) (lf 1117012562409111559) (lf 18143888187405) (lf 18143888187405)) (node (lf 4228276247) (lf 1035933474257289280) (lf 4228276247) (lf 4228276247)) (node (lf 122610379350219) (lf 101164465094664) (lf 122610379350219) (lf 122610379350219)) (node (lf 3309861) (lf 7453376411968333201450) (lf 3309861) (lf 3309861)))) (node (node (node (lf 11074183301) (lf 1116978478823964700) (lf 11074183301) (lf 11074183301)) (node (lf 12013838499) (lf 8265096193911231774748) (lf 12013838499) (lf 12013838499)) (node (lf 3615931174303144902723) (lf 1080990361923141718) (lf 3615931174303144902723) (lf 3615931174303144902723)) (node (lf 57181383442468) (lf 6125012663782550487052) (lf 57181383442468) (lf 57181383442468))) (node (node (lf 1695903) (lf 954865384912748602) (lf 1695903) (lf 1695903)) (node (lf 102815948431523) (lf 1116987273641639980) (lf 102815948431523) (lf 102815948431523)) (node (lf 129207314768067) (lf 1103472078591655956) (lf 129207314768067) (lf 129207314768067)) (node (lf 62129856913489) (lf 972878684514615316) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5838725143) (lf 981901276328181844) (lf 5838725143) (lf 5838725143)) (node (lf 11216124826914795126800) (lf 8855464075059188760628) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 46734814781461) (lf 1103489672657010736) (lf 46734814781461) (lf 46734814781461)) (node (lf 16510599358) (lf 7453376406470775062560) (lf 16510599358) (lf 16510599358))) (node (node (lf 6936696433977169445004) (lf 1117015861950873696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1531963) (lf 9150666030031676768320) (lf 1531963) (lf 1531963)) (node (lf 14832803997) (lf 101165807435784) (lf 14832803997) (lf 14832803997)) (node (lf 3309873) (lf 891817192172601406) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1138699) (lf 981879286095626284) (lf 1138699) (lf 1138699)) (node (lf 10773348923200854310916) (lf 8486529180390187106332) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 55530505150469) (lf 8634103170363527299168) (lf 55530505150469) (lf 55530505150469)) (node (lf 127008828350631) (lf 7969714092754625363980) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 11879587985) (lf 1116994971498381370) (lf 11879587985) (lf 11879587985)) (node (lf 26941055082509) (lf 837768492509249588) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 1103500666028621846) (lf 5436465223) (lf 5436465223)) (node (lf 974899) (lf 7453250300183650320406) (lf 974899) (lf 974899))) (node (node (lf 118759605141654) (lf 1080980468130512980) (lf 118759605141654) (lf 118759605141654)) (node (lf 16174686353) (lf 9150539925943575281722) (lf 16174686353) (lf 16174686353)) (node (lf 52232775721031) (lf 1103489673596534846) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260681) (lf 7453340379872779288612) (lf 3260681) (lf 3260681))) (node (node (lf 6375858207) (lf 1080990363735162982) (lf 6375858207) (lf 6375858207)) (node (lf 12953559227) (lf 1117015860944044108) (lf 12953559227) (lf 12953559227)) (node (lf 14967070927) (lf 891806189405683720) (lf 14967070927) (lf 14967070927)) (node (lf 3260747) (lf 7969885257028256448574) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1204357) (lf 3252619) (lf 1204357) (lf 1204357)) (node (lf 10625756950164884652048) (lf 8633850931400998748188) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 12953575599) (lf 8486511196778003169364) (lf 12953575599) (lf 12953575599)) (node (lf 1013431976714764448) (lf 972888576092618760) (lf 1013431976714764448) (lf 1013431976714764448))) (node (node (lf 95118293082253) (lf 954862082686615563) (lf 95118293082253) (lf 95118293082253)) (node (lf 11745419427) (lf 8855274919476792344620) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768159698950) (lf 134700240912392) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 60480320978986) (lf 855785093665898508) (lf 60480320978986) (lf 60480320978986))) (node (node (lf 7748434236364146507923) (lf 1053947874981527616) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8707709976289488486540) (lf 954862082821095476) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843418129) (lf 1103478676735262756) (lf 62127843418129) (lf 62127843418129)) (node (lf 2023543) (lf 7453232287984164061210) (lf 2023543) (lf 2023543))) (node (node (lf 120407194820755) (lf 136348502523990) (lf 120407194820755) (lf 120407194820755)) (node (lf 3557179412) (lf 954868679756578880) (lf 3557179412) (lf 3557179412)) (node (lf 16711950553) (lf 1103503968992739416) (lf 16711950553) (lf 16711950553)) (node (lf 3162395) (lf 909818391576526886) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409359877) (lf 85770967367708) (lf 1409359877) (lf 1409359877)) (node (lf 12953329809) (lf 864776896133988380) (lf 12953329809) (lf 12953329809)) (node (lf 106115288670369) (lf 1035947767908483158) (lf 106115288670369) (lf 106115288670369)) (node (lf 15369789603) (lf 7969660049559096819724) (lf 15369789603) (lf 15369789603))) (node (node (lf 1187979) (lf 1053941278180196404) (lf 1187979) (lf 1187979)) (node (lf 58827026571307) (lf 8265096202707324796972) (lf 58827026571307) (lf 58827026571307)) (node (lf 50033081294923) (lf 1103463281961631756) (lf 50033081294923) (lf 50033081294923)) (node (lf 1080994218402152620) (lf 7969687075554907602964) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12147990677) (lf 126453166161996) (lf 12147990677) (lf 12147990677)) (node (lf 12819243183) (lf 8412697181293080428596) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 1103503965637296166) (lf 5839151123) (lf 5839151123)) (node (lf 136905708437688) (lf 909811794506760218) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 17594132365324) (lf 1026943867054456839) (lf 17594132365324) (lf 17594132365324)) (node (lf 7986274327) (lf 9150566950839874437184) (lf 7986274327) (lf 7986274327)) (node (lf 122610245066907) (lf 76973196017672) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260711) (lf 909820590197129258) (lf 3260711) (lf 3260711)))) (node (node (node (lf 73735) (lf 837764098019508268) (lf 73735) (lf 73735)) (node (lf 15235080355) (lf 9150539909450900865052) (lf 15235080355) (lf 15235080355)) (node (lf 15235326147) (lf 1117024657037197398) (lf 15235326147) (lf 15235326147)) (node (lf 1099008066820260036) (lf 7231817308207136849932) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 1140957193) (lf 981886982677020730) (lf 1140957193) (lf 1140957193)) (node (lf 129204361715875) (lf 8855419034664868462636) (lf 129204361715875) (lf 129204361715875)) (node (lf 1053962173196812426) (lf 1103490770289606676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 62129789796432) (lf 7674755343157132083220) (lf 62129789796432) (lf 62129789796432))) (node (node (lf 10805764245) (lf 1008922874092453972) (lf 10805764245) (lf 10805764245)) (node (lf 132503030849709) (lf 9150620987438333214772) (lf 132503030849709) (lf 132503030849709)) (node (lf 46734747664404) (lf 1103500667773452336) (lf 46734747664404) (lf 46734747664404)) (node (lf 3187075) (lf 909815093041643552) (lf 3187075) (lf 3187075))) (node (node (lf 8117414155484147122316) (lf 1035953267949748324) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 34088820293658) (lf 1035944469373550668) (lf 34088820293658) (lf 34088820293658)) (node (lf 53332690034767) (lf 792723697592205320) (lf 53332690034767) (lf 53332690034767)) (node (lf 3178821) (lf 936856486981271620) (lf 3178821) (lf 3178821)))) (node (node (node (lf 614411) (lf 1026915279751708683) (lf 614411) (lf 614411)) (node (lf 99517413499043) (lf 8634112140179386712092) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295802051) (lf 8855473106447699329120) (lf 14295802051) (lf 14295802051)) (node (lf 127008761233574) (lf 7010501415318493364236) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1204243) (lf 954868683179196480) (lf 1204243) (lf 1204243)) (node (lf 26391299260428) (lf 864790089602433076) (lf 26391299260428) (lf 26391299260428)) (node (lf 6375989323) (lf 134702523695130) (lf 6375989323) (lf 6375989323)) (node (lf 64877763379250) (lf 909828289865531414) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 50029859676187) (lf 1117009265149542484) (lf 50029859676187) (lf 50029859676187)) (node (lf 434227) (lf 1116994970223034426) (lf 434227) (lf 434227)) (node (lf 52232641372183) (lf 134702925938750) (lf 52232641372183) (lf 52232641372183)) (node (lf 3195149) (lf 7453250308979743342630) (lf 3195149) (lf 3195149))) (node (node (lf 14966595743) (lf 1117019160754192486) (lf 14966595743) (lf 14966595743)) (node (lf 12953559221) (lf 1080990361923141708) (lf 12953559221) (lf 12953559221)) (node (lf 53332690018385) (lf 909823886718533640) (lf 53332690018385) (lf 53332690018385)) (node (lf 3342673) (lf 7969930299621600002122) (lf 3342673) (lf 3342673)))))) (node (node (node (node (node (lf 155653) (lf 3277151) (lf 155653) (lf 155653)) (node (lf 14966579351) (lf 1117021358502264843) (lf 14966579351) (lf 14966579351)) (node (lf 12684992669) (lf 1008922871206690900) (lf 12684992669) (lf 12684992669)) (node (lf 53332622901280) (lf 114361557975048) (lf 53332622901280) (lf 53332622901280))) (node (node (lf 1155085) (lf 1080958476085461003) (lf 1155085) (lf 1155085)) (node (lf 12148056197) (lf 9150666010240467468316) (lf 12148056197) (lf 12148056197)) (node (lf 15369543813) (lf 8634112179761805312100) (lf 15369543813) (lf 15369543813)) (node (lf 66527500755045) (lf 7010528436916257636364) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 5570224147) (lf 105562445103168) (lf 5570224147) (lf 5570224147)) (node (lf 95119232770189) (lf 8633941016587685855284) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 1103472079396962336) (lf 14027448523) (lf 14027448523)) (node (lf 2023651) (lf 7674755344256643710998) (lf 2023651) (lf 2023651))) (node (node (lf 85231410240267290920763402) (lf 125353386082390) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 417827) (lf 8412724206189379584058) (lf 417827) (lf 417827)) (node (lf 53332287348821) (lf 1103492972668338246) (lf 53332287348821) (lf 53332287348821)) (node (lf 3244303) (lf 936849888703545382) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1335431) (lf 98965106622475) (lf 1335431) (lf 1335431)) (node (lf 106113677910173) (lf 810733699934355484) (lf 106113677910173) (lf 106113677910173)) (node (lf 1581121) (lf 8634103163766457532500) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 5903624713299868942348) (lf 6913040483) (lf 6913040483))) (node (node (lf 774704907479523466) (lf 981883680853491723) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 12416508069) (lf 8412580083304722071596) (lf 12416508069) (lf 12416508069)) (node (lf 14027382981) (lf 134701985955848) (lf 14027382981) (lf 14027382981)) (node (lf 129758144512202) (lf 7453340366678639755276) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 46732801187861) (lf 1080969473014235200) (lf 46732801187861) (lf 46732801187861)) (node (lf 3288719399) (lf 8634031088580233429044) (lf 3288719399) (lf 3288719399)) (node (lf 132506252353743) (lf 1103496268921569316) (lf 132506252353743) (lf 132506252353743)) (node (lf 974951) (lf 7453277323980437848090) (lf 974951) (lf 974951))) (node (node (lf 8043618172539944263818) (lf 1026940568519524363) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 99517816152213) (lf 8265096213702441074752) (lf 99517816152213) (lf 99517816152213)) (node (lf 52232909840411) (lf 666609712007053320) (lf 52232909840411) (lf 52232909840411)) (node (lf 3178785) (lf 855785095679164458) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630618117) (lf 1035913683047514123) (lf 4630618117) (lf 4630618117)) (node (lf 1335331) (lf 9150449837458353291292) (lf 1335331) (lf 1335331)) (node (lf 1597507) (lf 1053965465221333078) (lf 1597507) (lf 1597507)) (node (lf 15772442787) (lf 6272568601973985820684) (lf 15772442787) (lf 15772442787))) (node (node (lf 1302667) (lf 1116991672695062580) (lf 1302667) (lf 1302667)) (node (lf 58827831861283) (lf 9150539918246993887276) (lf 58827831861283) (lf 58827831861283)) (node (lf 58829174300739) (lf 134702523580428) (lf 58829174300739) (lf 58829174300739)) (node (lf 62129856897071) (lf 7969714097152671875092) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516339626117) (lf 136347495530503) (lf 99516339626117) (lf 99516339626117)) (node (lf 1450033) (lf 8412724202890844700724) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 1103490771766001706) (lf 14295916691) (lf 14295916691)) (node (lf 1941725) (lf 7674611234566125731872) (lf 1941725) (lf 1941725))) (node (node (lf 88521223348365) (lf 1035951066443415563) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953526453) (lf 8486529200181396406336) (lf 12953526453) (lf 12953526453)) (node (lf 990912328639266970) (lf 909809593067159560) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3244331) (lf 7453367408067613327408) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1368199) (lf 94563100622859) (lf 1368199) (lf 1368199)) (node (lf 29140078338083) (lf 1116978477548617756) (lf 29140078338083) (lf 29140078338083)) (node (lf 15235375299) (lf 8855464095949909688410) (lf 15235375299) (lf 15235375299)) (node (lf 1892455) (lf 6272613637970259607564) (lf 1892455) (lf 1892455))) (node (node (lf 5435957257) (lf 1035930178205564986) (lf 5435957257) (lf 5435957257)) (node (lf 8633913991695816810634) (lf 8855446056262632734764) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 44535388872717) (lf 1103473178237517846) (lf 44535388872717) (lf 44535388872717)) (node (lf 16175169744) (lf 7453178242589612261398) (lf 16175169744) (lf 16175169744))) (node (node (lf 12416458901) (lf 1035944471588290644) (lf 12416458901) (lf 12416458901)) (node (lf 11879686289) (lf 8412580091001303466042) (lf 11879686289) (lf 11879686289)) (node (lf 9003002018649834406084) (lf 134703463465030) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3260675) (lf 7453250307880231714852) (lf 3260675) (lf 3260675))) (node (node (lf 4228128799) (lf 1117018059967332359) (lf 4228128799) (lf 4228128799)) (node (lf 105015911276699) (lf 126450683002956) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913153249393488019486) (lf 101166210138120) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3211591) (lf 936859785516154954) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 548875) (lf 3342697) (lf 548875) (lf 548875)) (node (lf 35736342749213) (lf 1117024658312331376) (lf 35736342749213) (lf 35736342749213)) (node (lf 35738356244527) (lf 1080980466318360660) (lf 35738356244527) (lf 35738356244527)) (node (lf 123710025212065) (lf 891817184522125320) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 42334217805837) (lf 837768490630152203) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229502117) (lf 8412526040109193527340) (lf 125906229502117) (lf 125906229502117)) (node (lf 47834057990211) (lf 9150666049822886068324) (lf 47834057990211) (lf 47834057990211)) (node (lf 1621361843598311524) (lf 7674611223571009454092) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 12013707411) (lf 1008911878976176192) (lf 12013707411) (lf 12013707411)) (node (lf 103915728511117) (lf 98961818484788) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972619) (lf 1103489671583268896) (lf 14966972619) (lf 14966972619)) (node (lf 1859763) (lf 7231844337501482516506) (lf 1859763) (lf 1859763))) (node (node (lf 87421711769747) (lf 126450683002891) (lf 87421711769747) (lf 87421711769747)) (node (lf 12148170899) (lf 8486529196882861523002) (lf 12148170899) (lf 12148170899)) (node (lf 1549291054346977364) (lf 134703462858822) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 3178773) (lf 7453340380972290916390) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597579) (lf 774704907143184412) (lf 1597579) (lf 1597579)) (node (lf 123708011454623) (lf 8412526031313100505116) (lf 123708011454623) (lf 123708011454623)) (node (lf 35738289045536) (lf 8855473099850629562452) (lf 35738289045536) (lf 35738289045536)) (node (lf 6913024067) (lf 6493920523659648335884) (lf 6913024067) (lf 6913024067))) (node (node (lf 385041) (lf 1026919680147488820) (lf 385041) (lf 385041)) (node (lf 101166882275492) (lf 94563771973676) (lf 101166882275492) (lf 101166882275492)) (node (lf 118761216065732) (lf 134703462531080) (lf 118761216065732) (lf 118761216065732)) (node (lf 129207784521898) (lf 7969903243938975268876) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 10182981059645083369476) (lf 116557561364556) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4228243499) (lf 1008905279020646452) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353681) (lf 134701181157412) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023655) (lf 972878684917268506) (lf 2023655) (lf 2023655))) (node (node (lf 18143888236565) (lf 1053962166686400523) (lf 18143888236565) (lf 18143888236565)) (node (lf 9002839869819446395028) (lf 9150539929242110165056) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 51683154018330) (lf 747674506507681800) (lf 51683154018330) (lf 51683154018330)) (node (lf 3293473) (lf 7305766430581369323562) (lf 3293473) (lf 3293473)))) (node (node (node (lf 10000375941) (lf 1116978477548142599) (lf 10000375941) (lf 10000375941)) (node (lf 2886000675) (lf 1080949679992700956) (lf 2886000675) (lf 2886000675)) (node (lf 5033746499) (lf 1053967664244621398) (lf 5033746499) (lf 5033746499)) (node (lf 57731139264549) (lf 675616916899020812) (lf 57731139264549) (lf 57731139264549))) (node (node (lf 1433735) (lf 864793387331960843) (lf 1433735) (lf 1433735)) (node (lf 90068884532267569981440010) (lf 1035922479141011500) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 120410416439491) (lf 1103500665357533196) (lf 120410416439491) (lf 120410416439491)) (node (lf 13503521126143398363182) (lf 7453250299084138692628) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 7822230220957683957892) (lf 116557292945492) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446957) (lf 9150593965840568942644) (lf 62126769446957) (lf 62126769446957)) (node (lf 1744981) (lf 134701583761450) (lf 1744981) (lf 1744981)) (node (lf 16577716415) (lf 936849888300892192) (lf 16577716415) (lf 16577716415))) (node (node (lf 121506840682637) (lf 1080987063388209163) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581241) (lf 8855473088855513284672) (lf 1581241) (lf 1581241)) (node (lf 14832853149) (lf 891797393312530440) (lf 14832853149) (lf 14832853149)) (node (lf 3211569) (lf 909823889134665776) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1188959098322862084) (lf 954857688331354156) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 55528894341157) (lf 8634085118581622439964) (lf 55528894341157) (lf 55528894341157)) (node (lf 55531042021443) (lf 9150639022727563657306) (lf 55531042021443) (lf 55531042021443)) (node (lf 57731273252903) (lf 7305631306099873546252) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805715085) (lf 1116994970222804999) (lf 10805715085) (lf 10805715085)) (node (lf 26941055131685) (lf 9150620983040286703660) (lf 26941055131685) (lf 26941055131685)) (node (lf 43985633050636) (lf 1103489670912180246) (lf 43985633050636) (lf 43985633050636)) (node (lf 132506990543024) (lf 828753600967917590) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 101165808402580) (lf 1053958870366240852) (lf 101165808402580) (lf 101165808402580)) (node (lf 132503030833297) (lf 8265096210403906191418) (lf 132503030833297) (lf 132503030833297)) (node (lf 9003002018649834291348) (lf 134705074077790) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3178761) (lf 792723701350400036) (lf 3178761) (lf 3178761))) (node (node (lf 6375596059) (lf 1053968763756265483) (lf 6375596059) (lf 6375596059)) (node (lf 855787295844155546) (lf 1026943867054456908) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 123710025195679) (lf 792726996127137800) (lf 123710025195679) (lf 123710025195679)) (node (lf 3342663) (lf 12348932200) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3285391) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 53330676293661) (lf 8264916049926136627228) (lf 53330676293661) (lf 53330676293661)) (node (lf 4228341791) (lf 8855419056655101018196) (lf 4228341791) (lf 4228341791)) (node (lf 123709890896033) (lf 909835981346619400) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 81000834017453136398098442) (lf 98961147199499) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 6912532515) (lf 9150395803058917769260) (lf 6912532515) (lf 6912532515)) (node (lf 12027664488512300269574) (lf 9150666053121420951658) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 61030076604459) (lf 7010555458514021908492) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 14161207443) (lf 1035933476472012864) (lf 14161207443) (lf 14161207443)) (node (lf 6936768500368374268044) (lf 1053941275965358132) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 134700912672800) (lf 53331750412365) (lf 53331750412365)) (node (lf 2007269) (lf 828752501724708890) (lf 2007269) (lf 2007269))) (node (node (lf 120407060603027) (lf 131948912230411) (lf 120407060603027) (lf 120407060603027)) (node (lf 1482805) (lf 9150620990736868098106) (lf 1482805) (lf 1482805)) (node (lf 15101272277) (lf 1103500669920936016) (lf 15101272277) (lf 15101272277)) (node (lf 3162391) (lf 7969903258232626429990) (lf 3162391) (lf 3162391)))) (node (node (node (lf 7158066364012550996100) (lf 864776899690758172) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677893777) (lf 9150395794262824747036) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691389105) (lf 9150666041026793046100) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 7305577262904345001996) (lf 15504023779) (lf 15504023779))) (node (node (lf 647179) (lf 1035926879670681652) (lf 647179) (lf 647179)) (node (lf 12349472932) (lf 1080958476085723180) (lf 12349472932) (lf 12349472932)) (node (lf 14497218758) (lf 134705073340424) (lf 14497218758) (lf 14497218758)) (node (lf 16175177957) (lf 7453160227091591118868) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339626131) (lf 125351037075467) (lf 99516339626131) (lf 99516339626131)) (node (lf 7449600047) (lf 1080962874132316212) (lf 7449600047) (lf 7449600047)) (node (lf 6107603027) (lf 1103490771497566246) (lf 6107603027) (lf 6107603027)) (node (lf 8121139288) (lf 7969903251635556663322) (lf 8121139288) (lf 8121139288))) (node (node (lf 17594132414484) (lf 1117012563415990362) (lf 17594132414484) (lf 17594132414484)) (node (lf 3422871575) (lf 1053947873035206720) (lf 3422871575) (lf 3422871575)) (node (lf 122610379350171) (lf 855760899175186440) (lf 122610379350171) (lf 122610379350171)) (node (lf 3162407) (lf 7674755355251759988778) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221666949) (lf 810742494416699403) (lf 13221666949) (lf 13221666949)) (node (lf 15235063971) (lf 8412670146501176623132) (lf 15235063971) (lf 15235063971)) (node (lf 13356277955) (lf 1117019159478976598) (lf 13356277955) (lf 13356277955)) (node (lf 55531914428452) (lf 6272586616372495335436) (lf 55531914428452) (lf 55531914428452))) (node (node (lf 1695919) (lf 102263641784378) (lf 1695919) (lf 1695919)) (node (lf 129204227498147) (lf 8265123224305089069100) (lf 129204227498147) (lf 129204227498147)) (node (lf 981897982089117834) (lf 1103475377126588436) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129856913457) (lf 7453340371076686266388) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10256777031044682629126) (lf 1008922871206674439) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11216124835161333678096) (lf 9150611980239078457396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 48933972254741) (lf 1103490772168654896) (lf 48933972254741) (lf 48933972254741)) (node (lf 1818814) (lf 7969885240535582031904) (lf 1818814) (lf 1818814))) (node (node (lf 8117288054694580748428) (lf 1117015860944044043) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 34638576050203) (lf 116554004594764) (lf 34638576050203) (lf 34638576050203)) (node (lf 1008927827197329564) (lf 909815090625380360) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 3326257) (lf 909831590682116158) (lf 3326257) (lf 3326257)))) (node (node (node (lf 106507) (lf 1008900880973791239) (lf 106507) (lf 106507)) (node (lf 11611185315) (lf 8634103132980131954716) (lf 11611185315) (lf 11611185315)) (node (lf 11953868503918561476612) (lf 8855464099248444571744) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 135805189808295) (lf 720652913172807692) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14027071633) (lf 105562176585792) (lf 14027071633) (lf 14027071633)) (node (lf 26391299309604) (lf 8264979113515059462196) (lf 26391299309604) (lf 26391299309604)) (node (lf 6376005711) (lf 1103503964563554326) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 7453277321781414592534) (lf 811091) (lf 811091))) (node (node (lf 118759605141652) (lf 1117009263874179079) (lf 118759605141652) (lf 118759605141652)) (node (lf 132504104607889) (lf 1008908577555529786) (lf 132504104607889) (lf 132504104607889)) (node (lf 65427317923927) (lf 1103490773108179006) (lf 65427317923927) (lf 65427317923927)) (node (lf 3293449) (lf 7453367401470543560740) (lf 3293449) (lf 3293449))) (node (node (lf 10805829787) (lf 1117019159478976519) (lf 10805829787) (lf 10805829787)) (node (lf 12685107381) (lf 1035953265466703948) (lf 12685107381) (lf 12685107381)) (node (lf 14967070879) (lf 909820588183601160) (lf 14967070879) (lf 14967070879)) (node (lf 3342667) (lf 7674755366246876266558) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919820304) (lf 8855211860285916020764) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 12953575583) (lf 8634085149367948017748) (lf 12953575583) (lf 12953575583)) (node (lf 1013431976714698912) (lf 999910174259494920) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 95118293049477) (lf 954862086377865268) (lf 95118293049477) (lf 95118293049477)) (node (lf 15503515811) (lf 9150422824656682041388) (lf 15503515811) (lf 15503515811)) (node (lf 13893165251) (lf 134700912082952) (lf 13893165251) (lf 13893165251)) (node (lf 60480320782378) (lf 882806691430170636) (lf 60480320782378) (lf 60480320782378))) (node (node (lf 1220629) (lf 1053947873035026443) (lf 1220629) (lf 1220629)) (node (lf 8707709974640019669132) (lf 8043735278220454035508) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12396716465226540220432) (lf 1103486373316771876) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 8121147495) (lf 7305676349792728727578) (lf 8121147495) (lf 8121147495))) (node (node (lf 120409073901723) (lf 136347495612427) (lf 120409073901723) (lf 120409073901723)) (node (lf 29140413874196) (lf 1053947873035124800) (lf 29140413874196) (lf 29140413874196)) (node (lf 1843417) (lf 134704670769240) (lf 1843417) (lf 1843417)) (node (lf 3195163) (lf 7010555475006696325162) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483101701) (lf 85771235803164) (lf 2483101701) (lf 2483101701)) (node (lf 15100813457) (lf 8043645193033766928412) (lf 15100813457) (lf 15100813457)) (node (lf 869299194305118384) (lf 1080983764853276758) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772475619) (lf 8191020978444014092300) (lf 15772475619) (lf 15772475619))) (node (node (lf 1187975) (lf 1080962875676033076) (lf 1187975) (lf 1187975)) (node (lf 32438613270563) (lf 8412670155297269645356) (lf 32438613270563) (lf 32438613270563)) (node (lf 58829174317131) (lf 1103466580496564236) (lf 58829174317131) (lf 58829174317131)) (node (lf 62129856929895) (lf 693635713857699860) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14295474325) (lf 128649974611979) (lf 14295474325) (lf 14295474325)) (node (lf 11745452199) (lf 8486484157588052852788) (lf 11745452199) (lf 11745452199)) (node (lf 6107586627) (lf 134701315325990) (lf 6107586627) (lf 6107586627)) (node (lf 1121531563521802424) (lf 7453223284083444187168) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 88521223397525) (lf 1026943869403299936) (lf 88521223397525) (lf 88521223397525)) (node (lf 64875347197990) (lf 8412724209487914467392) (lf 64875347197990) (lf 64875347197990)) (node (lf 122610245001371) (lf 909808493555515400) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309863) (lf 909820590599782442) (lf 3309863) (lf 3309863)))) (node (node (node (lf 188423) (lf 864785695515344940) (lf 188423) (lf 188423)) (node (lf 12013887651) (lf 1008892084881113116) (lf 12013887651) (lf 12013887651)) (node (lf 13624729795) (lf 8412724223781565628506) (lf 13624729795) (lf 13624729795)) (node (lf 1099008066820260004) (lf 7305604284502109274124) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 2214731789) (lf 1008908580441292858) (lf 2214731789) (lf 2214731789)) (node (lf 129205167055019) (lf 9150566939844758159404) (lf 129205167055019) (lf 129205167055019)) (node (lf 8634058124478159274122) (lf 1103492969312894996) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 62129789796400) (lf 8191264177221939052564) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 12416376981) (lf 1026937269984591879) (lf 12416376981) (lf 12416376981)) (node (lf 12953460911) (lf 8855491096656953032756) (lf 12953460911) (lf 12953460911)) (node (lf 48384216432660) (lf 1103503966308384816) (lf 48384216432660) (lf 48384216432660)) (node (lf 3195139) (lf 936836690805915680) (lf 3195139) (lf 3195139))) (node (node (lf 8117414157133615890572) (lf 1053967664244621323) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 34088820228122) (lf 1080980466318344268) (lf 34088820228122) (lf 34088820228122)) (node (lf 53332690001999) (lf 891802890870751240) (lf 53332690001999) (lf 53332690001999)) (node (lf 3195205) (lf 936857586492899398) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1155211) (lf 1026915282369413164) (lf 1155211) (lf 1155211)) (node (lf 125905692565667) (lf 8855473069064303984668) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369543875) (lf 9150621011627589025888) (lf 15369543875) (lf 15369543875)) (node (lf 1108012517094375590) (lf 7453223273088327909388) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1543675923) (lf 954868679756480523) (lf 1543675923) (lf 1543675923)) (node (lf 97318390292645) (lf 7822284277342989189172) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1103489671180615706) (lf 7449731147) (lf 7449731147)) (node (lf 2023669) (lf 936849887629803542) (lf 2023669) (lf 2023669))) (node (node (lf 50031738724379) (lf 119856096297046) (lf 50031738724379) (lf 50031738724379)) (node (lf 3959857203) (lf 8412697184591615311930) (lf 3959857203) (lf 3959857203)) (node (lf 4353854988144777773126) (lf 1103490773510832196) (lf 4353854988144777773126) (lf 4353854988144777773126)) (node (lf 3244301) (lf 7453277330577507614758) (lf 3244301) (lf 3244301))) (node (node (lf 10671579287) (lf 1080992560946429963) (lf 10671579287) (lf 10671579287)) (node (lf 12953559213) (lf 1117019159478976588) (lf 12953559213) (lf 12953559213)) (node (lf 53332690018337) (lf 96764405612552) (lf 53332690018337) (lf 53332690018337)) (node (lf 3211609) (lf 936859780147445834) (lf 3211609) (lf 3211609)))))) (node (node (node (node (node (lf 286725) (lf 3318163) (lf 286725) (lf 286725)) (node (lf 14966841503) (lf 1117021359777448042) (lf 14966841503) (lf 14966841503)) (node (lf 7084401006900703232156) (lf 1026937269984608340) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 53332622835744) (lf 118759604551688) (lf 53332622835744) (lf 53332622835744))) (node (node (lf 42334217707533) (lf 1080958477897957420) (lf 42334217707533) (lf 42334217707533)) (node (lf 15369412773) (lf 7822230229749414133804) (lf 15369412773) (lf 15369412773)) (node (lf 125908377182341) (lf 9150621013826612281444) (lf 125908377182341) (lf 125908377182341)) (node (lf 66528037642343) (lf 7231889365801174908940) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5570256915) (lf 981890277923356683) (lf 5570256915) (lf 5570256915)) (node (lf 130303739125901) (lf 8855301945472603127860) (lf 130303739125901) (lf 130303739125901)) (node (lf 14027448519) (lf 1103478676466827296) (lf 14027448519) (lf 14027448519)) (node (lf 2023635) (lf 972859989864153110) (lf 2023635) (lf 2023635))) (node (node (lf 85232590831888008332066826) (lf 125351037157387) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 417811) (lf 8486511182484352008250) (lf 417811) (lf 417811)) (node (lf 66526426882133) (lf 1103500669249847366) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 101166210678822) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1597575) (lf 126452897726475) (lf 1597575) (lf 1597575)) (node (lf 123705863954589) (lf 7822230220953321111580) (lf 123705863954589) (lf 123705863954589)) (node (lf 35738356162593) (lf 8855464092651374805076) (lf 35738356162593) (lf 35738356162593)) (node (lf 7181475939) (lf 6051198665889813790732) (lf 7181475939) (lf 7181475939))) (node (node (lf 774704907278172292) (lf 981883684142137396) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 12416589991) (lf 8633941012189639344172) (lf 12416589991) (lf 12416589991)) (node (lf 14564253893) (lf 16443179016) (lf 14564253893) (lf 14564253893)) (node (lf 129758144512170) (lf 7674701295563557027852) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 46732801122309) (lf 1116998269764829248) (lf 46732801122309) (lf 46732801122309)) (node (lf 4228259887) (lf 8855392017465150701620) (lf 4228259887) (lf 4228259887)) (node (lf 16175079633) (lf 1103500666968145956) (lf 16175079633) (lf 16175079633)) (node (lf 974935) (lf 855785094605422618) (lf 974935) (lf 974935))) (node (node (lf 8043618171440365453450) (lf 1026940571136852058) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 103915996881045) (lf 8412670166292385923136) (lf 103915996881045) (lf 103915996881045)) (node (lf 50033349713947) (lf 693631310173929480) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211553) (lf 909828291207708714) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483200005) (lf 1035913685531148316) (lf 2483200005) (lf 2483200005)) (node (lf 2617548835) (lf 1026906483658948636) (lf 2617548835) (lf 2617548835)) (node (lf 4765294659) (lf 1080987063388209238) (lf 4765294659) (lf 4765294659)) (node (lf 8634112179769926238370) (lf 7231799293808627335180) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1433739) (lf 1116991671687872523) (lf 1433739) (lf 1433739)) (node (lf 90067113590792198824411146) (lf 981879282807259180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 58829979639883) (lf 1103489670241091596) (lf 58829979639883) (lf 58829979639883)) (node (lf 13503521126143666995246) (lf 720657311621971988) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 117108525670533) (lf 136348502523980) (lf 117108525670533) (lf 117108525670533)) (node (lf 35737416622125) (lf 8486511179185817124916) (lf 35737416622125) (lf 35737416622125)) (node (lf 14698569923) (lf 1103492970789290026) (lf 14698569923) (lf 14698569923)) (node (lf 1941693) (lf 7453277327278972731424) (lf 1941693) (lf 1941693))) (node (node (lf 103914654638229) (lf 1035951068926492768) (lf 103914654638229) (lf 103914654638229)) (node (lf 1515701) (lf 8634103152771341254720) (lf 1515701) (lf 1515701)) (node (lf 999919527894007962) (lf 720660604922314760) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260715) (lf 7453376415266868084784) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1630343) (lf 94567328743468) (lf 1630343) (lf 1630343)) (node (lf 55528357404707) (lf 9150566931048665137180) (lf 55528357404707) (lf 55528357404707)) (node (lf 1613893) (lf 9150612001129799385178) (lf 1613893) (lf 1613893)) (node (lf 57731273482279) (lf 6493974566855176880140) (lf 57731273482279) (lf 57731273482279))) (node (node (lf 3288604689) (lf 1053944576715079738) (lf 3288604689) (lf 3288604689)) (node (lf 8633913990596238000266) (lf 9150593961442522431532) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 43985633099844) (lf 1103478675795738646) (lf 43985633099844) (lf 43985633099844)) (node (lf 16175169712) (lf 7453205264187376533526) (lf 16175169712) (lf 16175169712))) (node (node (lf 14563942549) (lf 1035944469373550603) (lf 14563942549) (lf 14563942549)) (node (lf 16174686381) (lf 9150449853951027707962) (lf 16174686381) (lf 16174686381)) (node (lf 9003002018649834406036) (lf 134703731900490) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3293443) (lf 765702103586127908) (lf 3293443) (lf 3293443))) (node (node (lf 6375612447) (lf 1117018060974129252) (lf 6375612447) (lf 6375612447)) (node (lf 105015911211163) (lf 131948912230476) (lf 105015911211163) (lf 105015911211163)) (node (lf 12913148743045081579550) (lf 855775192826560520) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3227975) (lf 111063023288394) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 286739) (lf 3162479) (lf 286739) (lf 286739)) (node (lf 53330676293663) (lf 6641602571436743295004) (lf 53330676293663) (lf 53330676293663)) (node (lf 35738356244511) (lf 1117009263874195540) (lf 35738356244511) (lf 35738356244511)) (node (lf 123710025179345) (lf 909831583300042760) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 80999653353768227677749252) (lf 837768496066019380) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 125905692565637) (lf 8486313016404165951532) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630151012419) (lf 8855491124144743727206) (lf 56630151012419) (lf 56630151012419)) (node (lf 1621361844068098150) (lf 7969759128750899150860) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 14161191059) (lf 1026926277217255488) (lf 14161191059) (lf 14161191059)) (node (lf 130304007577741) (lf 1008905279020564532) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966972615) (lf 1103490771094913056) (lf 14966972615) (lf 14966972615)) (node (lf 1728691) (lf 7453205266386399789082) (lf 1728691) (lf 1728691))) (node (node (lf 102815008792731) (lf 126453166162006) (lf 102815008792731) (lf 102815008792731)) (node (lf 12550824099) (lf 8855464078357723643962) (lf 12550824099) (lf 12550824099)) (node (lf 1549304248486510676) (lf 1103500669518282826) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 3195157) (lf 7453376409769309945894) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335443) (lf 810733704162213916) (lf 1335443) (lf 1335443)) (node (lf 10805813393) (lf 8486313007608072929308) (lf 10805813393) (lf 10805813393)) (node (lf 35738289045536) (lf 9150621005030519259220) (lf 35738289045536) (lf 35738289045536)) (node (lf 6913024035) (lf 828743704692031500) (lf 6913024035) (lf 6913024035))) (node (node (lf 647185) (lf 1026919677798285323) (lf 647185) (lf 647185)) (node (lf 11812520100) (lf 1008900880974053420) (lf 11812520100) (lf 11812520100)) (node (lf 118761216065732) (lf 134703730999304) (lf 118761216065732) (lf 118761216065732)) (node (lf 16175177963) (lf 909804097522712588) (lf 16175177963) (lf 16175177963))) (node (node (lf 10537312403) (lf 9328836684) (lf 10537312403) (lf 10537312403)) (node (lf 7449468971) (lf 1026919677798563892) (lf 7449468971) (lf 7449468971)) (node (lf 1080987069898670224) (lf 1103478676869480486) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2039929) (lf 101165405372442) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236557) (lf 1053962168901124186) (lf 18143888236557) (lf 18143888236557)) (node (lf 9002857884217955877012) (lf 1008911876090413120) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 50033282596890) (lf 765688905285599240) (lf 50033282596890) (lf 50033282596890)) (node (lf 3195173) (lf 7453340383171314171946) (lf 3195173) (lf 3195173)))) (node (node (node (lf 11074117765) (lf 1116978478555529244) (lf 11074117765) (lf 11074117765)) (node (lf 11208532131) (lf 1116978477548535836) (lf 11208532131) (lf 11208532131)) (node (lf 5570650179) (lf 1080989262411497558) (lf 5570650179) (lf 5570650179)) (node (lf 57731139018789) (lf 675616917301673996) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695879) (lf 864793392365174842) (lf 1695879) (lf 1695879)) (node (lf 102816082665643) (lf 1053936877918928940) (lf 102816082665643) (lf 102816082665643)) (node (lf 129206509461699) (lf 134699570495500) (lf 129206509461699) (lf 129206509461699)) (node (lf 13503516619794991923246) (lf 7453277320681902964756) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 116554004594699) (lf 1237015) (lf 1237015)) (node (lf 62126769446929) (lf 8486529193584326639668) (lf 62126769446929) (lf 62126769446929)) (node (lf 48933972369477) (lf 134701583810602) (lf 48933972369477) (lf 48933972369477)) (node (lf 2015454) (lf 7305766425083811184672) (lf 2015454) (lf 2015454))) (node (node (lf 103914386137229) (lf 1080987065200279648) (lf 103914386137229) (lf 103914386137229)) (node (lf 16711688377) (lf 9150620994035402981440) (lf 16711688377) (lf 16711688377)) (node (lf 15101305045) (lf 909811792090447880) (lf 15101305045) (lf 15101305045)) (node (lf 3244337) (lf 7969930285327948841008) (lf 3244337) (lf 3244337)))) (node (node (node (lf 145136138895364) (lf 94567328825388) (lf 145136138895364) (lf 145136138895364)) (node (lf 55528894275589) (lf 8855446047466539712540) (lf 55528894275589) (lf 55528894275589)) (node (lf 55531042086981) (lf 9150666044325327929434) (lf 55531042086981) (lf 55531042086981)) (node (lf 56631493189671) (lf 7453205258689818394636) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 11879456909) (lf 1116994971229945914) (lf 11879456909) (lf 11879456909)) (node (lf 26941055131661) (lf 9150638997438796218412) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1103490770423824406) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 7453232285785140805654) (lf 974947) (lf 974947))) (node (node (lf 118757994446996) (lf 1080980467862077524) (lf 118757994446996) (lf 118757994446996)) (node (lf 12953460881) (lf 8412670162993851039802) (lf 12953460881) (lf 12953460881)) (node (lf 52232775721043) (lf 16443179112) (lf 52232775721043) (lf 52232775721043)) (node (lf 3211529) (lf 909828290805055524) (lf 3211529) (lf 3211529))) (node (node (lf 4228112407) (lf 1053968765970890854) (lf 4228112407) (lf 4228112407)) (node (lf 846779546229620890) (lf 1035951066443415628) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101321423) (lf 101166478606344) (lf 15101321423) (lf 15101321423)) (node (lf 3195211) (lf 7453367415764194721854) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1106053) (lf 3309935) (lf 1106053) (lf 1106053)) (node (lf 53330676293649) (lf 8412490002516081475612) (lf 53330676293649) (lf 53330676293649)) (node (lf 11732417495893935505438) (lf 9150566961834990714964) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 123709622460577) (lf 108859033698312) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 86321394720901) (lf 98965375254580) (lf 86321394720901) (lf 86321394720901)) (node (lf 6912598055) (lf 837764094462738476) (lf 6912598055) (lf 6912598055)) (node (lf 12027736546106338197510) (lf 134699569741832) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 58830516477995) (lf 7453277316283856453644) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 12013756563) (lf 1035933474257109003) (lf 12013756563) (lf 12013756563)) (node (lf 8707709976289488486564) (lf 1080962874132234292) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62128917192783) (lf 1103473179177041956) (lf 62128917192783) (lf 62128917192783)) (node (lf 2007253) (lf 7453223280784909303834) (lf 2007253) (lf 2007253))) (node (node (lf 120409073885339) (lf 131950724382806) (lf 120409073885339) (lf 120409073885339)) (node (lf 29140480991253) (lf 9150639005135377612858) (lf 29140480991253) (lf 29140480991253)) (node (lf 1777877) (lf 134704133898320) (lf 1777877) (lf 1777877)) (node (lf 3227927) (lf 8191264187117543702566) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1089541) (lf 85771235721244) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 8855274910680699322396) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115691389089) (lf 1008926169741606998) (lf 106115691389089) (lf 106115691389089)) (node (lf 15772459235) (lf 7453151215494289850380) (lf 15772459235) (lf 15772459235))) (node (node (lf 647199) (lf 1053941277911760948) (lf 647199) (lf 647199)) (node (lf 1400875) (lf 1116987273641558060) (lf 1400875) (lf 1400875)) (node (lf 14497218756) (lf 16442523656) (lf 14497218756) (lf 14497218756)) (node (lf 16175177901) (lf 6272586620770541846548) (lf 16175177901) (lf 16175177901))) (node (node (lf 117108525670547) (lf 125353654517836) (lf 117108525670547) (lf 117108525670547)) (node (lf 11879702699) (lf 1116991671688151092) (lf 11879702699) (lf 11879702699)) (node (lf 6107619411) (lf 1103492970520854566) (lf 6107619411) (lf 6107619411)) (node (lf 8121024600) (lf 8191264180520473935898) (lf 8121024600) (lf 8121024600))) (node (node (lf 17594132414476) (lf 1117012562409111563) (lf 17594132414476) (lf 17594132414476)) (node (lf 4228177943) (lf 1080969471202082880) (lf 4228177943) (lf 4228177943)) (node (lf 121510733373595) (lf 891789696731021320) (lf 121510733373595) (lf 121510733373595)) (node (lf 3211559) (lf 7969903260431649685546) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221798021) (lf 810742500255236140) (lf 13221798021) (lf 13221798021)) (node (lf 11476983971) (lf 8486457122796149047324) (lf 11476983971) (lf 11476983971)) (node (lf 13624713411) (lf 1080992560946430038) (lf 13624713411) (lf 13624713411)) (node (lf 57181383196708) (lf 6493947545257412608012) (lf 57181383196708) (lf 57181383196708))) (node (node (lf 7600842271574581133446) (lf 102263910219834) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 129205167038635) (lf 8412697176895033917484) (lf 129205167038635) (lf 129205167038635)) (node (lf 1053955576127045770) (lf 1103478675661520916) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 62129856716849) (lf 7453367392674450538516) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10671546515) (lf 1008922873824018516) (lf 10671546515) (lf 10671546515)) (node (lf 11879702701) (lf 8634112153373526245428) (lf 11879702701) (lf 11879702701)) (node (lf 48384216547396) (lf 1103492971191943216) (lf 48384216547396) (lf 48384216547396)) (node (lf 16510599358) (lf 7674755349754201849888) (lf 16510599358) (lf 16510599358))) (node (node (lf 8117414157133615939732) (lf 1117015862219309152) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 32439015923739) (lf 1008922871206674508) (lf 32439015923739) (lf 32439015923739)) (node (lf 1826911) (lf 747687700647411720) (lf 1826911) (lf 1826911)) (node (lf 3211583) (lf 999903583229689918) (lf 3211583) (lf 3211583)))) (node (node (node (lf 221195) (lf 1008900880973791243) (lf 221195) (lf 221195)) (node (lf 12148056227) (lf 8855464061865049227292) (lf 12148056227) (lf 12148056227)) (node (lf 11953940561512599404548) (lf 9150612004428334268512) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 135255434215622) (lf 720652913575460876) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 14027202705) (lf 105558217064459) (lf 14027202705) (lf 14027202705)) (node (lf 26391299309580) (lf 8633913994989921583156) (lf 26391299309580) (lf 26391299309580)) (node (lf 7449747535) (lf 134700241584150) (lf 7449747535) (lf 7449747535)) (node (lf 811059) (lf 855785094336987158) (lf 811059) (lf 811059))) (node (node (lf 1269787) (lf 1117009264881107028) (lf 1269787) (lf 1269787)) (node (lf 8855301943827497320592) (lf 1026922976333447226) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 52232775720983) (lf 1103492972131467326) (lf 52232775720983) (lf 52232775720983)) (node (lf 3326217) (lf 7453376408669798318116) (lf 3326217) (lf 3326217))) (node (node (lf 10805829783) (lf 1117019160485757030) (lf 10805829783) (lf 10805829783)) (node (lf 12685107373) (lf 1080989262411497548) (lf 12685107373) (lf 12685107373)) (node (lf 1008928926708908190) (lf 101166881308680) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3178833) (lf 909835983359918150) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 10625756967207516225552) (lf 9150359765465805717532) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12819325103) (lf 8855446078252865290324) (lf 12819325103) (lf 12819325103)) (node (lf 1013431976446263456) (lf 111058056986632) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 6346382602072256233604) (lf 98965106901044) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 15503581351) (lf 7822284272944942678060) (lf 15503581351) (lf 15503581351)) (node (lf 15503777987) (lf 134701180551176) (lf 15503777987) (lf 15503777987)) (node (lf 58830449360938) (lf 909828289194442764) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 29139004465171) (lf 1053947875249963072) (lf 29139004465171) (lf 29139004465171)) (node (lf 8707709976289488437388) (lf 8265096207105371308084) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 12396716473473078771728) (lf 1103489671851704356) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147479) (lf 7453250302382673575962) (lf 8121147479) (lf 8121147479))) (node (node (lf 120409073868947) (lf 136348770959446) (lf 120409073868947) (lf 120409073868947)) (node (lf 3557064724) (lf 1116998268757835840) (lf 3557064724) (lf 3557064724)) (node (lf 16711950553) (lf 134704670818392) (lf 16711950553) (lf 16711950553)) (node (lf 3244315) (lf 7231916403891613597738) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630585349) (lf 981870490002604060) (lf 4630585349) (lf 4630585349)) (node (lf 15101075617) (lf 8265006121918684200988) (lf 15101075617) (lf 15101075617)) (node (lf 869299194305118368) (lf 1117012562409111638) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15504007363) (lf 666609717644263436) (lf 15504007363) (lf 15504007363))) (node (node (lf 1302673) (lf 1080962874132037643) (lf 1302673) (lf 1302673)) (node (lf 58826892337187) (lf 8486457131592242069548) (lf 58826892337187) (lf 58826892337187)) (node (lf 50032947060803) (lf 1103472078054785036) (lf 50032947060803) (lf 50032947060803)) (node (lf 62129856929871) (lf 6272613642368306118676) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12147925125) (lf 128652189450316) (lf 12147925125) (lf 12147925125)) (node (lf 12819226795) (lf 8634058110177997701172) (lf 12819226795) (lf 12819226795)) (node (lf 6107586579) (lf 134701315375142) (lf 6107586579) (lf 6107586579)) (node (lf 2007277) (lf 7453232291282698944544) (lf 2007277) (lf 2007277))) (node (node (lf 88521223397517) (lf 1026943867054456843) (lf 88521223397517) (lf 88521223397517)) (node (lf 64875347197974) (lf 8486511185782886891584) (lf 64875347197974) (lf 64875347197974)) (node (lf 999920078253867210) (lf 720658405899026440) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3326247) (lf 909828291610361904) (lf 3326247) (lf 3326247)))) (node (node (node (lf 319495) (lf 864785690750451723) (lf 319495) (lf 319495)) (node (lf 15235113123) (lf 1026906483659030556) (lf 15235113123) (lf 15235113123)) (node (lf 14161600707) (lf 8855446081551400173658) (lf 14161600707) (lf 14161600707)) (node (lf 1099004218327990436) (lf 7453178237092054122508) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 3288473613) (lf 1026922976333217803) (lf 3288473613) (lf 3288473613)) (node (lf 129205167022243) (lf 8412724198492798189612) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535388921925) (lf 1103496267847827476) (lf 44535388921925) (lf 44535388921925)) (node (lf 62129789599792) (lf 909808495569223700) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 12416458903) (lf 1026937272333533268) (lf 12416458903) (lf 12416458903)) (node (lf 16174686383) (lf 9150639001836842729524) (lf 16174686383) (lf 16174686383)) (node (lf 119311307530437) (lf 134701986414640) (lf 119311307530437) (lf 119311307530437)) (node (lf 3219847) (lf 7453232293481722200100) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 1053967666459263076) (lf 1302559) (lf 1302559)) (node (lf 32438948806682) (lf 1117009263874179148) (lf 32438948806682) (lf 32438948806682)) (node (lf 53332690001951) (lf 909817289648668680) (lf 53332690001951) (lf 53332690001951)) (node (lf 3227973) (lf 972886383511928902) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1269899) (lf 1035922481624170540) (lf 1269899) (lf 1269899)) (node (lf 12148121765) (lf 9150620974244193681436) (lf 12148121765) (lf 12148121765)) (node (lf 125908377182403) (lf 8855491120846208843872) (lf 125908377182403) (lf 125908377182403)) (node (lf 135255433986214) (lf 738667311682322444) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 1812111379) (lf 954868683447631936) (lf 1812111379) (lf 1812111379)) (node (lf 103915728511147) (lf 864790090273521716) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 1103500666297057306) (lf 6375989319) (lf 6375989319)) (node (lf 2007267) (lf 972878684648833046) (lf 2007267) (lf 2007267))) (node (node (lf 32437673615379) (lf 123154362794070) (lf 32437673615379) (lf 32437673615379)) (node (lf 3557187619) (lf 8486484160886587736122) (lf 3557187619) (lf 3557187619)) (node (lf 4353854988144777773078) (lf 1103500669115629636) (lf 4353854988144777773078) (lf 4353854988144777773078)) (node (lf 3293453) (lf 855785095410728998) (lf 3293453) (lf 3293453))) (node (node (lf 12819095707) (lf 1080992562758418538) (lf 12819095707) (lf 12819095707)) (node (lf 12953559197) (lf 1117021358502264908) (lf 12953559197) (lf 12953559197)) (node (lf 53332689952801) (lf 104465953177608) (lf 53332689952801) (lf 53332689952801)) (node (lf 3227993) (lf 972888577166475338) (lf 3227993) (lf 3227993)))))) (node (node (node (node (node (lf 548869) (lf 3178857) (lf 548869) (lf 548869)) (node (lf 8191210140627843104918) (lf 1117024658043895920) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1564735) (lf 1035944469373567060) (lf 1564735) (lf 1564735)) (node (lf 53332220182560) (lf 12348882952) (lf 53332220182560) (lf 53332220182560))) (node (node (lf 42333143932933) (lf 1116987273641295883) (lf 42333143932933) (lf 42333143932933)) (node (lf 15369281669) (lf 810742496698466348) (lf 15369281669) (lf 15369281669)) (node (lf 1026937276495052932) (lf 8855491123045232099428) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 66528037642341) (lf 7305676342096147333132) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10134659219) (lf 981890281211904064) (lf 10134659219) (lf 10134659219)) (node (lf 103915728511141) (lf 9150449850652492824628) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966989007) (lf 134702523744288) (lf 14966989007) (lf 14966989007)) (node (lf 2023603) (lf 6272613645666841002010) (lf 2023603) (lf 2023603))) (node (node (lf 85232590957989897477251082) (lf 125353654517846) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12550840499) (lf 8855446063959214129210) (lf 12550840499) (lf 12550840499)) (node (lf 66526963769431) (lf 1103503967784779846) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293455) (lf 101166210727974) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1204363) (lf 136348770959367) (lf 1204363) (lf 1204363)) (node (lf 12953329823) (lf 810733700605444124) (lf 12953329823) (lf 12953329823)) (node (lf 4362584112) (lf 9150611997831264501844) (lf 4362584112) (lf 4362584112)) (node (lf 6778806339) (lf 6124985642184786214924) (lf 6778806339) (lf 6778806339))) (node (node (lf 139275) (lf 1008905279020367883) (lf 139275) (lf 139275)) (node (lf 12416589989) (lf 9150449846254446313516) (lf 12416589989) (lf 12416589989)) (node (lf 14564335815) (lf 134702925594632) (lf 14564335815) (lf 14564335815)) (node (lf 129758144315562) (lf 7453367388276404027404) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 10182836931262867980292) (lf 1116998268757737483) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 7449485359) (lf 9150539922645040398388) (lf 7449485359) (lf 7449485359)) (node (lf 15101206673) (lf 1103503965503078436) (lf 15101206673) (lf 15101206673)) (node (lf 2040055) (lf 909828290133966874) (lf 2040055) (lf 2040055))) (node (node (lf 8043618172539877081226) (lf 1035947767908483083) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9002857885867424759972) (lf 8486457142587358347328) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 51683154083914) (lf 720652908340805640) (lf 51683154083914) (lf 51683154083914)) (node (lf 3244321) (lf 936849888971980842) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630683653) (lf 1053928084040663068) (lf 4630683653) (lf 4630683653)) (node (lf 2885984291) (lf 1035913683047907356) (lf 2885984291) (lf 2885984291)) (node (lf 5033730115) (lf 1117015860944044118) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 7305586270103599759372) (lf 1876069) (lf 1876069))) (node (node (lf 1695883) (lf 1116991672963498036) (lf 1695883) (lf 1695883)) (node (lf 90068884478223274941366282) (lf 1008900880974135340) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99739700883462732043010058) (lf 1103490769752735756) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110620845065368920025317422) (lf 7453223277486374420500) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 117110136348821) (lf 136347495530507) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446959) (lf 8634085131775761973300) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698569875) (lf 1103496269324222506) (lf 14698569875) (lf 14698569875)) (node (lf 1810621) (lf 891813892027105312) (lf 1810621) (lf 1810621))) (node (node (lf 121506840682645) (lf 1053965465221333003) (lf 121506840682645) (lf 121506840682645)) (node (lf 16711622837) (lf 8855464081656258527296) (lf 16711622837) (lf 16711622837)) (node (lf 15101305051) (lf 765696601867108360) (lf 15101305051) (lf 15101305051)) (node (lf 3309867) (lf 7674755358550294872112) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1188959098322862084) (lf 954857684640038919) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 55528894275619) (lf 8412724189696705167388) (lf 55528894275619) (lf 55528894275619)) (node (lf 46734412128323) (lf 8855473103149164445786) (lf 46734412128323) (lf 46734412128323)) (node (lf 61029942616135) (lf 828750301761896460) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 5436088337) (lf 1080966172666970123) (lf 5436088337) (lf 5436088337)) (node (lf 8633913991695749628042) (lf 8486529189186280128556) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 43985633099788) (lf 134702523662358) (lf 43985633099788) (lf 43985633099788)) (node (lf 132506990543024) (lf 7674566193072293806102) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14564139157) (lf 1035944471856726100) (lf 14564139157) (lf 14564139157)) (node (lf 106114751766673) (lf 1116994970222952506) (lf 106114751766673) (lf 106114751766673)) (node (lf 9002984002601856041108) (lf 134704134553680) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3318163) (lf 7010555471708161441828) (lf 3318163) (lf 3318163))) (node (node (lf 2080595991) (lf 1117018059967332363) (lf 2080595991) (lf 2080595991)) (node (lf 855787295844221098) (lf 136347495612492) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 123710025195727) (lf 909818389160312840) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260743) (lf 114361558220880) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 548883) (lf 3244399) (lf 548883) (lf 548883)) (node (lf 35736342732817) (lf 774704902915325980) (lf 35736342732817) (lf 35736342732817)) (node (lf 4362592303) (lf 8265123246295321624660) (lf 4362592303) (lf 4362592303)) (node (lf 123710025179297) (lf 891820483057057800) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 81000833945388945089052676) (lf 864790088797028363) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8412526040113556504708) (lf 8633886968994110799916) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630687883331) (lf 9150639029324633423974) (lf 56630687883331) (lf 56630687883331)) (node (lf 1621361844068098148) (lf 8191120057635816423436) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 10403111059) (lf 1026926274868150283) (lf 10403111059) (lf 10403111059)) (node (lf 103915460010125) (lf 1026919677798481972) (lf 103915460010125) (lf 103915460010125)) (node (lf 999913480378728646) (lf 1103492970118201376) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 1108019663920054450) (lf 7674566195271317061658) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 120407194837147) (lf 128652189450326) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550824083) (lf 9150611983537613340730) (lf 12550824083) (lf 12550824083)) (node (lf 1549304248956297300) (lf 134703731245130) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 3227925) (lf 7969885243834116915238) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597587) (lf 864776899422322716) (lf 1597587) (lf 1597587)) (node (lf 12953329821) (lf 8633886960198017777692) (lf 12953329821) (lf 12953329821)) (node (lf 4362469408) (lf 8855491114249139077204) (lf 4362469408) (lf 4362469408)) (node (lf 7181459523) (lf 7010429357724455305228) (lf 7181459523) (lf 7181459523))) (node (node (lf 253963) (lf 1026919680415924276) (lf 253963) (lf 253963)) (node (lf 12349391012) (lf 1026915279751970860) (lf 12349391012) (lf 12349391012)) (node (lf 13960265924) (lf 134704133701640) (lf 13960265924) (lf 13960265924)) (node (lf 15906726117) (lf 909804097925365772) (lf 15906726117) (lf 15906726117))) (node (node (lf 12147925139) (lf 119856096297036) (lf 12147925139) (lf 12147925139)) (node (lf 4228243495) (lf 1035926877187522612) (lf 4228243495) (lf 4228243495)) (node (lf 1728595) (lf 1103486373450989606) (lf 1728595) (lf 1728595)) (node (lf 66528440295513) (lf 7453340374375221149722) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 15944730714125) (lf 1080983766665396314) (lf 15944730714125) (lf 15944730714125)) (node (lf 9002857885867424645268) (lf 1026926274868330560) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 423388398255423514) (lf 792710503452475400) (lf 423388398255423514) (lf 423388398255423514)) (node (lf 3227941) (lf 7453367404769078444074) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13221601413) (lf 1116978477548142603) (lf 13221601413) (lf 13221601413)) (node (lf 11476967587) (lf 954848888681562140) (lf 11476967587) (lf 11476967587)) (node (lf 6644392003) (lf 1117018059967332438) (lf 6644392003) (lf 6644392003)) (node (lf 57181383442500) (lf 5903651734897633214476) (lf 57181383442500) (lf 57181383442500))) (node (node (lf 1433759) (lf 102259682131979) (lf 1433759) (lf 1433759)) (node (lf 129204361732267) (lf 1080958476085805100) (lf 129204361732267) (lf 129204361732267)) (node (lf 129207314800843) (lf 134699570544652) (lf 129207314800843) (lf 129207314800843)) (node (lf 1974385) (lf 909828289731313684) (lf 1974385) (lf 1974385))) (node (node (lf 5838659603) (lf 116557561380948) (lf 5838659603) (lf 5838659603)) (node (lf 11215908654132681342992) (lf 8634103146174271488052) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 48933972369429) (lf 134702523875376) (lf 48933972369429) (lf 48933972369429)) (node (lf 2015422) (lf 7453340377673756033056) (lf 2015422) (lf 2015422))) (node (node (lf 121506572181645) (lf 1117015860944044039) (lf 121506572181645) (lf 121506572181645)) (node (lf 2039993) (lf 9150639008433912496192) (lf 2039993) (lf 2039993)) (node (lf 15101304989) (lf 765699900402040840) (lf 15101304989) (lf 15101304989)) (node (lf 3260721) (lf 972874283917967408) (lf 3260721) (lf 3260721)))) (node (node (node (lf 145136608681990) (lf 981879282806915083) (lf 145136608681990) (lf 145136608681990)) (node (lf 10773132750418740527108) (lf 9150593952646429409308) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 46734412128261) (lf 8486529217773582450784) (lf 46734412128261) (lf 46734412128261)) (node (lf 61029808136231) (lf 7674566187574735667212) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14026940557) (lf 1116994970222805003) (lf 14026940557) (lf 14026940557)) (node (lf 24741897609229) (lf 9150666019036560490540) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 1103496267982045206) (lf 5436465227) (lf 5436465227)) (node (lf 974931) (lf 7969741119849947774998) (lf 974931) (lf 974931))) (node (node (lf 118759605059732) (lf 1080980466318344203) (lf 118759605059732) (lf 118759605059732)) (node (lf 16174817457) (lf 8855392020763685584954) (lf 16174817457) (lf 16174817457)) (node (lf 48934106587159) (lf 16443179118) (lf 48934106587159) (lf 48934106587159)) (node (lf 3227913) (lf 101166076461092) (lf 3227913) (lf 3227913))) (node (node (lf 6375596055) (lf 1080990361923141643) (lf 6375596055) (lf 6375596055)) (node (lf 855786745484361882) (lf 1053965465221333068) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101321375) (lf 855777391849848840) (lf 15101321375) (lf 15101321375)) (node (lf 3244363) (lf 7453376422963449479230) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1138821) (lf 3342703) (lf 1138821) (lf 1138821)) (node (lf 10625612834976808796176) (lf 8486276978811053899804) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 12953575611) (lf 8412724220483030745172) (lf 12953575611) (lf 12953575611)) (node (lf 1013431976714764496) (lf 936859778536783880) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 95117487743109) (lf 954862086109429812) (lf 95117487743109) (lf 95117487743109)) (node (lf 10847144907794593103878) (lf 8264979109117012951084) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12027736550504854511622) (lf 134700106678280) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 60480320979018) (lf 792710507210866700) (lf 60480320979018) (lf 60480320979018))) (node (node (lf 14161240211) (lf 1035933476740448320) (lf 14161240211) (lf 14161240211)) (node (lf 8707655931444491223180) (lf 1116991671688069172) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192781) (lf 1103475378200330276) (lf 62128917192781) (lf 62128917192781)) (node (lf 2007221) (lf 828753601236353050) (lf 2007221) (lf 2007221))) (node (node (lf 102815008776339) (lf 136347495612423) (lf 102815008776339) (lf 102815008776339)) (node (lf 3557179428) (lf 9150666026733141884986) (lf 3557179428) (lf 3557179428)) (node (lf 16711885013) (lf 134704133947472) (lf 16711885013) (lf 16711885013)) (node (lf 3277079) (lf 909818391173873702) (lf 3277079) (lf 3277079)))) (node (node (node (lf 872488965) (lf 954848892238331932) (lf 872488965) (lf 872488965)) (node (lf 123708011454621) (lf 9150422815860589019164) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115691323553) (lf 1026940568519524438) (lf 106115691323553) (lf 106115691323553)) (node (lf 15369789635) (lf 7674512144379207122956) (lf 15369789635) (lf 15369789635))) (node (node (lf 81605370723245044590002182) (lf 1053941275965161483) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 32438747504683) (lf 954857684774584364) (lf 32438747504683) (lf 32438747504683)) (node (lf 1663051) (lf 16442572808) (lf 1663051) (lf 1663051)) (node (lf 15906676909) (lf 7453178241490100633620) (lf 15906676909) (lf 15906676909))) (node (node (lf 10537312389) (lf 126450682920971) (lf 10537312389) (lf 10537312389)) (node (lf 11879702695) (lf 8265123228703135580212) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 1103500667102363686) (lf 5839151171) (lf 5839151171)) (node (lf 136905708437720) (lf 909811794104107034) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 15944663597068) (lf 1117012563684425818) (lf 15944663597068) (lf 15944663597068)) (node (lf 7986470935) (lf 1116998268757917760) (lf 7986470935) (lf 7986470935)) (node (lf 122610245066955) (lf 909804095508938760) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227943) (lf 8191264189316566958122) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1105927) (lf 837764092583575563) (lf 1105927) (lf 1105927)) (node (lf 12013854883) (lf 8855392004271011168284) (lf 12013854883) (lf 12013854883)) (node (lf 14161584323) (lf 1117021358502264918) (lf 14161584323) (lf 14161584323)) (node (lf 130307497435301) (lf 828747003226963980) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1187857) (lf 981886979388424203) (lf 1187857) (lf 1187857)) (node (lf 102816082649251) (lf 8486484153190006341676) (lf 102816082649251) (lf 102816082649251)) (node (lf 1053962173398212746) (lf 134702523645972) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 62129454063665) (lf 7674728321559367811092) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86871553228934) (lf 1008922871206674443) (lf 86871553228934) (lf 86871553228934)) (node (lf 106114751783085) (lf 8855473082258443518004) (lf 106114751783085) (lf 106114751783085)) (node (lf 48384216547348) (lf 1103496269726875696) (lf 48384216547348) (lf 48384216547348)) (node (lf 3162371) (lf 8191264183819008819232) (lf 3162371) (lf 3162371))) (node (node (lf 8117414157133615939724) (lf 1035953265466703883) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 34088820293674) (lf 1026937269984591948) (lf 34088820293674) (lf 34088820293674)) (node (lf 53332690034775) (lf 765702099425329160) (lf 53332690034775) (lf 53332690034775)) (node (lf 3350935) (lf 104465953521726) (lf 3350935) (lf 3350935)))) (node (node (node (lf 352267) (lf 1008900883859898412) (lf 352267) (lf 352267)) (node (lf 15369281699) (lf 9150611967044938924060) (lf 15369281699) (lf 15369281699)) (node (lf 11953940565910645915652) (lf 8634112177562782056544) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 135255434215590) (lf 828752500785184780) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 936845490254913676) (lf 105562445021248) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 24741830492172) (lf 9150422829054728552500) (lf 24741830492172) (lf 24741830492172)) (node (lf 5302214727) (lf 1103475377529241626) (lf 5302214727) (lf 5302214727)) (node (lf 679987) (lf 891813891356016662) (lf 679987) (lf 679987))) (node (node (lf 32437673631771) (lf 1117009263874179083) (lf 32437673631771) (lf 32437673631771)) (node (lf 1466419) (lf 1080966172667199546) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 1103500668712976446) (lf 48934106488855) (lf 48934106488855)) (node (lf 3178765) (lf 8191264186018032074788) (lf 3178765) (lf 3178765))) (node (node (lf 12819112095) (lf 1117019159478976523) (lf 12819112095) (lf 12819112095)) (node (lf 12685107357) (lf 1117018059967332428) (lf 12685107357) (lf 12685107357)) (node (lf 1843297) (lf 855780690384781320) (lf 1843297) (lf 1843297)) (node (lf 3244369) (lf 909835983762571334) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 1138823) (lf 85771235328007) (lf 1138823) (lf 1138823)) (node (lf 10625756967207516209168) (lf 6862999529118679597084) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 12819325087) (lf 9150593983432754987092) (lf 12819325087) (lf 12819325087)) (node (lf 1013430876934635680) (lf 5534689831825006821388) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 702640716170477700) (lf 98961818288139) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1035923583015338118) (lf 864785692227010604) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15503843527) (lf 134701314785288) (lf 15503843527) (lf 15503843527)) (node (lf 130307900137643) (lf 972878683977744396) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 46732801122323) (lf 1080969472745799744) (lf 46732801122323) (lf 46732801122323)) (node (lf 1433647) (lf 8412670159695316156468) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 1103490771363348516) (lf 15101206735) (lf 15101206735)) (node (lf 991351) (lf 828759098794573850) (lf 991351) (lf 991351))) (node (node (lf 6862900449933387776138) (lf 1008926169741606923) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 101716973740181) (lf 954868679890862144) (lf 101716973740181) (lf 101716973740181)) (node (lf 2040025) (lf 134705073422430) (lf 2040025) (lf 2040025)) (node (lf 3277083) (lf 7453277332776530870314) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409392645) (lf 1008892087766876188) (lf 1409392645) (lf 1409392645)) (node (lf 123708011454609) (lf 8412580074508629049372) (lf 123708011454609) (lf 123708011454609)) (node (lf 869299194305052832) (lf 1026943867054456918) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15504007331) (lf 666609718046916620) (lf 15504007331) (lf 15504007331))) (node (node (lf 1433745) (lf 1080962875944468532) (lf 1433745) (lf 1433745)) (node (lf 58827831877675) (lf 8634031084182186917932) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829040083011) (lf 1103475376589717516) (lf 58829040083011) (lf 58829040083011)) (node (lf 62129856929839) (lf 7305631310497920057364) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14295408773) (lf 131948912148491) (lf 14295408773) (lf 14295408773)) (node (lf 12819226791) (lf 8855419039062914973748) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 1103478677137915946) (lf 14698586323) (lf 14698586323)) (node (lf 2007261) (lf 828755800662294560) (lf 2007261) (lf 2007261))) (node (node (lf 121506840682651) (lf 1026943869671735392) (lf 121506840682651) (lf 121506840682651)) (node (lf 64874541793302) (lf 8855446067257749012544) (lf 64874541793302) (lf 64874541793302)) (node (lf 999920078253867162) (lf 101165136265224) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3162411) (lf 101166881767472) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 864785695783780396) (lf 581639) (lf 581639)) (node (lf 8338730055520019054755) (lf 1035913683047989276) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15235342531) (lf 9150593986731289870426) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 7969687071156861091852) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731785) (lf 1026922978950807610) (lf 2214731785) (lf 2214731785)) (node (lf 6862972516324592599178) (lf 8486511174787770613804) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 44535388921869) (lf 134700107366420) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129386946608) (lf 909808495971876884) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 14563942551) (lf 1026937269984591883) (lf 14563942551) (lf 14563942551)) (node (lf 132504104607919) (lf 9150666023434607001652) (lf 132504104607919) (lf 132504104607919)) (node (lf 117112149942421) (lf 134701986463792) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227907) (lf 828755800930730020) (lf 3227907) (lf 3227907))) (node (node (lf 2214846491) (lf 1080989262411497483) (lf 2214846491) (lf 2214846491)) (node (lf 105016045559979) (lf 123151745466444) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232909938767) (lf 90167335747592) (lf 52232909938767) (lf 52232909938767)) (node (lf 3342661) (lf 108864000032838) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1400971) (lf 1053936877918584843) (lf 1400971) (lf 1400971)) (node (lf 11611185285) (lf 8855491083462813499420) (lf 11611185285) (lf 11611185285)) (node (lf 15369674949) (lf 9150639026026098540640) (lf 15369674949) (lf 15369674949)) (node (lf 1108012517094375590) (lf 7453232280287582666764) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 5570207763) (lf 105562176667712) (lf 5570207763) (lf 5570207763)) (node (lf 130304007577771) (lf 8265006135112823734324) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731143) (lf 1103503964831989786) (lf 7449731143) (lf 7449731143)) (node (lf 2007251) (lf 999900282413105174) (lf 2007251) (lf 2007251))) (node (node (lf 50031738740763) (lf 123151745466379) (lf 50031738740763) (lf 50031738740763)) (node (lf 3557187603) (lf 8855419042361449857082) (lf 3557187603) (lf 3557187603)) (node (lf 4353827965996922093590) (lf 134703328591940) (lf 4353827965996922093590) (lf 4353827965996922093590)) (node (lf 3162383) (lf 891813892429758502) (lf 3162383) (lf 3162383))) (node (node (lf 14966579355) (lf 1117021358502264839) (lf 14966579355) (lf 14966579355)) (node (lf 12685058221) (lf 1117024657037197388) (lf 12685058221) (lf 12685058221)) (node (lf 53332287299617) (lf 108863999754248) (lf 53332287299617) (lf 53332287299617)) (node (lf 3277145) (lf 111058057232458) (lf 3277145) (lf 3277145)))))))
set_option maxRecDepth 524288 in
private def p42160 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x10943ca87c1103a1f5420a479581c2016403b8325059642e400280ef1f22019c7cb876f0dae20643e690fc8f0306a402c8077064a03ac85c87c310321e543c0900502a51e060708059064a1e0285cc07700f60b2c164824705d242e47ae47818f861f0440c881d0f2a1e048ac81528f3f038402c83d300ee0c943ce879f1032204c3b787c522320b2a8a9c32f229e0ed47718ef31b863bc403a81e907a6092c16587c30f82206440e876f0faa454c7729163884a10528a9c0e102c6430475950dba1b6453c8a98f7b1ef2379c78c8e7f064a01dc1e980e1006e0bb416487c7100a1df404681ad035e3cf48b0c1631d91454e1da91531dc5457e221848d0cc613b48aecfc522b7019425051598bbe02da86dcf8b1f823cbc7d68e0d1d46017419180750496038401b82ed21b60b1a8abc18922ab0b2c872d0e50f3d454e03a805d065e0ed47798dc31de2392407083d3049600dc16590dba1b61f0a8a8c7470875453e7c083b51df11fce3eb87f2a29b206c3cc514b80e60374178804101191ede40c881d0f5e1edc3e58271052e1a041a85149805e121a8a3c109006545161bd86f8a28707d406a51418062121a866d0cd059544fe2d286f8a27b143433f513b80ba0a5a3c2c785016d44e62cd861ea26f03d428280d4a26b14d4811513381ea44c628380d4a25f0d6c06a512d86ba03523c8c8130f2144ae36a851aa253109410b512781de076a892c7e10ed5448e84a87e2a2430164033511f8ed6440a885c44b221519b633686f8a1471f8c3f6c81d0fd91f9603f833501a9135e04084d680d7016405b877f10361dac0358005210d0dae1b580d48f0702dc851815280d302dc3bf8783103620643b587e500d2124a26dc08109b54476031833701a9446e03790c5043944660028066a22f0b2c0068182a22b1c9437c5113a1861f0a888c0e109ee0eda887c7f50a3501a600380688f131e2405b510d80b2054a885c693099140b620482168ec317f481643b780b21d821d8c3b707621be2884c77f016d421e8438296a20301648805107a1861f32882c0df2207016403751018076019a87fc0592135435e02c90d6a1fb10941a950fb8bfa147287cc1a9043143de852879c8f73004c05b87b90eb543d640287c68fbb20643ee47eb8fae1faa879c781016d40b605b851d205a1dfa878c03900b2037c0d580690f1a049a877d0c5042d43b602c80d9011a01a4875d0c30ef543a629a85d70b512fce63084c117e50b1603b82c4a1cf16040b650e590261f12871c08d21c31f1c402877ca1bf01ec076830921711e1e3c380b6a1bb0dec1cc50458f7e41141a750db90321dbc03350d9879610ea86bc03d00d5435634187308f1b1e3440e876ca1a70dec1ec50d186860ac2867c37b072d433605b87b90f81432e40d87bea193108c1a950c790321eda862c7a7218720643b750c180ba42fa855c7c121560d4285fc03900cd1de640e87788f931f241a850bd8efe1efc05b817f059542ee07790b9809a027285bc07700ba092c85782c70f6a428640e87c08f770174857476783be06b405b808f0efe206c3bb47598f661eec3ac87670ed61fa485050b58f0602da3b0c0b70efe1e0c3ac87610ed61f94850d0a100d542ce40c87e4a1631ecc857c24b052d42b62258579093142ae40e87caa1530204853c50301a9429640c8794a1471e5440c87828fa31d9c3e850a1800e125284fc81b0f251d7602d875ca13b016c01d80df2137019c841c0b721061daa84cc8130f3d424e84987b2a12f206c3d95095903a1e6a3f0c81b0fc11ee640e8780834701f40d1475d820202dc3bf87810f061d643ae87610f461e6c3ca8219030a175c0a947978f2e204c3dc509390361daa848c7a5211f20743c6508580fe4212846c7670f75422e3128696a113039c10b50878f7602dc3b38786a10b0cf417147c9816e1f24841c81b0efd069e03e81a684af095c12c870ea1031c9c39cc711079a1ce283fc17b036541f61a18426a0f7161c39950798a62155a83bc7110e7141d61288032a0e708b409d81d4a0e314d42d4506f829a05b2836c5871591419e1f99066a0d7084c21450698a221b8a833c3c520cb1c541c381410751418e393874ea0c303cc22047378e221cda82fc2370c3d41761f483eb071a0b821afc37306be035282dc02d005e191282cc3fd0e91415e19e82dea0ab0cec17050538e2619643a18562a0a314c42aa504f87d20fb403f824f067a0b82826c24f06020b7a825c41707d140ae22d902aa0930204284845b09b5411e38b83c107f20e9a5fcd04717f21a043438bfa97f32ffc3418bf8a08f2fdc5fa868517e5411640d87c8a0870fd41f650418a1a080c2fa503f87f61d2281ec8130f2d40ee1f98387074d094e06380cd0065094612882530e1d40e603287370e52128281bc507206b07e42fa480190362002819c0bb0192090239dc7110e4e1cea818c0cf048140be0788374a05b206c3fa502b8102142426950298c261d22304c6090e91409e38b82850cc1409604084550a06134a811c4c10b4d408612a82dea03f130434d501d898216b280dc51f0a4e035280cc1170341405e80b8c1d0b0a311280bc5870b12302a80ac71f0e65404e2a0854300654046399900f8de20e5a806c34b0dbd402e1c0840907ad402612a833b053d401e2eb90058a6a169a801c34b05e5) (q (ReplayFast.packedGroup 6 0x43d43e5835102ba370c0f387870f6f1b0470e47af84960c843e187af0f1e43d402e8077008a1edc87d510b81d6028287dc0450eca09c4094862b08d6193a85fc3d108461082164d0bf1e7a03940378de7059239fc17681ad006e0234857877a85930b247c044a1a186440a164c0e50642101c87d8ec90096056c77682c922060ba425081a901490b2688f8101213e432c40b82c90e4a0f541dd510981de0282250c10103be1dac8a684a1030943f6123803b216d43ee02c80e503be0c8403b81ab01fa00e4890876b0eda1dc48a6880d211e1ea40c28129043214cc878c5d90b4d43be020824721c3023487082c6a1db177c0a950bfa17e39fc06e82ed20ca3b240d7803f011a1dec86191211bcd1e9621487a4a1c7116422b870ea1b7013418880a0a17f3e046f380e1217645847ae804d01d642fc860c1a9013d42fe01c80fd22421db48478127217b0de41cb50bb81c20c8401d82eb048e42de16387c3215f430c89050ad8a8a170a84ec1af20e5420e8419004a10f058c765507381fa1e52832c1631f011d760f5875c8f8301643e047a586421e9282bc05d210d1d9e06d8766a0ab01e4888475980be1d62826c1e121391e561958794a08b13cc87d503b864a43f281cc0792215179628085e489f313e4856503781fa43c240ec07321d9206e38890389033019489b481783c2443240ac329216d01b602c806c830701d40c1409180e60242163c077058d061603a8184831301d40c4449580be1252046c0730119124e02f84928933017c24c449780be125a0c3c075030d054e02d8152898f01e4263408f80e6023a049c0730125204e28b84e4859701dc16544c980f21322164c07705911d7e40c875e8ffb20643fe47af90321eba3c7c8190f1d203640d91088eaf206c3ab480b903620323ebc7d7102d20263eb880a8ff31f5c3fc47df8fae1f7a402c8051029200e40288088f6320143d847ff9026200a3edc8130ffd1ea640987a88eb720743ad47ad903a1f6a3b4c81d0f59004e3b480128ecb1d9400947638ec6004a3afc75f00251d6e3ad80128eaf1d5c009406781be016403350218ba241ca3bfc1df0efd40661f99064a01301fc82a4fc180fe415a3eac07f2099134e04084d2814b01ec05240a180f6028232dc7130cb50eae38b83aa875b1c5c1d644d58102135226cc08109b10a7e031829e85cf01fc17342df80fe0b7a170c07f05c10b8e03f82e28f8f01fc81042e580fe0b922b2c7150ac9055e0308156813f01ec04f409d80f60272051c07b0145196638986588cc31c4c330465d8e26197232fc7130cbd15ae38a856a8acf1c542b345638e2a158a2b4c7150ad10ea638b83a8875f1c5c1d743a78e2e0e9a3d9c07d2031068603e81a0833f01f40cf41a580fa06923d3c717207502de031900880df01bc05b8f8b1f821e9c7a78f2f1f5a38343cc8ed302b63f4a3d2d045058d1e6607281df049601d4191805d01fa06ac01c90c10ed6206c3ab87990f66004c3d2877e8f4f05747e947a5830a42bc315853b07aa105639186f8816f01bc05b87c7064a1f5420a8f191cba3c74786807305da092c3d2441583d2105402e87a71be63a247a080e1006e10940d68067a1de019a20ac075064a3de46f38f3d1cfe0f4c07081ad006e0bb420a47d583a6056419280770faa3adc78c8dcd1cba092c17682c70edf1f0c40c876f20091f5603b8159064a07a41e987d504960b2c3e1881902ba40da858cdbb035e36da3eac0771cfe3b2417680fd035e0b248728182816f01bc05b87c79e463dec7cf807503d20f4c197824b05961f1c40287a11f7a05747a2877f02b63b323bfc07501fa06ac0c140b780de02dc78e8f791be607a40e98f41084a1dfc765815b1f491f062ff911a8f7f1904019477f81c206ac87790c083a705747d240b780de074c3bf87a71b9a3c3405b8eb702b63c9a3d3c24b00ee0c940f483d3217a0b2c3e0881d0faa1e9c0ad91631e911e9e1e981e9064a458c760477f864a379c78c8f3d01c207a41e9842521623b240ad8f80816f10940f180e10496017403b832500f643043b5876f103620643bf87bf0f4e1f3405b82c7043a085c87e82e905d614540d48f1521763cc285ec32500ee092c1e982cb0f8620643b7805d01fa1e540d58dd301c242fa858c1ab0f26085a0e9c077064a01bc0e9824b02ba056481b88190f860b2c1e98f26a06f1dbc7008ecf200b038486041d380de05747c041d183a61d1c0e847b780ba1f0c3db87c08f4b0b1c3e0881d0f961e6a3cfc79f035a06ac71a479f9cda06bc760479b864a0394212834e8f2b01dc0f483d322aa060a3c9c0770f521e94409881d0f8a1e6c88b4415a1c60b2214bc611206d01be86d84151f163f047978fad1c1a3c043cf80e1049601d4191805d0f2a0a5c76980e100ba06a40e18f4f00de128608081e701c21dac3b7881b10321e4c3d3910d200e0862246c07b05d2028214bc10101c2092c03a832300ba00e4860876b10361d5c3d990bd00260a5c2768443091a3fbc03284a08f3f03841258075064601743cf81a90f2b401416387950f85401603d82e905d63dc402680a48943017403784a10ed6198c40d90b08f3f04040f3807500ba06143ce879590321dbc037478180ea455a20ad0db22a63dec7bc8de71e323bb4192807707a607a4080879f0312060c0d487811e7a) (ReplayFast.packedGroup 6 0x77c7998ef302b63b3401c81df00ea1232799c10100ea3ccc01e8fc3223e0ca402e9097101a1eec27684f10cc61dbc7e24f338652092c02e91210ed6425c40687570f7613b427884431e6535167cf81631d9a00e46a24f75a07a1d8a6a2cd451f913cce331915c9a8b0ca4036876b212e3dd43dd448d81c60ca402e91210ed63f2c406430f80de12347bc8f1d1be60174191807501c23ccc765815b1de2079c08081631e823ff47d990051ec6012c79891091a8a0c3a841c4ed212e017489d866309223ec48ad84a308863ebc01e8756a00b01741229101007641343b5876d0eb613b484f90970886054c89d848f0cc6456c7d84ffd82b63bc478e81e700ea1ebc7fdc80d223d3cce78e840701fa00e47998f41035640143b5876d229a423c7fcc77f024e3cde1bd83d69e673ccc7d980ef1e3a03f40708075064601740fb843502ba3bc40f390050ed645344068fbb0a023edc308829722320902799c0e11e3a01d4191805d1e663d040ef90050ed61ebc4064f3381c23c7403a832300ba1ebc0ae8ef103ce420a187c311061e1d22798c0ef039e027a246cf3101de43ec0378407215a12346e691731d6e1eae0259164891b3cc407790ad21f61eac246804b01de4592246d111009a03bc246911a9e633ccc87d806f1ff2373479890b71e6d3fe679980eb21f2035c87d832100de1eac0ef910f02b6059c7fc90b701ae02f405f8ffd22ee1f027fcc3211e063fe408083b907663fec8bad1030ed6427c84b88170f7615bc33286f8a21f443c8ba51778846458e88191690ed5443e88790b781ae02f405f83210dae440c3b590b70ee543e618b8f0c9e6743ec125806f080e42b407291771b9a3cc48b98eb70096056c0b38ee31e6607842ff916322060ba43b8809d0f5243e28bbd0ad21f61eac8b2804b009a44428b2c48d01ca45928bac7991db142b687d824b06420c5c6e68f0d2176058c0ae8f151d6e3b8c88d804d0072401407d82e90ed61db404e90cb211e06a4856517384960c84802876b21960b2c8a9c38107b1444685d911103563b1a887c7991db943ee1648f189f9713d47e54f758cd23f2a3dbc80d221d1ebe27a8fba8f570c5c07281df0592092c02e832100ee01bc3d587af017e02f40778e1702ce38642ff90fb0f0e203487a87a3059642fc10e47af80de0b2418b87ab009603940ef824b00ba0c8403b87af0f0e43d47ba47af8096123412588150f6e42aa3d5c1df04960c843d780ef1b76385c0d580fd22a61eaa3d7c0e50496017419080771b7606ac07e87af1bba01348b78f74a2e3176c2ec815321ee06128b7c1df0f8a428484c87a921e6061410c84ed0b4217642fb8e1b219308142fa47ab817a02fc07281df0842108c10b87ab0daa38723d5c0bd017e0c843d587a3216f1f4486491688f231e443b1477d8d5218d4321828e8edf114c8ad43178592092c03b806f080e0c5c070876f216e1df28b6c1631d3945ae89080371d3945a612590cb22cf0b2c889c3d1084142de3b7831701c20b2412583212226058c74e82ed006e42da8b2c24b22c70c848ab51138ede0c5c164911301c2092c02e832100ee05740b4911b05da38d47248eab01fa00e480281e70ed6203484f90970eae13b40a987bb088615dc8acc66322b63aa288dc24b06420b1c3e190c31ee5444e12583211d3a3b3c176900522260b1a88cc5a1035206123b7c76f062e0b2488d8f4921763cec02680e100ba0c8403b815b1dca456417480a101de44647aa51619ea2198c8ad511983ce440c3b59119101945661259157858e455625087c2a2a70f44872c18321ca0b2a89bc3d10305446e3b7831721763cec02680e10592092c02e832100ee3b0407e900500721dac3b690cb211e0b1c16582e91c2206a40bb809d101a03bc7aa911989ea3d623b7c3170ede0b2276dc251051d1dbe3b7804d1db6445e0e180eb013d3b6e76d876f009a42ec075824b06423b3c07e900500721dac3b690cb211e0b1c16582e9013a06a47084edb8ede01340b1815d1db53dd624682c69db742ec07580e10496017419080771ee61dac3b690cb211e0b1c16582e9013a06a476d80fd0072384276dd14d1d663b7c0f38101101a061427a85010b423b6414b8eda9ee70384881476fa1763db485d80eb01c2092c02e832100ee058c0ae91110ede3b1c77481a905d203f4802803903ce02743b58757101a0074027909709da3dcc3dd84450cc6456c7ba511184960c843b782eb1d8e03f480280390ed61db4865908f215b0b2c708d0cf024d1dbe070824b064243f4163876f1d8d0c5e18b80dd1b6e0c5c6e980d7055a0134246806f059203a470b80a901ae092c1908815058e198c3e190a51c223802364c6c91c3938460fb843502c636ec07e815d02d2370c70c81530aea15dc70d8e130c22141c14b824122b6172c85647cb8a0a456a3d2cd650e910c5e164824b00ee01bc20387cb062e1df673682ed0f490c5e125805d064201dc6db82ed102a0b1c33187c321ea42943be831702b2370c0f3810102a61e1c24884ed1c26456c22184530eca010c70843179b6e42c418b8dbaa21b14943754317807e0232189c3170e8a0c4a3e5c7cb1ba542ae19090ab058d1ebe125832105d620543d782c68f970b2470080eb0f960ba41758ddd009a028287dc4f51c391f2e125805d064201dc40a82c72142))) (q (ReplayFast.packedGroup 6 0x40b41654f5da2020a9c78a4f3981da0ca40d490df1e2a43f4799c2e901453b8e7938f2f076a05747714f23a24243ac0474f019cf606b479d45138a263a72245ce49213a3aca1eac06f039e04142458f011fa63c040a68f230652092c880876b212e432c3dd82cb0e460f541de4f198652092c03b805d01fa00e40d591210ed61dc48a687570f52061410c853b1f253c06194824b07a645541654513a13a3b3a245c3290496122c78083d31f220b2c0d487c3218644048908ee9006e144a245cf19076a3f4c080848b1e470a9c7b8448b86520ed4125807700ba00ec880876b213e425c406875702a61eec27684430916198c8ad8fee8a27437c7244105839e01bc08285131b991e4e2808f388a270ca41258513017a03b40788db71ba606b40ef87931b8638040ad87951b760f4407e90e48f27077c19c83290496040487283d10f253b3619c87938f263802289c3290496144c755cdc31c0238760ad87951b760f4416587c521321dfc0ae8dd28a27380419485131b6e1d746e981ad1d560a9c6ee475d8872058c8584513886604040f383390652092c03b85131ba63b3487283d10842081470d875d0a023872766c4330a26374c0d481ab1e6636ea289c1e7067207dc21c81a90a2607dc03d833909da035400a809e9c2318d432c479584020ce43c9c43308411dde35686a68a270ca4125807700ba1e1c87a9166887307dc21b83390652092c0f38101030f444c8724105839e0ca4125807700ba01bc08280ed01e203d46e68e0d1ba636dc7088e1707a606b43c990e505963c8c10c800321421ddc8798513011d04166e681cf0652092c03b805d08723b347088f5d1c1a374c1e987950f260b2c08282190f8a428484c90f321e2061a7aec1ad1ba53b361258e0d213a0ed47664439839e0ca4125807700ba10e47ae8e111c1a374c1e983b50f260b2c6e182190f8a42842fb909921e6061c2d085d91c36410470984ff1c393de62fb85f49ebb10e40e7824b1c1a1e541da80fd1d9b370c0ac8dba8873073c7668439039e0ca4125807700ba38346db83d303d201ec16590a121e60ed42768dc31e7b01848a14f1983d2079c78044398352073c21c8ecd9c1a374c0d58dbb076a370c0ad8e009c2307a40ef8f4e887301bc194824b00ba10e470880cf048218443a94e1180ee385c7068e111c3910e621c8e009c230f4c0f484f52199073e7bc8ecd00de3de40e78e111cfd3bb637087489c233c647088de69d93188c3294e119c2203647558f5d054e3e02708c1ad035e3cf48328ec89a6b16840c448178c2209020e7c06f01da01ec6f38f191ef234d47088f3d01be3dec7c88f8b0672205c01d80391eba3b2486f90db039e07360e68748902f037c0ef805900ea019c89084230ed61dc4861909f229a1ea410c8fc91dda040440b8183030a175c1e88f951f9708142104fc980c2080406a84ed1d9a42d27c9c05921e220327c8cf230ed6448400180050f293c8e1e9832b229a432c791800d05953dee07681a903563b24799c04b013d38467088f809de703b40268309014138467798de700de38440e18ec900723ccc7a2c76b00d93cce78c80fd08723de48a68f231f160ce40fb815d1dda10840f391369e470f4c0f481829de706a47c08e1180de3c647bc8e111f1610dc0fb83391bce437c7ae803b048e01ec0ae81691dda3e4c0f381011de6038c7c8881900da3e343b58577213e054a779d1210ed6432c21083d105963b361968f989c23379c86f8f5d007603b419583d3217237e63e190c300d9351620186b506351ebe19c820522650c3e222849280df0c3c0378fbc8f57041c0ab4799865220543dd82e9211a02743b9803500d901be187806f1f49123601b81ad00cd0c5e286915a859318d4354406f861e3c9c164824b064601bc176830f062e06b46a28e0080df0c3c793830f1d3a0c5c164830f00de380424680ef1fc642dc7f2448d8f561e64767430f861e12347bd8f231f3e3a5403a8e111e8a077c06d8df9006e1ebc766815b1e663bca7e1c0db0ee21ea421382169d570bbc8774e119f3e3c8c74a8df90f5e058c7664d45806e036487047af835e03f401b80d904960ca4890876b0eda432c84782c705960bbc708448d861e01bc1648323091a03946a28f1d1cba092c17687ae9a8b3f0c6a28e89006e06b40ef80e5080e019c890876b0eda45348478eab1d96056c77881012016060a755c0fd1ff13516191824b1d5600dc6a24eab8f3238d40ad81671d560c8c0728e4902020ecc1dc91751d593f16125805d22421dac84f9097101a1d5c40b87bb09da110c24891589f8737cc7e28fc31b6e370c01f815b1b753f16125832300ba3f127e3c66b1d593f16080807501ca36dc17681ad22de0b1a7e1c24b064636dc6a2c0e5035a0bb4870448d85920c8c187848d1e3a397412582ed01ba1ebe16387c32186373401b9120891b0b2418783171d123d046f980dd064612340ae8ef0891b00dc890876d211e1dac84f807500ba079c0808153101a0ecc3d78fb32106091484381af072e049a164cf1905923de2187c06f061e3dec7918f9f1bf235147a2848d1f8e037c0ef83290496101c7e191210ed6425c86587bb05960e0439183bd00ea3cce0808f329f8703bc194824b006a028417491569e670ca4125805d22421dac84b880d0eae457c3dd448d81be) (q (ReplayFast.packedGroup 6 0x205e07988168f7f112c36447a583f203cc8984799807a1e5607091208f2718ec351478181ba138402180908ebb173c0ed46c9892a184e89291208a2701f42f685e901aa00840d0448d8b361872245c115070e067a22fc42503c6019a22ec10903e606ec0cf42c98d5e0b2221cc19f0346045c2de441385d6091c85543d58ed64482185c6430f7d074e2d085f4839f17443a4418786720dd20acc45f08ba1c3a082c401074d02763d8876480df01bc0e7809d01ae02ac0828df301be038c06c8f411f663a240c381591ec60a9c7d241599d9600e403d824502b20ce40fb88191f623ee40e6c66b00da05f6849913a82b33eb41da81d31de1041604e80ab01ae073c037810501be03640ac8f0d1cba05f475b81878096070c04f417d80723b8c19c843703ee061a0acc09d020a036406f80ab039e01bc0ac8e6d22da38d40be8ea303ee10dc19c8039030f45a47a2417d84960ed4245815d0a25056604e810501c6037c05380a90156035c0e7806f02fa05640e58f551e92012c1ea8f311a1e056c1538ee51e76040401d81cd030d072e025911682b305f404e810501be073c0ac8f4f076a3b940ad8f4882b305640b181c9a29e3f4a0bec09d020a073c03781c901be029c05480ab01ae05f47608f49007203f419c824b0866061c0d490e507a21e54772842101a23d14125805d213e425c3ab81530f76110c2479160830f0ce4219806d030e1dac772820122d1061e125805d00da1e643b58663213e1d5c8b4815308860344247915b1ea105f607180ab03963b3c7f1833903ee02ac21b80fd049602a40be81a9030d05f60fb843701ae0904309817d0145072e21b833903ee45a43b582a7039600e403641cb9d8e00ec03641c9813a041406f81cf049602ac0e48f4f1d820f4c01c84388393027408280ab039e01bc0e48ecf007212347e941c982ba02ac071830b082603f401c848d0496029c055805d039200740278fed00da1dac84b87570f76111433187cb1fdd07266ba80d707aa1b240e581c90e911b2606b809e891b092c1e984399bf20b2a209ced3076a3aca185cff3076a3c0c0ae8fe2820b373404e81cf00de041418584131b6e036c6e98e0102b61d746e1441386163804025815b1b86058c6e980e71c2e040419c8433049602a405580d7218243941e8841287ab0c34050430b849602ac18590b11b6e036c6e984391d550c2e05380a9015636ec18583d51c0202ac05480a70616374c0738e1701fa092c87283d1067210cc70e8dc3082710841028e1b082642940a985750af238642538e12882702b405580d70f86203c16382e906ea1b3c364430b9c023bcc6ee804503ee03f40ae8dc30496017476683b907660f4416587810f86431c3af87bb0c5614ec37c417d861a0c2c3d2410582fa073c700815b020905f60e7824b02fa38348398dba82fb38040be83d59b7606ac6e9417d82ba041670683b51b8502760e7806f020a05f41ea809d1f49049e29985a6813b10cc19c84071e3a0d0c0938ecb02b63bc40f38101013a3a2401b91210ed64534209818307a23f0c21081f71e81104e0d681631e810276765815b1de204040f38433067203b4153804b1ec6091401d91010ed61db43b883b3213e45343b487a902a602740c1818507a2108410281f71f6e3d041cac5d7043102760d4809d05d20e6413741279e3a00e4890876b229a049c74481af0f263bc41d9848c824f00e4890876d211e1dac8a68f1d01fa0a9c7b18413024e0e542468ef10f2705743ca8f4107a21dfa246c03922421dac8a680fd080e079c1eb8182882703b403d803922421dac84f80fd08660ce40d4841303563bc47a081e702a607dc12081691f6a15d42bb8fb71f6217b403280d487ab04147d28105039e05f403783d51f59104e0ae8f410356056c76543d5865e0a9c7b18fb9048a44043b59097227619a47dd417d9be604160e7806f020a0f540be8f2706720ca421982a71e2a4404209876b03ba45a2209c339065201dc02e91010ed620348b48793040a3cd20bec48d03d6077c194824b00ee01742098edd1cda3d5c01b91210ed6425c86587bb0596198c0be875708863d6433783171ea13b762098edd091a077419c8329086e3ba2209cedd091a104c0ef81dd06720ca4880876b22d210dc7a44edd891a077419c83290866458a246cedd1e023b7c20383431d3a3d24213848c9e033b7476f8339065210dc0fb8ee9a2d21dac8b54edf84960ca48aa82cb07a20ce421987951e5e0a9c125832922aa0b1c7b8807700ba3d743b58771101a45a43d482051e763c047748edf1eed3dc6194807700760bbc7248e6d02023f127aed101224200dc73d4f2f88660ce478cc1f708413b76797832922061dac12590cb058e0ba476e8f491eba3c647674f5d81da3ce2799c0610402035276ed1030ed6425c19487bb0496432c16382e905960f4402e8077101a453484f80ed067210cc3ca8421040a3ce476e8f5d03523cca7aec0fd030a3c6477290ed1ead3ce602580a09dbf086408091709dbb3b743348ede9e5f0ce4194843703ee458a209cef31ed90f5608283d500de073c2098e5d0652092c8aa82c705de3c541538f2688273cbc79c81e31e1a104c3b5910122423c5401c90df03863ada209c3290496432c20982ca9e733cbc7718f0d1e4e0ca41258f391eba1dac3b890cb0f52) (ReplayFast.packedGroup 6 0x30c8f2c5f50ea545468a8808b23c70d0c17a51e18116395a4f8d1dd010201fc4f891df8c761aaa8eec6ad2349476e2e38ebc9e53020403d807d1cae3c9c26f85251e5147661e591910e3e1ccc2c091d910ee08f40b851d98b0e21b28ebc5910ac5475638f8730a3a70a0418951d187f601ec03f83692351473e1bc8398a37b0ff403d807d2379473608d81d8a39713ec8e4c6cb100a1e1a8e3c26b219d47162c885f4a38712e425e87b8a32f469c38f85c90b8e465c39951c185de0bac7494f67906a05ec4974e799cf20bb47b351bf8c4a194275ec08100fa17a42e04eb580fe3ad48df81ad035e3af28dfceb500f601fc71481ab1cc5469e8d38846a37b173c11b81d6a37716244d3518d9152226c8c688a4a373130434b51b7810201f42e491aea36b046c1cc51b38c4a0afc8d8c4c10d3946be29f85c2a35b0d8418951ab8baa16a2792c17b1e49468e1ff91a2a3531ad418c4f07857e0f7275ac07b00fe01f47298f0703623ad23dfc4f70f7d46861c091a0a34f05ec4d651a5810201fc35351a384fa0c6a8d0c17b07b1467e01380170e2e1c540a5519d8b12155a8cdc9310b1224aa8ccc9510b1226828cbc96b0b1227228cac07b00fa173c11881d6a32710242145191804e030c0ab518f8b124052843c3fb210d46362c4918b8a66155a738c1af1ce13cae31086f89da33b4479581af1d3d462602780a0a30f0afc1eb425b84b6097438751858e1e09741f6518380ee0c843c35181a212100c04f50a389ee112c24c90a3099145fe07a852ca2fb01741228756a2f713ec225866f093145e60808782a2ef04f41d745e38bf2178a8bac1fd07ca067a8b9c0f103ee03528b8c0f122df07e406a516d866a0bec8b5c24f05bd45a60fb8339086e10828b3c5330b5145963438654a2c718943295161816e0ab28afd10f01aa01f41f6515d89be137471851598696109a309c6130925455e26986aaa2ab03cc0758e36a29f13c43098496a2870bac16251378d26104a898c0372237137c047511983ce04040c1511786721082888c5332045443e03f833d01a943f62e581d88f1b154c890878d025143ee05086b50a5943e63ad876c8f07016c3c150f783ce060c87b8152a1e30c8412382eb058d43be27f8667092943b60fd90e5821e055a870c1fd07ca0cf421050df87ca3f0286dc08b09d5433618690c181da028285cc59b0c3142c68588440a16f1374300459d8b3a1cea858c7af0c3d42b629885830aad427631186f8a127188c328508786c21102841c3cd0e7541ce09c83a8a0cb09f41d3504182820f0c1d4502d8b9a1d22802c5cd0ac53ff6084819e9ff311942aa4ff38e1219627f7c53f0ac53fb635687489fcb01cc03b8fe384d60bda7e4c6b30dd53f16381865a9f87172429f85649f770e1c1f64fb58a7e15a27d8c07300ee262a7cac19503b13e4e14283aa9f230dbc3724f8b8b121cca7c0c28505653dee23f856a9eef149430f4f7185aa410a7aec6870e613d5e2c285569eab18d43514f51846e10f27a7c40707d13cd62e58f349e7711942b14f35832a16fa798c47f20a535d61bb839893af1d1437149c386de11024d3c5570dde1cca4b2c6ed0c9d24de31c86370065245629f85bc90871c142de436b86b20daa412c585202916be1fa874887b720944e185af13ee20944e185af00ea01e449b89651b9a269c3a9840713ae210c41289c30b5e245403a80770b7e06541ed49d793ae20944e18525104a270c48a85af00ea01cc6ba4f2f8e3a1cca780c235044a035249bc825138616bc48a89371de3164c30b4ee98b021cca49bc07900e6144427389369dc7051c1d64eb38b0227ae09d856493170d2c17a45af80ea01e42ea85e9134e262c29a85ae93af20944e1891513d6275c4d349f78e0a1d324ebc9d712ca20944e185e913ed385e09181b69aeb186c10481b499fb119427449ef87f227ba4fbc74d0e321c9c4c589f719ef161439949ef850a0e9a4ebc825138627bc29f8cf70e321c9c4fb87310d0e275c2c8847f0ac533de41289c3197717a43a649eb80ea01e42d685351315245603a80790b8e173477448e1880e10a2458c2d50d4920964f5882500ea01cc03b8ef11d66269c77189151162238470b87490dfe1c54388870112ca27dc2c48e191086065465d85bf19ee0fa467c8cfd0be617c419e8d751dbb059c0ea48b19dba1d2403a807707ba38641bd8843080222c276ec07500ee1c5c76e4eb39de227ac759884300ea01e478087490e2a37344b24f0180ea01e42d6807500ee1bdc1ee8e1911c20fc448a4eb39de227ac759807500f237342d589650baa1c543a88749080e3c02781c2d507cd3c0603a807707ee0f6e1ed88e09de301d403c8f011de2210a780cee31c322452771ceb31dc62384779c4170e9d3bc62e885cb1dd325946e689a69dcb0da43734ee39d6601d403b83db1dbf101c3a74edd91623b3e1bd83dc93d73b3c4f589ee9da7093c1704ecf926e3b3603c80731c393b1e03c80771ba53b061e083ae9d67262c39389f70b0e3aae38c87329cdb0d8421d4e1d8a2e139a70dc74b07d1386603a80731bf1385e03a807307ee210c6fcc21303693776283852b01a927ae03c80770d661ab44eb89eb1ba7189434e4dcd8a6616b26e1c05d0fd242cc84690b5001244ea6ddc07909f620326bac07b01d60352687c04f013d)))) (q (q (ReplayFast.packedGroup 6 0x498e03b824b0eb500fe01f81af025102461788090a4c31acc8d2525f857e402a92ec2130c0d496e1259056a4b309ac1ce47bb86521eea92bc2b52015495603182aca4a71ad43a4525180c648ca927c3fb063949363788398a49718cc32d5249909a084c492476780ea1d9a33ec67d0e0619e2923c00b093148be122921aa2f31cac9174dc583ce45e26d3c5330aa936966d28da7035e37126d2c1b103563692922d0f922411b2600880050d91490e1bc8f3ea48317d491ac3f7246948fe359865888eb11d43d6876ca47b1adc81f523b8d6e1d2291cd1010ed60a544065237a20e0d4291ac5cb032a0752919c343055948c61bc8531222948be03280630cf948b620b83f1087d48ae26084e6a453172c3a452278e4e48961e79076a447019403192218c6619ea90fc721213948763508674a4370c8c82b47598eb244ea12fc7090e1a097a90cc3f507d1485e52e858714cd48561229213866244ea857c5d10ac51fde85787f68fbb13bc26e84c708e61f743f752118c7619d2907c45509a548362dc81a6a417168c0c4520988c61c3a903c5bb205548160898156a407100c0eb875d0212069a900c17b0b5147fe04581b8a3fb1c9c39b51fb87e21d228fbc72b0e991f2e25887cb096947d637a839aa3df189432751e78b9e186a8f0c6870ddb19443768730a3b307dc88751a78de615443294f398e8a1d0c0eb8f3903a946963198658a32f188c327518d8c6a0b3c35251518d7618a434b514988f6120c0194fd9878a05ba7dfc01922913e9e2c98fc29f3b013c0524f5f9ebe01ba7b6c07b00fe1adc145831a9ebf01ec03f836104fa0c4a78bc27d075d27be2328566857701ec03e822f03a101be037908111e20aec47483cb0e3e3c5c39886850d0e238c46f89ef0c66101c38f8f5f077527be1bb837913de22327afc72b052219da78bc06f210223c415d88e90e3e3c7c4718f138d0a1cc2742c47f096116760be912085770f2c037836f0052031415d829f1e2e144429288db0b3a22341fc844104121cac3a68e778baa18122cec379072e098415942bb86de0ade1e582b0810b3ea475082ed1f7d01be1e580850b3a01ba044c3cb0b3901be04291bd00de0f2c444885100f601f44a4808b23b63e744db408580de0f2c040807f2102222474291b7136e252404291f714090216037908107963a144a491b7136e2224413808100f601c400b807f005201f416489e91f4e21441fe85d103b2051c463828f04d63c4c73b8f6d1ebe05fc0c08089010a0adc15d91c29f4f252403d807d01163e760bd8e569ecf09ac1794f3f8e4618a437c4f2b880e3c7e395874e9d7b231c09188509d0b01bc84088891d7a031c05c852d23ba281415f838107963a1478f834305e53c7e37287450876101c1eb4e8580de3a148ee8a049d0b01bc4a48979111201ec015801700fe0afc7c886b30dc227a4243846d1f3a0bc47424ebd879601bc840888913aa0e0478f8a0b06de0f2c37587450d5a10ec75e8a049e3f25244bc80810056005c03f85171e3e281416489e9090e11b47ec4f1f857e3e9a78bc36f0dd13af620391869d37020403e85cb0b813a06393907693e3145c300493d823642b2037d1d923220f2c8c6806f127a0e0403d807d13e205ec1ee8e571dc20bb417783d91e3e3c4c1da82a11e2d27c68f3806f236e268411e83cb2322164c0b8493da36e20f438f83cb010201fc41a8731127a210416491f7108d24f634391b30d0627c44234177847a1102037d1d923ce0f2c8c6806f1e5205dc7408959057e0e0449e83dc9d030afc1c0807b00fe0f7474d8e81035a08f479f4e9b8e3e33dc4c04177a3b2479c1e5918d1e5205dc4988959010201fc4e482c9137e01ec015801701163a6a0bbd1d9079646340378f2900f601f40bb892b0116395c49ec17b1d7a25420bbd1d9079646340378f2900f601f40bb893d0116395c75e91a682ef47648c6806f1e521c7c040807f05924694356817712823d7449a41778056005c040807f0592121c1e5807b00fa022c72b817b1d7a05da722c23d087905de045808100fe0b248c8807b00e201f44d789a508da40547428e4509d63a9c72c8585056e0404277851902ee1e0a794c8370b4b1c7c67b883a80df0f2c8ec91e7231a020403f91970b8e01bc15f85a5107a47d441a45a587020afc8c383dd080e45447b3406fa3b2479c1e5918d232e171c3a183810e3e169403791dd127a469c79445a5810201fc41b883d108e14cc795406f870201ec03e806f127a469c8f0406f8e3e0314040807b00fe00a403e82c90d52188431d829f00de47bc04586f91cae16944a889af134a1a1c8fcc46d0c9d47be49586f90a6624ba795cf2b0d513c1e1c08f06a32f0f2c41f893101162564040807b0056005c03f807d1d02395c15f9197059226fc74dc48708da3a6a8c6d1bd23de46328fbc2bf23eb13047d251f188da15528f6c6b30e91479e03d807d23ce47c48fa83fd23d947d68ec91e723220f2c8f891f51082471c4168141202a16040b751f5a36e20f4040807f0592211c41a883b23e7130480351f1a3e217dc8c651f1a31e20da8c6c38100f601f41fe822f03ae07442e5811b02720e648c651ef87fa01ec03e91ed8ba208bc0eb51e7a31e479c80a8587129d479e1c091b723ce0f640bd91eba02a47a62c3897aa3cf101c8db85f7018e) (q (ReplayFast.packedGroup 6 0x3d523eac1ff24191f1e19e87d48cf30ffc7b641fb86761f1a0bece4300e601dc17b8874814f22dc4e380a08147028c356886f0d5e277c41186b1110609ac05340b1809a0a3a053c07300ee0bdc44140a390de208c431887f11ea028c03a807300f2233c72e80771d1205f435a80a701a60b8c1f28752814f028c467807300f2208c43180b1127e029a058c073014601dc03c88cf1d121ad48048678814f01cc03c80a701623aa2059c2e1066a1ba2058c06500e601dc03c8e890d6a402493680751cba1ba43f281fb03fa39241da8ea2814f01cc03b80791d121ad4804926d00f201cc6db80a7016602c403c80731f8e1b22730c4d709aa14fc22a85689c8721d413589bc93b725a446e48cf9046218c03c8073119e24fc051807300ee3a2c437817d1d1e3a9c2848e871b5a029c0009121014e002c059807300ee1dac3ba87e10ff2124c82285790ae2398c721815f1d19271e00d801d05c2034c26a48cf904621bc4ed900910fe271c06984d508b6233a4e3d00905c200c426a8509119f01e403b867d13560f6a449c7430e9a1d4c38283e50b7d06f633786c88147208c437817d10fe218c7308893119e028c077874301d6186c076887f112601e403b86b3037a3edc7d98f410bfa3b1c4de41bd817e4024170824f055902be37985ac814721fc4498863014606a40538001015e01d403c807300ee271c7db8f1d1be606f47a091210ee21ea410c85fd09cd3ab60ca85c09cc3208c4378e61018203bc753c4d508aa116c2574e6193b64624050801d09aa140c28484ae9cb71d143a18dc7832a27ee2df870d07d9276e449887f80e601dc43f496980ea01dc767491b8e863bc245bc0bf01820b8401884d482fb21bc411807300ee05f443fc9fb10fe1acc7f189da82fb208c437807300ee246c4b4817d1b8e098417b88b69b8f01d403c80771e3a07fc0398e89112601c46e386e101da43348c48015095e0d7428680d49b8f01dc03c8f6300e63a244498dc701de1ba26e3c07300ee01e474480751e3a029c0058001014646240e08faf1d9637cc890876d0ee63ee43d688030c9a11dc3478553202905f6411886f1236224c804817d0cf302fc170824f06e20ab20bec82310de224c804896912361acc00480b100f201cc4e3926d0cf23a54156824f051e3ab402a8db71d4e3abc3cc866902f919e603a807300f239740ff900924da0cd47568eaf05c219a4011825d07b61f942868678938f4024050801b009a0b8419a82ac92d321bc4498745014e002c00080b300ea01e403b850b09aa135c018801d08c6116c2dd89691e36371c890876b0fc212544d5c6290d3925a603a807320120b9417080bf067a02841f48e611cb63944383866f0cfe0f6a48dc86311eb224c467c8830d7201e4039807705ee13a434e826108ca188432e48b79126220c3598ec710f1224e35b86b51d8e277a43fc9fb0d6a21fa437c7431046218c4e3886f00e601e44498ecd116e139c288823d227121be44985d510c601d403c807310de1ac44678ecd09d216ac45b846508da26ac2cd929d12d121be48d88930baa218c03a807900e63ec447a8ecd09d216ac45b846508da21bc95088689237224c48d49c7a53e208a48dc91b0d621abc4e3529f9126218c3a1807900e63b3427388b70a223f962cd8616938f01cc03b885d1fc6243a49fc51109cd24ee38383e6926708f430c48f5919e21e4357887e919f1adc35889da916f01cc03b89c70d621abc43a8fe31379229e08d839c913f08dc8f34899832a4a22449c863112601e403b8ec722a21a741ed86f323ee22642ea902313463b342f489bc913347dc2ea86b7204621bc76685e910e9224e03c80770d3601e40398077254a0bd2431c07900e601dc44c86af0d6e1acc49d893f10c6454434e83db0dea1cac3a782f5080e0d2c47a9187112522664998fe510c61ac4763893a9127105c4674823912601e403984e7104622b444f929f117a01e403988930a2e229c274846508da4a8444c48238d5e22dc449929f117a208c03c807300ee1a6c952c6d509cd227e451807500f216b429a889ea543164494e4823904622f494fc6ad0d6622dc76388ac9047208c038807900e601dc95088b7253e4a941ed8ec70d3a22b4310872b23ee1adc33b86750e9e0a74804850d040a03547d080ed1d214a9695088b700f2454294fc07300ee4a9445686b7253d4a96340868707b62314951c72924494a8603980770d624a7e17a88528e731ca439c529d8a7e4012309c3f307cd01a603480010016184a94dc70b0cf54a6631a86af0cb54a5e1c383f307d14a563d58172a52703bc051475985d61e6a364c6c90eb14a46028814a97171a1c3428b8a9e231a1c3428c829ce311b48b14e5f9cbe39c4788528f8b9a1592946c6330ce94a2e616846d17f5207601b881ca41b045c90652898a7e16fa943c1ff1ff94a1631f8032a013095480450e583fa4392941c3c920ed494e2e7840324a54a069408ba30b0a2f02940c5830b0e2eaa93fc24d053d49f616a8314a4f708bc1fe843ca4f31c6c3984955a4ee25542c3894aa4ef16242c2897ca4eb0de437c52138cde484a939c7b5227549c62dd81a08fab0f7c3ea5183858a43d48c1526f819602ec1e58374a4db01cc03c8e7e9cbf06c40d58e5ea4d70f3c4cc526983de15e40a95267869610ba932c2a70cb5) (ReplayFast.packedGroup 6 0x10ba9b3d26520ed4d56130865aa6874d7c572532d86e20352964c3f7032a4d0a896d2c9073541a61ce83990dee1bc42ac864d0e613c76104842e948b0dc48964a418b0a2caa507ca4125624ccc5078a451422294c9af8a24948b29049998a0f14892e669af8c22948b3c7425b8a45153a2e64045906909cd3b263a6872726be2b0a524c26b072d29163a98407265a109a511cbd715763084045872326cd283e52092b123ee4dcc5118a0f1492286453c8a7308da09ac7644a0f896e4ac48fb8a4526f24d549af8a0ea6f34ad453b4a45a6ee4d545228a0ea6ef29c4314872306f249d439993378a9e0e62511d2b1096e288c9aa8a2aa563172c1fb92b0a643048c99b89a70b8e160499053739482498c9b953758e4e16662cc87369e3b0fc478e5373a3ee4c5425b936526de4d549b8d2b516a54dbe95a8b16a6cb4dac9b6808b09d2139c80a84650a224d929b6cb111d962c3a9b5ca8b1d962a32999d2c526654da602680a4a6c74d8c045936789d2139c28884650e664d962c084aaa6c74d7c5eb536186861ba2522ca4526bf09ac85e535d88da374c27482ef1ce1371e2e583f71b8d4d6e0ba808b1c2d48262309208a6b30dbc995535784c2492a9aac46d20d213929a9c5250dc54d2e0ba8df8a68716fc37f8748a5a34b44170533d81160bda988ca8f169e2c4c967c46d257f022c27441b5951e2c4c04581b4a503013404f4a41a56a29041fa9311257e47dc49d8f1d080e4cf49408b2714b22eac9678c1ea5034d0c9a59280a6a3161c5275281974e1c6c940534b87ea4d2a9a1cafb144a4ce68358b1ca5031ccc9408b9ea65b0d0c37252cf87ea084c9a1842f06ee0d0c99c839694830fd4988933d14824cb48e7812315024b3c80a533b86860c5299bd2cf134d4cb699b8b5c94830fd4988933d1e3a47dc99d932d148628f4520934f8b124d3638d8732a65b0fd495f931112764cf499d840723ee4d14996934b884e0d0c18a934984c242f2996d32d14654cf62e392b0a6774afc1fa84b7268a0fd4931933d231e4cea9a3c5030c2d4d161b2930ca687084c1fa904307ce05d42038df90856020c1a18318a68311b499fc1231f654cee5a1933b16194cf65a98b17267711b4274916304c2020c18d533984c20c52996ca2b1d9628b295fd32d257d4cde8c78b46a66b101c3a9532d86ca0b4499584d5004a00bc996533389aa4cc628186e2a65f101c213532d8102452432c866108c60a340194ec584c20e5a75dcebb1d8a06b471f532b8a061b9a994c547033a16fa993c4b71ba54c762c28a5c9e3b105c78e87510b6a4c4e3838862a5c3144437552bf856a4c4425b92b523ee4b8498e8dd3257e30c47658c28a57f374c95f926315014afe8fb93131ba6269c76592bea63b47dc9709327263a308a993d32713563082993c9ab24c629c2970d2e126474c8c6e993259d962d52991cb4f13562d327d9cfb30ab14c4e2c093130b8e4c862928616a63f11b42ad52e3a5c631d298ecc89189649b4539531ba4fa313a98cc123134d4c5e29891f0a62b116c28484d4a62716242c28c431ba630fa988c3f50b9606542df89fb0a8e118416884d504a64c3e04d813703b14c361408314927724ec3a8530b86f24c2629a86f8a60f161452d53058102404c2b1856508aa04d401951478102158c2b28455228d4c0e7658c76a603160479d52ff8b26186297ec45d0c314bee38a85aea5f3401c58c52f78236437297ad00718a54b869708b5ca5e700b40d352f18b0a162461f52ef8522101c1dd52ed86f20e6a975c68723a94b7601292dca5d3082421452e7868610ba972c58718094b8e2c18c4ea5c3374c5a952df8442035296ec0cd09b54b6e1b586e6a5b314c461d52d782f63b3a96ac12321b902be057869ca5a71cac33f52c588c64b12968c3350dc949c612e9270a59f1624966c58518854b2e2328658a5931bdc2ab52c78bae180a962c4550cb14b0e20b8752a55712dc95552c18c4649d295fc12314f14af609181b9842606e295dc6230d02193a95cc5330ab141ce1b09072a56f188c20ac37908294ad6393874ca5670d9437452b1a54e1d32957c2130c054ab609181b8a5572cf45a3900716614aa607487b6a4db14c493652a78df61d22952c5311ead4a862c4855aa52b4a540b8529f8e3a41ea94ec5830aa949f609190aca4ef048c8dd5271849e196a936c1231ead498e09191cea41b048c2ab520b851a197a901ca83024630ca8ebc1f301a94636130839ca303048c1cc51738b06315a8a7c123073943ee1408660a1ef0a0432d50938de61a72839c2810639412e10981b2a08b095419d82e6a083129c33e503b86c20fec86c503984262f427e3c1230ab53ee620490d29f6f0d943754fb38dee0e627d7c5890b062cd27b6d2770e653d562988f3e9e3b1d2437d87509e37173c90147c181c61f02765c68324f11f7622387dc9cf3470473c4eaf81be08622f1c4f30bc53ab6071914e8a2707fc2894ea78d6249f201fc0fd007d024602080909d4701749314e8f83d6482a746c0ef21f53a2e19c91729d0f040487b4e4981ca40ea721c4f7207117960f885e489f3017c27c49c78b9a475a49fc5cb1d5922662e4889891eb07fc93848cf880241ca45bc6b1231921fe1fc904090eb1a04849486f81de460240bc1f9102d218e1f8904a8c270e1c30948238d5e))) (q (ReplayFast.packedGroup 6 0x145c92e4bc585e20e72552c581143129ce13b9012947b09ac8f04a3984d64592507c71d0e6113660dd81a0836b283c0da8a3d09b228e40da92aa89b313640da936489b306d426c8a39173229cc95a936c94f32b849af8c7094e706d426c803109ae034c170802f0a06034450793a503424e9a50cc13b0ad506d650785c9036a14fc8a385be836b283c53c81b50b2e420a0daca0f0e2a172453c8b9b0a7e16fc0ba8899147212dc9998a19160628bc5a38213036928662e4853f0b7e05d45f78aa514e64d7c50c4aa5a71e172429f8bc526062a94135839b0dea194c2cb8f3aa71f412c981c11b0b2e3f0a53cd2c3141e226451c85c90e2a4ccc53c8b9b8d6a16ba53cc5c90a7e16fc0ba8a7917fa2a045e7938f18fd29e68fb9303173629e45394b9b8b9214fc2df81751736046c9ca8fc2a71f4e5c5764b9ba09606dc5cd808b15492fbe5f78a6b271e2b82981d30318e14db66449343a6be2bb2982c7430dc528e695a8a38a5f709ac8b14a39941e4bec51c8a3d8b9a4db47784a3994724bec51e8b41162e2d2c8f9d1f3166928f697d84d90e9a1c1c8fb8a3908c200c45078715096e28f42e883f70e921ad43598a3b02ea4c14312934326b216b480386f7270e2b4251ec4d909ae1154231802f0a06034425b81a1147a1ad482186e7056a0bec32f9390947b00c451e53919ba61a743148c84a70f09ac9c55359a6be2b6a982cc6518ea4b768038c4e947b275c51dc3ed07d20cf41704a39a5f6283c51c84d709b211542308a3b0e864d6251dc3f10ad2158c0b38165138528e697d92dd141e4e7426b84d9006200749c8874d0ea6101c38c8a390ba23ba49824a39896e4e1c51e8a3b200e28e29d2c4d908aa11842e893a4a74f1d3438389d707d94e962b185690b02046c926539da5f6135c28192b327394e462e69390a73b136401781a909ae03440d0845508c200c40698a0f05c21d3438383ed0e8e4e729d1c70b07cd4e2e1cd938b0ca54e862328568a5f74b0c97d539b8ad24e6608d91ce9237149448d52fba6664bea9c9c63904ee196a926d24d0e654cce3599332a66b18e413d865aa5f74e6c507889925f614fc2e485bf27264e6499a8a1d04d64e7c8b15335941e14fc2e492fb272612dc99a8b9d27422a9a99aca0f0a7e17242df914725f64e4c25b933515ca2fc49d0c08b09d24e7e232939d8b2a158a9cdca0f11324bec29f85c90b7e4e4c5748bc914ee05d48a38bf7272e31d29ccca9314662c1c0ba9147162e2d2c9cbc08b1bf14e4e507853f0b924c549c993958b023aac3a653938ac6115426a850309654cd699a906aa28f4e4426a8031004a00742c99146a723140c778538f811613a40db938b88ca046c2b452fb8d6a283c2e492faa71316542b2530986f216041cc811b1f854b168e79015023631de2c085649813172429f8055174301442b44abf8b0e3022507ca0f09b22afc5ccc6b325892afe63b8ba127162afc5cc8b22a59f1acc3714ba1a56a4b0c5d04ee58d6a3b925d0cc77259e4e245d58c7706f247dc5d38629141e1c7c5d09309173d4e2650784d70ea6101c9c3c50326c34d84213536fa6de30629bbd00718194dbe2c38c06a66314d460652cf98ee2c9c50791f716423b2c9678b1e98ef283c96792b518ed4c969928b5c98ef283c26b84d901a60344281874d006200bc383936505c231dc9c7861b09b200c426b80d305c2034401793310e8a0fb411881a098ef47dc9b78a0f09ae1d34383871926ca136401880d305c212dc9bb874507da05d49c38c771b9a31aa63bc7310d063e2c63b536f941e4ad49678a0f27124db426b84d901a600c49c582e126dd4e3e3a385cf03420fb29c6c533270b14c461e536f8e9a1c6438384b70dc61d0c3a2861707da16040ba93850e664dba9c5ca0f26cb4d9426b5389a712283c967c6b3259d4e2650784b709ae1364069874d256a00c4383871926ee1d1435a82e107da05d49c3936f0e6616242c28ac726ba2f7a9b7cdcd26dd4e1e9c292f125c54e166e6873318c94dde5079330a6cb1ad49b25371845e076a9b7cbe926ba2b6a9b6c50309ad4cc699884d6a6cb0d94995536384d64042991c37707cd4c860d784e8a62311b42ac52cfa58a4cc426d4ec9a316319272dc5810965291e37d86fd0ce9288e1bb83ec942f1c1c3858674941f12dc50786b50d664c5450b91f7256a224c5118a5314aa3b2c52c4a23a3ee291c5118ec9184d288e8fb8a230e9a1c649b18ecb1579291e58f8b211d962c9a50bca0f0d661ad425b91f7256a224c50b8a471cb629cc5408a799d9629e272dd32117fa32249678aec948f4c445174a17941e224c95a93652646285c35984b7148e29dc9ae8a4c948f47dc25b8e5b26ba3b2c5234e5ba3ee1acc4499376942f47dc35a84b7142e28745758e5b26d70ad44d54a17a6d647dc35a84b71ba63b2c15a8dc7142d4dae35986b511262852991d2b523ee1acc35a84b726464daa449c8931cb54c8e9918b1726ba2d4a991d32326ba4db2991ca2b1cb60ad4991536ba6d62a4a9b2ca0f262a12dc93191f70d661ad49c2936526ba4db49b75365a6ca4dc29c2c6b5270a4ad454953858d6a1acc8fb936a8337066c20f85bf0e0a1d429c1c20911c14e061b886eaa6ff16245a2537b885e4dec17c537d880e41f29bdc1b107394b969728c16a6f30dbc21d53738426) (q (ReplayFast.packedGroup 6 0x408c5fb54299792279c4f183f7032a172c62785830a6242b488a811b024a047c317863103aa1d7c10484290c0610bc20784110bb60d2485a493d814e489c63a83f7127a31946278387215a43a408d8175209e0eb249ec38707ee06548278c4f127a0eb2a13c5892022369c3268734a84b47dc37287af0dc5508e9ac8b40a82b4d7c58b51bfa37e1b6c1759402a3070c848c15231a22a18948748c6a94474ef491894152846288c412935f158d288e9de9231282a288ca11d22718fe311c5a5853125f3189488a5231a5f2463c918542184d6458c9a1c553073948c697c93bd244e50849a19227277a4be4a108625217a09ac9188ad0a8432cd4a0fcfaf0a621554a0ec46d162d506e1b885290dd14be69de922728324be485e826b253e2adaa0ccac326be2c9aa0bd31717d150061bc83990a6a1c94a0053c787ee00b49e35415963a4d7c55c51cd84d6473288ac3792229504e1358874a82305d40ea540f871e28eaa06c583262d4d76260935ca817145c3035409880e4562a03c4650ca550168da81d4a30b461451d4f4f8e1a3d3aa01c6250d314ffe0ad815d03a94fee28585f4a7ef160c82851af8ba206548d745f98bf213929f7c37927db14d488a53df878e3a022a4ca3b07da00b4018854904b54f562368da6814f4ef405351e581a647929dec387276b0f1446753a58786233a9cac2850cb94b2e9658da6a72305d48b35377a2164db602781d8a6ab13048a84edd86961b6a5efc4830cb9029e91380a693f705a476e453da6aa400a053d3c50a7a4ddc4fd8bdf162e2c9c5a58b5f0a2e3ebc0534bdfa78a27ec5ef918f25f34a7c58c4bdfa78a2f7c4fdc53d032a0fdc4fd9173882e4ef24fdd3c50a7a4ddc1fb819527be172c8b99391272a4db44fd8b9d176e145c2c180a693f70fdc29e819527be4f149bb91732722172c9ca936d274a145c053858325f22b42053c1950b960fdc3038601041217540eb89fb014e17029d2d2f915694db662c85830a621554232936ca72b2b0c5d592f918654e468b9853d26ee06542e583f715ca2f0497c8c80a6ef172c1fb91eca6cb142c26a51738a7a172c9e283f723da45cc8c781950b960fdc80a8587202e2e7c97c8ab6a2e70fdc29e85cb23da06549e2871f22e61ccc2c29017175a2b1c97cc37906964e528b9c3f70a7a06542e593c523da2ae45d18c1d06964cbc61ad3b307d114f629e8c3516824f1458d8825165130d69e2853d186a2c9c58b8b4b0a662d749ea9022986b14f461a93c522e6463c97c533788ca369a97ccb0909824be28b9d3c5231e2c8a743c175272130d69e28bdf963a288e4128b2a90cf1484371453da78a14f44338c1518be288c5ef4c0fa66e3cfa5efd3c510ce31ac60a938506f2155479f846527de31a2511c5831879219e433853314462f7c607858317ce130481185f909ca154c8e74c0f90ce288c5ef853303520f445f889d3139e2b9481190bd06f209a41318399188e15cc9fa4bdfa2e631fa511c8670a66369c2ab811b17be14cc23283791e7e303c80e902302ea175451187070e99303e6078bfa97bf219c2998da708ca0de485e93650c4218cc37c8723191d219e9e28c1f18622f7426093768a7b14f4433918f17bd303e31993a49803093c9da4bdfa78a219c80a85871801219e9e28c0f104a30d229ec53d231e219a511c3f727d9219e5ef8867104a1c7c56388250a66407403a81a907a23a1c1bc86f9072e0e641df863104d201749fa49ab8c5226ac37c82b514452f7e966901490d317543a848678eae40523c8c6b324951d5e2c28bde8a7b4f141fb81a90eae4fdc9fd84c107a24ffc434886706f21c7c85e8399008a5004379853b0a7a1a7409482470f21500685e804506f249d431893f4a7ff130480a8379072e098484984650cba1c0c9ef81750b564ff62ea874ca7f72afc80a53f9879605ca9fbc757278a40543ecc58717a51d5e9e281a90c8e0f444ab89531572306c5ea84c106f21c7c1cc839704d2098c9fa86f30a7614f434e875705de1f6423b84e8a7eb408c37c901d03d618bc0c1c0fd03054f2e2d393cb0b594fce1e5927aa7e317542d353ef8c664db2849c4c109ca13a42fc82ef2126169a0c1c18321321d8a9f6d3df209e28ec32f801b0e86442e0ea910b03b14fae299901ca7d3130405753e78e661bbc2aa53e5898213929f1c2870cc14f861bc871f07754f7e385863914754f769e083e6a7b7020c27550218ba204ec810918903b14f665a0858716514f2e0ba93caa3e747cc58b53d78c521aec34c53d58bae2cd29e9c43d054e10fa9e8cb37161a40745a353cf83ee07529e6c3e907d601fc9e053cb8baa4eea9e4c07d00fe0faa9e3c19114754f1623f93aaa787130440953c1871a0e3c01953bf80fa01ec0ec53bd87d21c1c77953bba6264eba9dcc41708794ede09d85d107ee076451d9021003602829dac33505c14ece383874ea763034c2fa50918252424410c53af882e1d428f6c71323d94eb622a84d4954b174455253ab8ba204ec9d4c5950ad54dc609d9370a73b14bc37b939ca74f05d480e53a59d8a1972991d323072d4e768da8568a6f70d2c9bd51cd86f20e6c17b808323994e561cc842f02364e4610481d4a71f0d2c9b9536da17a4d96130865ca6671a1493c53038a2e4aae04584e6a3c30d2c36e514784c23cee319865c97df) (ReplayFast.packedGroup 6 0x511c09a83f7032204640af81d4a8b30dec8c3545795ee0afc5ae54558cb61c2c1d34133826600caa29c389071600caa28c04f2211513e1018170a89b1754a1e544b828e0eba938d27105cd51260c5812d04420742a23c5d1202600cc09a8564a88b173c3a4544383b6076411081a6a88304e41d7543f84621872034c05f00d1042e085810d0e1d4b7e11692dea87b172c2de50f78c6a1ac487b4f1b9e02035404c8f1aa877151c2df54378c6a22c635888b0a8631ac42e7903ea85f00540128065090e12c2a15c50d09655056876816ca78f43b40ea4b578d061a1c5ab5331832a170a8c2c7050ac52866575826b16b105f60be94152662029c2e78a190e9e1c144f54a19814e173c1fb8a190e1a0f8c81085629433029c2e78715143215948c281bb1eed461620f841d014e173c1fb8a3b230a008c3a594010c2d286650c80a7083e4f1c0ab855f046205b2a11c2310c3d286605385cf1431506630b861f0bda3c02a0ac0a70b2605f2a00c5230a56457a9fac52509654cc6998817ca7b313045f3533187ee029c38a85cf26614b6629992d893870f044e153a78e1a4e9a0bed01502f94cb68fb8f1f265a10746ee532da3ee3c7c2f686e9083a4cb29dbd42d074d166606f912082fb05f42cc93b6a7ab166c7bb53b7870e1c3405393a728324edc9ac853326be47c455a53b7962e4f545a053a78bd23cd22ccc0a70e0e1662998c6b90e914b26577826b16bd46fe62b931717f926e62cd84b493571ca42cc454987ee107c0c683e882fb05f405385cf07ee152437d87270e921ae44dc8e61274e1c9c3958719014e0fdc99889ab27aa155c08d8525282a0fdc1d483ad054e1ba24d5cbdd185a130480e8175135526e639389b9182a4c5c61e4549a59246fc2a493a795864f5455a4549a59246fc73093310c4a15241c993a727aa50529d3ce61222a3032998cc3123e22ff22a4d2c9237e39840be83f726624f5458b87170a9205d498553319cc22c9c5ee8717274e1522985d3fd0b514b260be91bf182a505c61e51cd8c4a49d28dfd375014d3986299933093731c9c5f448938d021aec8df4873883a1d3a0bec0a70b9e17a444992c8814f39842c0817d014e21cc9138c7513721c341bb838716860e6408d92f1182e424e2e88564937305f443980a7127a50c462d8c7115ba489c63a83d121262d0c2e889bd137206a438f8379258a0e641cb852f04c609a49fa8bea9cc305f40538873244e405463a487382fa489c053887319123984759c58718953986439817d014e312c053922702fa21cc7978c88954b11942584873954a24f4053817d10e60e1c38685d1258a2b32570c11b0ac92a965708873014e05f4552893d0ba22cdc94f901506f216041cc811b0aca4edca1d8be0966f4a7c61b4ae190e605f405391cd159b40542c38b2c954b24f453cc53f14f121ce0be9227014e21cc5528c6516a6313c29a942a954b029c0be922716a624f42e8853f032a50c479a85c306ee2cda439c387239905f6439817d070e2a945a3935f15c12a960be870d127a17447599015244e21cc0be838716961c3449e85d115ca0ddc566487382fa1c3449e85d11d6640545528873244e2bb449e85d102fa1c34a034aa590e605f41c39227202a2d72439c93d0ba23984439862502fa0ddc3868aa5285e4e1c80a85810b0e50f2552c87302fa0e1c552929f150d2a9649e8e6110e605f41c3922727b22a9480a51f38b024052730c17d127a1c3453cc1951e6a17c42e585c3027629e2566c625270d21ce91388730c4a05f45668ad10e4a39849858ada9cc324f42e883770e1a22640ca85c3166f17c48da8a78959b21cc49e85d10c4a05f41bb870d270d29e62e88e6090e724f42e8817d070e1c3491391f3168222640ca85c30be204ec730417d966e2b340be80a714f105f659b8acd014e05f449e943107a2508c5638ad310e606a4a008aaca8474d7c59b52858c7a4a129e8c26b0ca148c60ca83e8966f2b3449e93b528622cac59b8535276e05d49e8509387ee424a8e6c3f7127a424e0a383c507512b3691891cd286e161c849935f159948c68e694370b0e16048499423127a1744918943d8ba20fdc9d5813b20421594555943b82ea14bc80e52318b0209ac1ce9163023648c2a1cd41121d1424e8e693b5286e161c5438b31239a50dca1193b528722a963128587154a119458590930ca550e68e69437276a50d69139434a86f40548e654358b0e3ebc58c54338b0e162455b5423a84624f48e69431285f1c7c9af907b1589508e49e91cd276a489ca1893d9a7b24052a03c26b073a0e5c08d86f5280e15a2918c4650ad54736a119227276a47cc9188175239948c62d09231286642f2918c6f30c4a48c462b51cda44e4ed4a1191f3127a17441fb83ed056a4734312942f286709ac9f78ad0a39b4734576542fa17a47ce91391f316b9508e91393b5286650bc0ca9422a85f24f4913942f26b150ce49e9227168250c60ca942f87ee0fa438a853f11321d2c8c2542d84ea0a0c0195429867e19f29d2c3cb1385288e1c393a4927b288c0539429127a305c4128c3ea85324f40538a23231e50a2919c3bb084e0a449195429a53e301249eca23244e029c1fb8c75184e24f48b98175032a31948748c4e927b029c913893d16a631d45748c8928523194299942b86f23cfc64291f70baa))))) (q (q (q (ReplayFast.packedGroup 6 0x534ea698ab10d061a145578ab30d66409c23f94daa1f30f1487c54d390c22194a698aaf0d0e2acca6e91f71e3e0814555929f155a149499694e1a92e1082a6fd453006604bc1d4512ba02644aaa6ec86110ca0fe41b789c307824de40fb941b0dd2148406a833f0561536ea6d8aa89de317342928ef0a9b740542c28aaaa9a7218443282850c66197432d8745090611eca2983c5074d4e461428633074e4c1e3a2865aa51314944dc512b828216542b350f98d660a149c990270cb60eac22c8053025e00ca231c7090b7e170c2319364a1b30eec1df81ed02a5429e28584d2a0670ad479b4ff189a216f27efd30714a11ce61b790d885571ce41e680b705553f7613490ce9f1f0fec1b4843e9f130154a344f63856a0bbc7b14f838cde19a47ef4f5385b60b3405344c783e601f407990a6812707cc0cf405f889613dc02f807903ce1e2487987f321421de426382c502f6024a7a6c0e922553d1e0f7857528cd3c8e03f833b01a93bbe07e81df03090b8e2708f2284bb0b8c16f825d0d453bae2fd81e51d5d1e3601c878c886310c43a44ebf8c6a1a926dec5170c0926ce2e492888cdb21a4301457f80c60aba2bec6b5207d15ee2058426892318ec458448fa53e26ea0a7c7271f0615ec81989bb029e123c2c3858100c2124444e457b829e123c382858113d62552247c8c31f06053c2c08061091e40cc248d39902d9123e0a78705133216044f594c0829f3e0c755857f244e230c336857b244e1c1438c89bb29b21cac4fa83791b7a25d4298848f092220a402b86032492083410a89b30afa053c75f49b3a44e1c6438394c9077623b420383f71c360fa49c889b29d7f0a5414987b90aaa012485e4e1b8e0e1c140ca8f3507ee386a758c5cb032a0fdc4fd4dbda44e26ec2ca89eb2492180a2bdceab244e3e0c3828f471d5615fc913866d0e3215ec4ba466d9d56489c4cc457f9d5615fc39389988aff1c9c75589bb11863e0ca6c872b13ea175c4d985db0bba175438c87050cda15fc2bc848f1dde0de44dd859502d2059c4ba83bf1052018402b8293052a3afc6de8eb1023e049487c806c9d7f20a406580c900c2015c92482151e6a203447684210ed610248818dc08aff3aac4618f8329b21c643828f4712ea3afc2988eeb0afd3afe7a389751376032c064806500c63e3c0b481671d7e3cd4476842108123e22775c7051f063aac7a383b5052a3baa7a3c9bb00ca16544f5924920663d4a775cf831d56230c38289bb019603240328021002a25d47758ff108423cd4819814b1d7d3bae41489bb01960324032816902ce3afc79a88ed08423d34705904d219d3afe0329249109a048c75f466d9376175c4d985d501960324032806300c23f742ca89750cda3bdc7bf83b529a6108479a924920663d1a336c53106f2018c03085790cda3baa7eec06500c23f742bc8efca9b3489c49254d7a53e23faa6ac2610559534e03280611dea15e47e854d1832a532e1fb83e893d717444f54f839f06532c75554cf82f643a2a65c72b1376161ca658988a99b2e6c05353898ba204ec9c454cb80ca16044aa84b108fe3b2c4c14f058b2a3f0a2bdc5310af53bbe4fa806300c23bbc3358f049f07489c7c14fe78ba241627edc52d09653e0e1e594cb0e5627d450389bb019a02ec0328063128a14b428b8fdb1f0619bc7f354cb80c60dbc15849d188fe48fa4e0c3cb02e126ee4be806313762704032867c9377489c4e8871d0e62489c4e886831376198ca658f2ea98b1654a6254cb804a16044aa847f0f9510b607080df085945f601d917d07a953261c084090775531e35a83690dc93c0e1fa8f02a74722c416a93a2a98b11fc7f754c388fe4692a60c95512ea160c4e8507387f641caa5fc6ad0d495106200944093870fe44e153318b964cc2a5ec6b721f53a9e1fa8ea681230374048543b8b9650ea99ac6b7266951c61f994709fdf17247f7523980ba48e28e1c0792385472e03c91ca9b8b01d46e254bba8fe029a5e2cbc5085d52e621382ed1d310d5e1b3835701a952862e394a0a96f0a04925506587fe4192a5ac72b29670a7433b54b18d6652bea128f1ea95b19649c99148a957055c1c583a8a9530fac08a81a0a94f164c94754a5869610aa305c60b0ea5528e20d841901a924ce2c98932a94317a430d53b987e24ee2a4fc07d0102170a7f4cfe90af23f72a4ec409084d526e1ce94998ab6226aa4bc35d0dd1525638287070231524e31b847d0cb152460e890ed02d5523e1fe82370eb952360b382b0a88f4f04a23548b8a7e150c0d354898ba204ec9df54478ba2404ca238032a90f07cc0d354858c724bcaa41c03303224f327b7c13b0462164c30c81d10faa1592750cf6f1d420bbc7d454818a622cd2a3fc3f7288951f60ff81d0a8f70bac2134f6980fa01fc1f64f639cf63da41768f62a5e71acc32d4f61a5e60b7a73cce791f363a0c1788f60a8d30204a345479840a0fa2a1dc193287551de19a86a4a8eb45b43525473866a0b7a172c24f05c951c61c383a8a8df0afc179546d83fa069aa35c2bf1d9d4f6661e93d918ad51a622a8032a657115499584d2a8cf03ec0a95465a8ae2a4a230c46109a5518e8678b80a8c315e46e2545f857e0bdaa2dc5cb0a8e064ca2d945da6ca170aa2dc5cb287a16fc26a819304a54e1673093851829063e0c785bea88f) (q (ReplayFast.packedGroup 6 0x54f64fc83cf1bfd3ede3a28fb6aa7709f4a20552187ea548416893dcaa4300cc0ce93cca41701fc04082c8890b1adc242920aaa2f0b541fa8ea729f70c6c076809ea8cf0dfc08e8398a60b4c1430b541da83a2c9a892c4171f2f47440374ec396ae2d343428b509d7b16ec81a4e5b81c603846ab4e598dea0e5a10fd121218a087a601c2370c31296e14882ac947309142c5c3232275011e023858a92fb4494036458b823616040b68a391a26162c0d590ed1a01255625895211a1d162e51c8cb5007201b43b887a91472344c65a811b0b0205b438a8f9721da162c5278d010b12077c7574627894635fa308c7130e221c5c5a9812314ed08b614f82a8808f2554388804714721c4c38b9517045a18442a985891f5e265c4cd8c4f023e049432a864f04ce189c3ad876d00da32d2308ca390e221c548ea8c0c845b1c4c37e86fb0e221c5439e897d14b6300c6238c3f045a154c7618ecb188631043a7874d0d4a53ec8ec40478b02011c30884b51cb2396c06986fd0df652cc3b74e5b808e184472d458b8e221c5c75e40479cb20c7c11885812a3e28e439f8617008e128c6878cb51b1233346cf84fd01b201a40f581ef1a0243b467a40479472011c2a98d7e808f17dc51c858b0fb61dc46bf8cb5008e01b272cc581046208a472c94670c2212d2a8ac02b22b539662c0823104523964a33d5150e7e1c5438b86172036228441d8123129d3966a8f82291cb218442594e598e7e019425184530c2e143472c80d492ab1cf49a98954a7031cf43724ebd966a1c4438a8c0d0246298a662ca6f0246307a4aaca392702046c39f8741198a32d401c806d0ed61db484f908f2a7654f4a33895500fa01ec9df8ebd1a0233340d7803f0b1220fa4aac7110e2a03544aa8998a8cf07740fa946719e954f639e8cfaaa771604662938102361cf40b68061232254ec67d80d4aa7728e46898581023605b41018f971b3e17ec52d55398a56546aa9bc73d0a0e1b8aa9ac7130e221c54a99cc272a6330cca97c681185954b611793f8829b05340b7552b84c2433a91bc6850d0e48daa91c7130e2a548ca94c6850d0e3082a91c7130e2a52be61294158d0630aa9c0c73d0a524e0275ec11b0e7e1d0438887150e2e4efc75e89789cb31c4c38a95289a1729f43408a829473160408d87130dfa1bec38887150e2e28e459a8c0d133a313c4cc812314c63e5c6858c590d02314c72c92df093e19d272cc6fd0df652ca685c7111f2e26644ce873d198a4b7c67dc35d0dc9331639e88669473046ca5785890aa6160439f87130e821c54a0a952302da43b40ea8a5b0c32547c101815700323efc04f8ca91a1633ec72c8cc5103a40dc5308a3914b9548e38994af0b121c5ca91868725e22cb4118812314b9548e6228b330462048c5305415a95e1624a0a873d26a6548aa94c017090d548e38986fd0df630fc4c089bb14b61a0c110822d1882548c29094b301a950562c4858102361cfc7bb8a5b1f2f50547cb54af8e261c5460286870d06302c6038715129e252c39e94aeaa4f1cf49a955258a521baaa91c73d0dc5548607784b2aa3f1cfca8ec5272a3708ec30f55178e221c54a8b55198e7e1bfc063949f0be9545e80b8c5894b71c5438b8a5b1656048c60155158e2a1c5c4a5883902462272a89c5770aea361aa88c6b12a19543e1e09378a77707e40f993baa0c7105c831550d8c761a9299dc4092016109c15a933aaa171c5420181ceaa1318eca83c72b0ced541620b843aaa0709ac376550185a2410a927c2810d6e493aa7fc28129fb1adc32d54fb8a161e4aa3cc1ff28f153e63a1874503ad441e8839100a9ef1a1c53854f58e2a17243a452b5a56a1ebc83154f38b2615aa848c0fb03c24242a5bc5c70b9e06827ffc7430e8e0c627fbc04d22113fd602985629f1b1adca5b48f58d620b541f583e70e16045447a86a89caf18eca5f47cf9f1a1f3c72b409185e2004400387b50ef21da404882710c4e11a4327410d821204342df4f998ba215a27cbc7410e7e07527c6c1b11cad39460d881ab1ca106f627f81bc88eb00f422384e108ea03648904f0ba9461d42784c61701e61862761c68723dd39a67348f971fea19bc7ff4e699cd23e343338f989cd319ac3348ff69cb339640d781ab1cd1396672c81b11e153ae646881231119399e71c8eb9035a3b0a72bce670356395a3e7c1af1e11086e10d87a90f9d53c60808152a9df18d43579477226553b61fe81d684b7096c16f54eb8a16483a033c1e100cd53a612d8fc0a20f441c1a754e7865e2032a72c44b09ee12529d6c5032759538e02a803308fa5372194c32915654d1e7178e1f24e70ed471350e3806200bc1c890e2a46f31bc610858919094366284845b22b5429633492150f7a2024344400b8016004482b4f9188aa4d927bac6b31f213afe3578ebe9d4714043664e6d80b601741df4ab39d4649ca558c3fb1cd92abe1df90d900b63dd2556d0a50ebe14dca334aab8b8e17a42df45e78bce4d1c2de4aa981c248dc8904861a44e2ad44308f2f155529ce02a9141051d219611783fd274921865559227156a16145548587155a17342c0886110ca538c55986870d0a2abc558863308fe3dec32e9053027e29caa71c5251eee185c259822904761434a4b80d48a3713bc28d54dd80aa0a3aa69d4d327be2ad2a6dc6ad1f21) (ReplayFast.packedGroup 6 0x26742c185310aaa11b44a44ea59d26482c8ee89e914161a046fa89f89d3b1c243544e9380be031c01592a322b53a0e13e83749be3226c44a931f115d209e02f80c70056209c4d5915a904f37c4413894900fe395c50291db136e47dc2ea9135133939fe0918e349cf31ad4706c3650dc937de2ea9022904f37c46fa8df1140a267441391bd10a2476c4db8df7080e37aca9e8e0c9bef46f44288df7082e46844784e0d810201f447883cb02f63c9a6fbc07d1bd623c41e58f24904f28143928a0b0e56476c4db85350e9e24a406280c3080e10846ef88c7104e109c8e6834323a627a26f8c05f018e54526f6c08100fe01f47a083d31e190af603d807f00fa393c1e98e6280bf0af40e4805f27be24a20e4cddf1ebd017e15e8ded27be0f1406280c3057a377c211842100be00a414f919101020abc15881c904c20a1413e834313d2222431182f92a82194a6f6c2bd00be4f7c4fc405f857a4f7c33182bd1bbe017c03d807f11e219f450b8ded00de22247078929081237d450282bf1be23a0a6fac08100fe477a6f8c03701b2020403f8fad0f7e3eaa6f6c07b00fe09f483282a50625378e31486bb057e1a626ecc26106250af66f192271bb224a415e8a0b118e01ec03f8ded1be2109c1a5888926920c4a6f8c07f00fa101c9d983ee9bdb24a406280b906860dd49978dfa9bc7489c6ec8929057a282c06280c311e210842048ded20fa1024463807d1be2378c7904df180f601fc1a58df7111137b602f92271bb224a44788409018a030c21082bd1416231c06380b900f621446f68df106961b5c444881d1d4a100c8ca852c9be301ec03f8f9b217a3a4c8e0881c9bdb24a4204907c857b489c4638dd9125237c415e88f106ca222480582bf140a482c9af89e89bc7231c0bd89b7236e498c4bc42bd80be489c6f8836511123764494808100f601fc6f6874707ee21446fa8777140a378c8ed8949136e022c2608e9d1d123aa415282a705720af473f8e7b007607326fac36511120314040807b00fe00a403e840707de1c3478f8777293e27e414f8a05136e252404584c11d5219ac73f4df1a44e231c06280291be2101c78f829f1b5137c69138df51bb21d146f883f51252020403f8777221a378a6f8c8c712520314061807b00fe23c42108df11bef54ac1894df18812231c6f888889beb489c6ec8929118e03140618def111237b44788421081237c69a48e789bdf01ec03f91a89bdb489c03f80811bb201f41f58777080e24a46f185250b3612ca6f1c9d5014e41ac4284dd980fa376c6ec91d122e601ba6ecc3cb1c2a489c6ec84370566098411e8ddb1bc6379620b806e9bc7031c05c807b00fe474c18c86b113d228144a4852d1ce225e46f0c595096537666ec8ddb87f60fc40374dd99b8211026e5c3cb1c2a0ff41179123088136de46c82bf135936ce9fa824080bf36dc02f8db30c6653fc6e58dd5018a02e41ba8791054254fa6eac4171bd5372e3198dc929fe01ba6e4c0c5018636d62108f1e9b67017c6db920b018a01ec03f8029053e36cc6e48dd91c1e372c1538de31b6a37846ea82ef10b2379442f4dd59bb619ac6ea4de19be219ac6f04de39c1e01fc471891713da21f415f84091bdd37666db80b9018a36cc02f8dc906ea1acc03f807d1bb2551c1f787070e164d9a6ecd22700be37246ef8dcb054e101c4fc88c712521c8c1bc92329b970314014829f1d0227e46f1866b1bfd372602f8dc1a24638526d9cdb70d6e0314061807b00fe01f483994ff0e161c0c82182c188421d3a02fcdb700be0b046d98ddf018a00a414f82ad04c2489c94d4db59b6a19ac6d54db3818a030c03d8421249e383a6d4c3791d8a0ab2413d15911110b066db863301bb1cac33a4087810e36a41758dae810f0bb41778dd880bf36dc905808100f601c403f807d2a86489c4138a051252551c6f6919111e2372c2048dc91bde36cc7068df71b820b0415f82c301ba13dc22581e70202017c3c287b90982426404381849bdb01ec03f807d07d637ec33e87451112492c1518ded1b620bb46fa55479b6e24a4062807f005201f44fc829f1bca23c46ef83ef07d6231c38587452a8b4d2432d4de59b9610243358de49aeb01fc03e88db1bbe0fbc6ba88a89c171acc3724dcb80fe01f46f88e0b1b9539e603d807f1cf1550e03d807f1bd601bc35b83fb063154fe31992d2a60f1c2c983529ba17a231a8e9c07b00fe474a70ac3cb1c29448e20b836100dd383e06280c300de10826f4c7072535379e712864d1c6136de6db8e0f018a00a414f808100fe54fc6f08de7224637a427b844b0cce0cb4366880f21661252a9fc66b244e27e2891cde10d2637a27ddcdeb1f2d38566f58ab100dd37ae03f807d1bd537ee03f807d07ea0faa6f5c3f107d536de7098db71d022814040807f1bda38043498e089bbf01fc03e83f31f7536de1e78db69baf13e48918e8e9b7322144fe82bf11d136de7098a0500f601fc33e82a3054a0c4c4448db71b721a4c6d68dd705e237aa6dccdb91bf60bc46ef4db7810201ec03f8db71ec637ca709c72b2421383e70792270e56384a705c3d31c15384e03f8df10102384c70a86750d2618ec502553da3b626dc26089489c1f54f4913807b1b6a020470989e90d02282c8ee8a052a7e383caa0c4e1129154fe01580171292121c26091b7136d))) (q (ReplayFast.packedGroup 6 0x119432c88ae908301f40408017004e052c2e585c30e1201ec0eb83f729da53e408d805f018a030c4598db5108124f66d6805e9167005c013814b00f601f42e580810b861c24a7c811b00561194243865b04c2526c2c08f770f3d210602f865910824a243cf8df121ba4a7c46d483b81b6046c452918d114a036c08d839d002e009c06d81c7029601f40e2807b29f220ec45948e18b9e4f52459c05f1f5a26bc9258685135120ee0e388a500fa071403d8017004e036c0a594f902363514438826b134a1c4c90594bb11c1071e06d811b038d071606d811b004e005c0e2814b038f46dc8e788a4838b071406d811b00be020403e8231038e04ec4a885c30a5e017c3cf8209111a20ec94f8f5712b1071606d82090236017c4598231038e08bc09d81c5129e254474d85d50f3e47748f6893d0c063d0443b4951a332269c4a8494f9a8a37bc8f68ea89167036c08d80c30172009c00b814b233e46dc45288b323a21ad412085cd0b5e238686e88d8916720f4497820923fe21c206dc0db00be46dc8ed879f202922364e6929f1329211e03d807d21f920ee4c0940b12591e7e3cf85850b1226023cfc94f0b0e25623c8c9cd0d0e26fa25dc7090e0a19d206dc4bb00be036c4d0901523d2017a06dc0db0412017c11e890712f61c74399888d134a1a0c4d488e11e3d12ee45289510976498c41e44bb81b6229425d805f046246643c88d4504c240423c8c05f233221c49b19011134a09843c8934d135112ee104805f018e02e47d689af0d0a26a4319892f29fe21c425d89510f3e20f411889a12332502a3cfc08b255912ee2ca847f1f3610b629684b481b7017c03d807d03a2036c452883d1d6a1e7c2168fad135e482c34289ad13521a54319871f239e0de480a81230df216044a8852f1e6110b606d88a500f601f40e8883d0f3e3ad402f807100fe20ec4d286831352395c6e789ad120e1a4c78f8ebb080e04846d2892f084e10a421684bb0642082c87f483b81b6229402f883b108e25ec446c5871f362682423c07b00fa074441e8e5f0b2647ac4d0483b80f601f40e8883d24c6254206dc07b00fa074402f91b701b6211c905883b105a226c45c8eb50f3e2234450c585114122368db889b23b622a44508531111a224492e855509ba2252446d1d110aa0afc6d7888c907701ec03e81d100be22cc6ed884510764d326f9c36523a520ee8db88370b0a20ea6edc05f236e030c013926312ce4d342c0898f82ae05b2472c585131d22ce9a48790908f01ec03e81d1236e017c794807b00fa46dc06d805f1d6a211c4598123024225843418dcf1b4a23f4036876b2196425c3dd871f217a4d7c9f0840f2992099c16248b380be22bc34188b31b9e23944484dcf9bb64e92472d1b71136476c8fb88a90baa1624957484780be473c8db889b254a2282420c05f130e1a0c4c640dba36e01ec03e81d100be036c93088470d0e22bc420812323b626fc8568986908f01ec03e81d1117e211c42440dba36e01ec03e81d101b622fc4248971108f048c8ed89cd215a265206dd20b236e01ec03e81d100be1a1406d884513da259c4598eb50f3e1a4c0918eba81b7482c31980db108e239441a94ff1be6101c44091591239211e8db805f00f601f40e880db103e211c6e78df324c623f26f9c3cb0186009c0ab816a9b9f22344488daf882e20d2423c05f00f601f40e8863301b6207c75a879f0d26031405c842329fe0dd44238855112a0d2c0458e651b5e395481b8e2a908f017c8db88471b5b21ac412886c908f017c34291b723c2499c8ac85110426101c41a8eb92246236c3a19138906b020403f807d07d60fbc3a3870d0b85207e8db8f2881b718cc90591b700f601f40e8808100e201fc9ab8847105a207c41b837b29fe20ac41a82bf230e3b3c0f48399024a047c0c2879d2132453486187a300da373c6f98dad0976036c26f8785042e0ccc8f053578c663ad49ab837b1d6a482c8db94ff26ce0afc8c0896aa6cf46dc8c0886aa6af482c45c94ff057e215294dc47f1e75394e4428db91ca62502930c05f12e21a1c4b0524fa49a22e48d98894a49b017c03f920b1cae22bc34188b28b4b46dc41b85a500bd3ade6ef88cd1d6e482c33c891d057e217a75bcddf119a01fc8d18eb7249a395c15f891ca49b270c42f51a380f601fc35a91a29e1b0afc7294eb780be244434189169ccf01ec03f91a29ca7020403d807f00fa022c7448e53098205ec4724e5f9cbe399a72ec05f00fe27249058e57137e1a0c4e2479f810201ec03e879f1d6e3c340d88e5ca38316447bb4eb7810201ec03e879f1d6d3fce23f8ff3138d46a63a1847f018e02e4015852d234a456c255512387320dec1ce88e326ae3a92839d24d00bd3eb602f89af0d0e26927d5c05f12821a1c49a4f9b8b9a16447bd4f5f8d6e41ca6a2c07b00fe3512754c01700523aa27a0c05f1e82224445784290d06101c78f88b29e830e641bd839d04d6237a793c53326213c9602f89110d0e248a752c05f11be1a1c4744e9392a226b4738892e904f017c442868710f5017e4138e9313aa017c8db89b712923a9450284c1200e2672754c365051d017e02f8ea9018e00ac8fb915a9d53017c063802b22b63a4c4bc882700be3aa42ea89d51e42282c4ce89490b0627c2790d2610d66128c3714ea99d2625e441389d513d2) (q (ReplayFast.packedGroup 6 0x1934133826d09ca0b1428887c309661d7c244853b08a110ae06d81c7003e0aec21688270102005c014828f018602e403d80270856493444a88b9105a022c26084e90c9a39ea215c595084609ac1cb839d0dea046c3298465251210aa413c05f003e0aec03d801700fa174409d910b03a20fdc1188827107a20ec94f88d4907b4a7c436483b81b6071c00f91c7249d209e4548877238e236a216cddf00be007c341842d11c6108c6e4442d878a377c02f84230576007c0e380db018a030c04091dd084210b4312871f070210248a9913f1fa510b603d8881081252e480542bd8a6a46aa0e2c14703890aee73c81c6803f071c03d807f057622bc00f83651bde0c4c1fa8261219e237a00fc1c7010201fc3bb801700520aec14788af057a244402f80db003e00ac03f807d13ba1c7c1bc9233080e102478f88df13b24f341f78f3f0e8e1c3429992c512c10af615d81c7002e00a48e883cb06de0a3c15942bb8392377c46f81c7234621ec1e280c5018601ec03f891108421024a5c8fa2838f017c0e382bb1bbe0f1475282bd1e4a10b4148871f299110b606280b9055e3a0c15842bd83920aee0e3805f057a1a1c457842d1e4a0f2c15d8291107e385215dc01700520aea216c1c700be0af434388af018a02e400b8029084610b4413828f06ea0d2c1568291103f0de438f9015085e0e642c08209023641bc1df442d838e01ec03f842d04c20c4c1a18427080e37ec2048ea4885b071c03f807d219e3a941cb837720850af615e88bf00be26544128f2f12e216048c881411fb10af60e389e1057a21243c88971273210b23c8c05f024641a2216c1c70b2a0af4424805f00f601f42168f2507963b440b9823d139a161c4ca442d838e165415e805f13c2030c013807f00fa10b4947852f0e1a265438e898f041210a420383ef11d20dec86785a58c961be2216c423018602e4013842b8482263a15ec1c713c2017c03d807d057a0744118888c857b071c02f811b027641a493042bb85620abc1b0828e838f036c02f80c50172020403d807f2416071c15e85a5085625c44fe88850a6613042168e531b7221247448791117e207c1788f9f06ea0aec8de811b233a27323c8c13905761e4240fc2bd0856482c0e385a501b627f4260842d219e23a2216c88512e2020403d8027002e377c3e788bf029621240458e7e8857169415e81c7018a02e4216881f1baa0dd406d920b1bbe1f3c215805f1076130434288410c6620f4a83484192ce498c422442b90aa22441a5842a8f9f0fdc3e7483d9bbe020403d883d10aa22441a58e951f7a0a8c7b1483d8522017c00f802b002e01f441e8745279a20fe20393e0907b02049258659054611947de86d709c9207e15e806f00be071c15e85a5085a207c06280b906ea20ec15f893c9077036c260808100fe407c3698f9e903f234441288d48f9f4654053442da41610b406d81c712d6017c3e7846511ca369a3e7d20b0c664e5479d9349117119e61f891728b4b017c0e3892b104a24b215ec1c72416017c03d807f0cf21adc14094ff0636492c330862108060fd4232842d057a25043428938885b017c4fe868513d90af606d84c10d2e139436888bf12e223a496a8848838f0af40e3920b01b610b447b885f123a13042ca847f275612d44198511255510b606380c30172165423f84b50a5a08f44e392051381071e0e382bd818e02e435b8ff30b2a11fc21641c7857a04ec08d8423038e482c06d80c50172020403d807f06ea169445f894113fa221442484c101163a5474482eb0739169602f80db0d0a169442a887d073a11fc8a345a5a4160d2c215807f00fa0e641ce90dd22b20ddc130840707de4a6c471442b810201ec45c8895105a13040458e94857b16547cd91a91ef5071e06280b91075071620085d1277d036e06d81c5028216548c88fd8838b036c0e291a301b6377c02f80c30172071c41f85a506861f3c43594d310be21644158871048221dc2c4821324ba10ac15e84df1bd91f3e05c81c700be036c0e2883f0b4a0d0c061883d0f9e23dc41988410116090475b82f48f9f017c40f83c523b6377c06180b904820314061807b00fa1084213842f0f9e10241098d74907b017c06d8ddf038a20fc2d28343125e20f404591dd1b6e0bd241fc401027246544239199202916960e385a5108220fc438d1db10e121068ed8906907f16948ed80db1bbe23640e291dd1b6e402a2d2c0db0b4a09841e282b28b4b036c0e281c723ba017c2d2888110d6534c42f882b10ee162473882130c0e21ec2888fc88b4b036c0e281c7018602e412091dd1bbe017c41f85a5114222cc2888fc90dd61d0c420808100fa17042ea879f0c0522ce3cf86068b4b169441e483f9262397446d883f0116517a450c21311ee3adc99e48419d2626920e2c0db018a02e40e2883b1f59071606280b9038a20ee33c81c906ea0f147c04791924623a44fe925f110907169308fab0392017c040807d1e4a476c0e285890f22172c41d85d50b8a14bc2aa873308da1c744c3483ba55e180428b88488f23020403e85c10b86175429786010aaa145c23689e0838f072406d41c58f22017a06dc08100f6009c00b807d01b6046c0e281c7029653e441d85cb03ae170c1fb87091082017c45988a121ba23442c288d49143228444d48b380be41cc45f94990d0e) (ReplayFast.packedGroup 6 0xcce4ec833313bb03846d143339b4638f44ee87730fa2278471783331c3e07d4711842506a638fa4f0c2011c3e0cce1998e3e86a70c9c1a949dd9ee627624e2c4f321fd26fe3ff87e6935317342b444978af2125a199c33303ee26fc7114333866601d471081f3138a388a199cda31c5e0ccc4e28e2303e607e47108e3b0a02277401d8e25054226a40708e2a93bb07e471d85010666016c0ee909b01c227664e48e2a938b276471e49bf840a38ec28081fd1c4201d40ee8da301be27144df49d99c7e368c06f8e2f139238ac3698e490f9a224486189cda20238924e4c2a51c590d4e3698352935301d40ee89a921fd26fea3089bf1c65271606880bd01920cb419983271c5238bc71591d904020a940b549bf80ea371487f8575007a38e42528e3087ab203400283d48b3b019400f80d5221e0cfc19c8e291c4e38ac03b824b131a03842ce921a935f0cc427686ca935b08040ab49a9807625424d0c0f11e7926567128de7214926363348e3e93030cec7148077066e38ac71f805b063e03a427a86d5239123a619f88e91c4d25ee19b83391c4e25c61da8e2e92d71b54954421d8bee08724b3ce3521b238ca4b0c32105d6441c85f82c48ec313cc3b0495981ae23324a8ce2d054638924a7c69105cd2506007801102a61e5c89d47e98fce1fa481e908d02a6003489d493d80ee0cac85a493982ba38b2498d155125f13d471f492d8cd638f2491c03b124524ae01d87be9247038c890491d89e238f248bc2eb06a11fbe2258e430fde42cc877490780ee496a47bce2921c23882474c8e31b45239633784ff2166431c24a80112425238e07488df866206f2450c01f1c79167633487bb0f7a1f5c3e386910d2638d42ce90488f931b4c1918243000a092c714833d05c20ba41a888a10f991f1e369866906461b12363c32300ba415c3c3922f0f92090c12588051c4a0ba471486c70f8e437c7e0869107c228ea413c6690002209a2cec1dd016a002428888df22aa388c0ef81e50b39237e28480650da619a4191910f1c521eec3de87d70d8e1a4498a40098da619a405a81dd064638dc2788e3300ca142422d902b11be38bc004910f1c521eec3de87d70d8e1a4426a48df83e207a42cece3b0b763882004ce3709e238cc284806506861b4c1918291001238840ef81e71c46387c0ae82b0801319a405a85bb1c7607bc0f28e1f1c46043c00491751c521eec3de87d70d95002605f801f25bd000600080090b39236603c84ef00d5234684b911e919b440c6d148b3876a387a457c88d1c5913c633383270daa13c445784950fd2201436548af8daa0c9c33384f1115e203c36548af800e03a4450d0c3113744846d1451d9c560c9c07481bd1c4e1474448c2a31c5914767158e3d0cce1b5427880e91c4a00ec8908ead0ee61dd440187f90d1a4a7c28e488d911a0574711488d83be43b47104885a42638ca440c01f0da21b4c71b8e2b067220623cdc66f088a13fc24c421b8f3610940f1821a90fb100c04c81da90f715944f58ffc90ef03543a685070dcd21c693f82b290db037c10b479187ea1e42435cbab1486048c583485f8036027c189418f8b96063a42cd15d1dad215642a8ed909c238da42ac4e309ba38d23fbc0e30fee146a12cc03104b24bcc243483f9a4a338468f883f19a1212622290ee908f4a2c64248458bda1d3241dc1c3107521066d08d890cde34ea41fc577008d20f602a84869077012c0a54837809e20b63898715105920ce029814a905b1154243451b89ba146a415c7130e2a006c8a04827866201aa1cac1e7207a42643d48153072a061240fcced1b0a3364a8980468f9f1f3c334866b1b151f3e69e86671a651e4682181fd07cd16ce114861c885708a430c41a383fe16cc0d142bb822a067a0e3c6ad28ee1b9202fd42d0755007e0e3805f085a007a06dc6292371017e0e3801f01b6482c215805f13da271449c84c1200e263202fc1c7003e10ac02f8df3057621dc413934f10d50aee0e3801f08560aec015881f0f9e1e4447e47cf8576207c485805f0b12036c299801f038e23dc905891d098218a42158df3018a01ec014807d0d2e1a7433482bf259e233428887cf0c0e155c419829f1ca1207e02f81c7003e036c359920b105620b44e489310c52130434e8697057e19a446d86e51bbe0d0c40f88a8905b1acc905882d1bbe0a141e29441204e119441d8da712d624ac4688f0d106d20b64168465269a20ee905919b0b1225ac26084e50a224b3a416c6b30cc2098485e918f113520ae0e3801f0856209e015879188fe16543e5442d8d664d4a215c6330e563c8433a42bb838e47446f28fba803f071c00b8029057610ac00f885f07960dbc15981c9051d007e216935f003d10b621582bb038e005c014842d051e2244228c3cb06de0aca216c42b00be007c3418ddf0392372448b442b80be071c00f82bb01b610b4215845110d621543c89427105621dc410c5cf04624f52228c42b085a017c06d81c7003e114492688b911364d7444a4451a6c609ac1cb86f50ca61194944879e8857005c01482bb085a0a3c02f80db038e007c341807f0b2a209c215887d10aa20ac4308e5728ce22042608dd321160cb4410845102f63ee2410c08100f601f41ce8e7b035e3c52228c0db057601fc0e3805f003e1a0c43e8e5711021304312882100e2)))) (q (q (ReplayFast.packedGroup 6 0x1ac7138e3f1c7a054c710807503ce0d4c3c38805139238ac2f2c6d30d950d4e0c4806b1c4e0a74010802703ba035c28080d50a0a38da0a9c115022e1322035cda30312198c0048e1f076a01ac7178e2d015207840f38e231c4210d48708e2911a21eea035c0270012387c1da8e2f1b16062433180b51b46043c0ee8e2d02a638ac21988191c6e14044838e2921c2388403a806a82a7368c05a81890cc6362c4ee800100d5043e19c833d1c5638a44ee8906816b368c05a80ad220502d605a892f1c6d02d627680f9016a002470f876b213e054c2538e391c7a15d471d84891c56043c498816c821f1dcc3e8876b212e02b42768021004e077406a85e51c4e0cfc7918e3f1c5e38a41a98409021d17960c486630012387c01081dd076a1eec717910f1c5112260048e1f0042009c0ee8488831300bc0c4915a89131ebc07a8e2f223a49ca165c03d0fee481c71a42119b1602dc714807721fd06260048e1f1b1603e4276850d0a12141471d8e351c6e07bc03c85010f06141471b85010012387c02d84ed0a1a38ec0f78d8b0a1238d403c880d0ed615d471c84a51c62435c6d1418593fa38fa089c1131c7d057e4e48e26821f002470f9273021e388408b8115005a32e4264815f01a60a7a0afccb9021e388408a81170992057a087c0091c3e07b420380f9021e06242d0934700ee06140048e1f03da016c6c590b5218638b415189cd1b45061671f84fb205638d2087c2110f39002671f8009030a38ac19a83371c52389c08787b50596198c3dd42cb821e1ed400481851c560cdc71383351c52092c442800901a6057e017915a821f043c7108009030a38ac19c8e2f066a38a41e983371c4e092c0af80d31b1603e401790a1212a0b2c0c486910d26168426d8e34830b122471981851c4e0024069802f053a456a244c1851c4e368c02c810f1c42002419f8e2f13ba057c03a8d8b09fe1e1c3e88489084a26ba244c9dd06a638f20f4c8271c7906164ee8d8b003200b40c284f509fe1fb471b8e330cc6128c7188da31c7a1b4c3cc89950ee61f4440183510d120ba43238e2d078a0a3a0c2c9dd1b46057c02e810f1c4201d46c590b50012034c017818511ca38ca0c2d15b0cc601aa0afc00901a602fc0878e211b1602a405a81e91c5e0cfc71f8da31c4e057c0de8e3282bf0774089c59d1c790026010802703ba1224713815f01aa38fc0898e350ce6388c07989a11c5606140048e3c830b009c01081dd02be03543398e2322aa38fc4d08e2b0daa13d406b81851c5e1224713810f1c4201d42f286c68ce7044c71a8e3f091219cc3f695090f8919ce0878e2103be17940898e351c7e009c01081dd02be035406b84891c4e017403a8d8b01f200bc01687850f0e426440289070d9a38a434889e08bcb179471981131c6a198c86c45e59c7e009c01081dd02be03542448e271b161792089ce3f004e00840ee815f01aa12247138d8b022638cc2f2c0d70bc306f46d141139c7e13ec013802103ba057c06a80d7030a38bc2448e2700ba043c71081130222362c0178cb922b6198c395870f0c7638f444091cb0d96077c4078e23218e268489d87c91c55057e2f084891c4e043c71081130a0238dc71f85050a0e140c7198e3b0b8a38d433785a31b46037c711815f1c7215c44f68c388bc322bc0878e210912389c27680751b160174199d0b50423430c4664185821e38840f484070912389c0888d8b01f20084013802d03ba38fc19980d70a02035471b85050a0e140c7198e3b1c6a19bc2d185e50ae238e40c288110fe23a8c72186910ce238a20c2c5011c6e141c71d85031c6a168c05690990ffe06142f0821102be388a2f2d17b137e1792199ce3f0fc6043c71080751b1607a42448e2700ba1fb43c38805066638ec33987ef8cd238f2339cd8b1d461a4433943338fda00bc18b8e330912389c337805d021e388403a8d8b03d242d486190b30666368a3f6c4ff09f6259a3f1c72b0fc519ce0878e2103d2101c2448e2700ba04446c5802d0ce51f8e3318e3f021e38840f484070912389c02e81130222362c0168cb90e1e18ec339c6711c52092c1e9867305961a4c71a89070f8b00bc27684d48ce701d46c580f90f8a428484c90f3031213fc27d85a11c66412471a467185ce486417043b79b460edc3338e3c8913044c088802d19720a7c2448e33099319c4339870e891300b414f8e3f0cc6043c7108d8b091236b46d184c91b5e07ac71d850b0a0e38d471b892b0a39132627f80f9005a140471b85030a0e38d471d8e3d0896168c24a87ef0fc638a484a87ed1d1e13241e8894e9b5f368c71f84ff0cc601d41db4dad9b46009c01081dd01aa035c016829f1c7e13fc331810f1c4201d46c583b7004e00840ee80d503d6077c71d8e2322aa45c428e492b9c660a7c15086631c4a24ac6d14d8b9b1638fc19389d89b4b486480483ee9b17389c6bac3311c7d35163a687030d4534d60f781e51c3e26be49c8e228ec307943b047d78cd20cc489d87bd0fae26ba4fec4f509fe13ec71b8e331c6a020440c49ed891219f2003c7bd212e1fac3b58495000e01b2280c0e31b450cce8908007092907766d18e3d0666389c0ee80df1c4607d40fb89ec83bb0ccc713850103ba38fc413c331104d140671f83331c4e140471d8203040a27b64598e2e93c30b9c26d83d11a69) (q (ReplayFast.packedGroup 6 0x38bc0f481dd022500060f48003016a389c1918da313ba016405690b51c7e08443318000842302d471387ef07b502b66d180ad000507ae0f08e2283d3057c7198065000602d47138da313ba077427681bd116638bc8878e29125e38dc71f84a31c6200f4890876b1c7a425c33487ba837b00240ee815682bf38fc6d18003016a389c19189dd037902d605a8e3f0006057c71b86d509ea0cec7148077067e38bc18f80c500c627746d1800903ba07ac712824d123a38cc1088e3b03d2198c0ab8e1f03da2602108cda300b200240f889c5101a00d43fa825283d701dc02c803b05d6091c890876b0ee6432c3e890f1058a05441a7840d0d7a20320afc0b5067638a471f800313ba368c71e86d31122389420981510d221a4c3e68e3521864eb43cc8e30816b018c0ee80b51c6e42a471a81eb02be38ca0f5c0b51c6e018c0ee850503d5057e05a8e3700c607740af8e3b0a0e07ae45080d482bf38f40018da31c7e199c1938d3520a902d603180030686077471e801f01aa02d410e815f1c6502d66d18e3d0006277400481dd03d638cc28685091c7e38ec71a829b02ae02d410841eb8006057e2788e3e82a30c8448b40b583de387a001c0031c5501ae150831a800738f40af898d1b4601ac030806300ca000c7138e331c5a0a9c712803b22421dac0a88e3e80d7057c71f801f03ba01ac3f280d51c5202d43dd909707a901ae198801f1b46077406984ed00d61b2471988190a1a142471b8e3b1c6a1b4446c87d703d607c41258e211c5e38a41f2916d048a3892035cda300d6000a129c03308a6116c718851b1c69087671586d713ba142471f8e35053e093412a8e25226e38a2108c05900f20c9c276896b21fe457401a845304a507a64e4850d1c56456c2298e31007a116c71a87f703131b5c71e4151a12e1f84909801121dd02b64ee84a0815718d432f40a9a2ea3882035c0df135d000e00f89dd1c56140471b81dd016a206471980df1c46387c00185771c7205a471640039c3e007c4ee8e2b0a0238dc0ee80b5103238cc05680a90156000c71d913300c6389c33589410fd21252001ce1f003e277471585011c6e077405a88191c6602b4001806b092e018c3358e2680071f9c3f5903d0eea000c93440b59b46037c71189391c3e27744bd8e2a8007000c036406b83ba035c2808e37003e27747158e3f10320354719850321de112c71a40698d620c72005ce3f001638d40328e271b46128c7188e3d003e141428881dd09f601a406a80d722aa07a471181e303c2077c7178e1f21ca3882034ce3d1c4e19a427d8da3007a077405f859d1c5e01ac71483351c560ac44ee81e903da223470f400b9c4e35d46d184a31c6200f471e8e3f0cd2002c0348e2b066a38a4035c7bb212e3d12034ce3d1c4e19a46d1834313ba1e6436982ad0ed61dcc13090970fa21eec17b83508017128c718803d1c7a007c282806503ba035440c80d71c564c5489086910ed6202c3e3400980d638cc0a98e3f0012002c71d806b1c6601a471382111b161782004c15100d2389c0358e330012387c05a8e3f0cde0ed47178339067a38ac71488e90f7638dc3de87eb22f61e6c71a90251c6102d671f80b51c42002c71d85bb1c6a16840a880691c4e01ac71980091c3e19bc1da90a31c5e1a4c19e8e2882a3002c71d81510a0227741088e371c56034c24441518012387c0a883b71c7e01ac71980691c4e19bc0058e3b016a3884017807700f20f6c7148e350a1616ec26d86a125a501a60058e3b00d20cec7148e3f00ee362c19b8e2b13ba002470f805b067e38bc0f687890fe613e440687a301a607740c48e23084a07b410e85f489f302d4710806b1c6616842dd8e431c690626034833b1c5201dc6c583371c5627740048e1f00b60cfc71781ed0f121fcc71f80d3001638ec05a8e2100d638cc0c485771c72183c27c90351c6a1684721418980d20cdc71589dd0012387c19f8e2f03da0cec7148077031101a671f80691b4601ac71989c90a3913e62858ebc8667142c2dd84d280d3002c71d8211016a38840358e330012387c02d8d8b0042009c0ee8e370f4a141c71181e11b4601a42bb8e390c1a17d42dd8e3500f20cca1eac76b119901a60358e331b1601a2108c021004e077406b850101aa141c71b41899b1603e43c1410f8cc60a7a005c00b1c4e002470f81ef00d638cc2bc8d8b139238ac71689dd0546368c712803b22421dd410890ff0fd6198c923400b821e388c0358e331c7e19bc0048e1f1b16002c06f8da2801707bc2bc800a821f062471580091c3e043c19c8970821f01ac7198e3f0cde002470f81ef0af202d47108d8b0042043c2808e37098e38d43f484f883132774087c0091c3e07bc0358e330af2362c496800b9b86002c24c40b59c7e02d471380091c3e079c0358e331b1619bc27f8189076a043c717418980d638cc05a8e270cde002470f80f90042009c0ee818901ae14044ee80d51c6e38ac1da85070a0638bc7168e3b1c6a10cc8898dd6831301ac71984ff016a389c0048e1f03ce01d402d8d8b0f0e423490983d51b4502d601680b5031227747158673866e0a7a0c4c1890012387c0f38075076f01ac7198d8b076e38fa1a9c60d0be906260358e3302a713fc71f40b582ea00240359495142e19d4384811880d7002470f805b1b1632e40c48663016a) (ReplayFast.packedGroup 6 0x23a60d58eee91cb018c79148e38b9224520f9c1bb03e523663578e1091a303bc68748cd87ee520a45cc01928b522d62e78f6e916745e4a1248af88324792450c0e10f7d066e2f9819a91371adc9a2489190e20ac22ddc0eb1a1d090e2dd8242911b014483a488583ce53c2440c1fd221d04d60a281352509209e2c29050903347dc2cc8f1e902b14cc6d390b70b4d07ae91381eb16b920462ca8f7a8db70d1c36186da901f172ca66480b8d6a542a0f5c1eb168e4a7c598423387fa0db4119844086e70dcc402c6b32a4903de04c80f68fff14a43fbc4b50feb1dbc25947f38a7e4e223f8c13f0902159a0f5c1eb16ba0f3c3f881eb20ee2d723f8c1eb0e4e2d723f7d2050f5615923f6c5cf07fa42c410e47a388f2158a3c4c59313d50a5620e83ea83d71e8c54781eb16060a545ad8b310e3a209459187310d0e08f43c48ff3169d1e8e598871d052a1e8c39841eb852a2d6c8ac84071e3e0a54598871d03d61cc23f4c5cf20bd1f8e299918b0b521f5e08d94108f472d6c0f586870f451f262e78c028f8f3fbc9d689148f8b1c4c91d47bd81c2426a3d1cf8d169d0a5614a852526a61d0c359891b0c2e2d3c5898b231662160498b479ba992205480547898e86166c30f86190a4e17543a288b5117217a42f78b3d1662406c29a85a902ea3ce4517817b15ea107461a47878b9a24ca24cc71520590a5629286e3052a1d0c9ea4295847a183c1048295080e10a458142958d662d3c78f91fd264909be35b83fb06c24c320d9c329016e0f9a048c1230365003e06c803722421dac84f87e100e601640f784fd24d215e484d800f052a1262020c24500ba0bc402080730f6a02443bc87690eb6452ca33826e887303542f884390e86351221cc5c10b7a10e43828709275e1d5487086aa8f0717c43a6475981160be2366c7930d561ac40fd46cb86f60e6a194c33f053d092e12583288d93188c8fc46c7880e454a362c5170dbd1a8620387548b3b08e42ce40ab8d5e02aa2f2c3f12a09178636a8e770ea916d672c86508b3b0db422041a58e5621120cfc19f034a07fc2de4599867e3f2a28ec72b0ea1146e81584ad0a03140c26944f99dd643142cc44f183ae012c0ea44db83ee090405f842089b302e4061824080bf0f142e681410aca1c342a0854300bd12861fd86b529e9125e08481a083e704240f981a0891317ac0c74435878a5102219c2051e3d10c635882d507ea0c6a209c5170db10f56a5b874887a752b49c9893722924f8a1d6c3ff28a60eb21dbc3f91d810d3e3198bde866f100c0ea433180a205ba18fcfd71f520f4c79642cb95de2b9428b8ab485130204285916e8013002474b8e7d05d63a42129c7450875090e0ff93fa843b0ff47a84211898216aa0f8c6810db107b6422953901a907ae5aa868516b507a61bd826b28d60afc7f181af0735077623f85670e1248fa0e7c6b70cbd06f62008ee283131ac435141858aea0ef20afc3791d8a4a620a9c585262d05262e8856509523e62089d3c702d5035e35882d50d5102d61448149075902b60f98f6128e2042426c40a987ee1c540e7403589e607c4406400b87fa10fa004c0091f420bbc7b5400985e20bb47b240018016389c4e480090001002e6ba8000801338ac1938e3e800300040048931001200d400080f71c46054c719800b12a2368c01a8e2b0002035c05f81dd22021dac3b990cb0fa202a4714875902be38ba054c7730fa21dac40580351c56000406b80b70cc638fc71e86d306a20ba480486910d8900d60048001017e07740c24009837a387c01a81eb000200d4108876b219606f470f81e71c4202b40548e27016a044c71580d7017e368c00481dd031238a40af8950831345d411990e082bf091c4b04035815a02a471380b5022638ac00080d71b46016484d8035007a00ec0af8e30816b000405f800903ba32e403b807900ea38a471a8e2104aa0f948ba90df208a069c35885b510fa10c421040a9815a06f470f800101ae02fc6d1800903ba02d4712824504221dac3b890cb0f5238b40f68e2b12c238a40c48423086a388c0f0886d209a06a403a80a88313368c0ee80b51c4a091400080d7017e02b4108876b212e432c0f68e2b12c238a489d81bd1c3e07a4870923903ce388205ac0ad037a387c00080d71b46016405a842304221dac3b881890f52388c0f0886d101a01d40db4189886a38b205ac1ed1c5602b40de8e1f0002368c0f480b503c2388c8aa82110ed6425c0c48e3311c638fa0c4c001037a387c0f08e2322aa07bc71d81e71c42030405d80b91b46002410e8e3103120b2a10ec05508a600cc121913b0cc61dba108c959000102d605a800083db02b47168433022607a603b807511ed044e0de8e1f000203c471181e1016b035c6d180591ff502b60de8e1f1c5e49cc4ec81bd1c3e38bc93981bd1c3e38bc0f68da300b2000406b80ad101a1dac05a8e31022600d401d815f9c4a093400080bf017602e46d18009053e198c019946908a638d482a8e32822706f470f8e2f03da368c02c800101ae02b484d40b59b4600f405a40ad9c5e06f470f80ad1c4a0ed44488e26816b000406b889a815b0d0c13082ad00ee38a405b86631b46000406b91010ed6202c71f85e51c79000e2c38589173d00060af8e330002000c2868d351c75000e0af8e331b4600040de8e1f03da))) (q (ReplayFast.packedGroup 6 0x3c74089750b2a21fc08d8141004b473c461400f9d0215fc0308057001e230c01285130b364ba40b845138afe3a04007805711860094030851302724ba40b545139d0226ec2bf800f00ae230c012924908510096203840911da51c494b811b027205d44268025209626ea012c0cb0176144c3a9400fa31e26ec2a5859b10fe046c952859b10fe20bc09c806102e2003c2038753080e15fc06580bb0812234c2899296801f01940318061004a3bd47e88f7d1bfa25542598e99102e003c7ea40258e2e032c06484210f4e0fcc0328025002a12cc25890290cae121a02bc0611192046c0b78581202a15fc74088c911fe018408d89bb02d605bc2c082090c06266447985dd0bb604944148057085210bc20787bc91ff046c47cc59b10fd23ce03280611b7e15e46ff48c98726152c74088c911e646ec4dd882f80c220ba479c57f1d0223241c9854b00c200844cc817102de253c104883b035208c4a608e051d3e2f1440e482f905e05c2464c581134e26642cd90ad1375216e0a384011f321c341d4482f8462253a2bfc82f123e216c48988f9019602ec031857f056209841ba828110ea243242dc82f123e23e406580bb00c60ac41ba8f8d121a3a049758924905f20bc8bc89128aff23e42bf482fa9b223e4032806311921a0c3e782af05622434130834306ca216c47986b3105d232647c806500c625aa417c2f905e6022c15a882f1d7e52ec48c946f119123e61e288ff1376370c8bc891300ca053c39b89250e3612c4765890d08fe3e2c47c48ff9b8623fc48f852512a1370e6e1859b1375370ea6b8dc29b931aec36c4dc588fe236247fcdc32666244c3958dc5141e23fa6e2c06500c61a1c910890c9b870f3c4924db98b9a47026dbc2dd07d936d6029936c9b5f1ac47b887010e9136b629f87b29b4716543f84d8ba99e31926bac7430d4534d62f889b29973528c3a7459d879616723f8c141078621fc0e487f090ff01840b747f190fe1c341e183f919721fc2687c4b7200d1fc63f894df08f244aa65cc38910fd045e08b910a987317442b541dd8b2a0772563d433158e161455c4c35840a47da601c6d10dae3f3a5efc07d23ad046637f8701023116de045800088c316dc2858460973f0fd41f34b5d8d6a44325adc5910b9a15aa5aac46d09d5285e24e8a16969f24ac2b34b478e1e2cc62a38b30967b08c42e78336966315140194b238c3e07e430b4b13a52220cc32f4b0381a2134a57ac52b0dcd2a3e80b8c8118b2160c6194a2f8d62190c4fec2d30d4927b61ff8f1693c306742a3811887c715d444242bb83fa0f8c15d49dd8c82190c49549d989ba1a5a4e6c41713930fc41f349c5836a238a4dfc12d03a1268635686e492d73fac7c18f848f8f1d0c35444f589ea25aa3c7d0010da63f323c5caeb15de1a04574460783a2076c2e5946c8ae71d0ca11430f861e00f44be456d882e002a146c6b7051a4cd48a444258e1a15042a1942d0379068e3ea928703461592046c5950f8d00fe2018a63007e296429883ff14660fd451b837b011a29f4390842514ee1be431490f7150110962018a63011a29f4390803f14b214c41ff8a3307ea28dc1bd909c811b100c01f8a5914c614c41ff8a33084a29dc0469114884b0fd42018a3707fe28cc3a2952b249500fe2018a63007e14d421283ff14660fd451b837b07f6290c3a287250df2402c31082b50d4900fe201803f14ca3e9c20183f5146e0ffc97b8a32884b100c01f83ff14660fd451b837b14c62a0421293ed14ca14fc2c992f7251d1096312862914ee3e3453e441388ca4e7207ec5910969023620183f5146e0fec52187450c42189454092570d4900fe01f840314de0ffc51983f5146e0dec5318a4d011a29dc07e8a830a2e502c30285d50ada15cc84e91f714f903f620188510e8a03f44598a7c81fb100c1ff8a3307ea28dc1bd8a630e4242747db85110c0e15b4302408d88060fec52183ff14660fd451b837b14c61d1c7c68a7d0e4253fc31086350df214d4532846302ea3ee201fc9a1080621443a2803f11662a0a01fc40314de3e3453b8a4d0a2e0ffc2018a3307ea28dc1fd8a43042a08342a5837b1096298c1748399219e0984022803f0dbe104c1a18347084a434c79b80fd056a04a4189878b010636ec70e403f808a046c28b854b0c9a13ac04685950ef63f0c3c78a65007e43a24d0c40314fa26fc1ff8403134228ca4dfc40307ea28dc1ff8a3314c61d1c08d89bf02363c124dfc72106f6299429a909d102229da4d7c7451c1926861fa8995a1ba28da4c6c17b127117ee299817b22ce155c2fd907e9303020c6ec497b896e1e4a4b3c62112cd25c631981ce92cf11940e7496188ca09840e7428d851a19624acc02f003a052a4a7c0150042253a49bc2b51cad0a3649b828d0cc1254603284b2929f052c0b7494184e609fc01949398812454a499cb431456084c58049318426464a497cc8120722a0a496c0b71d7d1eee53a8b51184a4c646454797a2a60f5c44287970f75044608889ac833f067c2e1492b826204fc019491da7924172366c63b0d991f1e2e487c689f300f427c48f587ea23d2436c1e110d9179e2e385e6923713d47a648b9805a22e20bec64702f922ce4598f1e915f033c45747f18b2a1fc205ac3ff0169245e1e2953a922b548ca9a49078186546247bc59b2a3d) (q (ReplayFast.packedGroup 6 0x3c09a4881801e22023f6c00f0fd929160078a4480bf003c02f43ad801e0eb2144c00f051107b600781ec9c6b003c8544e33801e3e2243bc00f10ed38c600795209c5f003c8974e2d801e3c2a715c00f296138a600792b49c4f003ca774e25801e538a711c00f27b90d5e00783569c43003ca5144c7801e131a70fc00f21f1385600794de87a7003c1e948cd801e2332708c00f25bd383600794469c0b003ca344dfb801e4cb26f9c00f28a537c600794009bdf003c78d4ded801e50b26f4c00f2781379e00793cc9bcb003c8a44ddd801e47623f2c00f0fc9376e00791709bb3003c8874dd7801e457a6eac00f1d150dae007836a9b9f003c7804dc7801e37723d2c00f0f491ebe00787ae9b87003c899435f801e0d7a06ac00f01a936ce007901a8067003c0194daf801e404a6a2c2d51a891dde45882d50e161c0c3bb904304861d326d4c6b511653516030874c940f1ab44594a018e061d320bec5cf07ee494c7f6817c93eb0e1c1e2906493cb053c45849bb801e50624d3c5d5226926663a9874d0e0a1c0c2df90e1297d264609190789313003c39581a51e15260e10494a092eb1c1c385838912db1d3c7e094be92cb09ac36549638b124042173c2e7067a1d3a4aec40922b125464b28730929f175490047978702102438f94c9104a1e5c1de494b8b4e25162ea91f6927f003c4228ddd25b5249619e825d0e7653a248fc0ed03ad01863bb8061297d2466260908a92271ab43718511121a12dc272490d801e1ab437189a123ba351435187af11ff1c0c3a748f986ca2682479c17f03021ee2476c08303a12386709950911a740ac366473b8e0a11843a643c7878e1cea461c46d257521fe1fa8dae9053003c1fb8195235e13449e640a5814a3e7402680aa8fe31c34998466d87ee48a2289c00f16623fc401943cd927e4ac434f8dc686170fdc7ca42b78e1e053e007830a826704bc065c00f276d0196120929480c7090c35140618c82429a02bc5e90c31008e35887488043003c6e38f3505a22cc200ac00f028604ca007c00f002a0f347408015801e018c0308021002a0f2c1578023050a032c2c08057001e0f2c03182af00460a144618261114e0adc00783cb00c60abc011828500c205ac47c8209086e26ec0a7866c8047015c15b800f06de281c1b083cb00c60abc1308065002a008c4f2828f07f21fc42c08513105225d42988557023621d41d48de913e91fc600a800f0796018c15782b706c2008c3f8828e80af003c8f9805710fe1fc63f8942e90ff015c15b800f00c60054011836107960a3c1574057a3e6015c0078061004200541e580cb938221fc11780cb0295015e00780630786015a145c28b0d6e5152464c3c307f2391215bc00f00c60ada45dc3c328e205949dc41bd828e06f4386856491573fb4053489d870e273244bc5d30e91213638986af0e9120be386928e8f7b051c7cc46578b923ed22edc261253115fe2d084d28aef1adca854561850a4a62247c40928f6402a1e4c147187103360ea886f03a102ee2018314804b1aec0f5400f804a0984247800f078a02ec1e4848f004a033400783cf078a09840328595096211942b090bd1185158685e88bb22ca22aa1e4c015001e0f140128023091e033414782a705831ad437240cd801e0f1413080bb0197019406640bba17a225a012c48f001e018c0308021002a02ec06582c1004a0f14156926f0d6e43ec23f83c90296439c80a40cd8b2a3a12012c2c10196123c00783cf004a25b44ae89750d0e0332012c00f078a0f3c030859502da046c2b091d50049158608d8065096215842af857711764b145034577a39e230c34388aa87930184010801512ea167c1e4814b02d90b06104857f00c64b9c15640cda3aa25d2065c0bb091e15dc06589750e3e003c0108015078a052c77485da8197003c1e285950afe019492a84b3068614940a780c9a65e1d3a05dc0cd019202ec41080cb0b2a1fcc4f585f513ed032e05d80cb06ca4952065c0bb0aee123c4ba8821001e0f140a7917912c6032c05392991d962572065c0cb01920b0205dc0bb24a2123c0078657079e25d232bc0610b2a04ec0b68209085e15fa05dc48f019a02ec03280610f7a195c38f896d0e621a1c342895d1f1a258a3dec00f24de495232bc595027605b41188fda891f1ef438f8657091e20847b647bd801e15dc3de834300c60f146d488c28f7b15fc78e8657091e238400783c5029e15dc4dd87bd02ce033406580c90e9e1d3492084208f7b0194030816d0962046c23292a10049123e00783c50f7a14c432b854b001e0f3c41789bb2982123c461837922f227d44a2940d1e7e279450088399ff22362247c7bd0cae123c417c00f079e01842cd823102da046c41280248f7b1ef4935800e9053167c4cc47bd8e3e264499989890e561cc434392231305195e32b8839001e0f14931889c8caf20942bb884d001e0f1493188c28bb7032405d806500c236cc0b64577879e003a289c595028221fa02bc285055d003e00780570a2626ec2bb929f129515de06480bb00c2165443f817102760902289c5130aee176c2cd939910fd176e2cd887f028222722bbc513001e252a289c0610b3605c411880650aee176c2898fe88bb701940308ef71dfa15c477f457780ca205c25945138afe0824214806300ca15dc1da8f7e80af) (ReplayFast.packedGroup 6 0x223430382090de210a40014105880204141d781431be5005620080151be60ea225dc865084b12ec00f842511661d141e291f71e3e0814a0d872b1d720e1c43987a728e2375c8278783092d3ae68fb8f1f040a2064749c42106720ac250fc3c5143d28860018732943f05042ca817302de07d41204a11870e0fcc3d38ed307cd28360a08f04884b12ec4e183c1084a07dc1b7801f05620a747fd44bb9fb63a4c0f5801f14d612ec5068a2124be287c3958f1f23ee21cc20382051e5a4d8225dca111d2629ac38f801f0e6616044598f1f1bf612ec3a184070ac611948008b0d15fe109c1a186e91d722a22800d29f20d62bf2749ca1114d6007c4598dfb09763a4a759ceb318e112ee78f91f7040a12ec29f8a9d893e17d2535cf1f08364002509c5951fdd284600f8a131422289478f91f7080e08148008dfb26722bea508ca1314d6294c9af8a1094d7284c00f8f1f23ee101c10290011bf642f454e8a6b20d6305a535c26b153a41ac55c4a13803e284c5358f1f23ee08148008dfb231e28a257cc3cb056529ae509801f1e3e47dc2038205200237ec535893308da2be48358b0c926724cc2148b0094d7209c9f385891655284e00f92631e3e47dc10290011bf61c7c39985891426299ca108a6a9bf73c7c8fb82050a4a37eca705001803e0dbc20c8ffb9e5a1ba254eca9d04d62e927b7d2931edd387e1c58e1e9f033e0418a4f9f98563e7c63c4ff599f60a7a075c0eb06313fc63a2924a9fd73d347e14fe98bd20aec3a84435850a10d2089c22f02253f9e07792809fb7007c7154fd795ba436c5f54dc7803e1cac4228f1f23ee106c20c835f1b8e1ba27eacbe121b629727e9c2bf0aaa1bcc34c4bb382ca059c21e49af819e4ec2378c4290de1226e4d7889a96c30c5c3a646f18e663cbc3788bb316c2461c54f4fd19c22076a7e7c8451d093f3606a880586e220127dec47f0b9a16447dbc01f1d823edc2b14fbb84c23b027dcc591138e3b047dbc5410a863e727dac47f0b2a1f2c31b854120a53eb64138b329f5716146204fa98b9e41627d1c74507a53e8658a81eb09822cfa7cfd27714f53e76143827700653e6e0b286169d83197433087091d813e5605f80d30a593e268bf90610a591d5e2c48756969f11fc2ca8b4e9f0b289458492bf15092eb65b4858716d5000e0018bad0b0a2e8a7c1d36503693e069408318969f524c00f86590e1218e45a74f7d8c7224aa7bdc0c101a209027bbc5cd0e2a04ec1188593087230e430f83f7173651440ed4f6f9f3a12d27b6c5250b3612cc25a876f0a1a4c12570cc8318de31c45a18b830c520dec38d934d0df20e642c0852f15c1320e3418b4515be471c5c24bf397e6320a7b5c82514bd3d962c38589180d3bd62ca8fc31dea3fba5decb310b892ec65de858717613d8e2e387489ec300640504f5787fa4dc27a8c4f1014253b2129c2530dc93d3629f85c91e8b067c08485c29e83013c0ed42798d5a1b8a05ac0b504f13cf60bd901c8293165424084b0826b1c2409a81489e63120425a4f2d8a4214a406a4f298b7a1cfc38740f79c2203541b580f69e4b1d143724f238f5e1b8a78ec63f1e393c862e88709026a159278ec7090c7a24ac2b24f1b9fea159278cc7430dc92d761b28b5c9e2f127c33e4f158b024042604c53f18113c2e10280d49e03101c81d4eff96924a7c5994efd8a6a31725dfcbbf253e2ed2742c59b1d2236cc7424ef78b8e187c30c85eb1b653bd623c892a9c6f173c71b86190bde36ca777c5cf0b3638dc7488db29dc704ec2ca952c98131c546048eda9db3161c6264ed7a53e3122768ca75184a49dc5a84ec587ea4e8a760c7430ac53af62328ebb8a2e436a3f6c3cb0fd905de1e581769d73144486d442587f2543a0e2c1c508493ade1b08eb5846e002a756c23103a91fb611b91bd0fda1f22284d2110a121e4a1e3c597078d249635689250e9d3aa68fb8e7b1e3d3a9629a921e9d4717d43a640638d5a1d3c3a987070e06018c1f44e9f8bd21e1a74cc7151fcd3a5e260853502f616b274ac5cd0b26529c38281ec9d271d0c96248ab901622aa0f6ce9103d922ae38a85d1115507b643981ec9d2317bc21548b587ee22d202fc59300bd22ae1fb88aa9d17371c71b4925924a0182744c72b1de53a16a8d80d49d07175473fc4070a3939f62e6853f1f862aac2f492fc9cf708149d884209cef0d541b180d49ccb02fc8184e5fa05e224272ecf190ea539662e88fc30aca150ca214e57886e1d3a707ce0f1c413956a3681a70bde1d42729c1a729d93946884861e9c9317b42f78e45883237ba721d3bf01aa373c8938e369c7f03546e7887c9177175c30248b582761744118859303b6187ca288c38913b175c4f8427984f236ba110c17302de08840ab473983fa4f3a21cc5d1116a1e2409d8593046230e430f8619009e1f54066433187e2105c39c41f39176105c6f58387113a4a5c1e1904721da17949dc947105f60cc41278335044e08e409781f300660b8426884389c5f0db47174e398f9238e471b4e3d882e38ee1e5821c9c7317bc6e14e378b9e26ea6fdd1f70bde37ea1efc3df00c12f7e260936a801f003c5ef4cb9801e32e25a3c00f168d2cc60078b30969f003c5a749dd801e2772446c00f1119109600784249283003c4a0492b801e24aa146c00f051910e60078438826b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x14a480a801326a229424b7cabf1835004e288868506f21cbc34391cf217a011408e82611cda25bc60c83db157a30a45ec82632606436c25f801292df1cac5d886330fbf3cec25186748a5340542c492631fbd11de03581350a52191c646871f0a2240541bc90bd239e39b40228a6124c6519c5ed8ac112de022c86d826309ce111c009c0130fbe11da7bbc1351ebf405c80a4ed1a02a0de42c08fbb072d29062c48a40991b2c944128b3294c3295c2c28a60990f08f49fc4c839db24052378cb5716a101ae03581770de1234628f85271c423c7a0bbc3fb06c205da035c6f100d652f44688f5e80d740546e386f119061a143438c870b0e01ac6374c8780d63122641d0151b8e1bc409a806b15e131f67ca8417275e1e94283917f087d01ae39583fb003e16542ce8cb91de614140354bb1826a24ca570c5070e991bc65708bb109ca1adc7f944e58cfa31f428881350e5a2fe464184650de21a143438bf309c91bc609a871f17ea1a0c6438b568cfb173400f872b0e9a17bc6d98f1f067e1bc433e87090946271a643cc8d18ce3b446284bf58b9a2fd46268b51190e318c29a84c10b4e4b147a6c5d513ed31f62f4808c97632b846d68c7d1d061a145d84e83826a4054578caf10d063b6263ecae118fa1a1c80a85810a22485c7418b43187e2fac63883790732046c7e18f7718b53a0e28885871d062eba63ec13515c240543978c459db2311462ecb490b0e2cca622c5811e9a31f462291cf239a046c29a8fc318b93d362888587176a2984741c21320d63a0c3024ed99db231ca570c01f17ae3e34a5e94ff050223443818ae106aa3d346d9874f040a1d327a6c3430e0604d48bf85070eaa101c80a842700052f5e5eb871f0a521a143438c2119ee3122294cbd70a521c7c39985810e3e39ec2f48cbb0b8e3ae44214529826a1cb4294901497af14443958dc71dae1a1c80a8cbb1e9a301458f8c2314a62f5c60891cf1eef14d4260901d035e139a7a6c585165a498c52e4ed78e561c7c3998cbb1cf704d46f38e7b18162c946178c131da314d48e64e7b8b0a4b6459991cd18a9379e61285851899371e09a854792664052294c529246e3e7c34185469b5b11fca5e4c838b221f2c2a089c697631a1c76b8c6e95e331442c38c7895c345841894a679b5a410a2a3ced118e505260b9810702e101ae00f89550cfa052414d90451b5e151c3a1874700d63ffa499d0170d0e3c12495c7af0e99216e24087a38b2a12d2378c67d208219dc25191848abf36bc2a3c5950aca16543d1892a8a5329ac3418b430b122c7a26dc0b706290b362c48abe851712cc25a849d090d04d673c8134840f0ffc145419787ea00bc00c8e231bce0b340cb80d4826b151c103855f014e04d406088670e8a4eac09d85950de104d609a84db0a521c7c77487f689b7081c2a3813509b5157e2e8801f0a4a1644a4b89ba89b74eac7bb813b0b2a4e243f991890e0a1fdc3a6829728fa17d2103c547026a3db46e3885b0a8e081c26d80c1143d136e09a854710b6081c5338a1e840f04d42a384db14ce081a26dcfab0686219c3a1885b1ef6148406881350a8e16546f087ef096a14340b687530abe101c962871f12661ccc2138bb0840f04d426d820716861a0c5a24207826a136c1bc85470b2a1fdc288871f040e007c3998399023642f457887430e8e33ec57080d495e30de4962856b0a5e119437c864b1fae485a26dc13509b64a7c5968683165d136e2a38595026a1fdc2888207003e136c3a1874706f233ec1cc80d502362b8620f891d21da003c0b644db8e3e4a7c85e8379258a14bc2a086f90f96192c2328fd51591081e2a3813509b6081c533c5290b2a1fda26dc85b0a8e034c068852108421d4c2868de0840f04d42a382070e862b8442d84db253e2bc226dc2070e86151c2ca81350fee3ae442d84db04821fbc0b68f4d0bea299a26dc5470b2a04d43fb82070e863ae442d8ea909b639ec533c74d0e0a4b1226dc71f0e66161c7e642078a8e165409a87f70e3e216c202801f19f653d406a8733040e2bc47e691cf09b63ccc08d816c840f161c1038c8314ce31c45f58e9718b53f3642d85470b2a2bc48e7811b1f9a1d4a5d8c68317613f3640b820302d92bc60f58afd15e2497c5434fab8a421ba2754c5f311c520160ff87528a8f04d47b68ea90d66219c00f854707a633ec00c880501aa0284a2445479d521acc433801f0a8e0f4c9c98cfb05c23f3470fc38f083e065c1f745479d521acc433885b003e0f4c67d802f1c3e135420291ed0ba63f340ccc5470be606642e24ea99d5204d480a8f050d063d967b28fab18313c5e265849b0a1d3c1697892e4840f2e0c3418b8482ab06640aa82069d734c549d684b09d5304d47b64dc78d662d3a61aca67182e498c5a14a6ba6fe2c824f0c19d281d22361c789e090b704d4212c3cb04a70dbc15982b124fe0cfc12942bb857607f40a1cffd075104d600f8425028617443958135014e21cc2928591137504d653591f71e3e0814395801f1032108433b8339026a1ba2378d1891cb1181e0a3840110b60ea423cc48108f237ca082c6b30e26416200ac105050609d400a4143803e050c6e38dfa89770fdc6f492308287109400f80a709761cac4598f1f10321cf43a28407186a108478b867d0cee2914a4b849d0e123aa415688b91fee) (q (ReplayFast.packedGroup 6 0x43b47ec42b990b6007c02f82b912b704d41db901511932094a0a8de690b7007c3efc2850fbe0f141d583a7025e3e8a413c825076d1f7e3858389071637949ca430986124302397cbc70d062f2a1dbcc4d0d0631421a7c02f09a90ae600982b9069d05260b8814913590d3e009834f076e1bc62cd86870a52198c3978ba50e3e1bc455d87a39e564562378c3c504fa27d415786f116d91cbe34383c5202a16145d7879716ea0fcc1c389f50f4e413c56490ed24ce08240b843b7869e166c38f80130a520eda099c3c507e604cca384529878a08f44649295040227021dbc3c5026a007c80a8de70a5230bc5d4872f1582497c1db8b6e8e5f0f1413e89f5055e2dbc378c291299114a61e28663026a007c2c28c55176a1e5c5bb83b7a8e21e9c09782611bda458c24e8aa4869f004c6e382b98c66007c1e2834f272a4e4423d8df281fb0a0c09e83b6802703f409a801300d63b0c7de82b90d0a0c5e5908825165d0ae603580fd026a004c7618fbd1919004e009806b062e03f40f58fbd057214a45128a270b0a414423289b88a530d3c7c6859b1372119429486f1104e2a1c58592bf0982021c59446f1950a3e145848afb0982499c4c18b1a862f03f40f5806b05721a1c5878b2d0e5632ec3a689a716710ae607e813500d62c5409a81eb16661cac65d874d134e2cfa046c08d0d0a53da07ec6f1062e1a1c34282b900d6004c2e681350e5a3ef407e8f1114e211948e792c517f214bc29f8c6117e64c8480e46f180d60ae42c880131e62007c2c885cd1e3a4b143828daf0d2b0a6c33b4317857201ac1bc81351f7a1c7c2e692c50a5e14fc85e86f90c962fd215cc2b900d6004c34a86850d0e1bc4610871f0e66160485e84b31372098422983170c2e1d343a18fc48de31a14035801313723dac232933e8d2b04d438f82b90d2a498c53f8a7b06f2303c3994695802601ac15c81350d2914a611e83cb0a511a566178c2b06f2166c79f852f18161fdc29a85e718250ae680a8581057201ac00984b3093e007c85e826124961d0c30f8b230476035414e82ad1baa3c7a294cc870292052a1a7c287069d0ae615c8687202a14a498e8a528a530ae4343901506f21cbc035859b24c6256c611895f180a473c08d8121023a42f4643872b174a32ec60885350df218c431787650f6209c4933834b036206ac17a86950b590ae676b806a835f1ccc73d80878e5632ea035c013010e1bc40d7808700d61a1c0098b431bc22cb498a8587161e27c42ea85d711c62ce20d7c08700261bc40d7808700d61a1c3428013026a1cb46379015239e2fe42c0811b0f463f0c2328bf3102506be0d7808708fe18cc32e826129861d0c78a8fb6835f01ac3439015242e40542c0808700d61a1c00981af057213962c38581096a2a6475e8be0835f2fac63891cf02363f0c62d84b5098230fc232853509d206bc2d642b9a02a1604043806b0d0e004c2c382b9003e139425a8c4b17c230dc23293c28573021c03586870026007c6f0885b096a12746258be1175e119483584091026101c5ba84c11c6230da043c06b0d0a021c15c871f14d61cca15ccdc7202a021c03580130fbe14a2043c06b0d0a021c38f83790e664dbc2c4918114d1021e6e3806b0d0a004c7c68379202a16047b787df1462306c4a98a5112ae2f5455c808b217a473c130804504c6047479d8465257e436c25f86d70a321d9417a9245211a0ae46d8808722760a946d54a31a3023f7a3efcf8d0b0e16242c08ac7149e2f4c75e84b480d7004c0358f770de311fc3d1406b826a3bfc0358e828a7731cc3418c7889cb0d8477a827315f101ae6e3806b026a40542c083790e3e473c08d90bd1f8609b4133864b0df214ec08d80ff1f860de438f8663026a139229dc5871df9139662a8be5132630ec260853b1ba6422c557832d156501ae09a8c82802701ac0098fbd09ca004a046ca7b0d0629d2035c013026a02340358b570de21a143ef8b4c8de304d400986f10fbf11fc3ef406b811a004c03590150b0228c452f86850d0e04d43968c6f14e22b9c8e78bf902364c0c7e18bf29463004c52f8135202a023457847df8b2a2afc5a7408d802604d43ef808d18ba1a1c23b858115b911de5668b42811b004c00f808d08fe530c79d8743050e09dc2af408d826a01ac00987df011a1a1c5878a55168502362888b15152228c423b808b0baa02347d084e68fbf004c80a85810fbe2b7623f94c3157f1d0c7db47df80d6004c80a87df0d0e485c2c08abf08fe530c79d874304c2229c2b54abf8b0214448e7811b1f862afa52dca5b077d2afe54c8eb315ba2fac55f8c5a95bb161c5f08c3709824c0a54cd06d15b91f7e03581350026297c3ef8a1b26be29d252fc47f1da11f7e0359015026a1cbc2c0872b0026007c8e7811b1f863b64622935f0fbe2b8c5678ad9299e2a6252ac94513e11f7e1f88c7c88ef18045a4401394aa004c5128825144d004e52a801308ee1a1480a87df1642161459747df803e01ac4688bd70fbe09845d8858516122a1452f8afa97632c2c57e8a8714bf0d2c3ac4a5588ee1a1480a8bd9176229542c28a5e97b340542c084770d0e1a140358511176242f49318261157a30845ec90db08ca197431b87ca97632f5c9a487df8c661cac3ef4abf811648aa009c013202a2986a1a852994822c72009c47700d6) (ReplayFast.packedGroup 6 0x6542e5854509a2170a5eac37111212f4e5ce8ab524be2ff2556cc31155a2dc25d9c4af1f2a2ecc4484bcb817e22425e3c55b234e15520f9c64103e52ed611d8170976703d41ba4bb1983e30cc28b8bdc972302b40fb8148971b05ec6fc4b77a0ca0e2413e8672969f53ec18a44aba2c612aa596d4af186508b62c9822c87831c341c583c0957b4e342ac4897927230540bd8a58845b0504116482f850645da3efc3890ce70acc33982ae8a531c0c0f944aba37e30c21fcc889057e23c21e0c3c1010213442d943c19aea067a15dc5c72651094e6158abd20062e9a0a1c0cf017a050a116c82f075107ce35686a2839313440cf414386ea08b207ec52901f904469c6855681fb044412981c90956368c0f983f90b3a1f7c07e85b3165a09f401883c10e2e225c59882bb0e0e1cac1d48b4f01a2050c2654b4f8b3a3e247108bb30fed0aee1fc874f19720aec2654b2d87f20f0438b9047165a1c3438383610e9e32e415d84cb112f1ae444b44cb8be2132a255c1c907f20f0438b8b4f01fa07cc2ce85b316ee1c1c8329047075212ac0188b8c895716745bb872b176610ec8b684ab16412dde320803119722ddc266818896ef3bcc3a78cb91f822dda5c6cfc11c422dde2668b208a53166c2944b6d951e30cc645931f17fd2d3e1b78f191fd902b61c383e707d20b6c87680ad02e1216e3cf897913aa160c4ce42538782216c1294b2d87820aca58dcb1b19012c8632086aa9637307c5f88c75118631ea578cbff15e2322c585c46d18652c2624f863b22ad2bc66198da718d92b9e3428ae68957436422a84cd0a5a12aa42cc85510b23b52088c22f0272044256ecadd0cd219ac7f04add9efe199c7c343c38d4a1a9c040814e82230f0c1fc81110879132e26585c4959b52ac0b74abf829210f2559c7171bbe0e1c5a342fb85f63002088c3a9022205aa2c5c039006e0002020c2450082162a556c2bf15852a96079852c8e531ca49414a998b961f12548c47f1f71290629f8a4108aa170a543c4b728992a1676f915894ff1c4c35b8403288929ee6fb874c8ddb09843764a7188ca13aa535c1730ace05bc0fa920480af171c02b4a698b9606542314a5f8c42197a245c07f00f60c6a0a1c48b028529561a1930c81ef3cb407b4a53878a3e4a15cc63305711f663ec8bd4840f14d420a40c5850a0f143ef82b3040e02e4062837494a337ec7b647ff81821ffa527c3f70871290629f945d136528c638e84e4944b026406a47bd9e5a1baa0e2c1c50f79010e06c804282670e1c0994197804e065a25dc8350975288e20b8e0e80433a6c0104259849a09624adc70712b522e68db8ef483e7288c0f9430b8b960c2a0dec5d1037913d601788b88207040c556439582020e52171c32709e9010e02182e288bf00ec22f42598036096210dc0e5043521eea45887a93871ac4a8b49c1a416389a4ddd3c91c45260e7ef858926a125be35a849892b71c347f48aaa80a7014c24349339b9e075242dc1c906de270c1e283f90f2e4de206ec72b01b91e5e8fb84190f4a1ba23c7c40128951a561418053075d03760ac80dc8c0f107c20e8dd68b670f146f985b28a8f004c8ea44e580261cc2120cc030f1d06be11b85cf291e0424a7641178e861c3c0858116826b2e443418b8c819b04ec2e8833680d717544f840138e3e1ccc09a824100264eac240801f271236bc384870508ca01ac3f980cd035e1a1434384e50d2a31ba272c58718962f849e18c3684831c7c3998135028228340358da30b2a03340d78687003e0f147ec84c90c0e27b40fa8241242e03cc2728c71187e2fac62d90670a6a40740bd8b82819b04d400f85910b9a017c009813b275608c40664317803e164479085cd0cfa1caca5989ba826b04d480a806b12660c5c009806b035e1a14343801f0a8e2c7c6108eef217a0a7478f833929a9151e80a8581062e004c03581af0b0a151c3f686850d0e007c5d787971dde2dd4378c41d1e3d151e34286871891044e1fe83cb02250c5e0358135062e151a264c3c502e50c5e18b806b0de206ba18bc06b035e1a143438c21035e01ac3428687202a1614624406b80d60c5ca61874308fe132215cc72b168d01ae15c83171f1a216c03580a7202a2b1c4ad8bad12de0e0492f91870006257e20393f292b720942c48581014e2b1c5208c4316e6473c92f811b2a5a000a2b9c22f07fa52442ce80a0862f0ae442d806b062e11fc2e884c9a3e63eda18bc1af0d0a0ae47b290148573216c00985cf05723e34319801f0b3608c44af812d07a615cc30c85271e7207fca5a8db28573216c0d7868500263ef400f895f0236473c18b41af9306256c15c871f035e04d426493890a5e3bfc1bc90151db226e637c864b072d260e4ad82b9035e04d400f83c50c0e151a4adc2b9278a13260d78f76857306bc009871705723ddc2ca81411b460f1450f8fd902e602f407880f3240a055c15884b30716132215cc013035e0f1415c85950282368c50f8173017e03c444842b98572256a2d9ce15005a032a15cc01f0fbe004a0d7c59b0572004c11885cf035e4eac09d80cd890205b487687ef019a080c2d941af8572260c38f81af12b5260e15c8013278a04d415c8013003e32341bc91b512bf173c118859b02da05cc87693ff0e8a0f4c30f801901990ae62cd82b9027208c42e7840103aa))) (q (ReplayFast.packedGroup 6 0x30b21d5cf6d025e04f407e87df0e8a308c1e183a980fe02dc0a78acc87432f245c78a7718ca46842048b8e83eb05ec9f441c9878a3a040e483a1078a0ea450689ed01fa012c1d58f6d185207d41308581078e12ae2558bd308da31121e3c3c7179113665ec8c8887570f140e483a10752283402589ed01fa1e3c5c68bd318960eac13083c708da2f0a1d5c0fd09b227b41d5870707120e2c5b981430552055c3a6816b0be239946ed43a9850a294c1d7870d0e0e1c2c1c587450e8e197c0cf8f910e990e860e480fd078a27b402583a927be30ac57383a1189623945058c2904c207d42c084ab08da2f4a0fac0fd0ffe13247ec81f500c9282e02583c513da03f40e483a927be37cc52848e597ee32245c78a7718ca3a5c62743a9839203f41e289ed00960e841d48e810cab2b9c4728c4b11262f4c1e3846d25762e4c28dc98d18d10f1e6448b8f24be2ba21d4c3c51bad0e860e483c513da012c1e38df300be287a1cfc97913f225244f488c3141507261e28e81039108b67bd8bac8393146c1e280fd1c1e13641cf865503920a0c38583a10781072607e822d0ac2146c1e28e0f09b20e7c32a828304ea2cc44f683a90e8e07246fd816b21da170c86c8bb2971b2f245ce8bb7178250345d5465593da03f41d583af0e0e1c2c1c4838b0e8a2dcc35181430552133c0ab874d28ee376c0b5439f809608b42b0851b078a383c07e89ed073e2e3460182610caa2a3c43a8af198a630b42c18c7a8cab2bc432a8875108d300e4f680fd07560ebc383870b07121d145b98dab159b300c15446558caa2f1ca978b2c8a371e3c1e2822d0ac227b42cd84c91fb208a456681570e8a00b40178fbf0a361a8c38183630d4d383e4f6897503e60eaa116c3c5045a287a5c6cbf7171e29dc63a8c6515d2022c5c64dfb9cca397a6f9ca0510a223c444489491e1a26da6ebc28507564c1c1d74dab817a030475141c985063efc243802b039131566258c551d910e7e1cf8bd098f32b0c5ee808b14b131c63688696989730c4561925f16e12f0e32991630c46323a5d6d0350e992e2e1f286aa96e70ca43a74b218a021b8a1a7c34f01252c0e38194be95cf290c5ce8bb716ca2ee474b8bce912728745408a7d112629da500c409153525b649791fe91cb324c5ff8c59150631b474b8b968bf717bc21044d3a10a1d3a1d6c5fb17810e7e5e48c4b17550d8e7e0874e867b262c8058a9a8197120432b406980d21d4a04bc6a50d4e190426940699f820cf421080311605012e065827d0096151c358896d0e56124473395090a122384159836314024472025c0cb0a8e1ac44b687930e561244733827d2a12384c28488e108b6012c1528068809728bc31d872b0e2e025c1cf804b168d025ea8883ad012e2394500c5f323ed25b606583ff04fa0f143efc7df074d063e2f9818e899b133435148199386012c218461b9f961d32065c0cb050a14ae94c85468a53429c35143a38d5a37d445943539f36186a09ad1dd0e9e1d3437187af1341032e06581350a8e1ab41e2871705061b8c0f983f328e231e409786090a4614ac1e18753083e37620f9c6ad0dc609d438b835307462494294870303e636aca5f43a384ea0e8c467881909a207ca40cc0fd0d5a1b8c141827523ba37b470a812f0e8e266440b84c886a71ab43718819124a14a438181f3297e13348b580cf06a63f043a94529924a140429448198d5a1b8ca0d89a1121a33ec71a916d0be62804a5f40cb826a03f42a391dd0d5a0f143d38819003600b401883890c860f0c06586a303f60b643a388c9214e134c3a980d1084123268ee8999099e17cc52282a890331e9c35683a3075604f409783c30fdf51cc4d043a38e0e1c2c4b641c984ea2cc40e48dec826b04d41c393b5078a04d480c85470e2e04d41c38ddf02660f143d380dd0e3e40541f9827507460a0c15d9471185e0ad4130872d0e622fe404687ef267a2b9c6f3478f8b361e3a116c22d00be05043a2807f01023a74a5347ef8d0e23241db413581fa0f142a3867f0e3e1cc409a869508125324213829121a11e3e2f485c7197610ac3828aab21da3ff47ec445d8e0a1174555467f8e5618ec3c7401581fa1cac31d8df51032005433f803108b62c847e08f1e8f1f206433b43a3874631c2397cbad0b0a16245b946958e5e1a1c3428bc28747151c63c83c5141a1fbc20085d1028e1e3c0e283a90d2a0e8a3f7c3c50e3e1ccc2c087ee943f16543f7c14101fa287c3f780bd0e8e2b3209acb8b0269371e35689251b631c0ca5f86a31b571ab44d086e328e600c42804da3809e2f2a6bac68702692496492874c991b151c289c6ad26a50aee2f485c70576144a63ccc7919070fcc031841f1bbe10743568f2d0dc531f615389a081bb190406e4c79878a4064638cc5d25d63d7a62ecf05202931568c5855b08da2fa224bca3b18a2125a617c3ed185e125a628c0cf05c230ba625cbcd11862e72622cc3115862dc492f8baa9887022c17a4c3781ea300a617c3e703fa0fb2034c3ff00d113668c884d902d530ae14292f30e160eaa614c7df07551fbe0a0859502e605bc0fa87ee9847166c3a3951c980751dc1ba4c01a89e4a525fac08b15d12f665c782bf15d12f4e5e98b6697972f64a21430986122f2c0504bf3a8e60aa21d1c3a304fa0e2ca21910b17b3028405e81a697af) (q (ReplayFast.packedGroup 6 0x10d61e5823d0b364a5455f87471d210ffe23f85911d810fce20b83f10d5e18d49dc9265087d0f563a3831c878f270c0278430878b07fc06a43c1a532004a1d7c5c70b7d0eb675f882305be034c90743ab989e319464483a9a26a2fda1d2c63b074a1c3a1d3c029005619121d2d1f708c2477a121c24325850e865fb8c65098232221cfc7430f250e2e35a874b127d0e2616a8b031a890e1e3c881a086bf2e245b8858316f10d4e76f9186850b1cac8fb874f050a432219ec72b23ee1d3c33a820515390c2620c8f1e85cf0ad416dc4b70591044639586b102221e4a15dc72b0d621e4c8fb874f0a16106c2fa4111822240fa145d1db11a20a2a154cac315a2160c572428b8bd2528411f8988850b18ec24f850b0d9a4b4a141c49d161105060a08bf084fb4b8c61342758832106c7968ee4845b1c8c3928c5284432b440458be683e74b3460d41c998ae31fc2c18c30838b015c22e8cba82df31d453b8213179105062c18be68273171c2f494a102d2185a099ca6f14b2160c53141118b621d3207ec35f1e31037646c801280cb22bc8b5405f983e11b45f8401580ca1cac00a838707e6377c38b83c513ea04cc9da882f28e200c431e80dd1566125a025d4431b464dda00ac0650e52019400a83c501fa47dc78f85f30b323a4a00ac04b078a019407e811100be245c9da8015086a04e41c583c7188a4e34110858123e22f4a02fc11101fa017c1e2804b028227b408d81c88283012c088805f01fa01940a082830392046c622938d07421cac5e991f10b0208b4264414180ca03f433f4111878a05044f6811108024ed40e285d1105e0e2c5e5902082230f1450f805f80be245c032872b078a017c832838901fa06cc17389ed02360ffc13e804b12b605bc4178b4f0e863e341d0811103e62dc2088c1a502222af42c0846d1d22252473b82b2836754448fb8f1f059e17ea0b7c3c500be05044f6405f81fa019413a87170cfe021c02f8401288a10d435c405f809603f4032867f0e560f145738df300be0a0c4728c4b17a64e3423691f10366160408d817302de08a43a68157102e00641454283809603f403283c5050a492c79d874508ca0ebc08d81b284eb47dc78f85ef08421494a4b425986e22bd20f9c897175507260e4828303e609d41d682588507296453190ad14dd09d60f9898d04b330f48568c5e83e7303460a94cf183d07265b88b79215a2e220d9cabd188904f60c3874e80d3061c3a9406580ca4ef403440ada8561fda034c065122e01a4141827500ca0f1446781390e0e2dcc18482b1292245a43a74069878a5104032c3c51d0204f405683c500d20e1c83287a7050a09d4a3883f31bbe012c07e87170392413c62881b3033a37b40f9825905520aec20e8bd500c90aee0348ddf078a51c4056813d0f4e09d41c383f320ca072462881b3209e06746f6871701fa012c14281f304b20aa450880bf00c90aa6a468a450be2148478b4259a8e20e1c1f985c70bd20d4c3a9841d1be107ce0ba86b907aa2e3408d8b1b03e6412c44941c9815a0f1403487a7050609d46ef82bb190601a405683c50f4e0a0c13a8ddf057604f41c383f3026619042688259056a012c1e2806928e20e1c83287a704c20a1408d81c884b30fb45c583e683e72a0c5ff896d15dd02b61e28e8103e604f42e9874300d20f143d38275070e4194a3883f3092e30bc6ef81330b362e4432080ad0f564a542668bb51bb907ce09e83c500d20e1c832804b07e651c461782b50f4e09d424b811b050a098438b8fed03e607260e48b6d108e21d41d541f38e2e01a41e287a704ea0e1c832947107e6125c61782db1bbe1d2434f81331d0a126c28f85ed0a1d07263ef8bf714ee4cf4574413d878a406403440c588fe3b02034d3df078a2ddc06281c9027a0504034804b01fa07cc1e282a9078e096419e826104ea12ac2c0885b0ffe019459880d10be61fdc75c85c503fa1d4a19ec069039204f41e282b3055e19cc1b88029006216cc3a2874710ce135488e8f450be627da12cc0fd00960504154811b078a1c5c2e98ae7189609641d281110b021ffc03280cf01a2224477687f684b30abc339803104b21f2c2c08c5485530f1414294850ce507ce7b680c4828730c45fe8c57281a31fa062c0fd0286012c03481c90282046c0628b8d16da0f1c22b8bd31186312a0a1c0690392050402580fd018a1e3c32a4069878a2ddc034412f8c361d3a034d3df00d20724097813d078a03f40a186ad23ba25d40f983c3029e0e9c05b86a30e8e23220a1c0690392050402580fd023603143c78b6d0756115c43a8261025e04f407e804b028203143c7839f029e046c1e2814305521d141e083a685532e345b683ab08ae1a0495d83c30d460ad405b83a921b20cf415480f5068612b436f85811762138c83c8be688af314c6168bfb281a31ea1d5cc4f184e42b463a414380a6115c22c803109a214a43e38f4480d31c5c6e383ab0392050409e812f0ac2012c07e811b078a2e341d08b6d0a3621d4034826101fa050c29483c30e8a0e9c383870b0e9a4fec3554529816e2fca034c12f027a03f401480310c8616cc3a28529078601a4351451b9726146c53e43ab839205042b0804b01fa046c1e28f6d07420eac13087df108e188c5058650941b2c2c5ff4a0b908e2fe43408b0a8fbf194c37986230ab2) (ReplayFast.packedGroup 6 0x68451d45679b5e159a31cc02d090b006414743f987f2281213dc27b090a271a13dc6b70c7209ec32f44858e1212146d740eb81d63e024a8c2b527ad24fe64483a122a124ce3578fa883bb1acc4e881dd29263df248bca3b0e8e170a489c28f29ba2e82488c52f11eb046ca5348f39502048c61848e5985a048c53e48cf9586048c50e44318c8206440a78941013610c2220c745088123362e881451b6a3e62065c145019523265af868116b11b9e5a58faf164d148e29186e6916b40ac28084b28fb31c848a247578eae1f6244ac1ab21d1224e028828e863301fc03d8318905317342af47ed8d624eac9c484810e1227f46d744c9813613223bec5cf046244e2096c019032604b488545fb851e093c3be42cd802a17ea0f9c2cd03e517ee0a685fb0faf166c3f645fb829a21942fd8687029a3b8c7af47c9a3ea19423ddc191025a0752376c50d0ea51a562f891f68bf717ec30d814c8bf717ec0a687352a063b8c2c087ed158d15b61b0856c8bf705342fd861b86c213322b6c237237a1f2475a80570ada39222fdc7350bf605342c08a61046e1f243f480570bda17bc3d38eb50ada186c0d744cd87fa0f2c266467da1ba1f5c86945fb9dc6053223bc477119912ae2e88195105205146da8656834f126c25581a68a3f0ad4a86450f86ee0984417447785ba26ea1e1c63b06790e7e20b903a83db11944a8414d8c8e005414581ed112a151c0a686870d062c5435688ce83db04c49a4814d03da22d446441ed83da108c2a3814d026232345ab88930cfa1644a8481b31e62093414741ed83da0a2e9a4813083db0534343801303da2c1428988b483db053434380130f2e2d5c1458efe829b1bb4098c52b0a3e05340988beb253e2f82098c0150261053600a8131029a07b41cf852b0a3e1c7c2a388250e624a7c3998c1718b616048e78535023649d431083c318e61a1419e8c6e87871ab4489813f13dd0e7e0f6814d0a56147c38f8131104a4a7c3999309182d07b6295851f026211da0a6c52b0a3e05342a38131187e2974109906b085e10241a18b751d4e26845649267189905360a6852b0a3e04c45d7929f177504c6098851f029a14ac0f6839f078649b464691d50a1e007c2a3871f0e66473c2c0811b0bf61734a53856b0e0a1c242a084810e9a36bc2f68fcf05b2455a2fdc5470f761a1461081b31e3e50242fd450f803e171c2f4859b1d22185c6d98753067e0ce415643c38a56147c38f814d0a8e0f0c62691d50d0a31240d98f1f28122b221e1c3790d5a04fc39991cf2302160408d928f18090e7e295814d0a3e04c42a3851316a2475476181b31e3e502454541ed8262147c295814d0a8e47542898a75011a06cc78f9409142904c60a6852b0a3e151c0988aa30366475447c8694827f1c242874131829a14ac28f8547175e244417488e5027e04c434a91f71e3e384c0d285e9083a40ac1cf8e8482632c0451f813124c62e9209fc52b029a147c5078bae8263173448886ad0b263a540f6813f0262277438283c30d46401416e8e0491cb151c38e8a3f16022d8c20292d5174a1c542e68fed0e6219fc34a48d3896e0ad43544847890215aa3ddc72d1bce1eea417cf030a774df475341b3892206ca28fc8470a3e00542a3852b23aa1a1c46488d30a7623949af88f311ea0e1c38f906b105e10242e488e11ae923d694f8ace91e71c7c3438a1b0d620e1c51a933b0e8e20ba472c5470a561a1c464853b0e3e1cb49af88e524c6084c5968ac10922464c5b748e59f16295a29dc71f0d0e14ac29d8a6d24c630749af8ae3070e23842e4882e91a705343438bbe91931a1c77f451f908e23242a386ad23aa007c341871f1166147c39948cf91662c42464d1d5108e22d42a390bd0c9a244a45ac683003e151c35680150e3e22cc5a2907b165d211e6468015108e47543438b150d0e292c45a8bdb0b9a1c7c41748b5a4da2f92423c847002a475438f88930b9a20bc2c885cd0d0e0534582867d1e3e4e0c30f48938d0e1c7c2a3889306f23c7c9779508912f192c85e4893964a11b47d64847802a14ac39691d50d0e3b0c046871f24c62cb42e6882f86f24b1429789b888a310743a9414da02a160441783cb0a56005438f90150b0211448ea8ec3055e0a440a6482f87961cac1598e570292300428e481982f606da3ffc62327a11ca63958ef306de3e5c7928729274905361bc91cf077e046c0a647df87960d8415947c784d61d62145cf1f1c265424145841711a51e1e1e5823d0b2630043c347a786da0d6c6e080d48f2f536c00943a58e560e923c8c5c91481132e2a284ca8ae70f2c2b9478f80ea23ca081c5cf1c85016e02d81028ec3173c49947298f2e3c7a34fd3bf1fa1195600a8eda81cf039c3b04645a37a38e2186c1af061a3ea2084c1db021251b231ec7052879186e077910909360064a3643c785aa23d449d438785aa270c1e388190032195c458870b070e3dc22fdcabb1516498c50a41b5899e06d22d9c4031531166606a823b02d9158645a84388a5304dc7a0451f97c6161c5f6451b8a624512287c73b0d45133611784408993174400c8145288512b62e88f5689573d840d7449b846e173c1fe8f508217042c58941af846e173c0d78e52837f4ee477981bf2625125e16e8e0c88bb17448f64459834a1cac3c98cbb241d115e1f8841700c5)))) (q (q (ReplayFast.packedGroup 6 0xf6c1168411030617543a9418386f249d41cc85a7089e0e5c2d48249008a060a3ddc40709fe2e4c9d394d0808303ac5e685cf09fe2e4c1fb804118d206543dd8c9122b22bac214820909e217a401047bb808231a42e784ff17260fdc0758bcd16ba47b45758c8504d610a410488a7246901060758bcd07261f5c6428429041201046488b5d14320e5c37a86531b724a2a020c0eb179a2fec3eb8c85085208242e784ff17260fdc02087e70e2a1c04616928b0a6647c495c8581023618643dd9479131d01060758bcd22b22bac21386b1191e130484586d50da6139c2da822d00820de41dd47e789fe51fc5c947d781d62f342e784ff17260fdc38991ed1922456457585738d6e511227fc4ff0ae6100c0758bcd002a2d643eb8743219e098499d47d781d62f3400a8b5909fe15cc3d5c409080609d613a84288ae703ac5e6840914fa15cc53e80eb179a00545ac893902ea05ec63485e913664b5461640bba19e09842138f3706860ad405d4573a0d631ea27fcaeb002a2d640758bcd05b7123c8674275841219f2075c2db207603ac20b8b9281d70b6c780801516b209d453e82db01d61adc1c083fb21a605ec63494f5230230b213ac21705b603ac13a8407219e098447f94fc84eb0b6c11789f909fe324413a8f8e89ff0b6c07586b707f61c4ca228c7b045e2fec1c08517219e0e64130811b21a63cdc0ba82b503a20c54041834309ce1b7425b86930592323a075c7ab14fa03ac634817b05b600545ac8f0121a503ae16d84ff185a0fec07586b129e913fe10b82db01d61ac41fd89f909fe172c81f92a70dfe1e0c0c783570ae6473a3d5c61b05b515ce16d83fb13f2046c117843f10fa388227fc54b09fd03ae6478c850c4a0e042b980eb185a14c46294573845a1be2075cc85191e03ac634801516b218949f78c5281d732140758bfb002a2d646488c8f0a7e17242b984b71d3e2fec312838105b631ec34e82b5271638741308083235915ce2e4853f19220f442e185bd1d5217542f48c7b094327c42c0887a81d7085c16d84a118d21ad41b483811d3229f40bd90d307ba101c15a80ea873727e40ee42db884a15cc16d8a7d086a31ec5758c9117f6022c28b801516b20de43d583cb190a28641cd811b09d616542328a6a8f573ed42b9c217185a0b6c27fc43511ca314c5789078892b08f402bc59b00ad0b6e3eb82da887b1c4c49942db95d600545ac837905b6323c0538b93065b257c8c342db85b62fec1968c850e261abc4328c9118f60ff49148c5315e22274634432d95d600549af8b5885b72bac00a8b5905b60cb400a815f16b10cb62e88aeb002a2d645fd8c7b07fa323c0538b93057e3b3c0ba91cf26be046c642845d0096075464885810412502a16dd35f190909762eb8603041250e210fc2b505b616b210bc01516b1079e06f821e81c7048c8c640c78a0e3c2a05dc6b5017500464648b52800f2c9ca0e9050800b13fc337800724260044002897d0929023e1e5836d06de023c93d87af237a031a047c0e3011e08bc1e58dd081c7023c1e580e31bfe372c10b40e383ce023c1e581a908460974a7280e30fce1ea4701908903c637f212ece090cce381a071c2050796079c04781a906c2108ca7287e70f52380c84481e101c636fa10bc22f07960ff42868e2f040a10f20f3c08f13fa0f2c700408f93ee023c1b080e382ae1eac00c8572811f08bc1e5836106da05ac09b808f01be036407180a11cdd023e11783cb02d627dc4fe81a922061dac3b687e10ef2023c0f3807d038238bc505850d1e92085c8988f4a842f39ac22590ef1ce5079e04791030eda1de43b589fd045e06a41b0835b042e53e4436825d03ce283a12ecf0f2262393a0f3ca0b229a01640f391191b760f44196825d1e8644c4731486d845e0f2c7a44217845e0f2c0b5813706c20db4050408fa2061dc43d483cb0352108c10b886d03be3b8488187710f5206a4211886d0eda1de43b587e1045e0f2c0b589f713fa01f40e08e2f0a1a3be40478e4d1c8e112c8778e4a811f00dc04784df1df5283e77391311c81282e7ac8e75006e446c7ad49fd8102142c71789f78796081493d40c7818e14b24fac8cf152527be02692f293db05146d749dd904640ac94649c18502029a4c1d00f0e6124aea7590250c2d08a62e685e90a7e015c73e8f090bce08a422880d48267260c099414182822f72280d16d0dc90e8e35983a30ea6142c46c86e30dca483c2f989c087472e641d140eb9f1e0fec07543a3a6ca1d4a172c3a30a8d012e2e88fc3212630e42a1804a80a3015423f8334809b093c026852504f202ca026c9dd066a0144026850106160b9400e892a93bb1c4c35989dd28fe14024eec24f00fe0b9446c8de5259e3fdc2808f5328923cb2495c92b12190b9605382e492571ab45904501a2da26841724335849e005414742dfa3ba1ab448689a10dc603d428182df066a52fc381892b0e9d0cd619a87e50be626643a985cb083e45ac09842df921a1ab43718503134203d400a8501012e00c400e8b99066a1f9416f828f083e04c41fb80629387105c76249b99ee21c2c06b4895912a22ea421c843197525d61e5908692db04ec52782310eb921be09d94f2862301344378ff7062218224adc04d10de3f9c7469228884302fc05e84208c1f05645b043af8c1e024c1d7465f98a2) (q (ReplayFast.packedGroup 6 0x14411d43af80a22d1438d83af169207142728ebf009a14aa0e2c051168a1c6c0e243af80a209069998b44838b43545a140518a8e22a4503805116861c7c7ae8b4880a311445a486330e5a1cac1d786af2a1a4a340e283c101ba19dc25184a500a20a84124824087ff1cac77983fe88a322a471543af802607121a7d33d11a64afa172c47b234908ee93c8b448443422c36c84dd0c9d0716398871d165506ee135937a82cb1c4c91e413985121b3489e410d925e10bc5e84087810e40540864087810e16042a391fd1711021e09c80871b8a2e0a043c10d010e2e1c09c801515e6236c343814d2a061fb454b41398e5e0432043c0871706489c5c482e51d962e12043c087021b489c5c44087802a2bcc034d3490a55015e043806900ad03c65008aa681270884531406980d2024c0dd8aab0e0a32ea049c5c70bd201a408680930e9a071438283ae8127171c2f48cbb0e0a16f455580930c2e1144263409382ca01a62f48753047607dc078841d19761c1455585c70bd216f486c80691f4e08c40498fe50c2a3efc25840f199761c148ed80d50b36179a034c4950bd2171c216813901e201a43e283f522d21d4a09cc5e90b8e210c24a85e919761d4c3828aab21c23afc1a784c7027222421a7c23101a610741a7422b8456234430f47bb96821eec59a4025804a2d7a3ddc7bb162d203e5e281b88fe30fec01147e78a1a1d323ebc9811bf11eee89a81ea8c6f198432c86371f391ede8678b94861f15e418747918b9a4bfa37ac40523d9140635685011d7d1b9e01689e08cdb2b744b54613849e4b4211fc7f107d908ae11f822b0612069406a41bf8e26029c0df86af23f50ffe18483fe8bf3119406e44ff966613fc4128b2489ff2ccc27f929f169113fe45f85cd09de2d440a6886f0ac211943f681eb002647ba277c71f08fe037439844318d5e116446c43ff8c661abc75f916b0cb507ce018801d051d00467618010839307cc0e4439ba44e005458e83ff157210c4277849118320e6ca1b8c168737307c166839a89df10c43488c1f002a2c741ff8b6b09de2e8c8ea8409219e11242148427182e0394805868704ce42aa277cb6b002a2c7460f82cd0892305a231c52f0b591126a95852a8863151c60f43ffa44e005458e8c1f0a8e4d7c0af8c1686d73cb41b58fc887370e6c60e83ff0d06489c60f43ff8b6a09ac73c8ab887372e8c34085b504da099c13582612576188c4a9895706f21c8c93a91cf089203fc3af87c307362dac2049153084e10a41de834d035642421cdc6db15720f4416293d7183620bc38588b0839f172c0e743498b4240921a2c0e52251092653086e684531684907421799be1d220e7c19510fd05e6140852a81ef37643a740eba4062d7a06bc547179e10245ca4041842e010407b871509fe2e4c06b83f5002a2d640bc8c6901d6173401187c518a6323c642853525f103ae0e780eb1921073e63d817918d2035c27f8b9317f60e2464784c125e903ae5fd80eb179a010453e8c7b042605e463485171176314a0bcc0d701d62f340208a7d09fe2e4c4fc85c902f216047e18fef0452046c63d904b02ea21fc3c8417997f6035c27f8b930e2a17245cd8c91008229f40758bcd02f22fbc2c98c7a82f3035c27f8b930e2a17245cd8c9117f601040758bcd14fa27e41148bef18f5035e02080d7002a2d6407bc8e5239d035e57580eb179a035c1a58c9101ee0e6c64240f781d62f3457580d706960d241a2801516b2010453e89f307b628641cb839d0dea046c32984650cae314c6348b5b18f6401c44a90e909de13740bc87b681af005457580eb179a010453e8bfb0eb2098450c8c85085e084c1ff8c7a808313fc5c9804101d62f3407b8c9115d60d2c0e78c8507ee00545ac8a191ece109c15a8407264501061248c8f00822fec218846501ad09260208c7b01ee32445fd85170862119400a8b5909fe09245c94431802a2d6407b8c91008231ec27f8b9317f6118c28b8431191e09262758813010613041248c69185a0c2c08d8fb28863118c0208bfb01af03dc6488c7b09fe2e4c4fc85f901ae10c44dc45f9896e204a231c1cf190a4eac94541cf808231ec07b8c9117f6145c33684ff172617e4053861305a20ad464789f90f7631a42e5819508c613d46f281ce8f7713049f289670d3919b627f8b93008217e44e0461381d619b45e6932f0c2519b627f8b93008217e405386b707ee2952309c04117f603dc27f8b930bf2029c6488c8f18f60fdc30983e707d62d64385819518d242f42608961102517e675f82b501d62f3407b8c9109fe2e4ca1b8aeb0c6a1abc29e424989fe2e4c25b84c1235e31a207bc04118f613fc5c988ab185a03dc64287130d6619b45fd8c690a66092464790230bae314a124c4ff172603dc64294371d7e18d44f740f7802a2d6427f8b9301ee1ab4124866d07124d7c5754249802a2d6427f8b9300820fdc07b806306f2107435689f90df61bf439f874d297e1a8c28583e51c22501207bc4ff172617e42a4804113f2029c35a82490df60d944398877018203da124c041191e31ec27f8b93115630b44078bfb251609222fcc04118f613fc5c988ab185a0fdc3808bfb2516060c647880f049331a429990231b4e13042fc41838e16018c1f094be8083085c02087bb18d2101c629853501d62f3427f81a913e6) (ReplayFast.packedGroup 6 0xbdc4d1807310f205dc4de90e9130901ce0398077217a09848f18af885ef022417287310d0a0f6c7c6845c839f073c45642e58e3e0222051c08900f20b3417b83dd07e2028c4ef87130e3e0b947b189cb253e264a172c2e50111028e04480a326660f6a051c08900f20b340518985253e10d44de40a387ba005405142e58d5e1392051c0a3011214ac13b8071050e0b946f482b887bb005403a80770992222c1c083dc839f02241e082610502073c42944c9811201e416689db05ee02240bc871f08ba25a4473445d80f2022439880130d0a0ffc1ed42f780f2022438f87970e620222057cb991f0501e63cd808900f201a4487407981121c7c03c8f5d124101e603a8079015e20c417b85f7085a243c00a888f26be217440588fb1b9a132217bc08905ee15cc2ed845c8ae7151c04442f781120bdc22ec003121d0bde3cd8089121202bc418807500ee3b3c46583f708ba258c47d41cf80e601dc17b40af811206a40578909085a053448740af811202bc2c38900815f4054044c0890b3e47f4044c5970112249c057884f00ea01cc0db8e190236274c7d389771c2e2182057d227039e221c0578089124e01cc03b898b141210b44f38fe310c1073e913882f118a073c2b98a02918b489c2cb4573a44e06a401f80af1d8e279c3898572905f489c4779227002a25a446240afa44e218491389d3105e221c91381a9007e01d403c807711ae280c6e989e7128e02bc4da8ecd0b9647b450448d7a44e25a44778379286e073c4f389b509220f6c39183891412427495d83990a5e14cc232811b1f3225da417d22700ea01dc41782e9014e489c85e935f04c24a644f348d587d6107406a48a39ee20e3c4f2479b802a223a2a1c1cb1ca102262a1808910c20e4c05188a307e21e6a451c8a30a8601d403c87491ec617344da8dcd12ed228e39e87150e8225dc451884f0a8601d403c80731c2e373446289b50e2e3d8a451c54300ea01dc4518015118a235450194310dfa22c441748d591aa3b1c4f348d5914601d403c80770b6602bc4da48a3910e235450188a3002a231403a946b082e23ba46ac8870a8610f44f3801526be2312451c5431d6a0d0c039807706c20bd44434597936a01d403c85ad0a6a266a2a1c8d50a86165c4da8079200e266a2cbc0150b2e228c831896911ad165e841859700ea01e46e69007129923562a1807500f2267c4bf85350b59218600a88c4905f3b3c4774543802a420446285430f3725a44774543802a0fc420b8543109e386c3a74543918a01d403980a329ea385c4bb44c9920a015c48441538e12150c29f8541145e22c4264803280070b340a9879b000640523cdc2cd02a6151c0a681ed0f362a8448587ec8f374a7c16681530e3e151c0a681ed153e240c3f68a2082a705342a381530f3623fc0f6893711aa21845698535002a1c7c4178050926f4a7c46a48ff87ee522406548d58e3e1e6c0a981ed10c223547ae8ace91ab05341fb85d10e2a3fb42a3479b82a6151c0a681ed11fe1e6c54a88d50fd91e6e2a3869103da1c7c765879a9267193c02848ff8a8e0b340f6929f10c23b2c33f8ade90c3054c2a3814d0d07100ca4487ec82a7151c0f691d5003e1a0c34381530eae21843588f2f17c622cc5f241538d0e1a0c47f8153253e0e6a47fc8ff0a8e05340f6893316d2302c55b86ad08120054201864f163124ce47f85470e5a11b449993e70b122a3c8058937188124ce236872f27cd23fe47f815308da151c49993e70b121244620493383da2b1c9f348ff8a8e07b41cd929f180e124455b40cb81962f5c0ca84971bd20fb230ac6150cad07b69af82cd002a0ba439681ed00261a1c16f850083db1cd4499801511fe161c513801514c207b49d54933802a24be9af805091ff06a40a648e596a62c9ca0e8bc6843b087402b841b034d06fe0df8237277110ee21d805091b7473c02848d3949a2e741098bf091a31cc485e8ec2919301fc35248bf806637a4a8046f5802a174c37a48a98c660cf212fd0cf16e1088e61c90af04be27b2005c2230015229e66b87489037143440d44d580ba539a0cfc019003a13540cf48979baa1d3a44ac313208a0ab221dd0dd010d0bee1f8843b05f652a44e4487f8ba2181430082090b02076c61c887d810629c243dcd0b14ed21de59695292a6521be343804090db433c0434865a1a606ac86e423f832a08fa190c321048e450a421c403004520be1bc86f9112e4752373c6bb1e7e4aec84586d90a6214d43ee46cda6923a9a327c427219e0d0c13090330629115e22b80a68c2b0fdc2e8853f235e3cd40ca845526ca21fc9bb434583c60d1213dc47f04f5132620184c889570fdc25541b58a1606d22fcc0571ca917a62e8886e845b1c7c116450189fe2d7a08bc745022d125e03f8496871717bc1c542b98e260ae224ac2610a550ebea9592988483140494c4051875e07145a494c700a1071602881c51686489c5a58f8d04810aae1b0826f05020aaa0e2c3af059a07121d7d227075e151c5a543af95fe0ebc5a280510d62125404385e7a4ae543224ac3af168a12440284451915201441d78da916890ebe1d78051244e2d2c342801311f22d221d7d22724f22d2a11dc6e707a5014602881c5a44e2d2a028c1c504761abc31a83af145201445a2871b15122c3429582610e6217e41a7423b8026))) (q (ReplayFast.packedGroup 6 0x225c37442df97d239c460a41dd802a2d04382856308ca4bea0dfc74318d62fa400a8b410d6a2b6c1358c3d0c4a317ca068c150b2a194c23285630e12150419e87ca832f027407f80fd244e31940cb935317d21b94635801516820d0c1b28adb04d651bc3ac8b81115629920cbc9b711663db462f8c15187a160ca0b40fd81fa1acc43381970b2e24320cbc42d032e1c0c393923f13a230f49c28c5f08ca4a7460a4197885a00540df8197244a2d0462f8adb18d62ee40ee8c1505a62e040538a65058a2fa2169c37b06a50b1604592bc837f489c4db41978d66088c433828d06d6065c12081be832f02f420f819684470d6437241bf8d66226c67d927081fb531c0df8f970d66219c1b98a230446041407e836f0015088e1b986b310ce288c111874e85074e143ec4223885a0054381872713a22d0462f8a65187a49f460a41bf8d6610b438991fb08ae174c779870313a103fe07f81bf03db536c2a340ff837e0b3407f8c62837f00540df81ed167e2dfc2a3844918c63b2c33f8c6683db00540f68223114a2ce471582831675088e0f6822316f610b44548b7d05071c6c12084e4844732340f690cf04c214ac098822311f20b7a111cc5b134a004c39887350e3616042c48c6118223c8419e41eda3aa004c2898002837f06fc0f68547044610b416f422383da03fe2958261002a03fa0f6c01504962b64631822303da0534765901518ce30ec2c283171825092e2a386ad26a60b7a111cb3f15b2540c63141bf837e088c00185470712318a111c1bf0e3e151c0d9838918ce435463141bf8a56098400a8547071203fe85e8b3e813b06fc04e8179037e027407f822325d6092a060c0bf018237ba125c5470366167a111c003166e316a07fc17702f2475400986870d0a0f0c630409d837e489c04e80ff073e2e0207fc573219e09843ef409da44e06fc2b9809d217a098407f8b8106f60e6485e8261177226dc12582d305061d1c01f822302463054240855e850742f413086b1177203fc99d8b80849703fc5c090f718ca1ac4a8680412576119499d822382361d1c01f81232752305207fd0f718ca12447538355145e0a7c24880410d022fa416a89b725761b242328c150b2a088c1c3409d837e15cc85e92270ae62ee404e8b8106f60e6408d8409232624e4104886502ea299401f83370e86193a04ec071244e31ac2b9809d18ca099c136862517720ba41e88379239e0a0c07f86971ba61afc16287c3218e485412586ef07760efc208805a8497189412540ff98d6473c1bc809d18ca099c136862505d203fc125d115187903fe038804113621bbc07f844d0ebe1d6c3e187b50496500c90a8f2b0775092e12582c506560eea141c681232e1aec8a88f3f0db215443ee409d80e231ac4d882e90c8e3e3402093d722a20de485e91cf1e7e0114123827101fe113404e41bf8ae6489c0df828305f62b6c5dc832d0bb61e8c23f45db95b60bce1a58ebf056a4a6413082f28b2f483c46c447f808231ac314847f136e30f45488721270a49d223fcadb18be029c9c78a64865b489c56d832d0ae50bee2b982fb147a151c03491d50d0a3184148d50905223cac9f042fb8ae60bec0348ad485f71a1c398871d15890a0e913857305f60a0c56d832da6be319217dd2270ae60a0c17d8a3d23aa004c342867f18c10bee56a82fb1d96238456b42fb94622b12141c2830a562b6c5c0895d17710a0e130859715b62e045dc834b28de0eb463541bf8ae6489c141832d05f60f2c0df42fb80d22b6c53282fb0ace19e45f4935b18290bee1f8841727a64eec23f83cb05f511fe20b87131b8a1abc8fd860b0ba50cb6141847f065a165e295826104ee165c4c1432d95b62e042ed929918d60dec19645db84c2518a23fc2830bb62e04532847f0d290eb613b83ad11b11a561bd8567230230522b3c595018911fe4db826104ee0a1c365811b024630542ca847f0acd176e03482828b2f004c1d680dc8507165c63291d500261a141418c608b3f4ccc6304597859a4d62141c72b2a12384c3a78283082e07ea2b9c015244e2d042b9801500261a1c3428b3916761cac4ee4573a44e00545a085730e3a2ca22b9c015244e1cc45a043c787ea0f1a287c5311ff248fa177c50f05de0bc469f450f9a2e0bb468c44c9998e350c1768d52892b362c627445d949a2f7496a8b6687bb17cc3a943db8be21d4a1e2c7530d5e208c2d8874885ef2a3c35d81c885cb0c2434a80d4839f141c1e240a380ae31d2044c465257101e679d804080ef4604287914e80eb460437b920c80e72c5c519808b152501c62b9808900ea01c438f90150e621a141ed807300ee12446e28431158d01de039807101121c7c398868507b61a1c03a8573092221e2039c0731f6201c604480730ae6108c03889a10a260d9416f4071811201c41ed8ecb002a277c03484fe80e3022403a857300e2005424884ff11064d7c03489de80e315cc0388a0680eb022403980750e3e1cc42b98077084e101c03c88e71e3e09041ed8ecb11b901e604480730e3e1cc42b984230d0a19fc1ed40778ae601cc04483431342239c1a5868710ae43dc46e407580ee402c039c08900f21c7c03987970e6101ce039808900f201d416689de80eb022424a801500e601d485e88bc80eb3dd403c4073811201e417282cd014601d43988015039e) (q (ReplayFast.packedGroup 6 0x9ac57b400f801e24b411c882305620d6c21b82890ea5003e007836102aa2ac2007c00b1d020104a6d8015004e003c2f282b30562098412681fb01620214574887515dd003e0138e8100160db41ad84370212395c38382af016e0a7c4e6801b005a003c050831f1d422a6a084c01503e60a8421b800b1d0201041a2866c804f002c7408041004e10dc08482a1044e007c71786ed15b90426013835b06da042405b82ae8213395c38184370ea60a24355400f801e0f6ca434027a9b6005411e82b10566093443880d31f2a07cca6e915b095d002e0058179004e002c389852b0212151c35786350d461cec12883631d7d04267798027886a009a032c5cd0b2624ac80240278212002c2a3802700ca14aa084c00b0a8e1c1c4318243104501960328ebe8017151ca6d800a80df03bc084400b8e3e05ac013800b00de1cb439987310b120f0c771887682d7009c166800b0e3e1cc43cb8c730d0a0f0c637410987fa0424a76400b80de0ff401391bd046e002c0a5816b113e17b41ab922d1c8a10fa0b5c06f0016052c2b691bd004e183496180c102d62b84716416b80de002c2b6860d0296009c11b92c30b9e0ff437d92a7061a0f2c220414b88363ada005c06f0296033c20d800b23e619120a5c06f004e38ec20b81a7035e03bc38f8ee90fd101be2a3814b002a05ac037813104c2097c38f842511a105ae21a8547004e052c1428157a0760f2c1b08155883222420a5c71f09ca0e7c013801507963bcc9dc87072776273443182dd0342121409840b986ae0d9c2f78e2c804f07b402b8027003e46dc3cf8734804f11342f880b9004e046c2268155029617c42f98e2f079608e40ab816a829711342f982e5002a11440aa83ff0261009e228844d0be208ec0aa80150262098401380b90a8e097c1f840b987f640ec2ce874b1971009e228844d0be2055402b8015002e009c015807b010202e48db814b0a5a121c42c82cd1269055e00a81570c720aca228c44d011f023c266444d889a151c22883fd0b3911462288e9b1c421d4a228c4cf0c7a1e0a226c54723ee00540aa813129b60ffe13083f18e3e23421e2c3cb078a4eec9dc423b882e20d43a985f10be60f120aac1790476055420b88350e86066c1ed83c5879638bc2f2423b82aa105c41a83f1078a08ea0aac17902aa0ffc2a34155889a0f2c0bc806f07a6151c31a86a3125a133c15887a70be6106c1138154878b1c4c1f8841707891136357854688931c8428d419d833a2ef2219c1cf0dc50efe372874f1e461d321d2c86d00a10e3e1d2838f18910e961d28003244e01021d2c3a5029a4dd402043a5802a2cbc1d184030b9e4dd41bc83a3008208b439985470732011c01143a3871e312400a8b2f26be2b2a1c7c015244e2cbc034804086e70fdc23b42018746080400a806915f50ae633f838f057108069138bab174a08049758ba8840308045d2837300060e8a100c2010747489c5d54373a6ea2eac2168ba506e63b2c5d3437387462eac6468372874726ac1b9c8fd1c562e943958003244a2eaa057c1070a8e010435980af06e6119491f870302e219841308015020e151c216939325a242f422881eb160e231c59a86370a623cfc1c08af7014e387c5198a4525c24972057c1f7002a041c2a3842d0d664e4c1cd804d164e2b0c6188bab25e60de479f87090e161c0c169938516e2029c057891714b231e49a5437383ee041c2a3842d077e0e942ad8fc706e6029c21983a320a2315a219d05115a10efe00a81070a8e52042aa43a58d661c0caa243a3a0a20b4c5bc437386f2298c7aa88f2868b1bb48ad433982e2035437283390e9d0c960ff83ee83c7078c19283450f520bea120cc7f15ca51bc0434201820e151a0fbc6b329863ed20dac0f50e9e1d341028339018e46dc2fa417195c21b8a083d20b002a208c5cc8635074a080494c8f9d0482268463e8373020e06d4522817103ee0e8a100c8231732208c31a920b25324b3c1b9824113423e74281888d148a08041d143a58c6a48fc254827886e748fc81292ce84bf0ffc184872b23ee18ec0f9916b0e9e1aaca868205214e1d142ce82e4809b0054593828104c210b41b98a59009a3afc053825e86e725e435988b3008210b41cd8281002a3dd45d58bdd074a09e44d08c7d11b2128c1b943a584c22c9c56190cf16e2184c8358407272e0e5c0ba837707dd0dce150866c82171c4c085407180e2135201ac0710069039e03880e685c701c4171436b80e22aba02dc07100b50d6603887b8865b01c48be431780e21d8a17dc0710f090be603890f285bf01c4406428380e21d9210fc0710ebd05f60be80a683bb17b407b41bf82f6087c767419795a231640cb82f3189d065e62c8ad124ce08241a581bb04d6298c867839d05f22de408d808307ee1d7405383f715a231640cb8c4f002a2cd4135834b1ece456443a82b5080e010470991f723be481c1f54197814e31641798ad081ff543439e83a481fb10cc8fb409d813a03fc07e922718d903f604e80ff002a03f40cb9227168231940df8c150a26317c0ee8be9071230f42368adb0b0609ac5e341dda44e005435691dd116601045a08b810c460a0c61e41bf84f22434812902b0b2a12c20cbc09d01fe03f40cb92270d6a1d0c00a89b7168231ac6328adb04d606fc29282df0b2a36e477881dd0bda) (ReplayFast.packedGroup 6 0x426393800700ae4e1439580410e320424314927482131aec02b801502122d02082c00700ae1c9c3958041085a00540828b41004a07ac084c0db162d041600380570e4e4e143958041009a1c1c1bc8f3f086a166c5e7915923020e6420380d71502046ca658549046206444c7404d800e015c00a87270e5604140208c15164e30340268c310c524fba026c04d0e4e041400a815f164d041e08483f2820b0414003804d085a005439587190016151c29582610e623afc15a82530d0a42f427f4105809a1c0ca7f404d800e015c00a87270e561c640268041270a2c9c9608c2681cb173c421404d8a8e1c6439880070e561c9c2898876800f001c0838eaa800f1c9c083804d0736311c5f88007262e31d2003c04d0e4e1cac0208007188e0e6c298924318fe1abc381865908ca089a026c199000e1c9c39587030e0a03940828979009a309c0f8826104d62b0c35a836504460ab43de80b7053e02f40c7885e83e342f4003419d821248b2082c0e5020a041c381850f020a06740f887270e560104298800706f2089c2368f3f17f907c60ce8727020a001c29880e503321cac08387030e0e1c14a5f86ad0d46133c212941b13421f942f9818f13321d4c3a3860723e211720cec727020a001c072837903321cac0ce86ad0e061a8c26794bf0e4e1c14a0d89a10fca49f40c78a76833b14c40208f3f19110396082800706f20664083819d01ca14c439383790e56010438c81f1047208ec98b8c8a847714c41bc85a1281a278c5c7855520f2502c37c920d08de119c08d811f0c5a29dc18b85cb2132044c4748939179108e684e8bf683e31c9c70d81f1132229320f8d40d24fa29da072c727184e2f7439381070e56010400395311866145c31189730e3207c436186c1213a502c4f88651232e1b1429c85370bba012413380e506b10676393872b00821c0c383819d17ba30cc28b8239186218a435d94ff15861a648f082b5155a2734100423982be001a113c10720a10676082819d27ed071e08493b8833b06642328105000e041c46c87270a620de439580410e063cfc32e826113222a0470d87b6820b001c1bc81990e4e1cac02081070e0630345f3810508ca11b4627819d0aa21974130912c820b1c9c5f3872b00821c0c0e38c57020a316435d851703e2313c1138b791c363f1c53142279fa653fc56841058e4e1cac7e38a631c362de40828227189d04162e5872b0e4e16cc08280ae844f10945db92fb081202ec56841c78e4e26743818705038e316435686a3099e26845228fc7031e298a0e3c72717ce1c147e38a6313e22a1c4094199800e1c9c3958041020e4e140cc8c0d06f215540cecbe708ca11b462788d91e7e315a0ccc7190e4e1cac0208007270a4b040cc8727020e1c0c0ce8c15184e2f742eb89f11866013602692f2833b02740cc800706f21c9c9c2872b0082041c38c87030bae06745fb81c7044e1ab468786a2844f27c464541c782ae1be20cec727000e06641bc9385020e0674393872b0082071c3598f3f17fa227464941c78e064b2a0cec727270a041c41c4199800e1c9c395804118be4fbc311862918ea31fc3938c5f0736041c99b88d882af188c3148c88800f1c9c00a8051166a2c9c003941f16a5001e38194ff0e4e001c00a8501164e2cd4298872b0082041c5498157160e06640f580250c5215548f089d9162d066659388c700a21abc4ae8af7253223641e98277050e119458b88131b4e145c25b8b410c0217540ce4157802a1c9c0038b27166a14c43958041020e1c1c41c8015152607ac01286290d320ad44e69456800f1c9c00a8b27166a041c38180070a1e2d4a003c0150e4e041c0038b3482ab315c47990ac8283498c53741078e4e041c0ab814103320aa43958041151e055413e8681002a09241bc81c704020e6c606887504c209b437381c90d6207b41af933b081241ac01f41ed8e0622c20e3c727020e05040aa827d0e56010454792bb0e4e05040aa827d002a09241bc872b00821c642a6909c82af1c9c0a0819905521cac0ab41998e4e041c547814102aa09f400a82490e56504c020416b81b602720aac727002a092485e82610e4e1cac0a08041002a041c0aa81c905ee1c0c09c80db013a2a3c8a884b70c521a6415a82490b021c1432e865b090611ec3a187450b7a170c3a585f1015a43b44dd8aa506be4bdc0b64155a53209843938015217a09220a0c727002a092400180691e09041e0a085470006041c78241418e4e005412483790e32055413e8141039247348e783970a9e09841358c0d158615bc1b28a5a82831c9c0a0872b084a05ac42d85810e0652fc13c890d038e0ad42908f2d21b2402c258835f241e107c1ee416b8402160c5db41558e561c9c212885b0b021c0c35992f3247e0554a7f827707a633ec0838ff705c23cb49d68e1f2892066437a41418e4e216c00a82490b021c0c1cd814118ea1acc979815507a653fc67d8ff71e5a498ca248a6e82ab1cac35988670e061fd491f414187361c9c62385310e56010400a92b7049104e63ab814082133bcc20b8deb04724eec08482e5001e1c1c4e683cb078a40ec05b80d31da60aba084c417045e08f49dd800f1de61c1c4e68863115e0684016903b05c1003e00782390e561d3c20b8df523ee18ec18481391971003e1e5800e810b26545194027971e))))) (q (q (q (ReplayFast.packedGroup 6 0x3d42c080750e261c4408095370a0e12bc52384650082061c48a813d0a6204120c3cda11b1219bc11a8d3a827b155448a41018df61d3207ac0750df61d34283942a80eb01d4a9388f704721cfc07a83551d0903d637d813c80eb1c5402682390202291473b81410686061c07a9117080e073415287110e2a0d0c39f86fd0df61d0439e87170e9a19dc2fa87f71d6216040b38075042e109c43540758e261c4438b8011122a01d443d41cd880e1c446b68d67084e35bc3688bd0829309ac30841418df61d3a080c0bd019e08e41a1873f0e221c5437f8141054a0a9c0e684071baa3ccc10281fd0b7e0404026809d0292109c5db41498e2a013438b8711083e101c39f87410bae01441cd808706f21c9496a8a6f0e72046c0c2918a820308140fe84070e261c446888cf31966367c69c8d2719fe037c882803b048a04043b5876d0ee60cb484f876910060ecc1dc88850a6e0524101c71500990736389871504461bec38087410e221c5444b8751040651e42f993850476073467083b51a2907360e68c99076a327a0e6c03b00da1dac84b824f19ea338c1978245039a44ec1218ced0cc619343b78cea849f0ed469d82430c960ec2121c7130e222e3c11ec409179108ee3898711194e35e46848ce91a5e346c882803b048a1db43b9876910060ecc1dc81498b4a09c45e491590d1d050637d88970df61d3c05e80cf1e6608140a48141094e12a46528ce71ad6358c6b084fd061d050610281fd0e221c5438b8ca51a0e339c6b58cf91ace037c88285fd0ed61dc4028839b213e0e5444281a924da050211cc239079603441b0835b0df608ec121823d1b861d32121c6fb0fcd08f6257882b0e261c5ca6e86728477127c523423986da1bec65c4235854a35b2113c61d287e16ea110c625044107c61bd839928d6433c08d817504c2378c020924b1e761d0c9bb41999f1a09bc4a880408323046c75641078c521122046c08d009a489c618408d802a07ac026922702aa31fa026c547020e07c40c8804d004a00540cc808d029a30d2046c72d044e4754046927710ed089e0a6918f163d07c62958261202a07c475f871f020e0b54396804d0d5e18d429582610cb211943998ac702720d3c0994191804a089c2a38ebf0d5e37d4005924b234a093c4ee8483057237920bcc38d1b6d041e0bc81910a8e005411a8107044e1abc11c802f07a508e6012854702f200540c88235020e089c3898635050e1abc6f4813f0e1d08d62958227809a088e0018c5c8323151c03ec2d507ee1ac4111831b04fe01f44dc8081114501f616a83f70d62088c18d827f00fa0642111c07b0136228c0c8c19113c905e6026800318ba00940bc852b04ee0d8c75f854683e3013400a872f219e29820ccd1dd0d5a0efa06ec0511e6e021a026c025009a037420191950a8e1ac42e780571f9e034c07bc2cf012d03760f880dd23aa066407b800b0a8e19fc413854700ae0eb41e0419981ee005427f80690331037638f81f1044606642a386af0c6a1c4c00a8057004a1cc406e874d0d46438c85342238e3e07c467b87310a8e002c342867f074507c62a380f7009a055c0cc81f125d6005427f882526be2b3a0f8c04d0a8e055c0cc802510e61c7c02688250e66261c2c082311c6d06662a380f7002a066438e81f1163e1cc439680f7052221da0f8c0f7002a1cc434384ff26be2b020cccab718162c6451e8c0482af1c4c357947e81ef013401288450b9e015c00585470e9e1ab43a680970bde438407b823508422bd41fb891e809b0134145854702ae475400a842d0e5a140431a86af0262098406e8685086211945468b11069e28b20abc14d0a8e04c4130801500162a2c5808a2b161e1d641a1834b134213fa083c029002e482c147404d80ae00942a3804d0e9e21148ee874d0bde0e2c03080bf1bb101360bc801500161cb42a381b323aa21dc04692631d8500960848007020e0054026872b0e4e1c64012842d0a023c4c412838e804b04240038107004a1cac38c8731002a144c7614109800e10d400380150e4e041c0128703160e04245a9842d0a0253fc1798a928213041c00a8727000e2c5c3958041004a0134323851300221b22083c107009a001c02b872b0e3204242c2809d071e14cc2c2927506f247548e7862b0c5a1994092811f06d504267558107804a042494c8727000e015c01281090d5e10b49c2804d002a1bec130828111b20eb42328ebf28fe041c15a855901d6233c801886a8213009408486ad26a6001a084c199009a001c02b809d02ae1c9c9c2872b0082009438c86fb002a0de40f881091916278c5e4927507324604315862d024a047c53b859b062e42f42e788430462426430c8ae90baa499c247877f20e10426364846d0d024ae408480e501d507c69608bf6833310d400341578e4e001c02b93850e56010438c92c1189d041662c8681189d00962a38105000e015c39393850e56010400a871903321b3c0ab8b53168207ac0128919162d055e2a3804102ae49d20ccc7270e56001c00a81991eda14020ccc0070a8e1c9c02b872b008204140ab819903e231649f78c6c83e32d7400341998e4e151c0828109000e1cac7b6410999164d7c5774105800e10b402b80150e4e1cac0209385020a324c9218500820b04140038727009a005408481eb15da0de453f91811501) (q (ReplayFast.packedGroup 6 0xbc251809f12aa06a4077882b0256050402180f3003e036401d8795021e1dc43d480c70382361c40f8eeb1a1a01d40ae82b28383141c0e787610a59031e0d480ef0386343422f8eeb1ae6031c6c340d981c206a40778059094603cc00f8d1f09ee043c01c8cd10386340c7b981e30ee2346c3d480c71dd6349a01bc82b0256050400284a3008603cc06c81490382347c65e8037021d070639e80750e820c7438987151f7e20ac07987110e2e00ec3ca876d0ef2043c66382f1229606a4419813113ea3362087c10f11410526002804301e601d46a98d190076043c3df412b8282001401784a300ea1c4c38a812b106e013c6c18d211aaa121c01d879508861dac3f090ef1b2104ae38987151f7e050400284a3008603cc03a87410e221cf438b831d038220cc09881cb275a04ac68c8cc119aa31e4039814913e904ae348858b000a1cf403a8741063a010c37d81e7197a04ac90e80b683cf00bc0028131013e01d438887150e2e31e403982b303be20fc668815d008e27d407581231a06160c1a581e683bf1a4438986fb0e221c5438b90bb05e227d43c5921d19a5072e39e80750e820c7438887150e2e34846aa8cc919b60bc44fa41c181b201d40d4816d1a423554664910121d6452a0b6c73f0e261d0438a8455105a014c0e04141800a128c02180f30e7e1c4c3a0871502da32b422a8837105a014c0a081c19b6a131c0ed40f38dfa1bec33a80f282db00bc03a8ca3013e128c0e5801f0e7e05b4077895528a214b406a81a905d217dc6e78c9b0c32086c1028ca682db20ac2518cab000a327403a8ca3008632540a081a922961dec859810f29c9050664e807519463254178873d0e820c7438987151f7e1c4438b8833026227d464b4101993a1934654409f8df6027c3a640f3853206c204fc4a7008600bc002809f067e050204fc6fb0dfa19d400f80750e261d04388873d0282031c05b80ef062a1a9400980410f160bbc2648667199d010e00280f4805f00bc65a8005095202c403a8d5d1a521e543b587e101c2129c6c48141008618344838da111be34ec19f87a5018e03bc08082f11999010e2538d89095235fc2228d9f09fa124c2bc8cf502c235b2017c6fb15c2366c65a8141000a00bc04f80751aba34a42588d8901c200ec890876b0eda1f8484f90970ef2539451c8d8f1a764eb4021816c813f00bc65a8141000a01d42518d5d1a5202c407091210ed61db484f90970ef228e469d80431a9642ec3488eb91b421a4c6c74043867e34a403a8d5d0e821cf412a804301e603bc689831d199a437c8a581ad1a01010e03f80c71e6622046cf8cf507c63402017ccb50282001403a873f0e821cf433181f30946189c6ae80b101c244843b687710f5a1ea486c915b1b1e0074221802f042e154c23984e1199a03bc04f91090e72376418a402f805e363c39f87150e2e1bfc4ac81a90086333441d81c11a2634042e184f903be367c75782051ef107ce0028663028212c403a82ad10560ca20e5ccab19621bf437d87010e221cf437f85030a0e32b43518cb31e52151c2b893d882db352c34890ba827b01d407080d91aa6072c2b8804719a904ae64a90bb197d036603a80e101b2330207ac075055902c609e8ca900923272002c6fd0df61c44058800509460a8c33d820300821f3c4204005800a101c0a0403da17a0042002c0b1054600f400280b101ea0584095891502da1f2c01789ac82db35c42a98d7681eb00f400280f500ea34b46988c9f1ee61dac3f0812b122a154c69b84a71a66212469e40f5807a001438987110e2e03d46b8812b002224542a98d77094e05b41168733008103d637e86fb0cee00f400287130e221c5438b8011122a03d4253816d009a01020b6c66b0cca35ec2a8841481eb046c37e87110e7a12c40b6850501e637743528013008219a46ce85531b0100f6002803d0e221c4c38b918d002100f60f980b0800b02c403a873f0e821cf40028627196a357401e80f5042e1e543b581f300ea35740ad8cf5054634ec0b18d1301c20784191805921b2363c6dd8da083e70a8c095c6fd0df619da07ac005196a01d46ae80e10c4e00f42538d9b0162098438987170aa644843b5876d212e423c07a81f305461f2c69d8663064644ec00690bd025503d60028cb50c4e00f403a8d5d01c2129c6cd91210ee21f6c3b687790aa6141405886fd0e7a0ba407a90d91b1e1e0466680ef060614b435485f70a8e163a07ac74100ea1cf418c84a71b36011c313811b196a3574070849d03fa1e340d480f519ea05b42ba80f31b3e205c0fc82e5052d03d60ae90ed01ea344a0fec74100ea1cf418c80f9128100160588cb51b1200141518d3a800b00146d040b1816232946b08d6d0946358c0fe86671add07f66b084a31ac601d46a787130e2a20f422a8d6529ca1fac0e6c7751ee506c637d8b72816301d439f87130e821c4438a873d0e2e353c6528d6f064e00f41588d6d049a1b4c3cc8aa90ed60ba43f080b11126212466188a71ac60bb428284a71a8235a419d8553184a30cc34f814c830f01344fa413d807a00ec68e4075827a01d400f8d6c827b01d403f873d0dfa020435487410e023da400f8711054e352c245854707f10416782827c82031cfc3a0873d196a344c6668d6d103a059c0d8821681eb06ac68040758df601d43f38715009a) (ReplayFast.packedGroup 6 0x47142b5402f8a8e00743c995090536384c02688b9205500760a6801505162d32000c10b0001004e0268c0c800b001403a9380800b01d4002801d006e004c02c8e5b008e010c881876b213e200401c820902c605a40ae802f068e014c02a803b19de00d4679403b80763d1c02e8cdc807700ec69c405d83de15d42f140559b2633c46cc84f303de0b7a029c01d0dfa541c0028043007205a4056403b876a10a2017c043007205a40b183cb000a1c4438a87170402014c66e8d93007600bc435877d1781014e02183cb00ea011c01b801d0dae535438987110e2e080c5e485b5160d00e603a801d055a080c00280530072098438a87130e221c5c1ce8b2700a23ebc4724039800a014c38a8039009a098485e87150e261c4438b8b2700a200ec47240538e7e44e201ac0350851011e03a801d29aa1c4438b90bd0a01010e03a801d0561004e6528043192e004c00281670969010e02980470085014e00980050969011e0b48ca48087046c0218013195200dc00e8c9f064601740028caf1936039c659804709ba138c6568c950102007400280750e7e1d0415682b1096a12bc0b0845b240e27ec08c894126d1011e0028caf003a327c02e80371936004c03a82b1096a058464c81e105c632da021c037000a010c6574013800a32bc01b801300871b5c65a40138072004c64a8005195e1c4c38a804704e6010c26f8fbf1c6632b2021c013000a32bc01b80e90072325402a8043003a327c19183510fa61fe448d8cb6808f1c5c389871514e5010e38982e905da0cd46504013996a004c0028caf106e32b401c8037003a327c19180e90e261c5436b83510f9a20f48598453195619aca724013906e00e402a87130e7a1c5c17485fb007209842328005195e00dc3898711196a1b5c0098c9322c6322a01cc01d01e900de01b800500ea328c00e8d2d00ea355c6a7816702b6058c6ac8ce51a0a0ed40f084270f8100de03a8cd5000a355c651801d1a5a396c88187710fb61dac38887150e2e080c01b80eb007229646a783cb10d6010c28a906b082201c2021c0750e2a0e6c2c780428073001403a8ca3003a34b401c87150e2e1c4403a8e5b22061dc43d4873f1a9e0f2c4358427076a1044672842f02c2057410c861f02460142021c59b1ab100e638887170e2a01d400e8d2d007635646a781610796339443583b5084d00de101800500ea355c651801d1a5a396c3be84cd0e2206a488187710f5200dc5e0842708220864217403780ea353c0d4803922061db4847803719ca0ed407d8129007635640b48d05084e019a01dc583008d00de03a816102ba35642ff8d04805f1614023401d803a001403a80371aae00bc01d82eb016e351a01dc075000a007401b8d9500da0a8c3a0873d09b6027a01bc01d00a600ec05b87130e221c5c0218011217a01d410187110e261c5c008826b19161b5c01b404380ea357469482eb1a9500ee00e80b700ea00743a0873d00a60c5404f803b0085027e389871104061e2a01dc0751aba34a401d8da080db014c03a82b280a7093400e81b08087010c1518ca48087007465a82030e221c4c03a8ca3000a32bc36b8c8b0e2e1d0439e8c9d09b64b2200ec043003a00140298d951b4200ec69482a31ad900ee01d87110e2e1b5428083270e261c54554826b009a322a029c01d1969010e00e80751ab900760218075003a0a8c6a7404380a601d400e8ca3000a355c3318d1912461dcc401804280a701d400e80051aae00de3688d5e803b001400e86d30dae365a00ec663003a001401b80438d1a1a240a6877d000500de40481cc805f348c1518d66803b001465786d70cc61c5400e804d1962001465786d700ea1c4c3a087110e7a1c5c3468c8b100e1f8465282a3193a040496484a5063a32ac41b94e51959007600f80050e7e1c4438a85810966127c5478b2311ee0a7406a4005800a01d40178037003a328c08087130e22080c64586d3196d007604f802f006e12c400280b100ea010c6ac8d191aa21934036877310060ab402980751a32193428287130e821c4438a873d21b2456c0828d55003a149c23a8cc1016e0c5405040538962007c39f87130dfa1c4438a873d0cc6127414e868b020a36cc009842b0d4617ac8534043800a01d41568043000a00dc05880e1005e44843b98803013e12c400f87130dfa1c4438a873d00a6198c06f86d31a563604326868b020a004c35286a3026240ac19d82311ded037e331801f0dfa1c5439e86ff0d1a1a2480b829d002605346d986a3091240aa029c043000a00dc058802f0e261c4438b8011122a080c02986d3064e322c554826b01bd014e01780050e221c4c48a87170022010c01b805301bf4d0c68e40d98d0221ba029c02f0e221c4c48a87170022010c01b80531b02031e2a990dc80a7001401b80b101c244843b590cb064202dc6a64043800a00dc05880e1005e44843b988030fa2027c6928d7d0c9a010c063805302a202dc6a440c78cc61a24029c6d31b3900de04f802f000a128c02180f3006e32c402980c71b19014e03a8d591a4a1c4c3a087150e7a115441b93ad02da014c18e8ccb0262077a063c09f006e32c403a8d59000a349401d87950ed61f842518d85005e112c8778d9c806f00bc251804301e6007c03a8141025620ac01b814901be34143d2813d1ab500de3a08005006e))) (q (ReplayFast.packedGroup 6 0x2d4c0608c890b2a41ac203816f025a016407a8ae90236203a07ac5651f8614bc382814d0139030603889e90182322c35688b3121a506c2ca90d904f2219c67d84b11c6a483c2e4819a81832fdc0378c750a2e028c0b78a7700e22f244f48595189e22ec04e85c90a7e22e47e18f1b005a0e3408d80f503da2fd40dc407180de31d400a8b53184e01c498d8a7680e301bc63a8021013a01c45c78063020901c6051806f17ee0304613801516a62f246458c7500e2100c28b802521ba046c07d814902ea0cdc0ec82090106502c06384ea81f71d0c76f864e80e301bc0388a7702b203ea060cc27018229dc010809d0a6600945fb814714f632220a3c0c114ee0084012801516a6018c3a7874d171e101c819806080e300545a98bf700de31d40518bc9058a2ba2037c06f14ee01c4060c01516a6498c613407180de29dc02b809d17ee028c5e4801516a6278c627853501822ba40388163191501c60388c89028e2e3c00a8b5313d2063a038c0c115d2015c04e8c4f0a6a17340378a7717ee00545a980a3179227a44f18163191601c4202818fa39e046c74a4163a8ce022c1a591591316499c3ac832b048e0824107820b04d21e448e193f08183015c03785cd013a313c29a8a7701462f24060898d171d051e0378a7700ae027462785351e7a2fda060c057013a00545a983f5004632241d083791e7e169c4a2804080df06a403780c10ac101be11885cf00de018c02e88210d72051c0b0c5d5217101be0378b8e820b0e8496e40b1801e25d2051c0a3030629da051c14b171e2fdc0b080b1191600943a7874d080e17548d0809d00ae04140514161816205843c38c7482970f2c0e340b1a9b61ca4058833109b22e3c574801516a601046278721191218a42248207228a3c1c34e8c27013a14bc0ba84b7025a170a058c369033a0da44d0801516a62e3c05889e91912313c6d480410c5204b42248c26825b313c2e485cd013a31d42eb8c890752313a010c021171e04b45e484090295041608289f0829700545a98021171e04b45e485cb06f6109c867842904120f5c33e82eb08062ba2010c12d1792015c2e5819507ee05640b184070296008497484f08297058c20f841d13d2015c0ac801502962d4a0b1c9e907ee015c0ac8195002a2d4ca6883eb0e1a3d4c79a818f029717c406a809927320c2a096c12d0bee028a096c61b07fa172c4f48169171e06540538bd702f208bc09684f1006503ee0b48b8e8183164c53b80c102c64a3a060c13b14ed027e11b897480df309c2fb80a3004a0f444f481b1179201bc04f80fb028e322c49f814b0baa0104060898880df027403785d5037901be11b85cf113e1d44570806f144506f611b83fd0b9e459c3f181750b020754a7684f10a8506c62fb80a3004a108c11e81b0828f17dc051809d0b9e045c1d08146836300545a98bc90b9e06a40d8803f04e906c600a8b5317920f44574915928b2322c0778c8882d305a40c1cee302fb023c0b6c0250e9905a65748bc9002a0b6c5a94147824e309a05ac9e907a229dc2c080b516a600fc97b814682c727a438281530a7e4ff41d5414793d20f442e88fc3212615ac72c815308ca020c1d084e8816b10040a383c9037a424c0258479016905866458bf707a206a424a8161096e238c7f585d50b0227c20b0c01516a6204c23292f70cad05769c78bc882b70ff4038415980c6029a0a6cdf70ea101ae0ca8a7702ea2fdc21180a3002a015c1098b530122412c613811b0b9214fc2b28059189e16040a08c8a80c70fdc03e8ae900d62f24031809d17ae172c0388c8b0696172c0ca83f724ce109c104840709e212ea031c07d15d20fdc00a8b5300d6313c5e4853500c6101c8ac8c8b0e4a1ab402e88ab027e060c012803b0c4249d2031c01500d62f246278bf716a60fdc0318c8b24ce053410485cf0ea617548388175273207520a6cbc922b2313c63a889d1dbe1604082870513d5018e1fb86ad00ba018a035c2e900d6322c22b86ad00b901ae035814d013901ae5fb841700ae12ac1e680a3020a01aa0a6c417189e0fdc779870707d205d415e875282933b7c8694141a53e05bca05413d85fe0bf401e41318bde0772034c74307a9000e9138bb7120601a45d78131027a151c00187ed0ac104f60268bb682632edc034814d175d01a600a8afd00d22eda072c0570139001600280e4825700140be4119800a1fc208bc00510850446002860e821f00144ad4101800a0c42011c005004503ee002943081eb001415b40f3800a0442077c005124903a6002920881cf001491440e1800a511206fc005022d02c6002857c8143001432a409f800a494a03ac005168d01c60028fec80db0014a744067800a096a02ec00528fd01660028b9a80ab00142d74053800a095a023c00502b1010e0028608807b00143a4403b800a1c3a01cc05114662bdca678b34806f1c945314035a39e24448e6402f87ea2e7c1f5837702ea1f5c1cb401d809a151c098802f0d6200748ee80350eee0efc4d0870328e900d6358805712de0c1c1808523012d0076026802f026200740a6871f0e62198c00f8685076e09fc13990150b0e20a4639402f826209843968015003a198c125803d23a900762a391d5003a007c00a804d0e565424709802f0e861ac48fb874f026219fc286841f0c7209346048e251126) (q (ReplayFast.packedGroup 6 0x2ca32425780164b2212ac00b119d094e005920284a3002ca0e424f80160d7a02fc00b00bd09360058a0c8497002c9c2403f801600fa122c00b0595090e005886a847b002c730423b8016252211cc00b118d08de00588c0846b002c425423380162142116c00b139d088e00589d4843b002c4ce421b8016265a10cc00b12f1085e00589288417002c2c64203801631620fec00b16f107ee0058c4683f3002c59a41f380162d920f7c00b1781079e0058bd083c7002c5ee41e180162ad20efc00b162d07760058be683b3002c5ce41cd80162ffa0e5c00b17e1072600589428387002c52641c1801629ba0dec00b150506e60058a1c8363002c58341af80162bda0d3c00b164d066e0058ac2831f002c577418b80162b920b7c00b154d05a6005888882c7002c640415d80162d9a0acc00b153505560058b9682a7002c5b8414d801623c20a3c00b11d5050e0058a42825b002c51b412b80162b42089c00b152504160058a3281af002c531409580162962046c00b186501760058972803b002c00e8b9500ba052c5e7401d8016315c00e8a8101ae31fc04694cf01390236046800b002a07ac00e80d7012a31fa046d4c50119035e005805d086a2f3a046c00b00ba2f3c00a81eb0042035c1358aed02ee023206bc00b00ba2f3c06b814b1729035e00a90cf03d50236005801503d60074540808d00ba2f3c50283fb06f240ec2ce84070832105c20d80d5172a0f6405dc17502f634d404e405d801600540f5801d150201749318c30812b0554618405d8016017400e8a8101ae31fc109809518ae041402c8c930226531404e85d70175044e0058095002a07ac02e8c57020a0164649801d150227fc01081098e4a084c1bc90bd20d60e64133826d080e1044207811d085e0d0c1a6802f05a2042445c809c821314d445d90070df214542278358820b002c62b801d1502084c2e4809d17fa175c6de8e7919250256005801503d62bb407b800b012a2bb207bc00b0259035e00580d70042315c3928057013a14d42e6801503d60de402e8a050732427408d8041034a1cac2c994a710e63a44902859881af002c02b809d18ae14d400e8a810b9a00540f5805d13fe10b46498bfd02c62bb435b8054817736f45fe4095801600745408213002a07ac407938f11e607dc649405d8016017463f800b003a2a0402b809d131a2e5202ec00b003a2a04109919317290076005801d012a060c02e8a0501ae02ec73c81f71c56072405740bb801600740c18bcf002a07ac02e8b9506f6008452480bb15d900760058183179e00540f5805d01ae0072073c08f0e990266119821c812b002c0738bcf0132015c02e80f7004a025424d81a7031617e204ac00b01ee30c402b809d01ce2f3c04c85cf00ba02f40d7809522121fa42c0918b0236044a07bc05d0871039e00580e7085a324c04c8aed00ba25745ca40e7801601745ca801503d6026457691c70041026600585cf002a07ac02e8b95013e100c5e780d704e9017604c80e70b9e03dc02c8a7f00b903de00580f7179e039c04c8a0515da0414203841f083a0424010805d02561604745841d083e173c1fb874d0e0e37c430b4109801610b48ac8c92820b002c576801503d6039c04c809d18ae14d40a181050baa0de43a883990e0a23d4084414380162bb400a81eb025b4d7c0104105801603dc5e7801503d6039c2e78099013a0fdc2168c9306f20e6408d85a91d0e499a07bce3d01cf002c053809901ce01742bb802501ee3bcc5e740f78016039c00a81eb0132027463f80a700ba15dc6188533004a1adc5fe8c9307ee27fc76f91cf217a10a4064811f024a0984106821506860d1c18e8f8d0106010470e84150c5a470a073ce79014d026600580570b96029c02c8c930b9606541fb801503d602649cc81d88133002c5028057014e0fdc07385cb033613d404c820917fa31fc0e186150392502a04cc5cb032a0fdc27881d7117e026418284cb11a90176005802100ba002c6498c7f17fa145c04e83f701ee315c2eb813b10fd03de005814280bb002c00a81eb1926008450285cf00ba2ff435c91cf023603dc08281a501b2010436492bb256e104c61841058b9e1d4c20f841d1c7d03de005809d002a07ac1bc83f7140a17542f68c570e4a14d4838909d02ea010437887608097100c0ba81d9066e020c1048e1d0b4636f200ec00b172a324c8ac842915da0824201864f0e8619f2005c0f70096002c00e40cba8760272026c53f0139012e2a3804d0d06032c02680f7020a002c2a38015025a1c7c3998581271204ec47087050e121c342a0804b11a222d43a282610d5204440fd84b3186e0ab2096c7f30099032e2a3804d07ee5224065871f0e661604026854727124eac38485410902125c45a86aa820b002c12540f789de013207ac7b1050503062cd8c86816b1ac407b40a38e121ac4464815280f3195c04e40718b7a0272037c3470af501ae1c0835280c707ac549805115ee51945198b1700e6140499e851709d609842328de300f100865fb806f18ea01c403581a90042174409d809d189e14d42eb90231912018c5c78169080602d412e406b80de01ac5c780a302de464c5e4406b989e028c5e4806f02de2fdc53b8c7500e20304645851702ba36f445d8ae90baa027403589b28183028c5e48bf700de31d40388a77002a) (ReplayFast.packedGroup 6 0x29a499885cb047e1c3402a830505a201d409b830a816f077c056801d0982027425b805700a2001c28091af11c604141cf85d5036202ce1098dbc80b3001c28081df015a007401580210082004402c405783be02b400e80070a02015c04e80b326aa0102059c0ad003a077c02b809d23ee269c0fc402b84e61adc0ef80070a0202b400e83f50d7636b40d382810166014428b80db013a45449eb84b7056a08fc5a7831b009e020c01540b3800e1404056801d015f1aec02b816a815b07b416a86b107ea22c4353870b0c820fb4199874c8143401c0fc40978a2e077a035c24913e1019e0dc91e10d7601043958a850371018635b91f70042016e02080d900b31aec110405391b6002c0e2402f81b21b14028402d8726090c109906b085e101c1a1802f056a0b5400e93d700823e340109403004a1782015cb55297a0082014c4b722a2010200fc1b9042605ba00dc1df0ffe0782003c0070059002600a81e102ba471c0ef4007800e007c95940078012006c0308595000d002600d870500c2001c00f86e30e8615943938279014e275c00e80150012010438384b30fee02b437689c5080e105c04e8c2f17be09a200dc01f0dc6489c00f827900360e34059874501e21acc004870d00a60184053801500d61ba400f8279003a018400480411de629143a6874f0be2142c2868407013a02bc734401b803e09e400d800900c2029c014802b0e8a3da451d8c5100b61e0c52286e8805700a400f8279003602cc004801502e21bac02c8017005601ac1d3873700760444257855d090d0166522874d083e0c92014c01f04f2006c059887300c2029c35981f71f920dc4033874d04fa10cc1f7401b80361acc9c9401b803e00240888031003612bc6f08486803f39e402c8009016e028404b8b7300a60e3400f80c300122dcc01483be8187018405380090e8a03c41f6874d0b72016a04bc0611cf201640508009016e005438380070e4e07dc03580970e8a03c41f3841d1e59025e02c80a10e4e00543838e7900c2001c0fb806b19f63cb420f88051b49016604b841f00b24ecc2a4405981860fd404b841f01a2018402c82c1036a1d4c383947880b3018404b841f0186016401287510be6174a061c09701de268420f80bd019e030c3a98f25039e2472077c097083e034405e80cf0186002403080150dc238a41df875300821c1c00381cf0be60fbc0fb809d01de007433880311f06456c73484c103c203dc0ef40ef812e107c3a986e101860efc38394790e8e02f406781cf07de018400381f70be61c1400a890d05ba4094489856901de059c15740f1883e033c48e81ff127503be3828563000d025e030809701a610743a985f506ba21cc3818061000e27442e480590e0a107400a834105ae244c1564097812e3cb202dc1a10f66045402d40af898209a204bce7923ba018400a80a700ce489c035c02102d24d7c11c4067802a489c0fb82390432498c119405ba0b600ea029c05316e500b6913805b003a1ab40358097005a1c0c09a402da97e1fbc35686a3099e52fc8ee82d9005a1d4c2f98a450f7900b6a5f82d9005a1ab435180af0e96118403340af80c21d3400385c9136626640ad9174812f01ac02d801d0d5a36c4077406b80b623e400e405b80b60024212405b81fa02bc00a806b004239e400480410c52018436780f701e205bc0c5872306f6025c05a9275219e52748c9829304da085410683bd2016054402d87cc815f005473c807e80d703f473c801503ee0094057806b022502be0fb8009008218a400a837b0e4604bc08780ae825f0094169410f833602d42a786f881fb39e400a8009008206bc0ac837926be00840fb80af181e054a050c009016e52fc381864316e5025e0ac837b01e20eea03fc1af0226497c0d8401f80121acc9c98ff480131ca404b8e0b058200540508029002e0a3c00f807b00fe025c3958009244a05a2050c0971e3e101c8fb85d50e5603f40308015134222cc3a187450dd214442838ffb10e60cfca1495072082127440d87090c7e26bc15680a11126067c08781db041210a430281ee816b473c0894097a5460d0c78f8407016a449404b40b586de281c7158da91e3e47dc3d789d701fa018405a833d0e1618fc522850d222e12bc25980a70cbe16547df40b5a3ee03f42f88a44812f109c10b4061a6ea01845ae81e1002a077c21680f680db4fbc0ee4065a56e0102030c05700ca009442280b50d5a018409f874f012e531c20b806c816b0194012937500ae027400e84c104964fc43a640658b9a4dd4216802100ae027400a93530d5a1ad400e86251de21754811852f0dee14d412f93870255018603080b5025e164401240618d5a015c03280250e9a018412c813080cb1ab402b849900ca1d343a783df01dd01963568057027e1c0c03286a2825f015c356813f016a1c0c01294bf0d461734802813d265502d602b8389025e211405a427f83be09ac0f0427d883e001c19c426984d210a40ec41938326027213bc899013909ce7c680408017002c66240638016018a010c00b004100e60058038806f002c01b40278016009a120c00b048109be00582a8810b002c04241f1801607c20ccc00b033101ce0058072832f002c0cb42698016234a078c00b01e1097e00587ba8127002c049410d80160432075c00b01d50106005804084b7)))) (q (q (ReplayFast.packedGroup 6 0x4de43a804082630084032935f1dc604c204bc0970a0104c60818021002a09240fc8251026102f605e8225031a3ce2081c015004201ec00381d307ee03940108137047a0094439819703be069c1288da725761604020874d1e3e069498882050236040a0cbc0f700c906460ef827f072d055e0cb8002826f01ec2b0406580f60fdc09b806502ae001c35c80e082af067403d812b0a6a019400e8137085a063c0f084c1204645442ea814fa3ee0102032c14f02ea01ec09b819d002a044c0ab8021025614d483885d523ee01920a7c07b03c201ec0a7816f026e173c1fb819d0322066c0eb811b03aa4ddc10489a91e9e10a20ebc07b016b005405a4191802a044c2998191073a4c4413081b5a53200820c8c5cf032106760728136829f38f409bc07b031601240f080a70d5e00840038245002a044c3a1818f026e066c012846d10e63ecc08d814f0e9a04ac137889d01dd053e1fb93db0d3d04de03d818b03c2029c0038245002a0fdc03e80b5023621fc2eb812a81db45640cd40e985e60082024c3f70092033a054c3f71ea60a52024c07b07ee038405381b5096e012438586a2809304dc076819d00f60fdc07080a7036a12dc054823d01d2053c1f484070082001c00a88230d46008431081c503ca075c95b8049022507960b781e7282606c20a7c0a907ee038403d80a703d604de0da84b700f60fdc07086a7014d03b61fb8f69036a12dc03d80e1014e001c7a981e506ea40bc07681f703a21a8c4df8137029d07de03d83f701c202a405381eb85ba08f4012817521be21a42d441e58152009477941d7804201040e981cf082a044a0e9c50104ae42f20e7c0d9294a17f480641c582c6062ca098050836b02a40b6c23d0b4e17540b64197832e07e2074c3f701c202a4012807b014e54343c984b7036a08f42d385d5038a14741f080e8838b01ec05481b507ee03840538793004a14242bf41b587ee033e061803c813b010403d80a700fa001c13580818c4621d4103820280fb0fdca4485d101a201340888179119a03cc706404980821c8c00380150a020d2c11b80210022427495d88750b4e10bc76e83850706111c02484fb042a0834361835880f701ec04e80cd010217540e2802100fa189400a802b02ea03449f7821103b9027603d809d0102073c20f8417080e01f400a802b038a008417483f707a206d40e980d1019d06d600384ed01de04ec0f240cf87ee522420e87a50ba2107c03e869103a601340888f91262a12ba03dc1cf013a02042ea841f083a071403e80150056001c1fb81ed01a2030c077807b03ae0824708822310b6180a03dc07b14490206040809d87ee46540e7841d1ddd020603e80150056001c0e283f703d607b406880c3013a06d406580cf01024c3c45f41ed804218949f7820303ba07ec009846d278507ae0e78417080e0714010807d0c4a0054015800705d20f4413b81ed27de000c101821b03ba07ec213834d217a1304214908b048e083435e918283cb18940f693ef0006080c10d81dd03f6109c28b834d217a10a443f824703ca460a0e7c1eb056a01f400a802b038a00841fb81f701a2030c1f4870d039d07de01082b503db18946e984c100d907ae1fb93b307cd01f603e801c839f4c9c08841c587ee39e40e79437002a007401586b701c23e340208629038a081c0ee41cf87ee030c3e241c58982036c35d8166836b0344061811482e305d40b8416b8042030400a817702d6004406c825725d905ae0bb80150082071408980c1004206d4364878702d5071606091ce836b078492c81de834700943a741a1898200720cfc0c121b9027e04f800e832b06540ac419984c200547d984651e760084236827e832b022c0ae4171a7d60342060c11b018105ae0d394130119059e0b190070405056e05b807082a30d0c1b28361021904fe02680b70ac900a60078113000e140401491588173144424640298052101c05c82090ea21e4401240b9800e02e42804131a0a2069a05cc00f24ce044a014c00f022604140288213000e499c280400f820a00ac0d780070a02077c00781b1027e05440288bef026202e40ad8175005202720adc00f036200ac49c81ae82a32634072413f800e14040ef8105005606bc00781b10baa02cc02880e502f6046683881f8817301341244029816e0922007c1df000e1404015800f01ca014405c804d016e04640f5813500e247dc0144135816e01342ea89f10b02068c2b18f91022102e60ef80250e9a01ae0728051000e14042ea806a801f077c01581af020a05ec09881350b9a069c01293eb03d6211411c802b035e003c01283fb01721b1c21f413da1ee008209ac02b035e05ec0ef811903d607e429a901c826300ac01c412f8b42135a04ec5bf013904562e0809c8223170c04e410f8b8a027207ec4cf013903ce268809c81e317cc04e40ef8be2027206fc5b1013903460ca809c819f151404e40c38b96027205bc5c9013902b62e3809c80b30aac0cc40578032037a02ac0f3057500ae056801d03be015c028802b013a1304050402b80aa015c028802b0042077c003850100b20944409405980b21cac779800700ae01440ef8501015a172429f8a79036204145f79301102501d6509809c80ab016439580070a02077c02b8051015a00741fa8239096e130404e80b704920e7c0d88bef020a) (q (ReplayFast.packedGroup 6 0x50dc0104089816200640ae800702aa07cc04481fd0262021c28b85d721d222ec059817504120334096413181120534358813104f60082098c00702aa04c408d8b5b08ca116495d8040826300548e781ae8113057400a81af0032054c2998131010e001404e808926220082098c153000e05740aa86b1027a049e23688c3102625ec0204019a1ee0084093815d003201040988153002a06bc0038155016e013495d8465273504c60728087281a07f200cc6b10042049c0ae80e5010e001c0aa872b0c761e4c51784b70032054c23688128033053400a804d016e00ec1c880190abd049e01080e50d620054024802b092203f406c81510d9903f600a802b004216d41308ea7070e0d0c0a891cf00161b140804033880600ca079c0fd0311026e45b8e1080670cdc0ed81930136208c51780f30065048e08d80150276092405390dd049d029e06f807b014d046602680b718ed042e79d804082070e4c8e7938f048504060f18123038503ee0728101003a03ec260896d0bd2020c67e4101823608c42e780df02020234527896d0f1217a42c981d501461f54a288226820308c42e78005020605d4085877d0462046c0e880830a220404a2880ab16aa0082085c2310b9e42e2081c53302c216a207dc11b039a023411885cf01f60074046811b02aa073426082310b9e049c9f585d502ea2cf40e881d5031e1d148d982bf23ce00848d894511fee297a07dc0df07ee00740b881d481c703ec0de81031b8a4a64071808c820703dc0c740ffa38e008207dc0ff01f6008207fc0df02aa471c0c740fb81be0ebc0aa407f83be191c2808113046e0d2c03f80410022063436492bb10ea3b7436f86db00a2069c232846908e2137413286c10a3203944e3878f08c501fe1e884230cfe01fc00e40cb834e001c012806b0a0200a4065824923e2008407d81130d42456207dc2390519012e0038501034e108c01884030d620384028853301f6046c02590e903f103ee0d382490aad03b600e84c122a2053a06fc0170d5e012206ec1b1020a00a42ea80b2808f037405480210062011c129808d049a3eca023c031008e070c0f181e125aa01dc0ae405d80620e6c005805f1f65011e01880ad008e017409b40ad83724d040cd405d84ce09b413080310d22011c02080d925761b2436d846900be025402e80ad28ce087c3e182c725ae054c29d83c6808f1d0c3c991f7092212dc2ea80df008e049c0a940dd802a02a4010803103b203740f785cd015a090c793820081bb07640188143002a02a4010874301ba05bc13581e5267a147c02040dd83ce076401881430152008406e81f301da4d0410040ed816e533c00140dd83b2124402080d910ea1b241308387040102a60188015008602a40a181d9036207bc0f3929901a205bca1b952b03e5034694c826126060b9c99e40a9802a00c40af85010152031e179811281530054007409783821754099860080fb175c05940438b9a02b403e8097047a010a04bc743002a18d401880250216050c12181d903e650dc05285b702dd010e04b807d0b9a02b40218031011250dc04ec12d0246054a044c635073a098445880ab0112054a021c0970e86005431a80310b9a009408580a5008607340de82530b6e063a021c031002a17343a18635004a042c0218751080e456401881b924c6066a021c031014a02b42e686350e8e1d0c2ea80430b4e12dc16482b5013a07840dc819b04aa215499f409d8e8614f204bc0ad002a1734018800f0a0206c4014823d022601cc2ea834b05ea0b9c2d3407d802a17340568031075e04140d88029047a253a023c1270b5605ec04a40318ba200543a38007004a01f401881a70402023476f80fb01d900c606185cf0e8601240188015008e001c0939111096e00743c98041012e0e940b18261118606d204bc7430b9e030c2e880150062049c25b8047222200743c9804100fa001c40a8249219e031c130929900424aec547407d8186173c2e88743009200c4023808702a6093c40a4057a1ba031c08d88ed09d5013e04b8050808f00543a180490e8e077c0ae81d9219e098499d85d103b2001c0e68025150a0782018c5d50ba200943a88407002a001c2e780c30e8601243a38031008e175c0f78933010d011e3a180490e8e07e40fe864f000500c601885d703de03741d2947b031500c6001820322b204aa017c05f232d005e024801500f6040c0538743005e005c1fb803101a201f427880a9004a1d340778e10806301ec0988103014e1ab43a1802f00ca055c0188145009e082402392c70b02211a027c1450e860fdc27881db02ea013c8388f4d0ad100c6032802100f604c408180a70d5a055c3a1802f07ee00c410484f102ea43a449740318062011e0f7926702c500c696388bb151e145c09c402f87ee00c47b4807b0206029c024802f0c7603fc39582dd00ae00cc0238e12806301ec08180a7005e37d450b8de8805f001c1fb8049005e00c4a44838d032d00c6032802100f604c400a8103014e0124017807d008207140f283f71ed2065c018817906e605d4203809d03a6073c08c419780f604c400a8041020601940108743005e36bc0f281c5032e21d40c6827e832f501c280402f802a01ec01080410c4600bc12b824d0ca500be09880410206008403280d90ffe06c40ef834b005d06361a580d90d89) (ReplayFast.packedGroup 6 0x54010867f00820364a09801b257643744618465023653cc0cd401780220f4400a8405002e0064010867f00824374867811b04fe09ac05692bb08ca2d6a00cc0070086213200bc18b03de070486e81bb001637140104011806a00440728027003e071c00a8019014e00a400b803d0039005e013801f038e00ac00b401f803e005400c80270022039405383cb006a00a401ed1cf018a061c01dc15f01ed00d600880e5002a009c05388db018a014a00fc0150022039400f83cb0056031446d402b8022039401380a7005203148e7401f803a0f2c00bc027002203940538053005201dc013801101ca029c00a80290032001c8e780eb030e090c28b810300cd00460088015002e041401380150056077a00bc01f0022006401380170372070c06b8035003a00ec020941302be008201dce890f46050a01ac535098244d49e591510baa050c0208e7f22b1005e01380df003a005c01a8040802f00f42ea802701be007405385cf07ee005c00f872b0c6601242609023226a16ac297823d043a05d401d88cd1bd211f49ce4049804e00640538049017a0fdc06f80650476077403d9071017e05d433c891d2812076201ec14f004e037c00e8035803e1aec31480db00d9007e0088027000e00540e68501040606f429a80df003a408c1bc85d51e7e053a008c035003206a400380110bee00a400f8087007a02240b781e100fa04aa044c34b03b2000c86d80750a6a22ec8749115004206ac13586490f9100f62fb803d0489021e00c8007039a038c0d08166807b145c1a581d8803f00d42fb80190352001c043801f0a2e00f4122401f8352006401a85f7010e007c04988bb035a43a2043c0070219007e0d48035003200a400f81e1007b4e3c0ec401f802a06a400384e7096e130400e8157104622ec01087c7003d00a600380150a0203740ef4011806a005400c803d022606c40ef81f90a6a00540038501069606a40148c430baa0ad42d39023096e007416491df0042010400892bb09ba4032040c5a709ce175405c403d806a005400c8007007a058c0e581ef031608b40fd88db22b20d2c85e84110a6a048408e840f085e098c0d5820f238616b201ec08700320de4013839902360204a5381690e0a21cc01e4087802a006401a83790352001c0d18407073203ac0c391590485020608d85cd26be2044010407b8e56069443980d48003009400a86350d5e0294000403d8b9a529c3828fce806b052c013c019000e00540aa815d035e056401a8027010e00f4096807501ed00f60c1803c80eb03440d09302807b00540d7801902ba001c013815502b2021c01a81f326be0084179803d0039009e0ae801902b200540a6800702aa01d4096807b0b9a2a442c88021004e21d43ac8041069608ac0f9407b806a006411e8075002a06bc04e8153025a001c0aa8195035e05640a3815d23024cfc8a78e1706fe0df4237846704c2009c0cc821f253201043ce801d20463a3c8a8407580320564003815500b207cc8ac84070872068a034cf1f008101661e58098806b057400c8159006a030c00a81af000e03940aa80870a2e0de48e7839702360984013815f003a0164020872b24963cec3a2846509d6020c0ed820927fa36f202cc6bb27ae0bac36e4035802a06bc00c815d000e03940aa8159010e04b475d8465239e046c03c809c805b02dc026813500e100ae05380e5002a07e429a80070a02037c00e90230baa03b200cc019005605740168007003a00d404381550a2e016402093d70d76372415a86dd01b20d0c0108281297a21f41894059800e00740f98035010e05543958edf003a3e3401086250a2e00f402c84eb0ca6020c130907d11290166232846d00ea054a01ec4c1200e07f201ac00702aa0394260915100821cac3a689a703f900b60bb8019003a00ac0ae800702aa021c28b802d0e560fec0a689752076167410481fd1c421d3445d80ee805b01046e480d900b20082015c39f010200b400e811b00f600540158007006a00f4064808903f6035c00185170b2a42f4109813f04c210bc26093e506863874232808300d215aa064c595027e13040b3408980f600d401e8089018a130429a9007203a06ac0e040c582360322044c07b002a00ac01a803d0236022411681ef038210a4217812128ce103c208834d018a03262ca813e818b4fbc89a862f0c62177c1ac40898a2e502c45d8118807b046c03d83f501ca126426086b70042374c15a85cd0b26529c748870d14cd00d600a802b07ea001c0ee8725007a126401a86b7004100f603d81d9217a09840ee81c3039207340e5859502120314010402d80f60054015801d007a039403b8053011212dc8e7807b002a00ac00380eb005a204c8a88095217a1194236804104c23cec010408980f60394029801500560094003808101d600b41218517012e42f413080c900e2022408740c980560de403d80950a5e3cfc06b813300825034828814108ca25c2044c3f50e8603243a8834307ca0c52040c015239e00aa029c007002a014c0b1403d80f60054015801d007a01de08091ce807b13040b6401985d2001c00a86b10032022401583f51386020403b85f7008e00f203bc6b100921244a1b802100ee036407e40778d62012400a802b1386001c0de81e700ee0232040c6b10092005401584910082001c1c382610102))) (q (q (ReplayFast.packedGroup 6 0x1e7449c919303da23a200fc017003600441bd8015219e09840f1918103b24a640108191007e1ac499d4017803e000400485170022006c1bd85f70732046c00b8027002643a444e94cf117605d409982090051009e00b80110002006c867826106f60e6400f80090a2e0094013801d075e008452481270e861d143588edf04ea095200bc0110002005c00d4027a7ca1304232846d22a2042c010401f8022006c000801f002f08048678261000650342c18016803f0044000801f004e24c404a4027803e004400d837b0002002401580271e6e0ad40178213042a083411a8399219e01bc2139159024a047c4748261048e0d0c12a879d0f424264189821f21ea0bec04182c709863872017c429004f007c00080090a2e006c00885f7004e502c96a81328057004400d8001003e002428b85f721a6009ca0580910265009e20380010bee009410980970ea9007e00080090a2e006c0088025004e17544f88dbd041200ac00f80568057002400880010bee009c2ea8dbd041227c400d80250246007c014c031004a002419b8a850335009e01880010012004400d837b004a0e6408d802702ea045425b8e1d010607441048edf0851009e008801b004700940a4401f82ea052200dc015000217dc0ef81b1034e006c065853103f1006e00d80150142000200dc015003e09440108001005206c40ef8009096e006c260801d0096031a00fc011000217dc00a80290362001c02781df0012204c25b801b27ca00740258113000a03a200dc0010bee005401480310362077c03580cb0a5e01c200cc01f03c1002600085f7002a004400381cd0a020dec1cb8261001202341018a8f262e005e828802108ca02ac79d801d020e0102004c009002a001c280800b80220dec0628398801300042fb8015000e1404008837b0732046c0e6820302ce533c26081bd003a00c4071803f04ba160454780a32125000600380010406001c0008011002a140486e80070002058c00480fb039900260008007002a058c0728535002214040de817b21ba046c07594a70e0a4c2a000c009001605dc0058009002e0044000801d0396006c02081fb02ca1aec3148023073600542248018804746e405b401b80123e3400bc009001605dc1fd822300360c2400b91f701e203bc2ce80d48037000400e8009001600840bb805b0395005e000801d0012002c00a8019004205dc312802680170024000801d0022002c00b80210036008c001801d002e008407285350022006c01180e51e7a408c01f81430baa0184070402381ca130400a908b0d76008c0b68041080e17348fb85d5226a16ac0fc817b007e09d406b401b83b2006c0188011002a077c3d5801b81ca00444c681c2802f0394008801514fe005c0ef81c321ba05ec08d8101294e077438293fd20e1005e00e80af04e5002e00a801100120ba4000801d00a2072c116822321ba433c0228261002e006c00a80510022433c86e81ef03960024000801d0c4a193401580c5001601743d5402b898231c49f2401b802a014400890cf21ba011408d80090002007400d862523de119402f81fb27de01e200dc261044608b40e582e9002f008435b924b00824f5c8a882c3097e0a3413880f901e90026000801d00220f4400a8009003601440e581ef0316005c1a582bf0042090462182610382007e15f93d703e23fc4020401b80220f4400e80e50036007c0f090dd005604ac29a8f3d087206e2015c11b01ca130411e8255203a08c40ba81d10106020200fc01b01ca007400882bf1d9e51642038023203e1a6c0e481d9098a102c4c592671fba1d9a00dc0150362039400e81df098200441e8825b02261a6c8ac84070045002601580410012023c8fb40098002002400d8011002a007c1e8843b002a014408d800b016e2042015c001003600740088de30315007e000801b0316007c0e54027a7de07ea011c6bb00d1007e00e84c100220afc6f191b100821bcc4a5401b8022005400e80e5003e0afc00d81df004607d4082402380220f4402c401f818202d2004c01107a20054000801d000e008400b80e5018205ac0d2872b025e134c00484c1003e4374089401f857e0f2c7d2401780a2471c0c54005800e005403f81b08003007c00a800500a2005c0f7801100021ac486e811b004600842f3804101b200bc95d804d016e4e82011c015000a014400b801121ba046c00f82230002001c31a80a901e6008c04d803280470014008801500a2437400f80c50015007e0088015000a01441bd80170002001c00f804103f61c8429a909d004202a40df803f0f89007e00881ef0d62179a002c017000206cc0008005002a003c020800101ca005c008837b003e00fc0bd90f7004224e40728ea50005007e35882e9000e008c24c80468033027c02840178162000600880170032006c0c580ff002e006400d86af003e009c6e2818b03960704045800b0001009e1fe80ce803f005c00c801b03f6005c00c801b002214d40df81830381006e0cf8010803300441e88015000e0144072801902d63c7c203915302f6016408240198182039400a8011087a04140398818802f005400b805100220f4400a8007036201fc0108019003e101200bc0170076062a00bc01b002d007e357863501ca236435182290692034c2f68e5d23cd006e018801b075e004200dc01107a2) (ReplayFast.packedGroup 5 0x5c2ea8605002602540d58022802f005c002800300260254000800b002217dc004800d06f600943a884070e4a454c86e81ab030a36f200bc0050006004c04a8001001600442fb8009001a00944f8940b0baa1d4420388648027000400585f7000a0024001800d0a2e00942c18531241a025c3a6400d83c604e408090788017000c003800500220054280825321b9000e001800502f900260088015000a0094001801303f24b5407380d6800b000400883d1000e005400281f903ba080c00480d70016024c0958e1d096e00340108fe3282607a415a804123be0072006c07501a200b2005c00307f6001400480d7002200540fc821d0b3a40ec71084070176434a004c001000a077400a81f9000e080c28b800307fa174474c8009022e00748e7811b10fe1754030400980060ff40088005002a07e40038203025642f49af826100424a640f8801c800b000c00283fd0ba23a64117813b095a002403c8529219a1332004c005000600042e8813b07fa08bca1c40058016002429a80010bae00140088003000e48042d381bd038606e426089f11b7a00742c08209079637140b9802102362592005c0090a6a00042eb8011000a0dec00185f72402169c0e184c1003a00dc02a8041213a0ebc01040098016001600a8001000e14040ef8105000a02dc026800f018a01cc0db8e1d02ea12dc0884005802a00042fb801107a200e2001c0010032004400480050036005c2a5801f0436000c03780270416502c4f88bef042a08342ec80d7001a0be2013c06f04361fec3fe800d01ae4dcc83580b325ae0d3420685d91279003684790a121ba433c022859506f6152c0d489eb278a04a42978021001a060480e8a49058e3b3a00fc0010032002400d8517002e22ec874820902ea007c09d8026803f000400c80110036175c89a801d299e0ebc010801f0285009e9d5887d03a1007e00080090032145c00a801107a2006c45d821521d205fc0c09007097a12e4a678235010a433c037804504ce0d62002c01b0002002400c8517002e005400881b103f2175c3028213020a04ec9e28021000a100c43f401b8002006400b800900220f4405b804d003612dc0ad81110baa03c4250401b802e000400c8009009a02dc9cf88128033006400b801b04c2159a00dc011002a433c0ef4019804200440008017002a077c0ec81dd12621c940e1935f2712078429780a3239a007200bc0010bee005c00c81e3027241440ee401988ca007c00e80110036005c867826106f60e640808009004e0084a5e8018804f005c0f180010bee006c008837b0732007c00e90cf023e04940ec81c9000e191c133846b043e)) (q (ReplayFast.packedGroup 1 0x17dc002800b002a000c00483d1000e077c0d38faf001e04142988557281a061c01080d100c5003600890dd000217dc002800b00220024001800d0a2e) (ReplayFast.packedGroup 0 0x60f3c00040039d02000600680110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42160 : (runProg 6 (evenMask 217) (s42160,get4 s42160 0) p42160).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3906 := (m.poolC true [21] [2, 4] 0 1 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 59] [2] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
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
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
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
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 36, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h27 h28 h30 h46 h54 h58 h61 h64 h76 h84 h91 h100 h102 h107 h116 h119 h127 h128
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u68 := (R u100 (R u84 (R u76 Z187 76) 84) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u63 := (R u127 Z3211 127)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u161 := (R Z3621 u205 205)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s42160 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3750,(R Z7845 u119 119),(R u1 Z4 1)⟩,⟨(R u71 Z748 71),Z4714,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u126 Z1545 126),(R Z5753 u107 107),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R Z6842 u28 28) u68 68),(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4240,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z903 84),Z5052,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u100 Z1753 100),Z5850,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2667,(R Z6972 u28 28),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z398 1),(R Z4435 u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1107,Z5346,Z1107,Z1107⟩,⟨(R u7 Z1997 7),(R Z6286 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2953 121),Z7259,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z618,(R Z4596 u107 107),Z618,Z618⟩,⟨(R u57 (R u27 Z1248 27) 57),Z5564,(R u57 (R u27 Z1248 27) 57),(R u57 (R u27 Z1248 27) 57)⟩,⟨Z2242,(R Z6626 u119 119),Z2242,Z2242⟩,⟨Z3384,(R Z7591 u28 28),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3906,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z785 76),Z4939,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1600 u91 91),Z5774,(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2507,Z6885,Z2507,Z2507⟩⟩,⟨⟨(R Z296 u102 102),(R Z4280 u107 107),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u84 Z997 84),Z5240,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1817 u107 107),(R Z5982 u68 68),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2764,(R (R Z6999 u28 28) u116 116),Z2764,Z2764⟩⟩,⟨⟨Z457,Z4459,Z457,Z457⟩,⟨(R u7 Z1132 7),Z5377,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2062 100),Z6378,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u57 Z3032 57),Z7344,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z647,Z4624,Z647,Z647⟩,⟨Z1319,Z5609,Z1319,Z1319⟩,⟨Z2295,(R (R Z6710 u116 116) u119 119),Z2295,Z2295⟩,⟨Z3447,(R Z7641 u116 116),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4100,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z808,Z4986,Z808,Z808⟩,⟨(R Z1658 u128 128),(R Z5797 u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2550 121),Z6902,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z322 71),Z4305,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1038,Z5274,Z1038,Z1038⟩,⟨Z1879,Z6058,Z1879,Z1879⟩,⟨Z2831,Z7076,Z2831,Z2831⟩⟩,⟨⟨(R u76 Z482 76),(R Z4544 u102 102),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1177 u119 119),Z5395,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 Z2117 121),(R Z6454 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u126 Z3206 126),Z7428,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z683,Z4654,Z683,Z683⟩,⟨(R u84 Z1431 84),Z5636,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2345 u125 125),(R Z6755 u68 68),(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3519,Z7699,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4210 u102 102),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z864,(R Z5026 u107 107),Z864,Z864⟩,⟨(R u65 Z1703 65),Z5823,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2612 u116 116),(R Z6931 u119 119),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z4403,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1072,Z5294,Z1072,Z1072⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨Z2920,(R Z7178 u28 28),Z2920,Z2920⟩⟩,⟨⟨(R u76 Z582 76),Z4568,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u84 Z1219 84),(R Z5512 u107 107),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2180,(R Z6538 u28 28),Z2180,Z2180⟩,⟨Z3322,Z7503,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z710 7),Z4684,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1484,(R (R Z5719 u102 102) u107 107),Z1484,Z1484⟩,⟨(R Z2425 u63 63),(R Z6806 u68 68),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3642,(R (R Z7753 u28 28) u119 119),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3799,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z758,Z4723,Z758,Z758⟩,⟨(R u27 Z1554 27),(R Z5757 u107 107),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2482,(R (R (R Z6847 u28 28) u68 68) u119 119),Z2482,Z2482⟩⟩,⟨⟨Z266,Z4248,Z266,Z266⟩,⟨Z907,Z5201,Z907,Z907⟩,⟨Z1765,Z5858,Z1765,Z1765⟩,⟨(R (R Z2689 u20 20) u36 36),Z6976,(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z418 65),Z4443,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1114,(R Z5363 u102 102),Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6314,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2961 121),(R Z7297 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z625,(R Z4602 u107 107),Z625,Z625⟩,⟨(R u121 Z1270 121),Z5570,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2254,(R Z6646 u116 116),Z2254,Z2254⟩,⟨Z3390,Z7598,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3967,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z791 76),Z4945,(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z5779,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2518 57),Z6889,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z304 7),Z4288,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 (R Z1017 u68 68) 84),(R Z5258 u102 102),(R u84 (R Z1017 u68 68) 84),(R u84 (R Z1017 u68 68) 84)⟩,⟨(R u100 Z1855 100),(R Z5998 u68 68),(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R Z2770 u125 125),Z7016,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z462 u12 12),Z4464,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u7 Z1141 7),(R Z5382 u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2075 100),(R Z6394 u116 116),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u121 Z3046 121),(R Z7357 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,Z4632,Z652,Z652⟩,⟨Z1337,Z5614,Z1337,Z1337⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z6717 u68 68),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,⟨Z3472,(R (R Z7650 u28 28) u116 116),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4112,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z821 1),(R Z5008 u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u1 Z1668 1),(R Z5802 u107 107),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2563,Z6911,Z2563,Z2563⟩⟩,⟨⟨(R u71 Z327 71),Z4370,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1047,(R Z5279 u107 107),Z1047,Z1047⟩,⟨Z1897,Z6078,Z1897,Z1897⟩,⟨(R Z2849 u63 63),Z7101,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z486,(R Z4548 u102 102),Z486,Z486⟩,⟨Z1196,Z5400,Z1196,Z1196⟩,⟨(R Z2131 u107 107),Z6478,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7447 u28 28),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨Z692,Z4660,Z692,Z692⟩,⟨(R u76 Z1436 76),Z5641,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u126 Z2380 126),(R Z6770 u68 68),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3545,(R Z7721 u116 116),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z4215,(R (R Z163 u12 12) u36 36),(R (R Z163 u12 12) u36 36)⟩,⟨Z881,Z5037,Z881,Z881⟩,⟨Z1718,Z5830,Z1718,Z1718⟩,⟨Z2620,Z6938,Z2620,Z2620⟩⟩,⟨⟨(R u7 Z344 7),Z4412,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1076,Z5301,Z1076,Z1076⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),Z6198,(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2929 u116 116) u119 119) u128 128),Z7209,(R (R (R Z2929 u116 116) u119 119) u128 128),(R (R (R Z2929 u116 116) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z591 76),Z4575,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1223,(R Z5542 u107 107),Z1223,Z1223⟩,⟨Z2187,(R Z6554 u28 28),Z2187,Z2187⟩,⟨Z3327,Z7516,Z3327,Z3327⟩⟩,⟨⟨(R u7 Z719 7),Z4688,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1496 u125 125),(R Z5730 u102 102),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u127 Z2430 127),(R (R Z6817 u68 68) u119 119),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3649,(R Z7763 u28 28),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3822,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z773,Z4927,Z773,Z773⟩,⟨(R u27 Z1559 27),Z5762,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2489,(R Z6857 u68 68),Z2489,Z2489⟩⟩,⟨⟨Z270,Z4264,Z270,Z270⟩,⟨Z917,Z5205,Z917,Z917⟩,⟨Z1782,Z5866,Z1782,Z1782⟩,⟨Z2719,(R Z6980 u116 116),Z2719,Z2719⟩⟩,⟨⟨(R u65 Z427 65),Z4448,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1121,(R Z5368 u102 102),Z1121,Z1121⟩,⟨Z2030,Z6338,Z2030,Z2030⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7303,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z631,(R Z4610 u107 107),Z631,Z631⟩,⟨(R Z1282 u91 91),Z5578,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u100 Z2279 100),(R Z6670 u119 119),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3417,Z7618,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4071,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u76 Z797 76),Z4949,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1635,Z5784,Z1635,Z1635⟩,⟨(R u57 Z2525 57),Z6893,(R u57 Z2525 57),(R u57 Z2525 57)⟩⟩,⟨⟨(R u7 Z309 7),Z4295,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 (R Z1021 u68 68) 84) u116 116),(R Z5263 u102 102),(R (R u84 (R Z1021 u68 68) 84) u116 116),(R (R u84 (R Z1021 u68 68) 84) u116 116)⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u116 116),(R Z6014 u68 68),(R (R u100 (R Z1868 u68 68) 100) u116 116),(R (R u100 (R Z1868 u68 68) 100) u116 116)⟩,⟨(R u126 Z2807 126),Z7038,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u76 Z470 76),(R Z4528 u102 102),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u7 Z1148 7),(R Z5386 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2086 57),Z6418,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),Z7383,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨Z663,Z4641,Z663,Z663⟩,⟨(R u27 Z1353 27),(R Z5620 u107 107),(R u27 Z1353 27),(R u27 Z1353 27)⟩,⟨Z2323,(R (R Z6721 u28 28) u68 68),Z2323,Z2323⟩,⟨Z3495,Z7667,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),Z5014,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1680 u161 161),(R Z5808 u107 107),(R Z1680 u161 161),(R Z1680 u161 161)⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),Z6919,(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z331 71),Z4384,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1054,(R Z5283 u107 107),Z1054,Z1054⟩,⟨Z1914,Z6114,Z1914,Z1914⟩,⟨Z2884,(R Z7133 u28 28),Z2884,Z2884⟩⟩,⟨⟨(R u27 Z512 27),Z4560,(R u27 Z512 27),(R u27 Z512 27)⟩,⟨(R Z1205 u20 20),Z5405,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2145,Z6502,Z2145,Z2145⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z7468,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩,⟨⟨Z699,Z4666,Z699,Z699⟩,⟨Z1447,Z5650,Z1447,Z1447⟩,⟨(R u126 Z2393 126),(R (R Z6783 u28 28) u68 68),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3550,(R Z7734 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨Z194,Z4224,Z194,Z194⟩,⟨(R Z887 u20 20),Z5042,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1731,Z5839,Z1731,Z1731⟩,⟨Z2655,Z6942,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z368 71),Z4416,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1088,(R Z5331 u107 107),Z1088,Z1088⟩,⟨(R u7 Z1984 7),Z6218,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2941 57),Z7232,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 (R Z597 u68 68) 76),Z4580,(R u76 (R Z597 u68 68) 76),(R u76 (R Z597 u68 68) 76)⟩,⟨(R u84 Z1227 84),Z5549,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2194,Z6570,Z2194,Z2194⟩,⟨Z3355,Z7533,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z725 7),Z4700,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u126 Z1530 126),(R Z5736 u102 102),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u127 Z2441 127),(R Z6822 u68 68),(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3666,Z7778,Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3854,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z780 u12 12),Z4933,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u127 Z1588 127),Z5769,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R Z2503 u128 128),(R Z6870 u68 68),(R Z2503 u128 128),(R Z2503 u128 128)⟩⟩,⟨⟨Z287,Z4275,Z287,Z287⟩,⟨(R u84 Z944 84),Z5232,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1791,(R Z5962 u68 68),Z1791,Z1791⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z6992 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z436,Z4454,Z436,Z436⟩,⟨Z1126,(R Z5373 u107 107),Z1126,Z1126⟩,⟨Z2046,Z6358,Z2046,Z2046⟩,⟨Z3018,Z7326,Z3018,Z3018⟩⟩,⟨⟨Z638,(R Z4614 u107 107),Z638,Z638⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z5598 u102 102),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u100 Z2285 100),Z6690,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨Z3441,(R Z7622 u119 119),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4086 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u76 Z801 76),(R Z4982 u107 107),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1649,(R Z5791 u107 107),Z1649,Z1649⟩,⟨(R u121 Z2542 121),Z6897,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z318 71),Z4300,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1027,Z5270,Z1027,Z1027⟩,⟨Z1873,Z6030,Z1873,Z1873⟩,⟨(R Z2821 u102 102),Z7064,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u76 Z478 76),(R Z4536 u102 102),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u71 Z1163 71),Z5391,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),Z6438,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3119 u116 116) u128 128),(R Z7387 u119 119),(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),Z4649,(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨(R u27 Z1361 27),Z5630,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨Z2334,(R (R Z6730 u68 68) u119 119),Z2334,Z2334⟩,⟨Z3503,(R Z7676 u116 116),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4200,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),Z5019,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u65 Z1695 65),(R Z5814 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2607 u116 116),Z6924,(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z335 7),Z4392,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1062,Z5289,Z1062,Z1062⟩,⟨(R Z1922 u102 102),Z6142,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R (R (R Z2899 u54 54) u64 64) u184 184),Z7158,(R (R (R Z2899 u54 54) u64 64) u184 184),(R (R (R Z2899 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z573 76),Z4564,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1212,Z5410,Z1212,Z1212⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6518,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,⟨Z3318,(R Z7478 u119 119),Z3318,Z3318⟩⟩,⟨⟨Z703,Z4676,Z703,Z703⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),(R Z5712 u102 102),(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨Z2403,(R Z6795 u68 68),Z2403,Z2403⟩,⟨Z3632,(R Z7743 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4231,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z895,Z5047,Z895,Z895⟩,⟨(R u100 Z1740 100),Z5844,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R (R Z2662 u116 116) u119 119),Z6950,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨Z387,Z4430,Z387,Z387⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),(R Z5341 u102 102),(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1992 7),(R Z6254 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R Z7251 u28 28),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z603,Z4584,Z603,Z603⟩,⟨(R u57 (R u27 Z1239 27) 57),(R Z5557 u107 107),(R u57 (R u27 Z1239 27) 57),(R u57 (R u27 Z1239 27) 57)⟩,⟨Z2207,(R Z6594 u116 116),Z2207,Z2207⟩,⟨Z3373,Z7572,Z3373,Z3373⟩⟩,⟨⟨(R u71 Z740 71),Z4704,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u126 Z1539 126),(R Z5744 u102 102),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2459,(R Z6833 u68 68),Z2459,Z2459⟩,⟨Z3696,Z7833,Z3696,Z3696⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3754,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z749 71),Z4715,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1546 126),(R Z5754 u107 107),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R Z6843 u28 28) u68 68),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z247,Z4243,Z247,Z247⟩,⟨(R u84 Z904 84),Z5054,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 Z1754 100),Z5853,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2668,Z6973,Z2668,Z2668⟩⟩,⟨⟨(R u1 Z402 1),(R Z4436 u107 107),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1108,Z5348,Z1108,Z1108⟩,⟨(R u71 Z2007 71),Z6294,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2955 121),Z7278,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z620,(R Z4598 u107 107),Z620,Z620⟩,⟨(R u57 (R u27 Z1250 27) 57),Z5566,(R u57 (R u27 Z1250 27) 57),(R u57 (R u27 Z1250 27) 57)⟩,⟨Z2243,Z6630,Z2243,Z2243⟩,⟨Z3385,(R Z7592 u28 28),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3911,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z787,(R Z4941 u102 102),Z787,Z787⟩,⟨Z1606,Z5775,Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z6886,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R Z297 u102 102),Z4283,(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R u84 Z998 84),Z5241,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u100 Z1845 100),(R Z5986 u68 68),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R (R Z2766 u119 119) u125 125),Z7003,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨Z459,Z4460,Z459,Z459⟩,⟨(R u7 Z1135 7),Z5378,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2064,Z6382,Z2064,Z2064⟩,⟨(R u57 (R u27 Z3033 27) 57),Z7347,(R u57 (R u27 Z3033 27) 57),(R u57 (R u27 Z3033 27) 57)⟩⟩,⟨⟨Z649,Z4627,Z649,Z649⟩,⟨Z1322,Z5610,Z1322,Z1322⟩,⟨Z2310,(R Z6713 u68 68),Z2310,Z2310⟩,⟨Z3469,(R Z7643 u28 28),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4103,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,Z4989,Z811,Z811⟩,⟨Z1659,(R Z5798 u107 107),Z1659,Z1659⟩,⟨(R u121 Z2551 121),Z6905,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z324 71),Z4306,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1041,Z5275,Z1041,Z1041⟩,⟨Z1883,(R Z6062 u28 28),Z1883,Z1883⟩,⟨Z2832,Z7078,Z2832,Z2832⟩⟩,⟨⟨Z483,(R Z4545 u102 102),Z483,Z483⟩,⟨Z1182,Z5397,Z1182,Z1182⟩,⟨(R u121 Z2119 121),Z6466,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u126 Z3207 126),Z7429,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z689,Z4655,Z689,Z689⟩,⟨(R u76 Z1432 76),Z5638,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2346 u125 125),(R Z6758 u68 68),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3521,Z7706,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4211 u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z869,(R Z5027 u107 107),Z869,Z869⟩,⟨(R u65 Z1704 65),Z5825,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2613,Z6934,Z2613,Z2613⟩⟩,⟨⟨(R u7 Z341 7),Z4404,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1073,Z5295,Z1073,Z1073⟩,⟨Z1937,Z6182,Z1937,Z1937⟩,⟨(R (R (R Z2925 u116 116) u119 119) u128 128),Z7182,(R (R (R Z2925 u116 116) u119 119) u128 128),(R (R (R Z2925 u116 116) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z584 76),Z4570,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u84 Z1220 84),Z5515,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨Z2183,(R Z6542 u28 28),Z2183,Z2183⟩,⟨Z3323,Z7506,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z713 7),Z4685,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1485,(R (R Z5720 u102 102) u107 107),Z1485,Z1485⟩,⟨(R Z2426 u63 63),(R (R Z6808 u28 28) u68 68),(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3644,(R Z7754 u28 28),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3800,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z761,Z4724,Z761,Z761⟩,⟨Z1555,(R Z5758 u107 107),Z1555,Z1555⟩,⟨Z2484,(R Z6849 u68 68),Z2484,Z2484⟩⟩,⟨⟨Z267,Z4259,Z267,Z267⟩,⟨Z908,Z5202,Z908,Z908⟩,⟨Z1776,Z5860,Z1776,Z1776⟩,⟨(R (R Z2690 u20 20) u36 36),Z6977,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z421 65),Z4444,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1116,(R (R Z5364 u102 102) u107 107),Z1116,Z1116⟩,⟨(R u71 Z2018 71),Z6318,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2962 121),Z7299,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z626,(R Z4603 u107 107),Z626,Z626⟩,⟨(R u121 Z1271 121),Z5572,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6650 u119 119),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3412,Z7599,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4056,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z794,Z4946,Z794,Z794⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z5780,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2521 57),Z6890,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z305 7),Z4290,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5259 u102 102) u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R (R u100 Z1865 100) u116 116),(R Z6002 u68 68),(R (R u100 Z1865 100) u116 116),(R (R u100 Z1865 100) u116 116)⟩,⟨(R (R Z2771 u119 119) u125 125),Z7023,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4516 u102 102),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨(R u7 Z1143 7),(R Z5383 u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2076,(R Z6398 u119 119),Z2076,Z2076⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7358 u28 28),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z653,Z4635,Z653,Z653⟩,⟨Z1338,Z5615,Z1338,Z1338⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z6718 u68 68),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,⟨Z3473,Z7653,Z3473,Z3473⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4113,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z823 1),(R Z5009 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u1 Z1672 1),(R Z5803 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2564,(R Z6915 u116 116),Z2564,Z2564⟩⟩,⟨⟨(R u71 Z328 71),Z4371,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1049,(R Z5280 u107 107),Z1049,Z1049⟩,⟨Z1908,Z6086,Z1908,Z1908⟩,⟨(R Z2850 u63 63),Z7112,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z491,(R Z4554 u107 107),Z491,Z491⟩,⟨Z1197,Z5401,Z1197,Z1197⟩,⟨Z2136,(R Z6486 u116 116),Z2136,Z2136⟩,⟨(R u127 Z3256 127),(R Z7448 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z693,Z4663,Z693,Z693⟩,⟨(R u84 (R u76 Z1437 76) 84),Z5644,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u126 Z2384 126),(R Z6772 u68 68),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3546,(R Z7722 u119 119),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4216,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z882,Z5038,Z882,Z882⟩,⟨Z1720,Z5833,Z1720,Z1720⟩,⟨Z2623,Z6939,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z362 71),Z4413,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1077,Z5305,Z1077,Z1077⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6202,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2930 u116 116) u128 128),(R Z7217 u28 28),(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u76 (R Z593 u68 68) 76),Z4576,(R u76 (R Z593 u68 68) 76),(R u76 (R Z593 u68 68) 76)⟩,⟨Z1224,Z5544,Z1224,Z1224⟩,⟨Z2188,(R Z6558 u28 28),Z2188,Z2188⟩,⟨Z3351,(R Z7520 u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z720 7),Z4695,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1497 u125 125),(R Z5732 u102 102),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨Z2431,(R Z6818 u68 68),Z2431,Z2431⟩,⟨Z3651,(R (R (R Z7768 u28 28) u116 116) u119 119),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3823,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z774,Z4930,Z774,Z774⟩,⟨(R u27 Z1565 27),Z5765,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2495,(R Z6863 u68 68),Z2495,Z2495⟩⟩,⟨⟨Z271,(R Z4271 u102 102),Z271,Z271⟩,⟨(R u27 Z932 27),Z5206,(R u27 Z932 27),(R u27 Z932 27)⟩,⟨(R Z1787 u36 36),Z5869,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2735,Z6983,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z428 65),Z4450,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1123,(R Z5369 u102 102),Z1123,Z1123⟩,⟨Z2032,(R Z6342 u116 116),Z2032,Z2032⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7310 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z632,(R Z4611 u107 107),Z632,Z632⟩,⟨Z1288,Z5579,Z1288,Z1288⟩,⟨(R u76 Z2281 76),Z6674,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3422,Z7619,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4072,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z798,Z4950,Z798,Z798⟩,⟨Z1637,Z5786,Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z6894,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z310 7),Z4296,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R u84 (R Z1022 u68 68) 84) u116 116),(R Z5265 u102 102),(R (R u84 (R Z1022 u68 68) 84) u116 116),(R (R u84 (R Z1022 u68 68) 84) u116 116)⟩,⟨(R (R u100 (R Z1869 u68 68) 100) u116 116),(R Z6018 u68 68),(R (R u100 (R Z1869 u68 68) 100) u116 116),(R (R u100 (R Z1869 u68 68) 100) u116 116)⟩,⟨(R u126 Z2809 126),Z7047,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z472,(R Z4531 u102 102),Z472,Z472⟩,⟨(R u7 Z1149 7),(R Z5387 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2089 57),Z6422,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),Z7384,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),Z4642,(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R u27 Z1355 27),(R Z5621 u107 107),(R u27 Z1355 27),(R u27 Z1355 27)⟩,⟨Z2325,(R Z6722 u68 68),Z2325,Z2325⟩,⟨Z3498,Z7673,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4191,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z847 65),Z5015,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1689 65),(R Z5809 u107 107),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z6920,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4386 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1056,Z5285,Z1056,Z1056⟩,⟨(R Z1919 u102 102),Z6122,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2885,Z7139,Z2885,Z2885⟩⟩,⟨⟨(R Z515 u12 12),Z4561,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1207 u20 20),Z5406,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2151,Z6506,Z2151,Z2151⟩,⟨(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),Z7470,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z700,Z4667,Z700,Z700⟩,⟨Z1461,(R (R Z5708 u102 102) u107 107),Z1461,Z1461⟩,⟨(R Z2396 u102 102),(R Z6787 u68 68),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨Z3551,(R Z7735 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4225,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z891 84),Z5043,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1734 u36 36),Z5840,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2659,(R Z6944 u116 116),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z369 71),(R Z4426 u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5333,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1986 7),Z6222,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z2945 57),Z7242,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 (R Z598 u68 68) 76),Z4581,(R u76 (R Z598 u68 68) 76),(R u76 (R Z598 u68 68) 76)⟩,⟨Z1228,(R Z5552 u107 107),Z1228,Z1228⟩,⟨Z2195,Z6574,Z2195,Z2195⟩,⟨Z3357,Z7540,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z733 71),Z4701,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u126 Z1533 126),(R Z5738 u102 102),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u127 Z2443 127),(R Z6823 u68 68),(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3670,Z7782,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z782,Z4934,Z782,Z782⟩,⟨(R u127 Z1589 127),Z5770,(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R Z2504 u128 128),(R Z6871 u68 68),(R Z2504 u128 128),(R Z2504 u128 128)⟩⟩,⟨⟨Z290,Z4276,Z290,Z290⟩,⟨(R u84 Z947 84),Z5233,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u100 Z1792 100),(R Z5970 u68 68),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z6993 u28 28),(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z440,Z4455,Z440,Z440⟩,⟨Z1127,Z5374,Z1127,Z1127⟩,⟨(R Z2053 u36 36),Z6366,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u57 Z3020 57),Z7336,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z641,(R Z4615 u107 107),Z641,Z641⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z5604 u102 102),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R u100 (R u76 Z2286 76) 100),(R Z6694 u116 116),(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,⟨Z3443,Z7634,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4088 u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u76 Z802 76),Z4983,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R Z1654 u128 128),(R Z5793 u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2544 121),Z6898,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z319 71),Z4302,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1028,Z5271,Z1028,Z1028⟩,⟨Z1874,Z6038,Z1874,Z1874⟩,⟨Z2826,(R Z7067 u119 119),Z2826,Z2826⟩⟩,⟨⟨(R u76 Z479 76),(R Z4539 u102 102),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u71 Z1167 71),Z5392,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2100 57),(R Z6442 u116 116),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R Z3120 u128 128),Z7405,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z679,Z4650,Z679,Z679⟩,⟨(R (R (R u27 Z1363 27) u28 28) u155 155),Z5632,(R (R (R u27 Z1363 27) u28 28) u155 155),(R (R (R u27 Z1363 27) u28 28) u155 155)⟩,⟨Z2336,(R Z6742 u68 68),Z2336,Z2336⟩,⟨Z3505,(R Z7677 u119 119),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4202,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),(R Z5022 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u65 Z1698 65),Z5817,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2608 u116 116),Z6925,(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z336 7),Z4396,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1064,Z5290,Z1064,Z1064⟩,⟨Z1923,Z6146,Z1923,Z1923⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7160,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z575 76),Z4565,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u84 Z1213 84),Z5412,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6522,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,⟨Z3319,(R Z7482 u119 119),Z3319,Z3319⟩⟩,⟨⟨Z704,Z4679,Z704,Z704⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),(R Z5714 u102 102),(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨Z2406,(R Z6799 u68 68),Z2406,Z2406⟩,⟨Z3633,(R Z7749 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4232,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z897,Z5048,Z897,Z897⟩,⟨(R u100 Z1741 100),Z5845,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2663 u116 116),Z6953,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z4431,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1103,Z5342,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6262,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2949 121),(R Z7252 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z609,(R Z4592 u107 107),Z609,Z609⟩,⟨(R u57 Z1242 57),Z5560,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2210 u171 171),Z6602,(R Z2210 u171 171),(R Z2210 u171 171)⟩,⟨Z3375,Z7582,Z3375,Z3375⟩⟩,⟨⟨(R u71 Z742 71),Z4711,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u126 Z1541 126),(R Z5745 u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2461,(R (R Z6838 u68 68) u119 119),Z2461,Z2461⟩,⟨Z3726,(R Z7835 u116 116),Z3726,Z3726⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3756,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z751 71),Z4716,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1547,(R Z5755 u107 107),Z1547,Z1547⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R Z6844 u28 28) u68 68),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z263,Z4244,Z263,Z263⟩,⟨(R u84 Z905 84),Z5198,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1758,Z5855,Z1758,Z1758⟩,⟨Z2671,Z6974,Z2671,Z2671⟩⟩,⟨⟨(R u1 Z405 1),Z4439,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1112,Z5349,Z1112,Z1112⟩,⟨(R u71 Z2010 71),Z6306,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z2956 121),(R Z7288 u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z621,(R Z4599 u107 107),Z621,Z621⟩,⟨(R u57 (R u27 Z1251 27) 57),Z5567,(R u57 (R u27 Z1251 27) 57),(R u57 (R u27 Z1251 27) 57)⟩,⟨Z2245,Z6638,Z2245,Z2245⟩,⟨Z3386,(R (R Z7595 u28 28) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3955,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z788,Z4942,Z788,Z788⟩,⟨Z1614,Z5776,Z1614,Z1614⟩,⟨(R u57 Z2512 57),Z6887,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R Z298 u102 102),Z4284,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u84 Z1001 84),Z5243,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u100 Z1846 100),(R (R Z5990 u28 28) u68 68),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R Z2767 u119 119) u125 125),Z7004,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨Z460,Z4462,Z460,Z460⟩,⟨(R u7 Z1137 7),Z5379,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2073 100),Z6386,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 (R u27 Z3034 27) 57),(R Z7353 u28 28),(R u57 (R u27 Z3034 27) 57),(R u57 (R u27 Z3034 27) 57)⟩⟩,⟨⟨Z650,Z4628,Z650,Z650⟩,⟨Z1331,Z5611,Z1331,Z1331⟩,⟨Z2313,(R Z6715 u68 68),Z2313,Z2313⟩,⟨Z3470,(R Z7646 u28 28),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4104,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R Z5006 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1663 1),(R Z5799 u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2556,Z6909,Z2556,Z2556⟩⟩,⟨⟨(R u71 Z325 71),Z4307,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1044,(R Z5277 u107 107),Z1044,Z1044⟩,⟨Z1885,Z6070,Z1885,Z1885⟩,⟨(R Z2847 u63 63),(R Z7081 u119 119),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z484,(R Z4546 u102 102),Z484,Z484⟩,⟨Z1184,Z5398,Z1184,Z1184⟩,⟨(R u121 Z2126 121),Z6470,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3208 126),Z7438,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨Z690,Z4656,Z690,Z690⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5639,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2347 u125 125),(R Z6764 u68 68),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3522,Z7712,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4212 u102 102),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z871,Z5034,Z871,Z871⟩,⟨Z1712,Z5826,Z1712,Z1712⟩,⟨Z2617,Z6935,Z2617,Z2617⟩⟩,⟨⟨(R u7 Z342 7),Z4408,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1074,Z5296,Z1074,Z1074⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6190,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,⟨(R (R (R Z2926 u116 116) u119 119) u128 128),Z7196,(R (R (R Z2926 u116 116) u119 119) u128 128),(R (R (R Z2926 u116 116) u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z585 76),Z4571,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u84 Z1221 84),Z5519,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2185,(R Z6546 u28 28),Z2185,Z2185⟩,⟨Z3325,(R Z7510 u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z714 7),Z4686,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1487,(R (R Z5722 u102 102) u107 107),Z1487,Z1487⟩,⟨(R Z2427 u63 63),(R Z6809 u68 68),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3645,(R (R Z7757 u28 28) u116 116),Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3818,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z768,Z4921,Z768,Z768⟩,⟨Z1556,(R Z5759 u107 107),Z1556,Z1556⟩,⟨Z2485,(R Z6850 u68 68),Z2485,Z2485⟩⟩,⟨⟨Z268,Z4260,Z268,Z268⟩,⟨Z909,Z5203,Z909,Z909⟩,⟨Z1777,Z5863,Z1777,Z1777⟩,⟨(R (R Z2691 u20 20) u36 36),Z6978,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z422 65),Z4446,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1118,(R Z5366 u102 102),Z1118,Z1118⟩,⟨(R u71 Z2021 71),Z6322,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2963 121),Z7301,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z628,(R Z4604 u107 107),Z628,Z628⟩,⟨(R u121 Z1279 121),Z5574,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2266 u12 12) u36 36),Z6658,(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3413,Z7612,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4060,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u76 Z795 76),Z4947,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R (R (R Z1631 u28 28) u64 64) u160 160),Z5781,(R (R (R Z1631 u28 28) u64 64) u160 160),(R (R (R Z1631 u28 28) u64 64) u160 160)⟩,⟨(R u57 Z2522 57),(R Z6891 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u7 Z306 7),Z4291,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 (R Z1019 u68 68) 84) u116 116),(R Z5261 u102 102),(R (R u84 (R Z1019 u68 68) 84) u116 116),(R (R u84 (R Z1019 u68 68) 84) u116 116)⟩,⟨(R u100 (R Z1866 u68 68) 100),(R Z6006 u68 68),(R u100 (R Z1866 u68 68) 100),(R u100 (R Z1866 u68 68) 100)⟩,⟨(R u126 Z2800 126),(R Z7025 u116 116),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4520 u102 102) u107 107),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u7 Z1145 7),(R Z5384 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2080 u102 102),Z6406,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3071,(R (R Z7360 u28 28) u116 116),Z3071,Z3071⟩⟩,⟨⟨Z654,Z4636,Z654,Z654⟩,⟨Z1339,(R Z5618 u107 107),Z1339,Z1339⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z6719 u68 68),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,⟨Z3489,Z7654,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4114,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R Z5010 u102 102),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u1 Z1677 1),(R Z5804 u107 107),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2576,(R Z6916 u119 119),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z329 71),Z4372,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1051,(R Z5281 u107 107),Z1051,Z1051⟩,⟨Z1909,(R Z6094 u116 116),Z1909,Z1909⟩,⟨(R Z2851 u63 63),Z7122,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z493,(R Z4555 u107 107),Z493,Z493⟩,⟨Z1202,Z5403,Z1202,Z1202⟩,⟨Z2138,(R Z6490 u119 119),Z2138,Z2138⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),Z7454,(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z695,Z4664,Z695,Z695⟩,⟨(R u84 Z1438 84),Z5645,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u126 Z2386 126),(R Z6773 u68 68),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3547,Z7723,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),(R Z4220 u107 107),(R (R (R Z165 u12 12) u20 20) u36 36),(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨Z884,Z5039,Z884,Z884⟩,⟨Z1729,Z5835,Z1729,Z1729⟩,⟨Z2629,Z6940,Z2629,Z2629⟩⟩,⟨⟨(R u71 Z363 71),Z4414,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1079,Z5308,Z1079,Z1079⟩,⟨Z1977,Z6206,Z1977,Z1977⟩,⟨(R u57 Z2939 57),Z7221,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 (R Z594 u68 68) 76),Z4578,(R u76 (R Z594 u68 68) 76),(R u76 (R Z594 u68 68) 76)⟩,⟨(R u84 Z1225 84),Z5545,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2190,(R (R Z6562 u28 28) u116 116),Z2190,Z2190⟩,⟨Z3352,(R Z7525 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u7 Z722 7),Z4696,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1498 u125 125),(R Z5733 u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u127 Z2435 127),(R (R Z6819 u28 28) u68 68),(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3663,Z7770,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3824,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z778,Z4931,Z778,Z778⟩,⟨(R Z1577 u63 63),Z5766,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨Z2498,(R (R Z6868 u68 68) u119 119),Z2498,Z2498⟩⟩,⟨⟨Z284,(R Z4272 u102 102),Z284,Z284⟩,⟨(R u27 Z935 27),(R Z5226 u107 107),(R u27 Z935 27),(R u27 Z935 27)⟩,⟨(R Z1788 u36 36),(R Z5954 u68 68),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2738,Z6986,Z2738,Z2738⟩⟩,⟨⟨(R u65 Z430 65),Z4451,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1124,(R Z5370 u102 102),Z1124,Z1124⟩,⟨Z2038,Z6350,Z2038,Z2038⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7314,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z635,(R Z4612 u107 107),Z635,Z635⟩,⟨Z1296,Z5582,Z1296,Z1296⟩,⟨(R u100 (R u76 Z2283 76) 100),(R Z6682 u116 116),(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,⟨Z3425,Z7620,Z3425,Z3425⟩⟩⟩,⟨⟨⟨Z35,(R Z4080 u102 102),Z35,Z35⟩,⟨Z799,Z4976,Z799,Z799⟩,⟨Z1638,(R Z5789 u107 107),Z1638,Z1638⟩,⟨(R u121 Z2538 121),Z6895,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z315 7),Z4298,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1023,(R Z5266 u102 102),Z1023,Z1023⟩,⟨(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R Z6022 u68 68) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116),(R (R u100 (R Z1870 u68 68) 100) u116 116)⟩,⟨(R u126 Z2813 126),Z7056,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z473,(R Z4532 u102 102),Z473,Z473⟩,⟨(R u71 Z1158 71),(R Z5388 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2095 57),Z6426,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),Z7385,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z4643,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R u27 Z1358 27),(R Z5622 u107 107),(R u27 Z1358 27),(R u27 Z1358 27)⟩,⟨Z2330,(R Z6724 u68 68),Z2330,Z2330⟩,⟨Z3500,Z7674,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4192,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z5016,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u65 Z1692 65),(R Z5811 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),Z6921,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4388 u107 107),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1058,Z5286,Z1058,Z1058⟩,⟨(R Z1920 u102 102),Z6126,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2888,Z7146,Z2888,Z2888⟩⟩,⟨⟨(R u76 Z520 76),Z4562,(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u84 Z1209 84),Z5408,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6510,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,⟨(R u127 (R (R Z3263 u119 119) u125 125) 127),Z7474,(R u127 (R (R Z3263 u119 119) u125 125) 127),(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩⟩,⟨⟨Z701,Z4668,Z701,Z701⟩,⟨Z1464,(R Z5710 u102 102),Z1464,Z1464⟩,⟨Z2401,(R Z6793 u68 68),Z2401,Z2401⟩,⟨Z3608,(R Z7738 u28 28),Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4227,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z892 84),Z5044,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1735 u36 36),Z5841,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z6945 u119 119),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4427 u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5336,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1987 7),(R Z6226 u116 116),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2946 57),(R Z7248 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z599,Z4582,Z599,Z599⟩,⟨Z1232,(R Z5553 u107 107),Z1232,Z1232⟩,⟨Z2196,Z6578,Z2196,Z2196⟩,⟨Z3359,Z7546,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z736 71),Z4702,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u126 Z1535 126),(R Z5740 u102 102),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R Z2449 u107 107),(R (R Z6829 u28 28) u68 68),(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3689,(R Z7821 u116 116),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z783 u12 12),Z4935,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u127 Z1594 127),Z5771,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R Z2505 u128 128),(R (R Z6873 u68 68) u119 119),(R Z2505 u128 128),(R Z2505 u128 128)⟩⟩,⟨⟨Z294,(R Z4278 u107 107),Z294,Z294⟩,⟨(R u84 Z950 84),Z5237,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u100 Z1794 100),(R Z5974 u68 68),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z6995 u28 28),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨Z446,Z4456,Z446,Z446⟩,⟨Z1128,Z5375,Z1128,Z1128⟩,⟨(R Z2055 u36 36),Z6370,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R u57 Z3021 57),Z7337,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z644,(R Z4616 u107 107),Z644,Z644⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z5606 u102 102),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2287 76),(R Z6698 u119 119),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3445,Z7635,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4092,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u76 Z803 76),Z4984,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R Z1655 u128 128),(R Z5794 u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2547 121),(R Z6899 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z320 71),Z4303,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1030,Z5272,Z1030,Z1030⟩,⟨Z1876,Z6046,Z1876,Z1876⟩,⟨Z2828,Z7070,Z2828,Z2828⟩⟩,⟨⟨(R u76 Z480 76),(R Z4540 u102 102),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u71 Z1169 71),Z5393,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2102 57),(R Z6446 u119 119),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u126 Z3204 126),Z7417,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨Z680,Z4651,Z680,Z680⟩,⟨(R (R (R u27 Z1364 27) u28 28) u155 155),Z5633,(R (R (R u27 Z1364 27) u28 28) u155 155),(R (R (R u27 Z1364 27) u28 28) u155 155)⟩,⟨(R Z2342 u125 125),(R Z6749 u68 68),(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3506,(R Z7691 u28 28),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4203,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),(R Z5023 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1700 65),Z5820,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2610 u116 116),Z6926,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z337 7),Z4399,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1067,Z5292,Z1067,Z1067⟩,⟨Z1925,Z6150,Z1925,Z1925⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7161 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z578 76),Z4566,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u84 Z1215 84),Z5413,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2164,(R Z6526 u116 116),Z2164,Z2164⟩,⟨Z3320,Z7495,Z3320,Z3320⟩⟩,⟨⟨Z705,Z4680,Z705,Z705⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z5715 u102 102),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2408,(R Z6800 u68 68),Z2408,Z2408⟩,⟨Z3635,(R Z7750 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4236,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z901 84),Z5049,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1746,Z5847,Z1746,Z1746⟩,⟨(R (R Z2664 u116 116) u119 119),(R Z6957 u116 116),(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u1 Z392 1),Z4432,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1104,(R Z5343 u107 107),Z1104,Z1104⟩,⟨(R u7 Z1995 7),Z6278,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2951 121),(R Z7253 u28 28),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z611,(R Z4594 u107 107),Z611,Z611⟩,⟨(R u57 Z1244 57),Z5561,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2212 u171 171),Z6614,(R Z2212 u171 171),(R Z2212 u171 171)⟩,⟨Z3378,(R Z7588 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z745 71),Z4712,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u126 Z1542 126),(R Z5748 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2463,(R (R Z6839 u28 28) u68 68),Z2463,Z2463⟩,⟨Z3727,(R Z7838 u116 116),Z3727,Z3727⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3793,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z754,Z4722,Z754,Z754⟩,⟨Z1553,(R Z5756 u107 107),Z1553,Z1553⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z6846 u28 28) u68 68) u116 116),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩⟩,⟨⟨Z265,Z4247,Z265,Z265⟩,⟨(R u84 Z906 84),(R Z5199 u107 107),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1763 u102 102),Z5857,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2677,Z6975,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z415 65),Z4440,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1113,Z5350,Z1113,Z1113⟩,⟨(R u71 Z2012 71),(R Z6310 u28 28),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2957 121),Z7295,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z623,(R Z4600 u107 107),Z623,Z623⟩,⟨(R u121 Z1268 121),Z5569,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2248,Z6642,Z2248,Z2248⟩,⟨Z3388,(R (R Z7596 u28 28) u119 119),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3966,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z790 76),(R Z4943 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z5777,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2515 57),Z6888,(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z302 7),Z4287,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1007 84),Z5245,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u100 Z1849 100),(R Z5994 u68 68),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R Z2769 u119 119) u125 125),Z7010,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R Z461 u12 12),Z4463,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u7 Z1139 7),Z5380,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2074 100),Z6390,(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7356 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨Z651,Z4631,Z651,Z651⟩,⟨Z1336,Z5612,Z1336,Z1336⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z6716 u68 68),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,⟨Z3471,(R Z7647 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4108,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u1 Z817 1),(R Z5007 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u1 Z1666 1),(R Z5800 u107 107),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z6910,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z326 71),Z4308,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1046,(R Z5278 u107 107),Z1046,Z1046⟩,⟨Z1893,Z6074,Z1893,Z1893⟩,⟨Z2848,Z7089,Z2848,Z2848⟩⟩,⟨⟨Z485,(R Z4547 u102 102),Z485,Z485⟩,⟨Z1191,Z5399,Z1191,Z1191⟩,⟨(R u121 Z2128 121),Z6474,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3209 126),(R Z7446 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z691,Z4659,Z691,Z691⟩,⟨(R u84 Z1435 84),Z5640,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u126 Z2377 126),(R Z6767 u68 68),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3524,Z7718,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4213,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨Z873,Z5036,Z873,Z873⟩,⟨Z1717,Z5829,Z1717,Z1717⟩,⟨Z2619,(R Z6936 u28 28),Z2619,Z2619⟩⟩,⟨⟨(R u7 Z343 7),Z4411,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1075,Z5298,Z1075,Z1075⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6194 u28 28),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,⟨(R (R Z2928 u119 119) u128 128),Z7197,(R (R Z2928 u119 119) u128 128),(R (R Z2928 u119 119) u128 128)⟩⟩,⟨⟨(R u76 Z588 76),Z4572,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨Z1222,(R Z5540 u102 102),Z1222,Z1222⟩,⟨Z2186,(R Z6550 u28 28),Z2186,Z2186⟩,⟨Z3326,Z7513,Z3326,Z3326⟩⟩,⟨⟨(R u7 Z716 7),Z4687,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1495 u125 125),(R (R Z5723 u102 102) u107 107),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨Z2429,(R Z6812 u68 68),Z2429,Z2429⟩,⟨Z3647,(R (R Z7762 u28 28) u119 119),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3821,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z772,(R Z4926 u102 102),Z772,Z772⟩,⟨(R u27 Z1558 27),Z5761,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2487,(R Z6856 u68 68),Z2487,Z2487⟩⟩,⟨⟨Z269,Z4263,Z269,Z269⟩,⟨Z915,Z5204,Z915,Z915⟩,⟨Z1779,Z5864,Z1779,Z1779⟩,⟨(R (R Z2692 u20 20) u36 36),Z6979,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z424 65),Z4447,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1119,(R Z5367 u102 102),Z1119,Z1119⟩,⟨(R Z2024 u119 119),Z6326,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R (R u121 Z2964 121) u125 125),Z7302,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z629,(R Z4608 u107 107),Z629,Z629⟩,⟨(R u121 Z1280 121),Z5575,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z6666 u116 116),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3415,Z7614,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4070,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u76 Z796 76),Z4948,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z5783,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u57 Z2524 57),Z6892,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z308 7),Z4292,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R u84 (R Z1020 u68 68) 84) u116 116),(R Z5262 u102 102),(R (R u84 (R Z1020 u68 68) 84) u116 116),(R (R u84 (R Z1020 u68 68) 84) u116 116)⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u116 116),(R Z6010 u68 68),(R (R u100 (R Z1867 u68 68) 100) u116 116),(R (R u100 (R Z1867 u68 68) 100) u116 116)⟩,⟨(R u126 Z2803 126),(R Z7026 u119 119),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u76 Z469 76),(R Z4524 u102 102),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u7 Z1146 7),(R Z5385 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2083,Z6414,Z2083,Z2083⟩,⟨Z3079,Z7364,Z3079,Z3079⟩⟩,⟨⟨Z657,Z4640,Z657,Z657⟩,⟨Z1340,(R Z5619 u107 107),Z1340,Z1340⟩,⟨(R (R Z2321 u61 61) u173 173),(R Z6720 u68 68),(R (R Z2321 u61 61) u173 173),(R (R Z2321 u61 61) u173 173)⟩,⟨Z3491,Z7661,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4115,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),(R Z5012 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u1 Z1678 1),(R Z5805 u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),Z6917,(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4379 u102 102),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1053,(R Z5282 u107 107),Z1053,Z1053⟩,⟨Z1911,(R Z6098 u119 119),Z1911,Z1911⟩,⟨Z2878,(R Z7131 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u27 Z509 27),(R Z4556 u107 107),(R u27 Z509 27),(R u27 Z509 27)⟩,⟨(R Z1203 u20 20),Z5404,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2140,(R Z6494 u28 28),Z2140,Z2140⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),Z7455,(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨Z696,Z4665,Z696,Z696⟩,⟨(R u84 (R u76 Z1440 76) 84),Z5648,(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u126 Z2390 126),(R Z6781 u68 68),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3548,(R Z7729 u119 119),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z4223,(R (R (R Z166 u12 12) u20 20) u36 36),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z885 u20 20),Z5040,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1730,Z5838,Z1730,Z1730⟩,⟨Z2632,Z6941,Z2632,Z2632⟩⟩,⟨⟨(R u71 Z364 71),Z4415,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1082,Z5310,Z1082,Z1082⟩,⟨(R u7 Z1981 7),Z6214,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2940 57),Z7223,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 (R Z596 u68 68) 76),Z4579,(R u76 (R Z596 u68 68) 76),(R u76 (R Z596 u68 68) 76)⟩,⟨(R u84 Z1226 84),Z5548,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2193,(R (R Z6566 u28 28) u119 119),Z2193,Z2193⟩,⟨Z3353,(R (R Z7529 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u7 Z723 7),Z4699,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1499 u125 125),(R Z5734 u102 102),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u127 Z2437 127),(R Z6820 u68 68),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3665,Z7776,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3825,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z779 u12 12),Z4932,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u127 Z1583 127),Z5768,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2501 u128 128),(R Z6869 u68 68),(R Z2501 u128 128),(R Z2501 u128 128)⟩⟩,⟨⟨Z285,Z4274,Z285,Z285⟩,⟨(R Z940 u20 20),Z5228,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1790 u36 36),(R Z5958 u68 68),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z6990 u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R u65 Z431 65),Z4452,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1125,(R Z5371 u102 102),Z1125,Z1125⟩,⟨Z2044,Z6354,Z2044,Z2044⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7322 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z637,(R Z4613 u107 107),Z637,Z637⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z5584,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u76 Z2284 76),(R Z6686 u119 119),(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3427,(R Z7621 u116 116),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4084,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z800,Z4977,Z800,Z800⟩,⟨Z1640,(R Z5790 u107 107),Z1640,Z1640⟩,⟨(R u121 Z2541 121),Z6896,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z317 7),Z4299,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1025,(R Z5268 u107 107),Z1025,Z1025⟩,⟨Z1871,(R (R Z6026 u68 68) u119 119),Z1871,Z1871⟩,⟨(R u126 Z2816 126),Z7062,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z477 76),(R Z4535 u102 102),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u71 Z1161 71),Z5390,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),Z6434,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z7386 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),Z4644,(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R u27 Z1360 27),(R Z5623 u107 107),(R u27 Z1360 27),(R u27 Z1360 27)⟩,⟨Z2332,(R Z6725 u68 68),Z2332,Z2332⟩,⟨Z3501,Z7675,Z3501,Z3501⟩⟩⟩,⟨⟨⟨Z88,Z4199,Z88,Z88⟩,⟨(R u65 Z851 65),Z5018,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u65 Z1694 65),(R Z5812 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2605,(R Z6922 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z334,Z4391,Z334,Z334⟩,⟨Z1060,Z5287,Z1060,Z1060⟩,⟨(R Z1921 u102 102),(R Z6130 u28 28),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2897,Z7147,Z2897,Z2897⟩⟩,⟨⟨(R (R Z545 u91 91) u107 107),Z4563,(R (R Z545 u91 91) u107 107),(R (R Z545 u91 91) u107 107)⟩,⟨Z1210,Z5409,Z1210,Z1210⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),Z6514,(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,⟨Z3317,Z7476,Z3317,Z3317⟩⟩,⟨⟨Z702,Z4675,Z702,Z702⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),(R Z5711 u102 102),(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨Z2402,(R Z6794 u68 68),Z2402,Z2402⟩,⟨Z3613,(R (R Z7739 u28 28) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4228,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z894 84),Z5045,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R Z1736 u36 36),Z5843,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R (R Z2661 u116 116) u119 119),(R Z6949 u28 28),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R Z386 u68 68),(R Z4428 u102 102),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5338,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R u7 Z1990 7),Z6246,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2947 57),(R Z7250 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z602,Z4583,Z602,Z602⟩,⟨Z1235,(R Z5556 u107 107),Z1235,Z1235⟩,⟨Z2198,Z6586,Z2198,Z2198⟩,⟨Z3372,Z7554,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z739 71),Z4703,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u126 Z1536 126),(R Z5741 u102 102),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2454,(R Z6830 u68 68),Z2454,Z2454⟩,⟨Z3691,(R Z7822 u119 119),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3898,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z784 u12 12),Z4938,(R Z784 u12 12),(R Z784 u12 12)⟩,⟨(R u127 Z1595 127),Z5772,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R Z2506 u128 128),Z6884,(R Z2506 u128 128),(R Z2506 u128 128)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4279 u107 107),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z969 u91 91),(R Z5238 u107 107),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u100 Z1797 100),(R Z5978 u68 68),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2755,(R Z6997 u28 28),Z2755,Z2755⟩⟩,⟨⟨Z450,Z4458,Z450,Z450⟩,⟨Z1129,Z5376,Z1129,Z1129⟩,⟨(R u100 Z2061 100),Z6374,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u57 (R u27 Z3022 27) 57),(R Z7343 u28 28),(R u57 (R u27 Z3022 27) 57),(R u57 (R u27 Z3022 27) 57)⟩⟩,⟨⟨Z646,Z4623,Z646,Z646⟩,⟨Z1317,(R Z5608 u107 107),Z1317,Z1317⟩,⟨(R u100 (R u76 Z2288 76) 100),(R Z6702 u116 116),(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,⟨Z3446,Z7637,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4096,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z804,Z4985,Z804,Z804⟩,⟨(R Z1656 u128 128),(R Z5796 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2548 121),(R Z6900 u119 119),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z321 71),Z4304,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1032,Z5273,Z1032,Z1032⟩,⟨Z1877,Z6054,Z1877,Z1877⟩,⟨Z2829,Z7075,Z2829,Z2829⟩⟩,⟨⟨(R u76 Z481 76),(R Z4543 u102 102),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u71 Z1172 71),Z5394,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),Z6450,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u126 Z3205 126),(R Z7424 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨Z682,Z4652,Z682,Z682⟩,⟨(R (R (R u27 Z1365 27) u28 28) u155 155),Z5635,(R (R (R u27 Z1365 27) u28 28) u155 155),(R (R (R u27 Z1365 27) u28 28) u155 155)⟩,⟨(R Z2344 u125 125),(R (R Z6754 u28 28) u68 68),(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3517,(R (R Z7695 u28 28) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4204,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,(R Z5024 u107 107),Z859,Z859⟩,⟨(R u65 Z1701 65),Z5821,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z6928,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z339 7),Z4400,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1070,Z5293,Z1070,Z1070⟩,⟨Z1928,(R Z6162 u116 116),Z1928,Z1928⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),(R Z7162 u119 119),(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u76 Z579 76),Z4567,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1217,Z5415,Z1217,Z1217⟩,⟨Z2171,(R Z6530 u119 119),Z2171,Z2171⟩,⟨Z3321,(R Z7502 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u7 Z707 7),Z4683,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1475,(R (R Z5718 u102 102) u107 107),Z1475,Z1475⟩,⟨Z2412,(R (R Z6805 u68 68) u119 119),Z2412,Z2412⟩,⟨Z3641,(R (R Z7752 u28 28) u116 116),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4239,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z902 84),Z5051,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u100 Z1752 100),Z5848,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2665 u119 119),Z6965,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4434 u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1106,Z5345,Z1106,Z1106⟩,⟨(R u7 Z1996 7),Z6282,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2952 121),(R Z7254 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z615,(R Z4595 u107 107),Z615,Z615⟩,⟨(R u57 Z1245 57),Z5563,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2213 u171 171),(R Z6622 u116 116),(R Z2213 u171 171),(R Z2213 u171 171)⟩,⟨Z3382,(R Z7590 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z746 71),Z4713,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u126 Z1544 126),(R Z5750 u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2472,(R (R Z6841 u28 28) u68 68),Z2472,Z2472⟩,⟨Z3729,(R (R Z7842 u116 116) u119 119),Z3729,Z3729⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42160 ok42160)
