import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s26800 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136348502523962) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 981883683269722164) (lf 15235113123) (lf 15235113123)) (node (lf 8043708269824413548682) (lf 7453115184498247565320) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1859795) (lf 936838887815823396) (lf 1859795) (lf 1859795))) (node (node (lf 80999653353768227677749252) (lf 1116991673835913268) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 105561572507706) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569923) (lf 792708305905909768) (lf 14698569923) (lf 14698569923)) (node (lf 3293449) (lf 936856480538820676) (lf 3293449) (lf 3293449))) (node (node (lf 7748434236364146507923) (lf 1008905279020367900) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 30239992635415) (lf 126457528238156) (lf 30239992635415) (lf 30239992635415)) (node (lf 1826911) (lf 936825693676290060) (lf 1826911) (lf 1826911)) (lf 3309887)) (node (node (lf 981871590588432522) (lf 7822239236948668891180) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115557105825) (lf 134699301928968) (lf 106115557105825) (lf 106115557105825)) (node (lf 128108474179749) (lf 936831191771381782) (lf 128108474179749) (lf 128108474179749)) (lf 94567060045835))) (node (node (node (lf 1597579) (lf 1117009264881107028) (lf 1597579) (lf 1597579)) (node (lf 125906229502117) (lf 1008906378532044854) (lf 125906229502117) (lf 125906229502117)) (node (lf 121510062301325) (lf 8559955857719852957704) (lf 121510062301325) (lf 121510062301325)) (node (lf 7986798679) (lf 91265371258918) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302673) (lf 136349643374650) (lf 1302673) (lf 1302673)) (node (lf 7449468971) (lf 119855223881786) (lf 7449468971) (lf 7449468971)) (node (lf 1761367) (lf 909801896486158344) (lf 1761367) (lf 1761367)) (node (lf 3277079) (lf 999910174259609674) (lf 3277079) (lf 3277079))) (node (node (lf 810731505810817156) (lf 117653516009500) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12953510041) (lf 14228111444) (lf 12953510041) (lf 12953510041)) (node (lf 122610245099727) (lf 720657308937617428) (lf 122610245099727) (lf 122610245099727)) (lf 3490133)) (node (node (lf 6375596059) (lf 9150548925446248644652) (lf 6375596059) (lf 6375596059)) (node (lf 117111747289283) (lf 134700107235348) (lf 117111747289283) (lf 117111747289283)) (node (lf 135805726941351) (lf 7231979445490303877146) (lf 135805726941351) (lf 135805726941351)) (lf 116558434230356))) (node (node (node (lf 9463472261) (lf 15301927012) (lf 9463472261) (lf 9463472261)) (node (lf 1450151) (lf 918834387998048310) (lf 1450151) (lf 1450151)) (node (lf 14027448523) (lf 7674539163777948139528) (lf 14027448523) (lf 14027448523)) (node (lf 17249018089) (lf 8560145030894435418160) (lf 17249018089) (lf 17249018089))) (node (node (lf 3288473613) (lf 1117009266021957716) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227842879504) (lf 8043735284817523802176) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 53332287348821) (lf 7010429357724455305228) (lf 53332287348821) (lf 53332287348821)) (lf 3227941)) (node (node (lf 118209782210711) (lf 981901273039798300) (lf 118209782210711) (lf 118209782210711)) (node (lf 1414164371814629418) (lf 123159932829786) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12986944728738332016672) (lf 999880487445512212) (lf 12986944728738332016672) (lf 12986944728738332016672)) (lf 3490145)) (node (node (lf 35736342749213) (lf 819754096684089396) (lf 35736342749213) (lf 35736342749213)) (node (lf 98531217821735768159698950) (lf 1103509463061299236) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136355080093924) (lf 792721500045443104) (lf 136355080093924) (lf 136355080093924)) (lf 119852807454731))) (node (node (node (lf 1237127) (lf 119856968712220) (lf 1237127) (lf 1237127)) (node (lf 10994466657705893576714) (lf 1008906380545622070) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 123159329734800) (lf 7674584199774221926408) (lf 123159329734800) (lf 123159329734800)) (node (lf 3162371) (lf 104459510792254) (lf 3162371) (lf 3162371))) (node (node (lf 7674638256168252833928) (lf 123155503890528) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12148170899) (lf 9150611986836148224064) (lf 12148170899) (lf 12148170899)) (node (lf 1558297154224209946) (lf 738667310608580620) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3375413)) (node (node (lf 720660063086346376) (lf 1026943867054456860) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 864796144030826654) (lf 15301853284) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 15504023779) (lf 8560036930209727168534) (lf 15504023779) (lf 15504023779)) (lf 3408249)) (node (node (lf 8265006124671624741008) (lf 864790092957876276) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 7046995977) (lf 16442392646) (lf 7046995977) (lf 7046995977)) (node (lf 16040911055) (lf 936836689329520672) (lf 16040911055) (lf 16040911055)) (lf 1116991671687872519)))) (node (node (node (node (lf 155659) (lf 12886007872) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 125356405981236) (lf 55528894341157) (lf 55528894341157)) (node (lf 5167996941) (lf 5682263782215928414216) (lf 5167996941) (lf 5167996941)) (node (lf 2040053) (lf 999889283538681892) (lf 2040053) (lf 2040053))) (node (node (lf 112711552868493) (lf 963870386016665654) (lf 112711552868493) (lf 112711552868493)) (node (lf 846773498580123812) (lf 1035940071326974010) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 48933972254741) (lf 7231979435594699227144) (lf 48933972254741) (lf 48933972254741)) (node (lf 3162383) (lf 111056580591686) (lf 3162383) (lf 3162383))) (node (node (lf 46732801122323) (lf 98964502642716) (lf 46732801122323) (lf 46732801122323)) (node (lf 11437512784544503578662) (lf 117661971955796) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 69825498701903) (lf 909804096448970764) (lf 69825498701903) (lf 69825498701903)) (lf 3440961)) (node (node (lf 18143888187405) (lf 954857684640153644) (lf 18143888187405) (lf 18143888187405)) (node (lf 141300197630113) (lf 1103469879031496716) (lf 141300197630113) (lf 141300197630113)) (node (lf 1099005867796758692) (lf 7010483408616565243930) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 117656804573195))) (node (node (node (lf 7158066364012550996100) (lf 1026938372113596502) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540137507) (lf 1116992771199549494) (lf 56628540137507) (lf 56628540137507)) (node (lf 990904631520952460) (lf 6124994647185017716744) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712130743) (lf 999890383050309670) (lf 16712130743) (lf 16712130743))) (node (node (lf 1433739) (lf 981890282084319296) (lf 1433739) (lf 1433739)) (node (lf 12819243183) (lf 125352782102586) (lf 12819243183) (lf 12819243183)) (node (lf 48934106488855) (lf 1044909887320539144) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244315) (lf 1071971067906162768) (lf 3244315) (lf 3244315))) (node (node (lf 954862087049461892) (lf 8456192028) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1581237) (lf 8412724221582542372950) (lf 1581237) (lf 1581237)) (node (lf 1008928926708973726) (lf 747678907909849108) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3342681)) (node (node (lf 10805829787) (lf 125355869110316) (lf 10805829787) (lf 10805829787)) (node (lf 117111747289221) (lf 134700241453078) (lf 117111747289221) (lf 117111747289221)) (node (lf 1108013067185963174) (lf 882790194058133530) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 125354527219812))) (node (node (node (lf 11074117765) (lf 15435874315) (lf 11074117765) (lf 11074117765)) (node (lf 1908903) (lf 9150539923744552026166) (lf 1908903) (lf 1908903)) (node (lf 16040714443) (lf 7231844327605877866504) (lf 16040714443) (lf 16040714443)) (node (lf 2105533) (lf 96762929397808) (lf 2105533) (lf 2105533))) (node (node (lf 3288604689) (lf 1026938372986011734) (lf 3288604689) (lf 3288604689)) (node (lf 12953460909) (lf 8265105220901695832128) (lf 12953460909) (lf 12953460909)) (node (lf 66526963769431) (lf 675616914617319436) (lf 66526963769431) (lf 66526963769431)) (lf 3260711)) (node (node (lf 7896026205551489900678) (lf 1117009263874179100) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12953559221) (lf 136354072559706) (lf 12953559221) (lf 12953559221)) (node (lf 123710025113761) (lf 999880487445659668) (lf 123710025113761) (lf 123710025113761)) (lf 3457383)) (node (node (lf 10625612834976808796176) (lf 963869282075623476) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 4765294601) (lf 1103509463195516966) (lf 4765294601) (lf 4765294601)) (node (lf 15973761226) (lf 8191210140623480274976) (lf 15973761226) (lf 15973761226)) (lf 810742499986800684))) (node (node (node (lf 10268778629) (lf 136349643374620) (lf 10268778629) (lf 10268778629)) (node (lf 783720904639398026) (lf 1035927978309894198) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5704933443) (lf 7010510420318724866056) (lf 5704933443) (lf 5704933443)) (node (lf 3260675) (lf 909831584239665214) (lf 3260675) (lf 3260675))) (node (node (lf 5570207763) (lf 16644243576) (lf 5570207763) (lf 5570207763)) (node (lf 1482805) (lf 136352327729216) (lf 1482805) (lf 1482805)) (node (lf 122610245066907) (lf 747674509863337996) (lf 122610245066907) (lf 122610245066907)) (lf 3522869)) (node (node (lf 32437539397651) (lf 15301640220) (lf 32437539397651) (lf 32437539397651)) (node (lf 864796144030826654) (lf 16644030584) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1892579) (lf 855766398478565398) (lf 1892579) (lf 1892579)) (lf 3506553)) (node (node (lf 2885984291) (lf 8043735278220454035508) (lf 2885984291) (lf 2885984291)) (node (lf 7047159817) (lf 134704133767248) (lf 7047159817) (lf 7047159817)) (node (lf 974931) (lf 747687702794911780) (lf 974931) (lf 974931)) (lf 12214919222)))) (node (node (node (node (lf 1138821) (lf 13690830859) (lf 1138821) (lf 1138821)) (node (lf 11611185315) (lf 1035926878798266420) (lf 11611185315) (lf 11611185315)) (node (lf 12248998395249496195084) (lf 6493920521460625080328) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 2023543) (lf 792724799788285990) (lf 2023543) (lf 2023543))) (node (node (lf 7527046280383705464964) (lf 100065759707190) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 846773498580074636) (lf 1117009263874179130) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 1531272257522401300) (lf 8191210127429340741640) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293455) (lf 114355115524166) (lf 3293455) (lf 3293455))) (node (node (lf 46732801122309) (lf 981884780365135900) (lf 46732801122309) (lf 46732801122309)) (node (lf 12282388647) (lf 981901275455766612) (lf 12282388647) (lf 12282388647)) (node (lf 69825364451359) (lf 7010438369321756573716) (lf 69825364451359) (lf 69825364451359)) (lf 3342663)) (node (node (lf 1279039888305586188) (lf 864785694911365164) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 13624713411) (lf 1103478675124649996) (lf 13624713411) (lf 13624713411)) (node (lf 61029942616103) (lf 738675005982015514) (lf 61029942616103) (lf 61029942616103)) (lf 10201686044))) (node (node (node (lf 2483101701) (lf 14630469643) (lf 2483101701) (lf 2483101701)) (node (lf 10847144912193109417990) (lf 8043645207327418089526) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 6376005711) (lf 7453160220494521352200) (lf 6376005711) (lf 6376005711)) (node (lf 1117028512710705334) (lf 7010555475006696325162) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1695879) (lf 1116998270905679936) (lf 1695879) (lf 1695879)) (node (lf 16040452267) (lf 1032250) (lf 16040452267) (lf 16040452267)) (node (lf 103367511432038939215151174) (lf 936823495189987336) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3440925)) (node (node (lf 10256632915856606773254) (lf 981890277923356700) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 16711590041) (lf 125358687682646) (lf 16711590041) (lf 16711590041)) (node (lf 1843297) (lf 855765297758978068) (lf 1843297) (lf 1843297)) (lf 3490139)) (node (node (lf 10671579287) (lf 11543756844) (lf 10671579287) (lf 10671579287)) (node (lf 954875284410613892) (lf 134700912394272) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 66527500755045) (lf 1044919782925189146) (lf 66527500755045) (lf 66527500755045)) (lf 136349643497592))) (node (node (node (lf 13221798021) (lf 1106046) (lf 13221798021) (lf 13221798021)) (node (lf 1908901) (lf 9150548930943806783542) (lf 1908901) (lf 1908901)) (node (lf 6510223437) (lf 720650713075810312) (lf 6510223437) (lf 6510223437)) (node (lf 140753864720572) (lf 936845485422542896) (lf 140753864720572) (lf 140753864720572))) (node (node (lf 10805715085) (lf 1008926173499752538) (lf 10805715085) (lf 10805715085)) (node (lf 3691421747) (lf 8412697187890150195264) (lf 3691421747) (lf 3691421747)) (node (lf 8120901717) (lf 7453178237092054122508) (lf 8120901717) (lf 8120901717)) (lf 3260715)) (node (node (lf 10268893333) (lf 1026938369496236060) (lf 10268893333) (lf 10268893333)) (node (lf 1564735) (lf 9150612004428334268512) (lf 1564735) (lf 1564735)) (node (lf 1153045214564942032) (lf 693636811892932630) (lf 1153045214564942032) (lf 1153045214564942032)) (lf 3342703)) (node (node (lf 10625756967207516225552) (lf 98964502691892) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 7047159879) (lf 134701986136112) (lf 7047159879) (lf 7047159879)) (node (lf 130857051963562) (lf 882793493800976416) (lf 130857051963562) (lf 130857051963562)) (lf 1116987274648551468))) (node (node (node (lf 221195) (lf 1116987275789402156) (lf 221195) (lf 221195)) (node (lf 24741897609229) (lf 918839882200645690) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107586627) (lf 747672310840082440) (lf 6107586627) (lf 6107586627)) (node (lf 3449251) (lf 999903577189843006) (lf 3449251) (lf 3449251))) (node (node (lf 10403094675) (lf 11543085084) (lf 10403094675) (lf 10403094675)) (node (lf 1387137825643986964) (lf 117661435084876) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 990912328639266970) (lf 7010555458514021908492) (lf 990912328639266970) (lf 990912328639266970)) (lf 3473719)) (node (node (lf 50031738707987) (lf 126452293746716) (lf 50031738707987) (lf 50031738707987)) (node (lf 175926223028272) (lf 1103472077786349576) (lf 175926223028272) (lf 175926223028272)) (node (lf 1859747) (lf 882787996242837526) (lf 1859747) (lf 1859747)) (lf 3416479)) (node (node (lf 6644097059) (lf 954862085505450036) (lf 6644097059) (lf 6644097059)) (node (lf 12175202411205714526218) (lf 5534653800828964536328) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 1666396739890462770) (lf 8560054952304818077732) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 100064887291958)))) (node (node (node (node (lf 1204359) (lf 1008922873824018516) (lf 1204359) (lf 1204359)) (node (lf 11611185285) (lf 864791188308705334) (lf 11611185285) (lf 11611185285)) (node (lf 121509793849541) (lf 7453151213295266594824) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147447) (lf 8781505954281794551846) (lf 8121147447) (lf 8121147447))) (node (node (lf 647215) (lf 117657945423930) (lf 647215) (lf 647215)) (node (lf 4228259887) (lf 117656200593466) (lf 4228259887) (lf 4228259887)) (node (lf 1098999269653364884) (lf 7674728314962298044424) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3227925) (lf 127550328864838) (lf 3227925) (lf 3227925))) (node (node (lf 117110136283283) (lf 100064014286876) (lf 117110136283283) (lf 117110136283283)) (node (lf 16577388695) (lf 125358553464916) (lf 16577388695) (lf 16577388695)) (node (lf 123710025195727) (lf 693635711173345300) (lf 123710025195727) (lf 123710025195727)) (lf 3391821)) (node (node (lf 4228128799) (lf 918828890439909420) (lf 4228128799) (lf 4228128799)) (node (lf 1613893) (lf 1103472078591655956) (lf 1613893) (lf 1613893)) (node (lf 108203214755541699262988326) (lf 765696603746287642) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 100065759780918))) (node (node (node (lf 4630618117) (lf 15033491552) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 9150449851752004452406) (lf 15503646887) (lf 15503646887)) (node (lf 7449731147) (lf 8559964864919107715080) (lf 7449731147) (lf 7449731147)) (node (lf 206716307161176) (lf 93464394514474) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 7600842271574581133446) (lf 981901277200597076) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1450033) (lf 8043699256020504772672) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 1044909887320686600) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3211553)) (node (node (lf 118207768879251) (lf 1116998268757737500) (lf 118207768879251) (lf 118207768879251)) (node (lf 2039961) (lf 136353804124246) (lf 2039961) (lf 2039961)) (node (lf 53332287299617) (lf 882786895523250196) (lf 53332287299617) (lf 53332287299617)) (lf 3318163)) (node (node (lf 14966579351) (lf 8043600170231632674868) (lf 14966579351) (lf 14966579351)) (node (lf 1026937276964839556) (lf 1103475378200330276) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 136904835916005) (lf 738678305724858400) (lf 136904835916005) (lf 136904835916005)) (lf 116553869918215))) (node (node (node (lf 188423) (lf 10201022492) (lf 188423) (lf 188423)) (node (lf 1908873) (lf 981884782781349942) (lf 1908873) (lf 1908873)) (node (lf 123159329751244) (lf 7010501413119470108680) (lf 123159329751244) (lf 123159329751244)) (node (lf 1720444884026638398) (lf 882809985267433534) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14026940553) (lf 1026943870544150624) (lf 14026940553) (lf 14026940553)) (node (lf 3959873587) (lf 8412724209487914467392) (lf 3959873587) (lf 3959873587)) (node (lf 52232909905947) (lf 720652910891106316) (lf 52232909905947) (lf 52232909905947)) (lf 3211569)) (node (node (lf 88520954912905) (lf 1026940568519524380) (lf 88520954912905) (lf 88520954912905)) (node (lf 69823350956087) (lf 15033417824) (lf 69823350956087) (lf 69823350956087)) (node (lf 1153045214430625952) (lf 738672806958759958) (lf 1153045214430625952) (lf 1153045214430625952)) (lf 3424627)) (node (node (lf 864779649745617040) (lf 8043645206227906461748) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7047094341) (lf 134703328313412) (lf 7047094341) (lf 7047094341)) (node (lf 1957999) (lf 87966836375584) (lf 1957999) (lf 1957999)) (lf 12080021511))) (node (node (node (lf 1269899) (lf 954862087250280500) (lf 1269899) (lf 1269899)) (node (lf 103915728511147) (lf 1026926274868150330) (lf 103915728511147) (lf 103915728511147)) (node (lf 14295916691) (lf 765686708141637640) (lf 14295916691) (lf 14295916691)) (node (lf 3178761) (lf 936856480001867844) (lf 3178761) (lf 3178761))) (node (node (lf 12013723795) (lf 864790088797028380) (lf 12013723795) (lf 12013723795)) (node (lf 12685058197) (lf 123158993305676) (lf 12685058197) (lf 12685058197)) (node (lf 15101305045) (lf 855760899712466956) (lf 15101305045) (lf 15101305045)) (lf 3440955)) (node (node (lf 86871821664394) (lf 98967589650476) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953575613) (lf 1103489669972656136) (lf 12953575613) (lf 12953575613)) (node (lf 7047258149) (lf 999881586957139990) (lf 7047258149) (lf 7047258149)) (lf 3441023)) (node (node (lf 11476983971) (lf 963869284760207412) (lf 11476983971) (lf 11476983971)) (node (lf 13758980291) (lf 6272523563778688778248) (lf 13758980291) (lf 13758980291)) (node (lf 2007219) (lf 8560081973902582349860) (lf 2007219) (lf 2007219)) (lf 117656804573242))))) (node (node (node (node (node (lf 286725) (lf 8456192011) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 123157382692916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1679437) (lf 630578720528236552) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 90165859631140) (lf 1859763) (lf 1859763))) (node (node (lf 81000833945388945089052676) (lf 98966248079412) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 103915728511141) (lf 963882476215304250) (lf 103915728511141) (lf 103915728511141)) (node (lf 14698569875) (lf 7674638242969750470664) (lf 14698569875) (lf 14698569875)) (node (lf 3178765) (lf 8560226106682844512324) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 1026919677798285340) (lf 1220629) (lf 1220629)) (node (lf 34638307581975) (lf 136353133035596) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332690034775) (lf 76971720097804) (lf 53332690034775) (lf 53332690034775)) (lf 3350935)) (node (node (lf 18143888236565) (lf 100067101294636) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953460897) (lf 1103503963624030216) (lf 12953460897) (lf 12953460897)) (node (lf 1099005867797004484) (lf 999881586957287446) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 100064618266635))) (node (node (node (lf 1335443) (lf 116557293273172) (lf 1335443) (lf 1335443)) (node (lf 125905692565637) (lf 1026920777309962294) (lf 125905692565637) (lf 125905692565637)) (node (lf 121509793800333) (lf 5682272789415183171592) (lf 121509793800333) (lf 121509793800333)) (node (lf 7986667575) (lf 999890383050162214) (lf 7986667575) (lf 7986667575))) (node (node (lf 1433745) (lf 10201579578) (lf 1433745) (lf 1433745)) (node (lf 4228243495) (lf 15033172026) (lf 4228243495) (lf 4228243495)) (node (lf 52232775721031) (lf 936823494653034504) (lf 52232775721031) (lf 52232775721031)) (node (lf 3293463) (lf 1044946171204403274) (lf 3293463) (lf 3293463))) (node (node (lf 954846693886673028) (lf 125351036928028) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1499289) (lf 1117009264277127252) (lf 1499289) (lf 1499289)) (node (lf 122610245099679) (lf 7674566191972782178324) (lf 122610245099679) (lf 122610245099679)) (lf 3539285)) (node (node (lf 4228112407) (lf 119858310889516) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311491) (lf 1103509461987557396) (lf 125907840311491) (lf 125907840311491)) (node (lf 1108016365787996386) (lf 7453340374375221149722) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 117657945825366))) (node (node (node (lf 10000343173) (lf 15301640203) (lf 10000343173) (lf 10000343173)) (node (lf 11879637129) (lf 8043735279319965663286) (lf 11879637129) (lf 11879637129)) (node (lf 14966989007) (lf 693629115311538184) (lf 14966989007) (lf 14966989007)) (node (lf 1153058410315284712) (lf 882802288686039088) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 2214731785) (lf 116558434123860) (lf 2214731785) (lf 2214731785)) (node (lf 11215908654132681342992) (lf 116561118134336) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 5973401685) (lf 666609715362562060) (lf 5973401685) (lf 5973401685)) (lf 3162407)) (node (node (lf 6715326495144419672198) (lf 1008922871206674460) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1414164371814629402) (lf 9150593986731289870426) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1585320401054597152) (lf 1044916484390305812) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3514795)) (node (node (lf 53330676293663) (lf 864790088797077556) (lf 53330676293663) (lf 53330676293663)) (node (lf 5436399685) (lf 1103478676869480486) (lf 5436399685) (lf 5436399685)) (node (lf 16040878251) (lf 792721501253402656) (lf 16040878251) (lf 16040878251)) (lf 123151744991239))) (node (node (node (lf 1368199) (lf 123155503644700) (lf 1368199) (lf 1368199)) (node (lf 96218878664867) (lf 125356540198966) (lf 96218878664867) (lf 96218878664867)) (node (lf 1728595) (lf 738665111585325064) (lf 1728595) (lf 1728595)) (node (lf 3187075) (lf 999903577189695550) (lf 3187075) (lf 3187075))) (node (node (lf 1204243) (lf 15302066276) (lf 1204243) (lf 1204243)) (node (lf 12282388643) (lf 1026926276613275712) (lf 12282388643) (lf 12282388643)) (node (lf 1558295504352788506) (lf 8560027917512914272268) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3391797)) (node (node (lf 1269787) (lf 1035951066443415580) (lf 1269787) (lf 1269787)) (node (lf 105565935550638) (lf 136354877866086) (lf 105565935550638) (lf 105565935550638)) (node (lf 1876195) (lf 792716002487304214) (lf 1876195) (lf 1876195)) (lf 3424633)) (node (node (lf 1008911880453030032) (lf 8265060178308352278580) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 7047159889) (lf 134705073340486) (lf 7047159889) (lf 7047159889)) (node (lf 16040911023) (lf 8560226086891635212320) (lf 16040911023) (lf 16040911023)) (lf 1116991672695062580)))) (node (node (node (node (lf 286739) (lf 1116998269764829248) (lf 286739) (lf 286739)) (node (lf 55528894275589) (lf 9150611980239078457396) (lf 55528894275589) (lf 55528894275589)) (node (lf 44535388872717) (lf 5903624711100845686792) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 1044925280483475492) (lf 2007269) (lf 2007269))) (node (node (lf 112711552835717) (lf 981884784526180406) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 13690830906) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1531272257522516036) (lf 855758700689211400) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3211535) (lf 999910174259494982) (lf 3211535) (lf 3211535))) (node (node (lf 29139004465157) (lf 100059450884124) (lf 29139004465157) (lf 29139004465157)) (node (lf 11437512784544503578646) (lf 9150548947436481200212) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 52232909938767) (lf 936825694213242892) (lf 52232909938767) (lf 52232909938767)) (lf 3506497)) (node (node (lf 1279039888305635348) (lf 11543199788) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 5033730115) (lf 1103472078054785036) (lf 5033730115) (lf 5033730115)) (node (lf 1892455) (lf 720660607472500762) (lf 1892455) (lf 1892455)) (lf 123154362793995))) (node (node (node (lf 1089541) (lf 14362402902) (lf 1089541) (lf 1089541)) (node (lf 56628540203047) (lf 100064014319670) (lf 56628540203047) (lf 56628540203047)) (node (lf 990906280989720716) (lf 7010438362724686807048) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 16577781975) (lf 1044926379995103270) (lf 16577781975) (lf 16577781975))) (node (node (lf 1695883) (lf 1008911879848591424) (lf 1695883) (lf 1695883)) (node (lf 16040468655) (lf 15435874362) (lf 16040468655) (lf 16040468655)) (node (lf 52232641470487) (lf 1071931485487415304) (lf 52232641470487) (lf 52232641470487)) (node (lf 3277083) (lf 1044957166320730200) (lf 3277083) (lf 3277083))) (node (node (lf 954862087250813060) (lf 918839882200645660) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12953493657) (lf 123159664394326) (lf 12953493657) (lf 12953493657)) (node (lf 1008928926708908190) (lf 765693306419363860) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3359067)) (node (node (lf 10805829783) (lf 9150611975841031946284) (lf 10805829783) (lf 10805829783)) (node (lf 125907840311429) (lf 1103509462121775126) (lf 125907840311429) (lf 125907840311429)) (node (lf 1108016365787996326) (lf 909811792090808346) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 126454038847590))) (node (node (node (lf 13221601413) (lf 16644104312) (lf 13221601413) (lf 13221601413)) (node (lf 1450149) (lf 954863185017077814) (lf 1450149) (lf 1450149)) (node (lf 16040845519) (lf 720650711867850760) (lf 16040845519) (lf 16040845519)) (node (lf 2007261) (lf 999895880608301104) (lf 2007261) (lf 2007261))) (node (node (lf 5436088337) (lf 14362542166) (lf 5436088337) (lf 5436088337)) (node (lf 11879686289) (lf 117660629778496) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 675616915825278988) (lf 8120901719) (lf 8120901719)) (lf 3309863)) (node (node (lf 7896026205551422750854) (lf 116556688949276) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953559213) (lf 14630764634) (lf 12953559213) (lf 12953559213)) (node (lf 141302345490593) (lf 1044916484390453268) (lf 141302345490593) (lf 141302345490593)) (lf 3539303)) (node (node (lf 10625756950164884652048) (lf 981883680853540916) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 5973352519) (lf 1103478677137915946) (lf 5973352519) (lf 5973352519)) (node (lf 15973761194) (lf 8560145022098342395936) (lf 15973761194) (lf 15973761194)) (lf 819749699241558060))) (node (node (node (lf 10268844169) (lf 10201579548) (lf 10268844169) (lf 10268844169)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (node (lf 5704933395) (lf 7231871349203642138632) (lf 5704933395) (lf 5704933395)) (node (lf 3293443) (lf 936853182003937342) (lf 3293443) (lf 3293443))) (node (node (lf 1812127763) (lf 1245310) (lf 1812127763) (lf 1812127763)) (node (lf 29140480991253) (lf 12885934144) (lf 29140480991253) (lf 29140480991253)) (node (lf 999920078253867210) (lf 7010528436916257636364) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359031)) (node (node (lf 50029725442067) (lf 1117018059967332380) (lf 50029725442067) (lf 50029725442067)) (node (lf 105015575691422) (lf 1103458883646619656) (lf 105015575691422) (lf 105015575691422)) (node (lf 15504007363) (lf 8191210135125922136086) (lf 15504007363) (lf 15504007363)) (lf 3539321)) (node (node (lf 6644080675) (lf 8265096207105371308084) (lf 6644080675) (lf 6644080675)) (node (lf 12101532535098593296452) (lf 134705073340504) (lf 12101532535098593296452) (lf 12101532535098593296452)) (node (lf 974899) (lf 747687704002871332) (lf 974899) (lf 974899)) (lf 12214255627)))) (node (node (node (node (lf 1204357) (lf 1117004866834595916) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 136351522422836) (lf 15369281699) (lf 15369281699)) (node (lf 114912724082885) (lf 7010429355525432049672) (lf 114912724082885) (lf 114912724082885)) (node (lf 8523817079) (lf 855775193363628070) (lf 8523817079) (lf 8523817079))) (node (node (lf 918828891447050372) (lf 105563317338170) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1433647) (lf 116556688949306) (lf 1433647) (lf 1433647)) (node (lf 117112149942421) (lf 8560145008904202862600) (lf 117112149942421) (lf 117112149942421)) (node (lf 3326223) (lf 999913472794427462) (lf 3326223) (lf 3326223))) (node (node (lf 10182836931262867980292) (lf 1008906378532012060) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12282388631) (lf 8486511196778003169364) (lf 12282388631) (lf 12282388631)) (node (lf 105784551419033653416149022) (lf 675621312663830548) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3408201)) (node (node (lf 1302559) (lf 8486421102795223040044) (lf 1302559) (lf 1302559)) (node (lf 14161584323) (lf 134699570216972) (lf 14161584323) (lf 14161584323)) (node (lf 57731273252903) (lf 738675007189975066) (lf 57731273252903) (lf 57731273252903)) (lf 94568201642028))) (node (node (node (lf 4630585349) (lf 14630871130) (lf 4630585349) (lf 4630585349)) (node (lf 12282290339) (lf 8412580088802280210486) (lf 12282290339) (lf 12282290339)) (node (lf 7449747535) (lf 7674521149379438624776) (lf 7449747535) (lf 7449747535)) (node (lf 2039929) (lf 792726998811541546) (lf 2039929) (lf 2039929))) (node (node (lf 1433759) (lf 105563317846080) (lf 1433759) (lf 1433759)) (node (lf 12819226791) (lf 136347898544186) (lf 12819226791) (lf 12819226791)) (node (lf 103367511432038939215151126) (lf 8191291192222633558024) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3490077)) (node (node (lf 10256777031044682629126) (lf 1008911876090232860) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1581209) (lf 1026938371241181270) (lf 1581209) (lf 1581209)) (node (lf 53332690018385) (lf 855765298966937620) (lf 53332690018385) (lf 53332690018385)) (lf 3539291)) (node (node (lf 12819095707) (lf 819754092120686644) (lf 12819095707) (lf 12819095707)) (node (lf 1026932878448541828) (lf 134700912541728) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274597) (lf 909811793030365210) (lf 7047274597) (lf 7047274597)) (lf 10201653374))) (node (node (node (lf 7231862348606289805445) (lf 1032203) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 15637717129) (lf 963870384271835190) (lf 15637717129) (lf 15637717129)) (node (lf 6510223377) (lf 8191075019440519381000) (lf 6510223377) (lf 6510223377)) (node (lf 1720444884563640414) (lf 999895880608448560) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879456909) (lf 14630977626) (lf 11879456909) (lf 11879456909)) (node (lf 3959857203) (lf 119859653066816) (lf 3959857203) (lf 3959857203)) (node (lf 8120967257) (lf 7674539165976971395084) (lf 8120967257) (lf 8120967257)) (lf 3309867)) (node (node (lf 88520954929289) (lf 14362001436) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738356244535) (lf 1026943868799320160) (lf 35738356244535) (lf 35738356244535)) (node (lf 1013431976714698912) (lf 8191048005539336503318) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3482023)) (node (node (lf 123705863954585) (lf 7527136372163099492404) (lf 123705863954585) (lf 123705863954585)) (node (lf 5973270537) (lf 134701986283568) (lf 5973270537) (lf 5973270537)) (node (lf 827469) (lf 8560172043696106668064) (lf 827469) (lf 827469)) (lf 94567060717612))) (node (node (node (lf 352267) (lf 94568201568300) (lf 352267) (lf 352267)) (node (lf 3020251173) (lf 954868679756480570) (lf 3020251173) (lf 3020251173)) (node (lf 14430150867) (lf 8560036922513145774088) (lf 14430150867) (lf 14430150867)) (node (lf 3514795) (lf 1044939574134636606) (lf 3514795) (lf 3514795))) (node (node (lf 12013707411) (lf 1116987273641295900) (lf 12013707411) (lf 12013707411)) (node (lf 169328347742228) (lf 963882478899740748) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101305051) (lf 792710504929165324) (lf 15101305051) (lf 15101305051)) (lf 3522871)) (node (node (lf 85231410240267290920763402) (lf 16643981340) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 175926223028256) (lf 1103473177297993736) (lf 175926223028256) (lf 175926223028256)) (node (lf 1876069) (lf 909809593067552790) (lf 1876069) (lf 1876069)) (lf 3359103)) (node (node (lf 11476967587) (lf 8043744285419708792884) (lf 11476967587) (lf 11476967587)) (node (lf 120410416455883) (lf 5682227753418909384712) (lf 120410416455883) (lf 120410416455883)) (node (lf 2023669) (lf 7010555471708161441828) (lf 2023669) (lf 2023669)) (lf 105562176487482)))) (node (node (node (node (lf 1335431) (lf 1035944471588290644) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 954863182198292534) (lf 15369347237) (lf 15369347237)) (node (lf 112713566560397) (lf 7674512142180183867400) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 882796791127900198) (lf 8523800679) (lf 8523800679))) (node (node (lf 81605370723245044590002182) (lf 123155503644730) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 7449485359) (lf 1026940568519524410) (lf 7449485359) (lf 7449485359)) (node (lf 1098995421161226388) (lf 882780299661443080) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3162391) (lf 130849266401350) (lf 3162391) (lf 3162391))) (node (node (lf 117108257235077) (lf 105557411708956) (lf 117108257235077) (lf 117108257235077)) (node (lf 9076653868811560468630) (lf 9150611997831264501844) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195679) (lf 7674539170375017906196) (lf 123710025195679) (lf 123710025195679)) (lf 3375445)) (node (node (lf 6375612447) (lf 116559775957036) (lf 6375612447) (lf 6375612447)) (node (lf 5704818755) (lf 1103473178103300116) (lf 5704818755) (lf 5704818755)) (node (lf 131407277777123) (lf 765696604954247194) (lf 131407277777123) (lf 131407277777123)) (lf 10201653306))) (node (node (node (lf 2483200005) (lf 15033171979) (lf 2483200005) (lf 2483200005)) (node (lf 127005875298467) (lf 864791192469504054) (lf 127005875298467) (lf 127005875298467)) (node (lf 6375989319) (lf 5903651732698609958920) (lf 6375989319) (lf 6375989319)) (node (lf 206716307046488) (lf 1044928579018211370) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 1187857) (lf 1008922874964869204) (lf 1187857) (lf 1187857)) (node (lf 35737416622125) (lf 8265060184905422045248) (lf 35737416622125) (lf 35737416622125)) (node (lf 135254360342678) (lf 1071931485487562760) (lf 135254360342678) (lf 135254360342678)) (lf 3244321)) (node (node (lf 118208171548823) (lf 105561572507676) (lf 118208171548823) (lf 118208171548823)) (node (lf 1116998272919437464) (lf 14362329174) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 1585320401457315920) (lf 882786896731209748) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3342687)) (node (node (lf 14966841503) (lf 8264961099116549947444) (lf 14966841503) (lf 14966841503)) (node (lf 5839118407) (lf 1103478676735262756) (lf 5839118407) (lf 5839118407)) (node (lf 15638257893) (lf 747685503771656224) (lf 15638257893) (lf 15638257893)) (lf 116557292929052))) (node (node (node (lf 319495) (lf 105563317338140) (lf 319495) (lf 319495)) (node (lf 1044931881714614408) (lf 8486511180285328752694) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 1008921229322190992) (lf 7231862342004387381256) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 17249018081) (lf 882809986475393086) (lf 17249018081) (lf 17249018081))) (node (node (lf 11879587985) (lf 1035951069798908000) (lf 11879587985) (lf 11879587985)) (node (lf 3959840803) (lf 123158187999296) (lf 3959840803) (lf 3959840803)) (node (lf 52232909840411) (lf 7674566187574735667212) (lf 52232909840411) (lf 52232909840411)) (lf 3244337)) (node (node (lf 10805780629) (lf 14630469660) (lf 10805780629) (lf 10805780629)) (node (lf 69823350956079) (lf 1117015861346893920) (lf 69823350956079) (lf 69823350956079)) (node (lf 1859683) (lf 738672808166719510) (lf 1859683) (lf 1859683)) (lf 3506547)) (node (node (lf 1008894837821472912) (lf 8265006135112823734324) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 5436383241) (lf 134703328460868) (lf 5436383241) (lf 5436383241)) (node (lf 69826438291535) (lf 999887084515278880) (lf 69826438291535) (lf 69826438291535)) (lf 12080701492))) (node (node (node (lf 1400971) (lf 981883685014552628) (lf 1400971) (lf 1400971)) (node (lf 97318390292621) (lf 1035933474257109050) (lf 97318390292621) (lf 97318390292621)) (node (lf 14698602707) (lf 765686709349597192) (lf 14698602707) (lf 14698602707)) (node (lf 3211529) (lf 107758045675588) (lf 3211529) (lf 3211529))) (node (node (lf 14161207443) (lf 918833285130780700) (lf 14161207443) (lf 14161207443)) (node (lf 12148056213) (lf 9150593979034708475980) (lf 12148056213) (lf 12148056213)) (node (lf 15101305037) (lf 855760900920426508) (lf 15101305037) (lf 15101305037)) (lf 3506491)) (node (node (lf 981871590588432522) (lf 9150395803058917769260) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 12953575585) (lf 134699301781512) (lf 12953575585) (lf 12953575585)) (node (lf 6778560549) (lf 1044917583901933590) (lf 6778560549) (lf 6778560549)) (lf 3506559)) (node (node (lf 12013854883) (lf 8265123228703135580212) (lf 12013854883) (lf 12013854883)) (node (lf 14698520779) (lf 7010393326728413020168) (lf 14698520779) (lf 14698520779)) (node (lf 2023651) (lf 855774093852000292) (lf 2023651) (lf 2023651)) (lf 475143))))) (node (node (node (node (node (lf 548869) (lf 954868683179196480) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 9150593965840568942644) (lf 1351717) (lf 1351717)) (node (lf 5167996997) (lf 8559919828922833928200) (lf 5167996997) (lf 5167996997)) (node (lf 1728691) (lf 1044925280483328036) (lf 1728691) (lf 1728691))) (node (node (lf 81000834017446539126980612) (lf 100065759150134) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915728511117) (lf 981896874993221690) (lf 103915728511117) (lf 103915728511117)) (node (lf 8043744303020015894674) (lf 792708307113869320) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195149) (lf 999906875724726340) (lf 3195149) (lf 3195149))) (node (node (lf 29139004465171) (lf 12080021532) (lf 29139004465171) (lf 29139004465171)) (node (lf 65424633159703) (lf 13691240524) (lf 65424633159703) (lf 65424633159703)) (node (lf 69825498701915) (lf 999876089399001100) (lf 69825498701915) (lf 69825498701915)) (lf 3375425)) (node (node (lf 18143888236557) (lf 819749698637578284) (lf 18143888236557) (lf 18143888236557)) (node (lf 17248559281) (lf 1103509461182251016) (lf 17248559281) (lf 17248559281)) (node (lf 1099005867797004452) (lf 1044917583902081046) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 105562176487435))) (node (node (node (lf 1597587) (lf 981902375571374166) (lf 1597587) (lf 1597587)) (node (lf 8412526040113556504708) (lf 1035927976698921014) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 990906280989769924) (lf 5903633718300100444168) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16712130791) (lf 1044926379994955814) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695889) (lf 954868684320047168) (lf 1695889) (lf 1695889)) (node (lf 7449468967) (lf 1117015860944044090) (lf 7449468967) (lf 7449468967)) (node (lf 65427317923927) (lf 74772696842248) (lf 65427317923927) (lf 65427317923927)) (node (lf 3326231) (lf 999913472794493008) (lf 3326231) (lf 3326231))) (node (node (lf 954862087250813074) (lf 475164) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 2039991) (lf 8412697199984778100822) (lf 2039991) (lf 2039991)) (node (lf 1008928926708973774) (lf 720657310145576980) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3359063)) (node (node (lf 6375596055) (lf 123156845821996) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182403) (lf 1103478675795738646) (lf 125908377182403) (lf 125908377182403)) (node (lf 9076870068535266394278) (lf 855768597501820954) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 119856969080922))) (node (node (node (lf 13221568645) (lf 125352782102539) (lf 13221568645) (lf 13221568645)) (node (lf 15637815463) (lf 8265096208204882935862) (lf 15637815463) (lf 15637815463)) (node (lf 16040730831) (lf 8559982879317617229832) (lf 16040730831) (lf 16040730831)) (node (lf 2105589) (lf 882802289893998640) (lf 2105589) (lf 2105589))) (node (node (lf 3288473609) (lf 981902376712224854) (lf 3288473609) (lf 3288473609)) (node (lf 1369129474381430800) (lf 9150539929242110165056) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 66526426882133) (lf 666609716570521612) (lf 66526426882133) (lf 66526426882133)) (lf 3211559)) (node (node (lf 7895918115861830975622) (lf 1035944469373550620) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1414164371814563866) (lf 125358956118106) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 123710025212113) (lf 909808494495481876) (lf 123710025212113) (lf 123710025212113)) (lf 3539297)) (node (node (lf 53330676293661) (lf 918833285130829876) (lf 53330676293661) (lf 53330676293661)) (node (lf 5973270597) (lf 1103489671985922086) (lf 5973270597) (lf 5973270597)) (node (lf 16040681643) (lf 7674701306558673305632) (lf 16040681643) (lf 16040681643)) (lf 229387))) (node (node (node (lf 1122313) (lf 125354526933020) (lf 1122313) (lf 1122313)) (node (lf 11745468587) (lf 1026920779055136822) (lf 11745468587) (lf 11745468587)) (node (lf 5839167571) (lf 8560027915313891016712) (lf 5839167571) (lf 5839167571)) (node (lf 3195139) (lf 1044939574134489150) (lf 3195139) (lf 3195139))) (node (node (lf 1543675923) (lf 125354527146084) (lf 1543675923) (lf 1543675923)) (node (lf 12282388627) (lf 126456722931776) (lf 12282388627) (lf 12282388627)) (node (lf 122610379350219) (lf 6272640659568023879692) (lf 122610379350219) (lf 122610379350219)) (lf 3424565)) (node (node (lf 32437673631771) (lf 15033171996) (lf 32437673631771) (lf 32437673631771)) (node (lf 105565935550622) (lf 15436071014) (lf 105565935550622) (lf 105565935550622)) (node (lf 15369789635) (lf 792716003695263766) (lf 15369789635) (lf 15369789635)) (lf 3449251)) (node (node (lf 1335331) (lf 8486421107193269551156) (lf 1335331) (lf 1335331)) (node (lf 5973352457) (lf 134705744511046) (lf 5973352457) (lf 5973352457)) (node (lf 131407076245678) (lf 999887084515426336) (lf 131407076245678) (lf 131407076245678)) (lf 963870384875814966)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105562176995392) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773132750418740527108) (lf 1026919679543509044) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5436448781) (lf 6051198663690790535176) (lf 5436448781) (lf 5436448781)) (node (lf 2007253) (lf 765703202024013862) (lf 2007253) (lf 2007253))) (node (node (lf 774698310208405636) (lf 1008906382290452534) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 846773498580123788) (lf 963886874261880890) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531272257522515988) (lf 7674701293364533772296) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3244303) (lf 1044946171204288582) (lf 3244303) (lf 3244303))) (node (node (lf 46731190509573) (lf 864791188308672540) (lf 46731190509573) (lf 46731190509573)) (node (lf 11437512780695877238806) (lf 119860995244116) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 69825364451415) (lf 999876089399148556) (lf 69825364451415) (lf 69825364451415)) (lf 3522881)) (node (node (lf 1279039888305635340) (lf 94566456180780) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 5033746499) (lf 1103473177566429196) (lf 5033746499) (lf 5033746499)) (node (lf 61029942616163) (lf 7674566195271317061658) (lf 61029942616163) (lf 61029942616163)) (lf 1105931))) (node (node (node (lf 872488965) (lf 1117010364392734806) (lf 872488965) (lf 872488965)) (node (lf 10846928735012479320070) (lf 7822284278442500816950) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5436465227) (lf 7231799291609604079624) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 8560289140584953397286) (lf 16577781943) (lf 16577781943))) (node (node (lf 1302663) (lf 1026926278358106176) (lf 1302663) (lf 1302663)) (node (lf 11745452199) (lf 126452293746746) (lf 11745452199) (lf 11745452199)) (node (lf 52232641372183) (lf 909801897425715208) (lf 52232641372183) (lf 52232641372183)) (node (lf 3375389) (lf 1071984262045827160) (lf 3375389) (lf 3375389))) (node (node (lf 1237015) (lf 954868679756480540) (lf 1237015) (lf 1237015)) (node (lf 1482905) (lf 9150593984532266614870) (lf 1482905) (lf 1482905)) (node (lf 1008928926440472734) (lf 7010555462912068419604) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3391835)) (node (node (lf 12819112095) (lf 126455380754476) (lf 12819112095) (lf 12819112095)) (node (lf 125908377182341) (lf 1103469879971020826) (lf 125908377182341) (lf 125908377182341)) (node (lf 1108016365720846502) (lf 936833390257684506) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 1245319))) (node (node (node (lf 11074183301) (lf 16643981323) (lf 11074183301) (lf 11074183301)) (node (lf 11879620745) (lf 8486466144289054965814) (lf 11879620745) (lf 11879620745)) (node (lf 1712209) (lf 7453205256490795139080) (lf 1712209) (lf 1712209)) (node (lf 2007229) (lf 1044931877553094704) (lf 2007229) (lf 2007229))) (node (node (lf 5436219409) (lf 1117010365533585494) (lf 5436219409) (lf 5436219409)) (node (lf 864788446912544912) (lf 9150548936441364922432) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6510288981) (lf 7010456379322219577356) (lf 6510288981) (lf 6510288981)) (lf 3195179)) (node (node (lf 88520954929301) (lf 981902372551442460) (lf 88520954929301) (lf 88520954929301)) (node (lf 12685058221) (lf 1117012562812010586) (lf 12685058221) (lf 12685058221)) (node (lf 123709890896033) (lf 7010456384819777716246) (lf 123709890896033) (lf 123709890896033)) (lf 3285391)) (node (node (lf 10625756967207516225564) (lf 1008905279020417076) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 7047094343) (lf 1103509463463952426) (lf 7047094343) (lf 7047094343)) (node (lf 15973564586) (lf 882793492593016864) (lf 15973564586) (lf 15973564586)) (lf 864785695515344940))) (node (node (node (lf 684626317392527492) (lf 954857689203769388) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131685) (lf 12214845494) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 747672309632122888) (lf 6107619411) (lf 6107619411)) (node (lf 3318163) (lf 8191291221909447508030) (lf 3318163) (lf 3318163))) (node (node (lf 5570224147) (lf 136349643423864) (lf 5570224147) (lf 5570224147)) (node (lf 169328347856932) (lf 1116998269160849472) (lf 169328347856932) (lf 169328347856932)) (node (lf 999920078253867162) (lf 765688908372852748) (lf 999920078253867162) (lf 999920078253867162)) (lf 3408183)) (node (node (lf 50031738724379) (lf 125352782102556) (lf 50031738724379) (lf 50031738724379)) (node (lf 1581121) (lf 1103464381204840456) (lf 1581121) (lf 1581121)) (node (lf 15504007331) (lf 8560145016600784257046) (lf 15504007331) (lf 15504007331)) (lf 3187075)) (node (node (lf 2886000675) (lf 116560312827956) (lf 2886000675) (lf 2886000675)) (node (lf 12101532535098593280008) (lf 134705744511064) (lf 12101532535098593280008) (lf 12101532535098593280008)) (node (lf 811059) (lf 7010528450110397169700) (lf 811059) (lf 811059)) (lf 12214951990)))) (node (node (node (node (lf 1335429) (lf 963886877550231636) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 12080627764) (lf 125905692565667) (lf 125905692565667)) (node (lf 121510062301387) (lf 7231790284410349322248) (lf 121510062301387) (lf 121510062301387)) (node (lf 8121147495) (lf 855775194571587622) (lf 8121147495) (lf 8121147495))) (node (node (lf 647185) (lf 112160387203130) (lf 647185) (lf 647185)) (node (lf 3288719403) (lf 1008923970718318650) (lf 3288719403) (lf 3288719403)) (node (lf 121510330671253) (lf 882780298453483528) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178773) (lf 1044949469739221062) (lf 3178773) (lf 3178773))) (node (node (lf 10182981046450943836164) (lf 12214255644) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819292311) (lf 123159530176596) (lf 12819292311) (lf 12819292311)) (node (lf 105785658228184424395685918) (lf 675621313871790100) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3457353)) (node (node (lf 2214846491) (lf 112161729380396) (lf 2214846491) (lf 2214846491)) (node (lf 15235326147) (lf 134699570364428) (lf 15235326147) (lf 15235326147)) (node (lf 61029808365607) (lf 747682205236772890) (lf 61029808365607) (lf 61029808365607)) (lf 98966248153140))) (node (node (node (lf 1409392645) (lf 1117012563415990362) (lf 1409392645) (lf 1409392645)) (node (lf 15503515811) (lf 8486367065097252634678) (lf 15503515811) (lf 15503515811)) (node (lf 5302214727) (lf 675614716802023432) (lf 5302214727) (lf 5302214727)) (node (lf 1693419988264484952) (lf 8560081977201117233194) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 1695903) (lf 13691453516) (lf 1695903) (lf 1695903)) (node (lf 16040452263) (lf 7822338327135587500096) (lf 16040452263) (lf 16040452263)) (node (lf 135254830145746) (lf 8560226073697495678984) (lf 135254830145746) (lf 135254830145746)) (lf 3522845)) (node (node (lf 10256777044239291965446) (lf 1026926274868150300) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 2040001) (lf 126458199326806) (lf 2040001) (lf 2040001)) (node (lf 53332690018337) (lf 8191210134026410508308) (lf 53332690018337) (lf 53332690018337)) (lf 3162463)) (node (node (lf 14966579355) (lf 7084369478396991160372) (lf 14966579355) (lf 14966579355)) (node (lf 1026937276495052932) (lf 1103503965234642976) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032807) (lf 1044919782925336602) (lf 8121032807) (lf 8121032807)) (lf 100059182235655))) (node (node (node (lf 1105927) (lf 98966247473180) (lf 1105927) (lf 1105927)) (node (lf 1450121) (lf 119858981978166) (lf 1450121) (lf 1450121)) (node (lf 123709085573325) (lf 8560009900915381501960) (lf 123709085573325) (lf 123709085573325)) (node (lf 1720444884563640382) (lf 1044931877553242160) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940557) (lf 1117012564556841050) (lf 14026940557) (lf 14026940557)) (node (lf 3557187619) (lf 9150566950839874437184) (lf 3557187619) (lf 3557187619)) (node (lf 12691900407449987498068) (lf 693631314334793740) (lf 12691900407449987498068) (lf 12691900407449987498068)) (lf 3326251)) (node (node (lf 10805780631) (lf 117656200593436) (lf 10805780631) (lf 10805780631)) (node (lf 69823350956091) (lf 1035951068054077536) (lf 69823350956091) (lf 69823350956091)) (node (lf 1153045214564941984) (lf 720658408449245206) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3359091)) (node (node (lf 123705863905425) (lf 7822284277342989189172) (lf 123705863905425) (lf 123705863905425)) (node (lf 7047012361) (lf 1103509463866605616) (lf 7047012361) (lf 7047012361)) (node (lf 827437) (lf 909815090625691680) (lf 827437) (lf 827437)) (lf 963869285364187188))) (node (node (node (lf 614411) (lf 98966247522356) (lf 614411) (lf 614411)) (node (lf 26941055082509) (lf 963875879145439290) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698586323) (lf 8781397851398063046664) (lf 14698586323) (lf 14698586323)) (node (lf 3547567) (lf 8560289153779092930622) (lf 3547567) (lf 3547567))) (node (node (lf 14161191059) (lf 819754091852234780) (lf 14161191059) (lf 14161191059)) (node (lf 12685058227) (lf 119860458373196) (lf 12685058227) (lf 12685058227)) (node (lf 14832853205) (lf 792710506137124876) (lf 14832853205) (lf 14832853205)) (lf 3359035)) (node (node (lf 85232590831888008332066826) (lf 1032220) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 1103478674856214536) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 7047258211) (lf 936831191234428950) (lf 7047258211) (lf 7047258211)) (lf 3383707)) (node (node (lf 12013838499) (lf 8265105214304626065460) (lf 12013838499) (lf 12013838499)) (node (lf 13893214411) (lf 5903588682303826657288) (lf 13893214411) (lf 13893214411)) (node (lf 2007267) (lf 792723699068698660) (lf 2007267) (lf 2007267)) (lf 105562444922938)))) (node (node (node (node (lf 1597575) (lf 14228185172) (lf 1597575) (lf 1597575)) (node (lf 15369412773) (lf 963870381587251254) (lf 15369412773) (lf 15369412773)) (node (lf 121510062301381) (lf 666607517547266056) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523800663) (lf 882796792335859750) (lf 8523800663) (lf 8523800663))) (node (node (lf 1187979) (lf 125354526933050) (lf 1187979) (lf 1187979)) (node (lf 3154468903) (lf 14630469690) (lf 3154468903) (lf 3154468903)) (node (lf 9003002017000365523092) (lf 8560172030501967134728) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3211543) (lf 1044957166320730182) (lf 3211543) (lf 3211543))) (node (node (lf 117110136316053) (lf 112155286781980) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499317) (lf 126458065109076) (lf 1499317) (lf 1499317)) (node (lf 123710025162959) (lf 693635712381304852) (lf 123710025162959) (lf 123710025162959)) (lf 3391829)) (node (node (lf 2080595991) (lf 9150539918246993887276) (lf 2080595991) (lf 2080595991)) (node (lf 5704884293) (lf 1103478675661520916) (lf 5704884293) (lf 5704884293)) (node (lf 135805726957799) (lf 792718201510559770) (lf 135805726957799) (lf 135805726957799)) (lf 105563317919808))) (node (node (node (lf 4630683653) (lf 1117015861950873696) (lf 4630683653) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 7822338321638029361206) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7449731143) (lf 7231817306008113594376) (lf 7449731143) (lf 7449731143)) (node (lf 17249018103) (lf 855780690921766960) (lf 17249018103) (lf 17249018103))) (node (node (lf 1140957193) (lf 1026937273474383956) (lf 1140957193) (lf 1140957193)) (node (lf 35737416605713) (lf 8486421113790339317824) (lf 35737416605713) (lf 35737416605713)) (node (lf 135254830145686) (lf 8560289124092278980616) (lf 135254830145686) (lf 135254830145686)) (lf 3277089)) (node (node (lf 118209782161559) (lf 13690830876) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638576115739) (lf 1117010363788755030) (lf 34638576115739) (lf 34638576115739)) (node (lf 1585320401457315872) (lf 936830091722801172) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3408225)) (node (node (lf 8191210140627843104918) (lf 100067638165556) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 6912860231) (lf 134701180829732) (lf 6912860231) (lf 6912860231)) (node (lf 16712016103) (lf 747685504979615776) (lf 16712016103) (lf 16712016103)) (lf 117656804573212))) (node (node (node (lf 581639) (lf 116558433779740) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 123157516910646) (lf 1400875) (lf 1400875)) (node (lf 114912791199888) (lf 738665110377365512) (lf 114912791199888) (lf 114912791199888)) (node (lf 17248821441) (lf 8560172060188781084734) (lf 17248821441) (lf 17248821441))) (node (node (lf 14027071633) (lf 15033630816) (lf 14027071633) (lf 14027071633)) (node (lf 12282405043) (lf 9150593972437638709312) (lf 12282405043) (lf 12282405043)) (node (lf 1558297154224275530) (lf 720652912099065868) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3260721)) (node (node (lf 10268876937) (lf 1117012562409111580) (lf 10268876937) (lf 10268876937)) (node (lf 69823216705591) (lf 126459138850916) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913040483) (lf 747680006213517334) (lf 6913040483) (lf 6913040483)) (lf 3252619)) (node (node (lf 1008911880453079192) (lf 105565196386356) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 7047159877) (lf 1103509465208782916) (lf 7047159877) (lf 7047159877)) (node (lf 69826438291503) (lf 1044923081460072480) (lf 69826438291503) (lf 69826438291503)) (lf 12080021515))) (node (node (node (lf 1663115) (lf 1008905282778824756) (lf 1663115) (lf 1663115)) (node (lf 103915460059301) (lf 12885426234) (lf 103915460059301) (lf 103915460059301)) (node (lf 14430134467) (lf 7010555456314998652936) (lf 14430134467) (lf 14430134467)) (node (lf 3227913) (lf 999906875724578884) (lf 3227913) (lf 3227913))) (node (node (lf 12013756563) (lf 954862082686615580) (lf 12013756563) (lf 12013756563)) (node (lf 9002857884217955877012) (lf 125358016593996) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14832804045) (lf 8560145011103226118156) (lf 14832804045) (lf 14832804045)) (lf 3522875)) (node (node (lf 119857371897994) (lf 819749694074175532) (lf 119857371897994) (lf 119857371897994)) (node (lf 12953559217) (lf 1103492968507588616) (lf 12953559217) (lf 12953559217)) (node (lf 13134550210374361710628) (lf 1071939182068809750) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3539327)) (node (node (lf 15235080355) (lf 119858847760436) (lf 15235080355) (lf 15235080355)) (node (lf 14698537163) (lf 7231754255613330292744) (lf 14698537163) (lf 14698537163)) (node (lf 2023635) (lf 855774095059959844) (lf 2023635) (lf 2023635)) (lf 475147))))) (node (node (node (node (node (lf 286727) (lf 963875882433953856) (lf 286727) (lf 286727)) (node (lf 55528894275619) (lf 1008905281033994292) (lf 55528894275619) (lf 55528894275619)) (node (lf 42336231399437) (lf 5534689829625983565832) (lf 42336231399437) (lf 42336231399437)) (node (lf 1108019663920054450) (lf 936838888352776228) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 81000834017453136196747268) (lf 864791194214334518) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 103915460010125) (lf 1008918473160097850) (lf 103915460010125) (lf 103915460010125)) (node (lf 1744981) (lf 8560081958509419560968) (lf 1744981) (lf 1744981)) (node (lf 3244301) (lf 1044942872669519940) (lf 3244301) (lf 3244301))) (node (node (lf 46731190509587) (lf 1116991671687872540) (lf 46731190509587) (lf 46731190509587)) (node (lf 11437260579116744491030) (lf 8265105231896812109908) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 69825498701911) (lf 1044912086343794700) (lf 69825498701911) (lf 69825498701911)) (lf 3408193)) (node (node (lf 15944730714125) (lf 864785690750566444) (lf 15944730714125) (lf 15944730714125)) (node (lf 17248559265) (lf 1103466580496564236) (lf 17248559265) (lf 17248559265)) (node (lf 1099004218327990436) (lf 1071939182068957206) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 112159246352395))) (node (node (node (lf 1597603) (lf 1008923973335646294) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 12214288438) (lf 1368103) (lf 1368103)) (node (lf 990906280989769868) (lf 6051207670890045292552) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 16712130775) (lf 936839987864404006) (lf 16712130775) (lf 16712130775))) (node (node (lf 1302667) (lf 963875883574804544) (lf 1302667) (lf 1302667)) (node (lf 11879702699) (lf 15301640250) (lf 11879702699) (lf 11879702699)) (node (lf 52232775720983) (lf 999873890375745544) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195163) (lf 1044949469739286608) (lf 3195163) (lf 3195163))) (node (node (lf 7822230218758660702340) (lf 136347495383068) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711606425) (lf 119861129461846) (lf 16711606425) (lf 16711606425)) (node (lf 8265145767599913156766) (lf 738671708655091732) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3178841)) (node (node (lf 6375858207) (lf 9150593961442522431532) (lf 6375858207) (lf 6375858207)) (node (lf 125908377247941) (lf 134700241305622) (lf 125908377247941) (lf 125908377247941)) (node (lf 1071984270166999206) (lf 8191210137324945391642) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 123155503964256))) (node (node (node (lf 10000375941) (lf 15436144742) (lf 10000375941) (lf 10000375941)) (node (lf 1368201) (lf 116560447045686) (lf 1368201) (lf 1368201)) (node (lf 14966972619) (lf 6051252706886319079432) (lf 14966972619) (lf 14966972619)) (node (lf 2105565) (lf 936845484885590064) (lf 2105565) (lf 2105565))) (node (node (lf 5435957257) (lf 1008923974476496982) (lf 5435957257) (lf 5435957257)) (node (lf 11879702701) (lf 954868682575216704) (lf 11879702701) (lf 11879702701)) (node (lf 6510288983) (lf 8559955859918876213260) (lf 6510288983) (lf 6510288983)) (lf 3227943)) (node (node (lf 7896026202252887867526) (lf 14227767324) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1414162721943142426) (lf 1026940570264436826) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 141302345490641) (lf 936830092259754004) (lf 141302345490641) (lf 141302345490641)) (lf 3391845)) (node (node (lf 53330676293649) (lf 954862082686664756) (lf 53330676293649) (lf 53330676293649)) (node (lf 7047012421) (lf 134701315194918) (lf 7047012421) (lf 7047012421)) (node (lf 15235375275) (lf 855771896036704288) (lf 15235375275) (lf 15235375275)) (lf 136348502523932))) (node (node (node (lf 1188959098322862084) (lf 1245212) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11611234467) (lf 126456051843126) (lf 11611234467) (lf 11611234467)) (node (lf 6107603027) (lf 6272640657369000624136) (lf 6107603027) (lf 6107603027)) (node (lf 3227907) (lf 1071961172301365310) (lf 3227907) (lf 3227907))) (node (node (lf 1812111379) (lf 15436284006) (lf 1812111379) (lf 1812111379)) (node (lf 819754100241744018) (lf 1035933475868033088) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 122610379350171) (lf 747674508655378444) (lf 122610379350171) (lf 122610379350171)) (lf 3506485)) (node (node (lf 50029859676187) (lf 123153758814236) (lf 50029859676187) (lf 50029859676187)) (node (lf 105565935485086) (lf 1117019159881777254) (lf 105565935485086) (lf 105565935485086)) (node (lf 15369789603) (lf 855766397270605846) (lf 15369789603) (lf 15369789603)) (lf 3473785)) (node (node (lf 2617548835) (lf 112162266251316) (lf 2617548835) (lf 2617548835)) (node (lf 7047094281) (lf 1103509465611436106) (lf 7047094281) (lf 7047094281)) (node (lf 974947) (lf 1044923081460219936) (lf 974947) (lf 974947)) (lf 1008906381149601846)))) (node (node (node (node (lf 1106053) (lf 13691314252) (lf 1106053) (lf 1106053)) (node (lf 10773348923200854310916) (lf 126455917625396) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5167947789) (lf 6124985639985762959368) (lf 5167947789) (lf 5167947789)) (node (lf 2007221) (lf 792724798580326438) (lf 2007221) (lf 2007221))) (node (node (lf 918813498284261508) (lf 12215058486) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846771849111306380) (lf 14227767354) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531270608053633044) (lf 855758701897170952) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260687) (lf 1071967769371164742) (lf 3260687) (lf 3260687))) (node (node (lf 46732801187861) (lf 954863182198259740) (lf 46732801187861) (lf 46732801187861)) (node (lf 11437512784544503480342) (lf 9150566961834990714964) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 69825364451407) (lf 1044912086343942156) (lf 69825364451407) (lf 69825364451407)) (lf 3547567)) (node (node (lf 1279038238836817932) (lf 105564659515436) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6644392003) (lf 1103475376589717516) (lf 6644392003) (lf 6644392003)) (node (lf 61029942616135) (lf 720660608680460314) (lf 61029942616135) (lf 61029942616135)) (lf 10201653276))) (node (node (node (lf 1409359877) (lf 117656804900950) (lf 1409359877) (lf 1409359877)) (node (lf 10847144907794593103878) (lf 7896071254737473241142) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 5436465223) (lf 675614715594063880) (lf 5436465223) (lf 5436465223)) (node (lf 16577650871) (lf 8781650069469870669862) (lf 16577650871) (lf 16577650871))) (node (node (lf 1433735) (lf 12886147136) (lf 1433735) (lf 1433735)) (node (lf 12819226795) (lf 16643981370) (lf 12819226795) (lf 12819226795)) (node (lf 65426780905495) (lf 8560199052099731406856) (lf 65426780905495) (lf 65426780905495)) (node (lf 3391773) (lf 8781695136252470034526) (lf 3391773) (lf 3391773))) (node (node (lf 47832447049751) (lf 963875879145439260) (lf 47832447049751) (lf 47832447049751)) (node (lf 2039989) (lf 1008923972731666518) (lf 2039989) (lf 2039989)) (node (lf 1004422578034032798) (lf 792714904183635988) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3440987)) (node (node (lf 14966595743) (lf 136350985551916) (lf 14966595743) (lf 14966595743)) (node (lf 1026937276964839618) (lf 1103472079396962336) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1908841) (lf 84668301492250) (lf 1908841) (lf 1908841)) (lf 1245195))) (node (node (node (lf 13221666949) (lf 16644137080) (lf 13221666949) (lf 13221666949)) (node (lf 1351817) (lf 117659958689846) (lf 1351817) (lf 1351817)) (node (lf 6510223439) (lf 7674566185375712411656) (lf 6510223439) (lf 6510223439)) (node (lf 1810621) (lf 909823887658270768) (lf 1810621) (lf 1810621))) (node (node (lf 9731940489) (lf 117657945751638) (lf 9731940489) (lf 9731940489)) (node (lf 1466419) (lf 963875881829974080) (lf 1466419) (lf 1466419)) (node (lf 66526963769429) (lf 693631313126834188) (lf 66526963769429) (lf 66526963769429)) (lf 3244331)) (node (node (lf 84122774184073) (lf 1008923970718318620) (lf 84122774184073) (lf 84122774184073)) (node (lf 105565801316524) (lf 125359358771296) (lf 105565801316524) (lf 105565801316524)) (node (lf 141302345375905) (lf 693636810684973078) (lf 141302345375905) (lf 141302345375905)) (lf 3309935)) (node (node (lf 87046201075363972919820304) (lf 12080070708) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 5436399625) (lf 1103489672657010736) (lf 5436399625) (lf 5436399625)) (node (lf 15168258218) (lf 7674728328156437577760) (lf 15168258218) (lf 15168258218)) (lf 11543085067))) (node (node (node (lf 106507) (lf 11543969836) (lf 106507) (lf 106507)) (node (lf 26941055131661) (lf 1116992771602710582) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 7674593206973476683784) (lf 5839151171) (lf 5839151171)) (node (lf 3350935) (lf 8560226103384309628990) (lf 3350935) (lf 3350935))) (node (node (lf 10134659219) (lf 819749693805658140) (lf 10134659219) (lf 10134659219)) (node (lf 169328347856916) (lf 116561923440716) (lf 169328347856916) (lf 169328347856916)) (node (lf 999920078253801626) (lf 8560054939110678544396) (lf 999920078253801626) (lf 999920078253801626)) (lf 3424567)) (node (node (lf 50031738740763) (lf 15435874332) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356162593) (lf 1103469878763061256) (lf 35738356162593) (lf 35738356162593)) (node (lf 1859779) (lf 882787995034877974) (lf 1859779) (lf 1859779)) (lf 3219847)) (node (node (lf 3422871587) (lf 9150539922645040398388) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 5460866824533992112136) (lf 1663051) (lf 1663051)) (node (lf 679987) (lf 765702101304426532) (lf 679987) (lf 679987)) (lf 1116992772206690358)))) (node (node (node (node (lf 1597573) (lf 981901276059746388) (lf 1597573) (lf 1597573)) (node (lf 12148121765) (lf 1116991672091082804) (lf 12148121765) (lf 12148121765)) (node (lf 114912724082829) (lf 666607516339306504) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 8560145025396877279270) (lf 8121147479) (lf 8121147479))) (node (node (lf 647199) (lf 116558433779770) (lf 647199) (lf 647199)) (node (lf 3288719399) (lf 14362001466) (lf 3288719399) (lf 3288719399)) (node (lf 1098999269653364932) (lf 7453367386077380771848) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195157) (lf 122052099637318) (lf 3195157) (lf 3195157))) (node (node (lf 117108257235091) (lf 1116992771199516700) (lf 117108257235091) (lf 117108257235091)) (node (lf 16577388711) (lf 9150593983432754987092) (lf 16577388711) (lf 16577388711)) (node (lf 123710025195735) (lf 7010456383720266088468) (lf 123710025195735) (lf 123710025195735)) (lf 3293515)) (node (node (lf 2214846487) (lf 9150503889449974857772) (lf 2214846487) (lf 2214846487)) (node (lf 14161633475) (lf 1103509461450686476) (lf 14161633475) (lf 14161633475)) (node (lf 61029808136231) (lf 747682206444732442) (lf 61029808136231) (lf 61029808136231)) (lf 98966248185908))) (node (node (node (lf 2483134469) (lf 1035951068658057312) (lf 2483134469) (lf 2483134469)) (node (lf 15503581351) (lf 105565330604086) (lf 15503581351) (lf 15503581351)) (node (lf 6375989323) (lf 8191029983444245594120) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161192) (lf 855777393594843178) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 1695919) (lf 963886878691082324) (lf 1695919) (lf 1695919)) (node (lf 16040583343) (lf 7896125303430559924288) (lf 16040583343) (lf 16040583343)) (node (lf 122060220809366) (lf 999873890375893000) (lf 122060220809366) (lf 122060220809366)) (lf 3178785)) (node (node (lf 84023517546408279781031942) (lf 12885426204) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688345) (lf 1035945570495938646) (lf 16711688345) (lf 16711688345)) (node (lf 53332689952801) (lf 8560145015501272629268) (lf 53332689952801) (lf 53332689952801)) (lf 3211615)) (node (node (lf 12819095703) (lf 7822239241346715402292) (lf 12819095703) (lf 12819095703)) (node (lf 8412670172895966150788) (lf 1103509462792863776) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 8121032805) (lf 738678304516898848) (lf 8121032805) (lf 8121032805)) (lf 100059182235659))) (node (node (node (lf 73735) (lf 100065759117340) (lf 73735) (lf 73735)) (node (lf 1908913) (lf 9150566945342316298294) (lf 1908913) (lf 1908913)) (node (lf 123709085556881) (lf 6272631650169745866760) (lf 123709085556881) (lf 123709085556881)) (node (lf 1720444884563509310) (lf 1071953475720118320) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10805715081) (lf 119856969007194) (lf 10805715081) (lf 10805715081)) (node (lf 3557187603) (lf 981890280339488832) (lf 3557187603) (lf 3557187603)) (node (lf 1794139) (lf 7010483400919983849484) (lf 1794139) (lf 1794139)) (lf 3178801)) (node (node (lf 10268893321) (lf 1008926169741606940) (lf 10268893321) (lf 10268893321)) (node (lf 35738356211759) (lf 136354475212896) (lf 35738356211759) (lf 35738356211759)) (node (lf 1153045214564843680) (lf 720658409657204758) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3391859)) (node (node (lf 123708011454617) (lf 7896071253637961613364) (lf 123708011454617) (lf 123708011454617)) (node (lf 5973352517) (lf 134702925807678) (lf 5973352517) (lf 5973352517)) (node (lf 630829) (lf 936836688792567840) (lf 630829) (lf 630829)) (lf 1035926879402246196))) (node (node (node (lf 1155211) (lf 864790094702706740) (lf 1155211) (lf 1155211)) (node (lf 3288703013) (lf 981890277923356730) (lf 3288703013) (lf 3288703013)) (node (lf 14295916739) (lf 6494019600652427411464) (lf 14295916739) (lf 14295916739)) (node (lf 3383707) (lf 8781695118660283990078) (lf 3383707) (lf 3383707))) (node (node (lf 10403111059) (lf 98959939239964) (lf 10403111059) (lf 10403111059)) (node (lf 12148170901) (lf 981896877409255500) (lf 12148170901) (lf 12148170901)) (node (lf 14832853197) (lf 8560081960708442816524) (lf 14832853197) (lf 14832853197)) (lf 3391803)) (node (node (lf 120407194820755) (lf 136347898544156) (lf 120407194820755) (lf 120407194820755)) (node (lf 175926222913568) (lf 1103486371437723656) (lf 175926222913568) (lf 175926222913568)) (node (lf 6778806309) (lf 82469278236694) (lf 6778806309) (lf 6778806309)) (lf 3408255)) (node (node (lf 15235063971) (lf 117659824472116) (lf 15235063971) (lf 15235063971)) (node (lf 120410282221763) (lf 6051162634893771505672) (lf 120410282221763) (lf 120410282221763)) (node (lf 2007251) (lf 792723700276658212) (lf 2007251) (lf 2007251)) (lf 116557292929082)))) (node (node (node (node (lf 1335435) (lf 14227767307) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 981884780365168694) (lf 15369281669) (lf 15369281669)) (node (lf 114912724033677) (lf 8191020976244990836744) (lf 114912724033677) (lf 114912724033677)) (node (lf 8523800631) (lf 936839987327451174) (lf 8523800631) (lf 8523800631))) (node (node (lf 1187975) (lf 1245242) (lf 1187975) (lf 1187975)) (node (lf 4228243499) (lf 1117012562409111610) (lf 4228243499) (lf 4228243499)) (node (lf 1098999269653250196) (lf 8781532959386884407304) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3227927) (lf 1071978764487606342) (lf 3227927) (lf 3227927))) (node (node (lf 117110136283269) (lf 116553870163996) (lf 117110136283269) (lf 117110136283269)) (node (lf 1581239) (lf 136353669906516) (lf 1581239) (lf 1581239)) (node (lf 123710025162911) (lf 7010483405318030360596) (lf 123710025162911) (lf 123710025162911)) (lf 3424597)) (node (node (lf 4228112411) (lf 117659287601196) (lf 4228112411) (lf 4228112411)) (node (lf 6778691653) (lf 134700107087892) (lf 6778691653) (lf 6778691653)) (node (lf 131407143526567) (lf 792718202718519322) (lf 131407143526567) (lf 131407143526567)) (lf 116558434197588))) (node (node (node (lf 4630814725) (lf 15301640199) (lf 4630814725) (lf 4630814725)) (node (lf 1368229) (lf 112162400469046) (lf 1368229) (lf 1368229)) (node (lf 7449862223) (lf 693629114103578632) (lf 7449862223) (lf 7449862223)) (node (lf 16712130793) (lf 855780692129726512) (lf 16712130793) (lf 16712130793))) (node (node (lf 2214731789) (lf 14228324436) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 112163071557696) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1108007568553951382) (lf 8781695088973470040072) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 3195173)) (node (node (lf 118209782145171) (lf 963886874261880860) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638576050203) (lf 8412724223781565628506) (lf 34638576050203) (lf 34638576050203)) (node (lf 1585320401457250336) (lf 81369766608916) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3440993)) (node (node (lf 1318945) (lf 9150404814656219037748) (lf 1318945) (lf 1318945)) (node (lf 6912925767) (lf 134701180977188) (lf 6912925767) (lf 6912925767)) (node (lf 16712016101) (lf 765699903489130528) (lf 16712016101) (lf 16712016101)) (lf 119852807454727))) (node (node (node (lf 1122439) (lf 117657945423900) (lf 1122439) (lf 1122439)) (node (lf 90067113590792198824411146) (lf 9150593966940080570422) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 123159329751184) (lf 7453223270889304653832) (lf 123159329751184) (lf 123159329751184)) (node (lf 141303889002688) (lf 936853181466984510) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 14027202705) (lf 1117015863091724384) (lf 14027202705) (lf 14027202705)) (node (lf 12148170915) (lf 125357211287616) (lf 12148170915) (lf 12148170915)) (node (lf 1558297154224275482) (lf 7010501415318493364236) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309873)) (node (node (lf 10805780617) (lf 119855223881756) (lf 10805780617) (lf 10805780617)) (node (lf 96114251522628260181950494) (lf 136354743648356) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913024035) (lf 747680007421476886) (lf 6913024035) (lf 6913024035)) (lf 3375481)) (node (node (lf 1008911880453079184) (lf 9150449850652492824628) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5973254153) (lf 134704133701702) (lf 5973254153) (lf 5973254153)) (node (lf 1648378493358686254) (lf 909815091565248544) (lf 1648378493358686254) (lf 1648378493358686254)) (lf 12080734260))) (node (node (node (lf 1155085) (lf 12080840756) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1116998268757737530) (lf 95119232770189) (lf 95119232770189)) (node (lf 14430134419) (lf 7231916385199915925512) (lf 14430134419) (lf 14430134419)) (node (lf 3260681) (lf 1044942872669372484) (lf 3260681) (lf 3260681))) (node (node (lf 14161240211) (lf 981883680853491740) (lf 14161240211) (lf 14161240211)) (node (lf 1499191) (lf 9150611993433217990732) (lf 1499191) (lf 1499191)) (node (lf 1008927827197329612) (lf 909804095509413900) (lf 1008927827197329612) (lf 1008927827197329612)) (lf 3277119)) (node (node (lf 119857170497674) (lf 7084369473998944649260) (lf 119857170497674) (lf 119857170497674)) (node (lf 12953559201) (lf 1103496267042521096) (lf 12953559201) (lf 12953559201)) (node (lf 128108474425541) (lf 909809594007109654) (lf 128108474425541) (lf 128108474425541)) (lf 10201653259)) (node (node (lf 12013887651) (lf 9150566944242804670516) (lf 12013887651) (lf 12013887651)) (node (lf 14698504387) (lf 630578719320277000) (lf 14698504387) (lf 14698504387)) (node (lf 2023603) (lf 8560145024297365651492) (lf 2023603) (lf 2023603)) (lf 1138746))))))
set_option maxRecDepth 524288 in
private def p26800 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x50e0308142829301840a4414b80c2052a036c05f00d9023e03b808e811b01dc046414780c2051a0a2c0610289162630585888b0f182c2c3449f8c1a127a24dc60d0935125e3068496893b183424e417b80f205ea0bcc07902f105fe03c817e8393018c75b40678392019a364c1ab00c205343644f8f80e2039c0c181729f0715bc0144f67883e1172380c0c51f05054e03081ab02a6050a37fc6270c850b0e14c80c905851b367b386cc8a17030402d81e704ea3bbc116435f833e016c1818fb885870dbc16141378a163e3c09b850f0d461c041af450b8a1a142c37f835e9fcf06bc2974fe584ea08327f1c52b0a5a3eae23d84f08d573eac3554fe181ba1172380c7390e013f7e22284268d9701bc0608275006e0202335c00d0cd61b2a7eec0e502613f6e2aa845e9f7b06ac05c4ecd808a3b32347cfbd155508be02d822e81371a3c04d4fc380b63f0a7ecc0df088602e27bccf7901093f5e485835912353f560ec8554800300047e9c05700cd3d2e14e8f4a9ec7026c7b181329fa30c0c0014fcf805a0212349c69301353f3602b81328d131a2404d4fcb84d60b027e4cf4d045d3f1e0ad81228dff1bfc04d47578ee21d5c2f84f8b80ae3e2a7e2c67d0db53dbe061829700053d5e1b782c48007015c7b787390d9608b400580031ead3dbe02b86810d463dba37fc68f0e9a1bfa7e1c0eb033a01cc19f830302e63ee4354c69f0d511a2e006809b0d161992369c7390da53f060f9828c8e231c0c3884f799ef2026a7dfcfa706ed07267c881c89f7b299c1ae8b649f7719f43434fb981d604c212fc33f04bd3ede236850309bd3ed62818b529f670aa41b34fb180e6097a7d7c35506e13eb63bb86f78ee21bda7d5c74d0da13ea60eb85589f4f1d8c384466b8e7219aa339c6730e411186230853c9f4b184c31b4f238eee1cb63b8872c8deb3c8c37a47638eca1d8a348c69101351c763b8871c9f470b4c1774fa181a207627cfc0c91ddd3cae1b88f2b0de93e7679a82ec9f37187428386569f330b4c1764f9785b20d741a147738eea1dcc79c4f95889614aa7bac0cf1ee93e4e130809b0d161b32363c75d0d8d3e4635d867d8eba19f27c1c05b1f053e3e02c809b1ec604da7c6c7750de93e2e018806686d702d41b54f8986460d8a7c3cf350c6d3e163668f670581056602181589f0700bc0334f379e6e18da342c76f0d093dc6039805b03da3dc413086c51f031dbc3664f7f80b63dc27bec07701aa02327bdc195030a026c0418f798d121db43414f77818209d41604f7580ee0104046466f8e22026c33786928d1b1a3404d4f738cda0b027b8c1ed045d198e04d86890cc61b5c1604f6f80ce00040984f6d81023dae15f8f698d0a3d9e3b786d89ecb3d8c04d46df8dbe026a34fc75d0d3d3d8e34f875d0d191b7e3478ee7026119b633686de9e3701dc78d469b8eda1a6a7b0c0590062030c7afc0671e8f026c7a386789ea71d3435546c39ea61b0a7aec19d02613d6e3b686c28d4f1dbc353468b8ede1a2a7acc09b1e8e1ada364c0ef02851a86350874d0d913d5e09880671eab1a6c7a9c76d0cf13d4635c86978ede1a5a7a7c66d0d953d36365809b0cda1a420bec07902f93d2e0f6822c9e930afc04d86d71e8f1db43444f1b808e0232763c0a306d51bce30986551d8618d20c0c07903010d963098ec686c70d9405983628ceb19d437941fd9e361bd20fdc1fb03fa181a7a2c7210c7219ce33987688cef19dc3b94f43868617bc26f4f41881a14fa79fc6150b6a18d279ec16d03153cee39082d30ce61b9c1774f398c26195a789cf130de93cde1778f358ec21b8e3b886e29e671d8431c46718ec619c438483708cef19dc3af86389e6318841df84b09e5f17bc1774f2d8c2618e2795c6770e093ca638f848c9e4f119c26f4f258c3e195a791c6770e0a0dca790c37306163c7e38286eb8eea1baa372c6e506e619c43844f1d8ee63c6e3ba86e09e330b441774f1789ee19423acc7590be11c7e3b2871e9e2b1c6c395c7750e553c4e3ba875e9e2319c4377830a9e1f12c438d87258eea1c92786c6b11e171d943724f09855e09a2783c5fb0bea196c3214f0589ee0fec2124f038c6a3c0629d84618ec61d9439f445988b2029423045838c16160a77fc61f06b20c2277ec4c31df711942454ef9802600941d84ef783e609f41344ef5829a3bce07781209de33bc465883cd19493bc67748cb507a2328a777c2c10d861db436b4eed814202942954eeb86961942774c3e3079632a20acc05f01ae05640364ee78e9a1a82772c1af0a5507de05580b1005107d60fa81f70c0d3b8e06b81ab02a60762770c44b01713b7e27d84269dbb17ec30084b88e6b1db439a4edb89f610aa0f1c09f015a077a0eec1e30142077276cc5491daf110c22f4ed58702036c1664ed38556179225ec4bd0bfa12da768c54f0a9a1942765c5470a8a1942294c07d07223b2a292c529016a1492767c1af0a92110c2954ecd80be03640364ecb8826110420041f983f209a23a3c7710e8d3b262fb84fb0ca13b1e31b8ec58caa3b0e3af8ec18eea1dca0bdc0ff02f53afe75f8b15098a2caa75fc4c9099e2c2275ec6190c713aee23b847900513ae616c835306813ade0fc82ad04793ad62818eb388da137256ec4c708a23ac2564c4cb09a62b22566cacd098e2b72758c3bf07d5) (q (ReplayFast.packedGroup 6 0x1e82872c48d21c70bbc870c6e90e45437e03b807b0519437623a84f09b1301dc03d8d888b37166c30350db815602a403e807b21b340342e64d8984960a3266bccd71b11435e30c90d69a3f34cc0c38cfa99af330468f818719ad432678887789b1343246c450d5a1aa0c2a86bc30b0c72435633a876a8693183c1a450d39b1e062466a50d188be109a867c50509bd433630c82d905de3ba418550cb8c320b641a98f2099a706240c18cd2a193345c0c48ccc9983060c0c28cc0a18f061c66e50c5827a430e23984ba840307fc1008606a1831cb439e853ca17f01cc14a8690a17b016c0f38660a17703ac35450b980ea10dc34450b7818203245fa4cb38a6a14e465950b583ce08320d9c1b302f142ce06d81af017142c60f98268a14f37647308e49214e0e0c1bd8e3ca15f17545b050ad96be17544d750ab8ee61d7a854c06109793c8e8278ebc9afb3c8c26f430f9af635f42c88d5c860f0c1c2f5830e99cb0a5414b8ce48dab1c0c36a50a7835a0aa2852c67d0d0d428e7dd80809ee303ac0ce8f7102654286063842d0d513fa601e8fe8855f01ec15780b8a13f03147e942a985520da27b1c38b0cca19ea354c0591ec505ce0ce81730d5204ca84ec05100511b3614a82bf0d9a3ec284dc29503d209b41305099836203dc0a54f65832e3d9409a509783660abc1b050959e161c22849c4f9092d424623d84ec825703c40bc41258256004c092508f8732122a846c475092d3b661588ed8877316fc32143af875e005c1dc508b8096106c844c3910761421e32185fb0b094216282853ca10713d423a8498a1030fec819507f88ca1c74245507d88ea127283dc355068941d627b86130ac60fec27590750b9141e61d3849c897f18bc25f507788e6126a83ac5d90a02194a839c2d106b20c2a838c47309310d261a48650a0df0e9c2c3506d8ae200a2835c6f920d33c2c7d150678a0213b2832c5630b91418e27b83fb09d5418639e853aa0bf18bc09e84b8a0bb159c014505b8a0a1382794cf290e5d41661578366a0af1cf439f871d0ec612342f48638a0ab0bbc2f58638a0a711d427550518c161942827cfa706e54136087818ea0973e3435650498ac61612823c2d3068d0636038806f038a0632822c7630c71410e23384e2a08301dc06880b8a07f13dc2784d538096023a6a6cd4d033a40fa6a6cd531a9a06946d34d538346067c0d38d529f1f03747c7503f8342067c6b5503d8ad21722721d03b1c920f7c721503b87920f4c72250398082023a81bc52108f613aa274c1b101ee05e20bdc4e902f5155e2ab86470aa5401604090050395019e1b7819900cd40d6191814a8263068c1818130a06711ec279851709d540c607881a902f140be0bc817d01fe13aa816c26d1edd40ae76881dc9f0715c47c15029816607621afc30306be1a841164f4b860603947a586a102610e267b683b087030e241c086508eab0c0c3aa502788e6125a812c4a70265408e23384dc8d87079c7c586c304593c6e0698f1aa04315240f0501f82a2048280ec1b90285406e15582cca0333c7c1b850178ac6160a3aac05b0eaa1a8c7a78f4a9f7b01847de5015817a00b47e9501389fa1942808c33f033e05ca770c1bb1dc12b360f48261159a083a807c1cb0d7a0032806c5e5201715a42e7500981de052a803c2ff1e95401634286b8a0073db41da4ee1856e3b82800c5630b9d3ffe34c86869ffb15a42d44f919f22072a7fdc2d306813fe627e84989fef0bb4371870706e13fd629c81ca9fe73b9c0064ff1814602841b34fef837e05827f6c02707653fae099869b0d293fa624481149fbb04cc35481749f9f056c0ec4fcd85fe0d827e4c6690dc13ee6135808c9f1f15240ef4f8581de050a7bdc04901a20a1c0464f798b020ed233ec67d1fa5024606a841f01213dc67aa8fd29edf0a540f48f8504c13db61ca83930c0d3d867e98f551eb93d5e15b83689de306b40ec4ee98dd61b82566c6c10d9d1dd6060803704ea1dd236bc0c1052e079c13a822d1eb61b5c15f836d1dc52b26768845e826f069c09b477580de3db23b8c06f1ef11dbe02d8fc88edb02fc7bd4765832e3d8212fc07304bd1d7614c8f568eb716bc778475995922b323aac1971fb91d4e0cb8fcc8ea3065c7b7474f80de3f3a3a6c29d1ee11d0e1f28ee882e701c40b9422d80b608b2042c06f0109021e037808684c301cc130417580e205d2040c06f01010fc603a83f0878301741e0423180b608c2099c059026504d602c813482630164098408380de020a37fc6090dfd1c663b287588ddf1d94377470f8ee21c62357c7710d5d199e3ae86668d831d7436046998eba1a62344c76d0d1119863b686608e1b1c3c38646fd8e1e1bf2374c70f0dd11ad638786b48e831d0c3a047318e861cc2390c7430e411ace3a186b28e931d4c3a447158ea61c52334c7750cd11c0e38187508e771c0c39d47298e061ca239cc7390e9d1af63a686bc8ccb1dbc33246bf8ede1afa2f8c75b0be119a63aa85f0801b19a400646678cce0032332c66500191986330800c80cf030c02b80669e97016c7a54f5d81d601647ae4f09832a3e3a77bc07b1e113b6603d8ef69d6f037476c440180fa1002049c0770125024603b80908b0b182c2c242fd8c1e0bf211ec063047909a603d826883f301ec0fc46438c12190a24cc60d0931) (ReplayFast.packedGroup 6 0x107c68c87ef8fde330a29fc53f07aa0f4c6a5853f18124474606c3d3079e351a604c53f07920f4c1e78c091a92351c05880ad00c2017c2a48d3b02c2448460690830a5d303600e800f0b760ed2605c0b1013e11723edc1850fb530266a490e70a2e351c02f8061003a003c2a48d3b1a4a05841d8841f2292331468e87ef830a1e3a29fc11d00be307c29f8c090fde44743f147ef80c2017c3f781609813017c60883cb07a20f1460d8c21182a303c3d3805f00aa0074007851721ce1fbc29487e90762302c60c8c0d0806107c8a48075086a2fbc3b68c089823017c60e453f8a7e017c0308c07103a3072607c05f00c6303c14b8257182107c60f881ef0cd1207625487a28fdf15243f1cc1d0796306a29fc05f183e0184603811d0a7e302c60e83cb0952306c2a488268a7f017c0308fee823b02c404f805f0a62002440e811d08be306a08ec53100121e6429f84d3023a1ec41998f008a7f002440e853e8e7f0f1c64c453f8162027c02f845f1961047626984cd098e1ec4410882d023a44c43f1862f0fde14fc39f8f188edb00dc3b650798c0217ec25d4f018f8e07144054c29877a08ba40ec81d0b5e002461483d3101e3c027ffc2a31fa13de612b8e509ecb08bc17f8ea89e0330a41e9881d00121e64058809f00c6117c71382511c0e00c40f382571ca2031414b87b11fa61b0c19983230cf23aa47ad822e98531e6461484d3109530a60048c289dcb18ac8984c298162027c772481d801202c404f881d18520fa4772c45f1d21333e1968128985302c404f845f1d2920761e983d5001202c404f845f1d4d16ae37182f28b4f16ac2fd85a6902713f4838480f9e0218ea3f4c01d001e3de23edc02d214a020a229c1891ffd0d5e1ab8d8b030e33621abc1890306333a115c63b0ce63bf2004c009016202b41ab83e50a5a44f2004c35707b60f941158453003a003c00487ad0fd21f6c1da8e7a8fd302c4030805f227a05848418ee48fb71f6c1ed83e51cf51f6e1f383e51d321604031806100be35dc7108d3f02c2380c0728f8b0cf21a6c0988e6106f6078a337c47309fa41e2235c6130ca5113e1fd85c880130d5c1ed83e707ca08ac227845300121eb209ac30305463d92004c4a1003a003c0ad8e991cf63764004846b076900260308d77032e018c710801b0ae6160470180311f16079c33c867b0d361afc3a98135041e0024181826b0eca398414e8ef71c7111ae0318e2100c235dc25080af015a44c43179145066611a61b48e6086af08ac228879900be0d5c26984cd0a72131c409882d10421ec462584fd02b641c21abc22b00be3292115c44f08a61e641e583cd079e0f0c425863b0ec21d7c3b4871d1d821bac3a087db103a3bf4245853d0bd217bc235846906ae08ac3d643578f1a018c030805f00aa30a442886570ca6066415185970cde0f02115c78d032e1aa409986a50e220f04199832310121fa411583568fb71144407914d0f32212c1e683cb0c761dac38683c3079e113c22987ad0f1a018c030805f00aa30d46388c9b074e2104199832d04ae094419188090fb6321463187e904120a5c1818663032e0dca0f0c37b03c11dbe0f3876ea29b0f341e583cf00be32e28a5c3551e71452605680190301451e05780ad06f20da28a2c05506060a8c3c18f64a2871b8c17650efa1de18ea8a0cbf318162fbc0c28c0897e72fcc5fa818718752fce0c4818317e53ffe0418fff022944fe3728fa2a27b017c65b83cf1d2d3fde1688ff6a277189c898513980c6017c1e583e518d944b626684c3104d3f267e482ec9d5302b40308d811d220c0c2cb8e6b1eae3aa23ccd12d0f3144de1a8831aa26b1e9c26387a2a26301848614799866a018c8988e2900c2360c05780ad06720c943cc830306d239c2898d131226a44cc03083d31af144d619a913109520ce419280ad00c6388c057879906060da4731513380c2017c65b8c370952329a898c061097a44be19c87a2a25b02c405680610a5a14ac313847b09753abe00c800f024538be058809f1e2e116a716ceaf1c5a388c2c78e2e9d5f3abc74e85911d3d3abe2c985971d5d44ae1ac8f2522530dc4893c70d0ef9449637182eea2470ae412d473f9e161cfa890c7ab077e1e8a1abc3570611447e2df83b4a23b02c404f845e8edf0a5c3b74f21833a067c790511b8c021814101511983ce0a96152822e80830104067806ca22f17842b485a2a22b106c38bc39108010fc61f885df0e721c5a889c059034a1a42888c09f013a0e440278028829b05340a2503789ae05b40be8c409fbb13dc1f990369603067407581831fb926b658085d71359443e06e8554a217442c37d510d80c2017c0eb81608f2b1e3c3cf810f0f29442e39884dea213185431a510788e6441631786069dd7197477550e58bd217ac872510388ea152427690312105440630986349db3158c8008ed90b9143fe1fd8428a11316142c18051211143f631784b4a1f70b8408c82fca1f3141426e50f786b20dca049c04b012543d603e807b201543ce1c6868aa1a302ac04e807d00ee43422f8c5f10e42122a878c5d90ca943be3b086e31f4543b60df818aa1d71ba43b58638a1d318ac25d50e789f241c286ec35d06c933c6138826d19e137ce3b086e31f31337e66f826f1be51e86233848c8f2f01f403c84f521b91e463c88797021e))) (q (q (ReplayFast.packedGroup 6 0x3d9c425865098cb132c2618820909714fc17c8019001e04a409083a721d60ce441584cb1095316e06280631bd2339c0188275188f42943a7485184ba3ae22a3c0971d2e2f8c1ef83e51cfa3a4c6a48c470aa9025e04b879d1012151c74b8e4b07d2095c74e48098fde095c72383e51c911e761e783d507a610f42a38f791d4d10f675582571ca5025e058809f00c6018402a80c5012e0f3c1e483d507a610f43c28e851d4a360c75582510a9e11747048de50806107c01881970f9234323c2c65d015e02b4030854b0a8e37846c0875105fe0c0c1b48e6a887b38a42a38e26812f018c04b8e230a8e304204bc097052e10f406287851d2e380c2a382510fdd1e161f483e50f0a1e360d18fd08f0b196c32e80af015a1e141b4878d18be0c8c3d8478d86461eca04bc297087a031432e80af015a025c3c68c6507ca1b0c17f830306d21e123c6c2970f1a1d9221ec0611aee35e41f285471ae9025e14b80c50cba025c21e879d10a220223cec65d015e02b462d8fd10f39319674b854b1bb1316e0308d550a9635e2428c297018a197405780ad06de1e763c2836905fe1b0a3c2ce5f0a8e398a21ec65b0cba0f941f3913d0866152c4288809109637641b78364844b20e429f805f1e0208943ad843d194a328c65483d7192a1e1432e865b0a96095c6258c810f3a316c1b7880898b7017c05780ad101b322c19183688f0b017c6008b7b18ad10f602f875b1e0210f45c08cb119720f0c2178c9b180209446318c5700c6017c63881e71972018461a80af015a015432e854b04ae3144642819701960a5c3c28c8f06d20bfc11686c70f1a1a323c2c297032e0154181836f045a1e147a6443d80be1d6c78080af015a018c03083cb078a31bc6198cb5193212a462d865d0cb6152c12b8c4f19061e74406843d18ca202a406c0af015a017c4068c6586de0c8c1b48c8c887b032402a86131f4a1d7c76086530cae10f41b7878502691e763ce87b30f620dbc62fd0ab1f49316e600805f16fe315e2ac8c478ca2309e0ad8019001e301617c812098030074007849517f313ec1d842258162027c112845c8fa71afc36c47cd84ea198a3c9cca9078a32723b6c3c51901089641c853f1e0215242a280af015a018c030805f00aa006400784030eda08945fb8793194a30d46388c5118c6326c0cb803f078e32e412b8c85052e032476582f90f92300c20b87cb195a04841358eeb00ea10d41918f4906c20dbc64747c9852e079c13a87c88f97027c007808c8f931dc404283bd0d0e1b1c11747938a7e20e4780876d17ee08942a3854500be1e4c64a83dd0ca2017c65482571902018c636829718ba079c17c87cb00be32a412b8c81013e00640078121011a2ffc13a87c88f970be4031805f18da018461780af015a00640078eeb0256048461f832306be0d8464547938a8a02bc056806300c2017c00c800f078a0f446358c2d18b632740f3825718fe0a5c76582f90f263bac0958121187a0c8c1af836119111e4e04f805f001e1e4c13a808d17f91e4e02f879306660c8c8a387d30f9a1f2c1ac8c8897ef017c5c08bf596f60f145bc422580be09441128b850fa32e041e88b7a844b15247658bf904a20bec05780ad00be0064007801b0252048484983230c0205ec2c1822504fa0a1c1b08c470fa20f141e88c9c8fa3018c030805f18011db641c84030a7e3c042a4811d015a0064007801b0826107c7b38fef1d960be43e8876d04962fd46028129074e089413e812b17ed301600c800f02412fde02f90b7015e02b4031806106460d846238bf7180330d46388c511806310c63d8c27191d1db608e853f10723c042018413083e3d9c7f787d11d960be42a480af015a027c00c800f180204ac5fa82cd04f2048405780ad00c6017c02a832306c2311c6028c7118a232b46018c6318861db46474c4780c6018402f8c2f18da312c5ff8c3f18f2322c613c1851f853016031805f00aa0f446398c55195e30146328c4519261db6151876c97eb017c5fa4c019fde018c02f91228edb01d421a876c97ef018c030805f07a230e46398c55195e31142548297032e01d421a90ba8fa315245fb87d117f30bec00c800f066604825fbc05f1d960df45facc8719020f4464247d186da0ae43e8834b05211f463e8805f216e02bc0308055003609a43c08bf517ee300462e8c27188e317c0cb8bf9086a3d62600c0371ed602125fcc19703a12fde031805f052e0a546334bf580be42dc031806100aa2ffc5fa8c0117e233940cb84351e911f46057805f003609ac1348c5717ee09b45fc47c98f920ce419187d10f9644ce30c91219f0e3c627f7c53f1ece20e478084131d960be47f74c5784de09d462b4fef815a04ac0588fef09260e9c81f852f21d73b9489d85c09fdf006400781289ecf0074007860d0c160ed2780d0a9226620aa6a4c01d001e107424a83b0824f0064007860f0c1a049a6a0d0eb1f4534f66e683cf1b9d20e608e8838983f02b404f815b03b5306e3b08c198dc63c62608c0631c4244e470f4c0f9c060f9470047ef8fde0f941f38e988fdf3a441f48e948a7f14fc02f8c170fde302669e83e51a7d1fbe02f853f182e350403080b1013e44742a48d3f02c20f7c69c8c090f46130c3cf908322923d9c68c87ef1a41302602f80610a920584690801d001e439c28b83b12292) (ReplayFast.packedGroup 6 0x782182c4690a0242a402f83cb09460c1489a882702b61f2a182d0a9060911a602f8501215201846518ca5185e14cc2538827060b154c0ad87a286031404854806106020c141f28d75094e1e8c19c815b105a155c2698826860b1fbc608850100c23a447248d7708620a5c1288c0f060a307c6ec85370f161d92182c0ad013e15442a9865d1f9d0c0628090a900c601841e983cf1c4e36040008e508007049c01985010162027c03080550a9e447400183c907aa0f4c2348301060a34546b28d711b0a211c06282511da2356c22e8d570062100c20f819b0f92332a182c033000612b4280881c86031404854806300c221046af400380661404854806300c2000c71088391ab9000e01981270a9e447428080b1013e018402a8003174e35dc6898d6307be0fa442380c5052e35bc6bd82511da211746ac8d55082600c40cd8d731fa642e433c40038066049c28090a9000620e47244003852e153c0628033034a447428090a900063f4417f83050602212c1f484a70f460ce4196882d1e6e1f52425cd3f17c239844238651105702bc056865d06d1000621d8055034a12b43c480c5052e1a2435486790001153e88e80330a02018402f854f194a30d4256881da15220aa2a7c033103a049c2a7480d87a20f7464a454f8a02211c854806100be212c5bd8c81185e129c32880af015a017c32e854f100e312c1b7880d0f45212e28090a9094620aa423c649184e155240ec0330a0242a4030805f182e210460348098162027c22f87e38cba19441bf8554824f017c09387e3182e30741e8825718411f8e09387e307aa0f4c12b8d4a8fc734fc1f482571a850e161c28c0d18110e1602f87e3182d049e0198127070a08923e5c535189d0e1632485010162027c6138fda824f049c112411d80be025c3ad811d079632d2093c033024e0e1405880af013e095c22f845d04960b3432d854f080609ac404881d0a8e0f541e9841f1bce382c3e58d0e903b00cc28090a900c2017c40e8c35108312b4415481d8066018402f84a307a220b44178c391f4a20743b0832d06461b8c3ea8f190fc9202604f80b108ba1404854806100be20246528c2f1073129c41548098806151420f880907d2380c6ec87cb1a0520266ee8e051a0e1f2e06180311f163eec04245458a8a39ec1f48e7e8a8b0f7c1f08e98824f1404058809f0ca2049c7b3815b17ee155422f85448f032f841ef8bd88a8f0f241ea83d31d0d15162a283cf07920f4c740454597be0f6c5ec409787a6025a29fc5012152018402f8c51196230d429b84ad104d0df628090a900c2017c6258ca5196630bc2538826844b0ae402f8257044a1d0c1be880919450df61e883d31969089608e80971011047602f875b1971025e1e783d51d4d00ce08e853f1072089401983cf07920f4c2a28547079e0f241e9854508d20f5404b8651184e02bc056809f00c20df412582571c16379c6c280310186065c7e9867f0d7a072c16682850256343c0c28db48e27095c743454598023a142a28e808a8f0894019853f1072025c2a38713184e1562389c53f10720894019854707a60f240318061184e1c4c6e88d711c3a40ec06181970ea20a5c7e882ff228e396a389c53f1072089401983d30a8e309c1ea806300c21c4c6f38e2b1b0a395406181970ea20a5c7e882ff228e39ca389c53f1072089401983d30a8e309c03180610e26355c6b28d5f04a20a5c6ad806107a6018c6af81e7018602b402a812b1aa201c40ca8f8b0cf23d6c61486888e2714fc112803307a6309c08e80ad00c6007400787131c22370c17c82510186065c6fb803103ce3e2c33d867f0d7e1af40e581d106da0d3c135820f025615cc6cf83b3030a107c67a47138a7e089401983d3184e047403180c50e2636f412881971bd600c47e9867f0d7a07441b6836f1c2a02bc056806302560d846cb82ff1ec11c4e112803307a6302c20184130f02107c13588470e2601d46844781844a00cc60587cb0f02212c2ea8840909714fc00c800f074e0be409447818162027c3c0845d108f0a5c1e9840308261c4c66e8d0904a210d43b28ce08e2703140168c468a8f0f241e98469012e1942234cf6717b500ce29f8839044a025c019854707be0f9473c8bdf08d1151e7488be107b639ec234cc0118ad00ce29f8839044a151c04b80ad00c601842a28549109635dc7108dd917c2030c0cb80331d3219442348e49052e1d447e882ff1cc20de47ab85a71d361644423446986fa092c701803100c63884057809f1fa619e433d8f5b0d7e0b340f3826b04f2083c71c85b307d70a747bf4033844a212c41c853f0a8e15246ec80c3023a0fac73d80331fa601846bb85491bb2065c06180631c4202bc056867f0d7a07441b682571c921d441b782ff08d10fae2d78061109635dc41c853f044a151c2a48dd90186018c710844d073209441f58e030e2600c40f38f8b0dc619ec35f82571c921d4478c82770419212e11283e9107214fc2a385490a8a025c4258ddd17ca30143288c87228e3992643c0611af6065c06180631ffe3892602cbe50032003c1918c050ca1320e31790c4909708941ef88390a7e151c2a48545012e212c6e68c8304ae390a641c0611ade2f640318e1b0ea20bfc1818e5918ce0de43284c67815e02b41b0484b813e02c422e88390a7e08942a38545012e)) (q (ReplayFast.packedGroup 6 0x240438003070e44742a4854d0f021f8c1bc454b818a018c0308d771c42398414b878c86f3089405780ad00c6018472183791aee388407287010cf21a6c0988e610fb636bc7e68f5c86f302c404f806300c20f7c6b78e1b01ca1c0433c869b08be01846b785490fb639f46d481a1204908961bc8257044911a623483db07c23a52234ce7907ce39fa229c24b0b090e1e1c383e507be39e21c3ce7b07b63a421bcc25707060de415c81bf015e02b404f806300c200643f7845303b23e3c76a8279064605e41b083871a9a0fa47128d7b1c763d2c73244538162027c564438780c601846bb8d03214e388405e822086f3078c12b832b8fde107c2a242259ece2f941f08bd883c7027c007808e8013021c00481e31b8208941f48dd8844b095c6ee422183463ffa0f1c0030012021c056801903c6088400180870012018c6dd87010d0219b414b80c5013e003c7e5808c83c701846aa80e500c636ec38086790cf61afc34b8685018a00bc08a848703c6375c1128dcd07c20e741cd8ddd010633641288db7217a01d43c384171ba9089600e800f0762100c20f808319b1078e0318dbb018a027c00e800f089a0f6c1f38d3d1bba1fa41d883b51b6e100c2b981e70106083c7dc8cd88013021c03081e306f2089400481971aea0f946bb4009810e000c061802f00c601840048e1f1aea391c07287010cf20cac34d85310ea611a47484009810e000c061802f065614c4004422583c608921bcc1e3000602b400c818306f205e46d64379803202b4001808707b60f9c0bc837886fb006414b82a3036638f21bcc1830186027c031806100aa003c1ab8d951a9e36a46d8808f032e106c6d5825700ea10b46ce83378e020a5c7a341e3815e02b403081e3032e06646b3833706f20d9a19bc1e3032e01840cd8d79174e3b2c88e41e38162027c22f80870006030c01781e30cfa1aea0f1c531010e000c06180ad0032072c0f1822182f20d5a0f1c18300be040c056809f00c20064007808f083e105c0f18337030240cc1108bd91ade3b2c73e81611cf6129c3d1422187be2f8404f800f011e105c20f84fb011a040c030805f1d9613ac0b0849f0c0a1e543cf82fd073e08843d443379b520f7c6d741e3813e003c0468183018600bc056806300c2015400c8281050e05e46d58d911b3236a46ca8d4f07163e2c07281e30cf5021e02f800308a6021c65240098a6e0022089c1890225078e03981ed0cc9044e05f8082810f017c056809f003a003c3b28487099a12242688c950762044c04384fb03be076c19b883c8227017c0308103015a00640b088190f461e9c61f84bd0a2e0602043c05f16f6021c328838703c6152c32d90a91059021e02f80ad00320dfc3e5878b00be018461780e502661a7434b8685003a003c1d8840300c631b404f8071010e2ffc845841f011a32846518281050a10b4640837d019a42ea043c0e5006a061c043811304d60ba41a7476580be040c05680190aa61d940c08c3e8ecb017c08185530eca2ffc04f800f011e1eec3fb882502da1fe23fbc813102e05b43fb47bb8f7a204c3dd481980be01840818c4b02c2060c3c7476580be018461780e5229230fc0ce8feb1055154e0309083102a12f428085170f3214fe40c84d31041114e001805f00c230bc08180ad003214fc2298ca3194a1d0c25384cb09860f5c6538c950e7e1d942ac8553103a322c3c5805f00c230bc072806318da04c434e86971f020a8c04f800f10562ffc7bd808d050231741358c7903ce097a415c035030e045240ec37f015e02b41b347db815a00640bc47cb80be018461780ad003206743c5c179187d154e39f805f0aa51d96030805f0c82152c0b087b08e7f007400784f917f1154e5bd865088a7000c02f8061185e14fc2a98c4b01ca040c058809f08ba100c27d8ca502c2130c3cf849f083e2ffc01a80bf08a5154e02f8061185e152465384a71949153e300849c8a7f017c0308c2f194a11a625384c709961e6441e44218c5616a21bec29706f90e161e6873e86fb0a7463b433186061d42195cf911fa50c1613a808483c3144c39d86a4824f079c11640338ce618ea001c00300661404854801d0032003c09384fb09f20ec40f0830502520cb409143018c2e18e20f0c019001e078409481230662319440a84d11059078602f81e1182e0f7c69c41e187a60f1460a4127824e000c0198501215202c404f806100be116c20e84fd03c20c1489a830102c20cdc0f1430580be307469f83c91a75078600181270162027c22d86470c96193c7179149084213f420e8403089a00cc28090a900c2017c00c800f183e3abc094833106560c040f08305095a30d41e48d70860b209c40a87bd105a201c82b81c50a850c068968c651029078602f8ca51bb2340c6d780c30fb5049e00180330a0242a400c800f070a049c60f81e106fa0c047488dd907b614dc73d87a7092a333a180c061225a0f7c1f28e791aea1254253881483c314040938c1f2152017c0f0912d07a60f2c25183c5102a125464c41e1823a1404854806300c214fc1e78e271b0200047bc41278032003c2ab84f91f8d000e01985012152018c030805f024e000c1c2830108d210ec08e8305190a32c461a8c71019a0a5c256878904a2444c6318f4f03ce08b417f8303191e0784415855083c302b404f853f02b6) (ReplayFast.packedGroup 6 0x79c1bd8f64815f00241e783d30f0a1e72000c0950006001400483c9005e0f4c072810300c6018402f8055000205843bf8083015e04bc3d190e70a2e1e7c3d987a508ce122c38d872b09ba137c21a838d033a04cc34e86a50d4e199438883c10c36157c0f886691b7a0b6c784412f80060014004805f0206018400081610efe0f541e483d300c601541dd812f1c3a1c4c6e8903b0186065c19b412f80120eec1df8003000a017c0818061000205843bf83d307aa018c02a867d03c633746f38dbd017a095c6e18701052e19e47ad8689025e08c20f1c7db00be040c03081610f1e04de0c4818319a902c602f810300c205840568019069205e43cd878f0f2a420c3d2816d21a502be00483d30792000c0818e850f0219f405840838a0212b485487a2800302540048005000603940818549215200043c0867d01061e8c25680b0800302542a490a9000a00241ea83c907a6018c70e8e850e26000481d40838006040c04a910d0a9242a40df8531001200141e983d501ca01543c0867d0162069421d84ad010602bc3c488070d4a1cec31d85130a2a1dac386837306ee0d641ad8355018a04da058c00907aa000c01783d300c63aac7148d0d1d4210f4037838d0e0219e485e82511c1102be256832a812b002404a80af0a0212b4854832b0f4502be0048095015e00141e98003079e0394081806300c2017c3cc87b102c206fc2a087450e1a447408e8e270666202c12b8e510e0219e434d813106e502be41e80af0f310256058809f08be0252057c501095a42a441340958006001400483d5079e0f241e9810300c204747408095097a14040f1880f015e1e9a0f1c061097a02c4056837c815f018c713801d001e0ed419983230b761f9c7548836812b002400283cf07a60f24740811d07aa000c08180b1015a00740078095077e12b42578ea50c6a149c3b490830e820ed429d85bb106d0256001800500120f541e783d30206018402f88270f4618ec0b08769037e1d042a140058012000c081805f03c60f2c1e284a9000a326404a80af104e134c1bc40af816202b4030801d001e12f405783b106fb420c2954379865644d204ac00903c60f141e5805f000a326408e80030952040c04a8379225e007400790e7223d0de602f80ad00c220b425e85170f8e20d481b8800812b00240f183c50796017c0028c9900c631bc08e800307a212a408180ad00c200642688553012a12f487385010f3e1fa4411910d18c2317c402818103ce0d6c1af8c40812b02b402f88250f7a40dc3fc40058006078c00483d10952040c0318061000a06fc04a83790a9a152488690a9100e0ce441684d1102a12642fe860506fa0dcc1a8831b0fca0d64417437d8e121d8c7d2882e86f302c404f845b015e209c269832b867220b2057c061097a204c28087990a7e1334268883c812b01843d184bd0a021524195400589520f14072810300c2017c0b087a3097a14041958517015e31240cb81330d3a1a9434f86850e221aec04a8004815f19f48a480ae86571e9c3cc84d30f6102be02f8bf30f1d00161e280b1015e018c02f8c6b000a1eac2cb85e5193d0016058809f00be162c1e0845d000a0e342018113192e105c5fe409580c212f41e280ad00c6017c00e800f012a0ef43d58ee50c561e7c25d84cd09a218040e587b10b52060c2dc817b076a30f20f1c05f0006040c03081e302c21eb2112c1890f1d078e004800300be089408e8cb1078610bc64d837906560df41c180e500be015436f806f00ea300c656841b03c50e0e02f819d0fb6310a195c05f00120894658800301ca10bc195806318e202bc05682ff06060da4647437980c6017c638829706f10df602f80cd06f3095c642432b80c6017c638805507060dec6428c8f052e033418181a30dbe1dfc1908782844b002400180b1013e117c07280ad013e017c00c800f0a6215248548cb7034a10ec25680830d4a1cec3de851309ae0604621818709b6300c6568417011d021e2fe86050635020e0d284ad026500260048087000602c404f822506f20cac72483e507d2391c726845d0cfa33cc05e802f0806020c33d8fd2810702f40308d6300c6383c01780190d0a020c12881871bea36741be86c303660c0c71e432b86f200240018087005e007400780c5070e0cac33e8c11052e1c0433c867b0d023d6c35f866d04a2303c0f3822f0b16152c1da85730ecb09dc107454b83c602b404f800f074e023413582bf06da076419c85c08657027c007832b011d0e1e3b280e5018a040c056806300aa0e1c3f787810a960fa47128e8d052e1c0433c869b026239941bd8f8f0eea3a722a5c0c5015a018c02a8e210a963a2414b870106f619e47c787751d2d1e0600e800f082614a484183b0870f1d94062802f0f02304438086790cf61a6c34286bf04a2303c1c38d0107ca340a1c3c1e7003a003c1c382750806083c2b983b28f0302c404f845d0826100c062802f1fa619e433d869b0d0a094462d8297070e3adc3c0438780360214182826b04de0e1c77b8dee8f0301546828cff0eeb069485c4765818a00bc0308d7707ca0fa46ba8fd31af619ec342867d1992302c201808504ea09446ac467d813e003c20f808e810309d40f382970eea02041b686870d821b1c85a822d05d20bfc19d408184ea02021c3c0611ab237ec072813086f3)))) (q (q (ReplayFast.packedGroup 6 0x2ba2b6c56d185912ce3928ec108da14342598657025a44da643c3a109391e0e3098782823b0a5408e40cd819a0a6c3314b6d8c322db2640c7250ebd31e6870848e986730cc3704c7785a23f22633c61d08da14346be865698cb2d2c7db8b3a98b714fc78e8836918b141428388c498af42541774c47814a14b2620cec50c7130fe05a845a987b03ec0a34c399d8243c261bc47d0c0d30ce39584de98631134280853a985b08d42d44c2985a20c2a613c62d0b51309630c8f4505b5308e00a80270761308623390ce983f133452f4c1b85a2186418446c98d9212da502cb2d140a13344f74b2d89a613444f54a4589a22912585c8df099a2302583cb07099a134c5854b07960e13445964b07960e132c58b4b2d89862cb2585c4c71615305e30986190c2a29a260ac5670426161a608c5bb0c611f6e7db85030fb514e626588c68a6714cc73685391b9114ce29a85331b8914de6e38e6b0a6e39c2607c075214130362b38202981744a432a443d8a1a10f2604c50d08d51e762b0879c900f11b44034c0789ea42323cdc4730f35202640482f2980b071429e47f98a0a1fe2600c4510a750f8e1f183dd07a239e2594c50d16512ffe2658b2897fb13d423a849721060e445fcc04f07652fde2b382130b092fce315860697e3071487b46718ce218da5dac3591fed2db616887571e652d9e0e2879e964b438c2484ac98a0e194a2c4c5890b0a0eac82e484b906e09dc1b8484788f643f2412c62d10492106072812e902f205c75e483d8d6643b240ec615103920e60eb8554906f0b441764835899e20be08787a8905b0ae4144482b899e1ea2413c4410aa1209611c85a88f5343943d4479f86b21e7a411c10f21ca1e32410c163212120762d8863690373cbc247481984360a2240bc2d11f3910ee21d84bc902b110422f480f9f460bbc1688a229017071446c477586961dd23c6c78d0c71202679a863a900f143426e4805816a0da2400c5e90cad1fe62838b248fef1be430990448fdf03c409047e9a06215523e4c0c10f911f9e1ac8f228fcb2d942d98b608fc705b482347db8e5a41823ebc1bf06e51f567df86388f97187c1ac86548f8f043c3d947bd83fa3fea3ddc3551f4a3c4c7fd47b39f461ec679a8fa48e7f1cfc3bc47ad8c0217ec25a47ab9e3a19523d4c6390cef1d84371871d0ced1e9e2f7848c8f4b037422f47a39f3a18ea3cfc6e51e311e762dd85828da716fc369479b8c4e12d23ccc24f04aa0a423c7c10f10d51e362d5876086b711fc303433786b60cda3c5c10f10b51e262828c5e8f0f133c2484785a08e07f47cc4783a15618e23c0c355152d1dfe1cf8efc8eeb0b24148475d8b7616123adcc1b1d791d3e1d587438446161a39fc7631f491cee4b9810f163d1c4e0d480b88e233c2c78c4701821e218a36fc21b0b0d1b4e10d85888d87086c2c24689838a062a340c1c515d119f616582908cc319842998539176919de797848c8cdb184c30c89c08cc32ecc29b8bea8b73133c44043f188720fc22afc0bf2009151e6788cde86bf0a8c1af4379889a0de2182c03706090e161ea83848a8b151c2a2455389ee43fa2a6c4f92205152e306910682e703ac0b9425f853e097a2a0c0c90eb9044e01a8112829b06ac0a6453f86b23c92293c0d5011d12be0d78f8e855b02f43a7417b836a05ea0fcc2ad03f112160388073208d114e22582b1017110f630e8652887743f436443c181de004c01283b510260eca1dec6030b510eee17685ef0915019e0178066870f347c6d2438390ba13444344137826e431c6c7437d89f212621bdc6210c2e18745b34379879e11a21adc0970eb50cde04b8cb50e8632e204bc0970fdd02b601680ac854b079c151822c844b033c81c41db88ea13b2058c1b5025502be2b68028815b02f48518fd2813f15bc1fc85c8810700bc84f40818d7e1b1202ac04b011900260ed8eeb03b1000e2cb82a480030184001800900020cdc1e983cf1b024474030806300020024001833707a6357c02f83cf1b020f246b883d51b0a095c6b2867d199602f401781030e7e01546c18549015e05846ab82510312019c6ad80b11ad202041928c6680ab018419b83d3079235c402f83cf1b0219f4665810300aa05841128d5680ab0cdc1e98061079235c439f8ba90a021f8c056809f03b20184031833707a6357c1ea8d85079235c41288d5b03ce140485483cf1b02095c6b282970cfa332c05e81030f0235fc1c6843500ea00bc02a87010cf21a2404181a1210645246a8433780c2017c08180ad013e2db461a83cb078a30cc61687810cfa30c45f8911d0e7e0cdc8548809186e128c1ad882d0cb6155419c81d886b7018402f8c35015a00642688553104a136c0c08c22866f018402f81030a9205841128c24812b1a1c360820e810701547ad822f0b160efc04a87890cc20cb40848082865713f424e42db88ce122a118c6770ca507c626b852683c7095c229412f832e0324354411d9f621b4c85f4095902a0efc40d40838faa0efc3eb4005890a181a000c0030012040c031800507a60f3c04a8001023a389c041910d04ae39440628701052e19e47ad82511c0e1b0c0f38f64810702540048005079e0f4c1e480011d021cfc0318e27023a000c0418ea5015e15647bc80631c4e03940628701052e19e434d8f5b04a204c47038e6b0d86) (q (ReplayFast.packedGroup 6 0x43566aa82511709434e305860d078a0f2c5bc8b7f219f107c1d750c98c1618340178035007a2de45b583af083e2dec1e58b7ea18f107c6a941a383463702862c1d30a3e155285fc64b0c8a074c0dd8554a17742ec5ec83d304b22de285dc3c507be09645bd50b98c323aba58dc25902c1269e30786090c1a281430589a704122c6c2668b509aab3554305860d09a242de2db8b18a16b18243068b1ea157182c47185b111cd429e30488e89417182c304860d0c1e2c6c505810f12d5355630489730c1218343078b1f021e284a462c8c51aaa2382852c62d0635428e2b485ca905b0d4c75c837104ba20b2850d03f1c0302c42754c6198c20f4c7004fed802a3fb284fc0c51f1542360819070a0e713f41d384969b0336040144c2f80ae30ba16ac2d505dd30be02c805d185d026e14a809a9f8b3f147c55061827a12ea790c60d1e41417e282846a9e07185c2818f02a0bb2174191890ea09f11cc8388497009e3fba822c47320bd30962678c24a077439c27c9039809e125a787cefb08ca3c3a777c35d05b20d02573c27501823bba53dc0f101ea13b251acae714f60d7451a4f2b9d720d4c795503789fa127a5d6d12721ed2e2688785508f032b2c3c08b3a970f2e245d68189170d2e260c381831711346668c8cc2a04b3ff42f24d21998a34740c28d249a3334840c28d18812b00dc13a80950609073e0e7901f8d7a1b7280ec0eb02653f662b18fd8a00b347c0904fd9854e3f627ffc20104d1111e22387169fef135c0c04fc59f8a0afa7facff507a60f446224ff598860f546da4fef81de407a0a5c0a1016a117207dc0fb02953f460098fd09fd70b641a14fdb836a05e2366c1e904da1b327e8c02507653f3e013802505ce3db229bc44308b914ce209845c8197032c7fa41b18a6614da07bc0f703613bce0218ef29f9b22cc47081c510d5199e21f84330a750c3602c805b061911be34f866708de37027e5c3fb207d3f260a88fc781de051a0a4c1b70291209e28c882709d53f0e77d867306013efe32d86fe9f730fbc2ec825d0b991cde30285ff0971144e28981750d4e1cda7dbc5d90de51d762b1875c9f630ffc2754f9d80a237127c8c65b0c8519ae262866b1e59364630f8d909f1f187c8648f24801b0e2c01f800c9eff06942538dc09ef7039c0ca81749ef303542208417011e005c2004f6b8ac61b0a7b3c5630b953d367a6870683b713d40ed4f658aee2b3260ccc190eed3d7678e8fa29eb3449c6d44f5786a63d1a7a8c3ef0b913d3637b8f469e9705b47db4f49821e3c627a3c2d306853cd61e48e829e6713f424b4f31821e1242797c2d30cd13c8627a86508cd741fc3b042a583ce19ac152430581820c12715c4f31c550536077814c8f9301743e4413580b604d2786c1951e413c060cb8dc09dfb13e42ac4ef7808601b2774c10f1f453b961a686508763013c1d84ed59e7a3b167868fa29d5f413c31b4c5798ae36a2754d0ab22013a962828f249d43310c6d28d971ffe3542749c07700fa10a2744c07900fa13c26ccc5451936366465c4e7d827e12ea729c23f063536061728d809c9b158441245838aca0e942c145678ace084c11982e30405392e120831a9c8f08cc1014e3b8b42181a00ec5010aa9003e007801d076138e61aa88849c63110422d4c1f948a307a717c47508f206026d5c567042a161261bcdab15d92cde3178c3686f70dec59b47ab86aa1eac7cc4e2b8a2e4242714cf510229389613683709c47145c2aa4e0f874a11dc24e4ded8bd6195a675c26d1ff50d6e315835a8a8f151c7188ceb04ea37b26e2c07d1b8938261ac835512f938161aa83429beb0b946f24def888614b26f4c5fd0b51379623d910485573f8c27742a7854e0aac2e54c3f814230fa0d8c1b1028937161c880289b8303940994397872e1002522c4d314891b9637282ec994302846504dbb8bb2172a26cc6f70eae13641a14db79b3e0dbc6c747519bce32e472a8d850ea238aa6d6c61f20e536ae559835314dd36a61aa837285bb0b748824d9d87fe41926ccc3c719493656075812e9b2320dc77490728ee70d543b94d838c2643547964d778c5a0b943034d499a9235da29cc4d30a713606317835a9afb0b7c170802885cb0b8c1724091809602424d3c9a7099a2672172c2e5005135ee221845a9883184c62042318c2608c26bcc5e9091535de53f835d147135d62288542868b0d5432b8fad0689229e45388b09ae718bc23f82e50c0d35be236850d1e61358e280873e943b0d541ac8a1c983f307c5244d438f96350c32a4d5986aa0d02463c3531145231646288d10a1a231a6aac8d70a06233a6a7c6310c0d3536539835d145935261ac8d4386aa28a269eca4b15263ae456344bf828212fa69cc6ef0ef1347e07980f50c0d29463098a5081ff03fc3034d13835a0d9a686cf9906aa1ef2510c2d305a2288259bc615166d1cfe39f846a914f229426288a69a0f132c4fb4d0589962cea679ccf3118121b6268886c916f134445b4d0185d6123a67fc62b0b4933ce26188cc99e312ec80e84b499cf184c672c6171675337e309861914d933662d88a0e86d3028c0508368999f16cc5b144b38c3a12ca664cc170c690d2632e834899670d641b84a518c3a187c5284ca7a24e1952650c0a50a5d327e22b84550171325e26488c8985b18ac30380af8ad6) (ReplayFast.packedGroup 6 0x2d4c50681c51f461b9c35987411e820642350c5b712d10fae7f583411cf21a841f5514fa05213c28a6c0fd02fd12c6236850d096132062838c0097e7185c23685030c6a32042584a538c32184c529462394a2188c5374be7822e046c01446c9832a2f9a151c4f90d9108b6151822c9593187456444e5879a139228cc60d17e50fde1fb8518a04306bc810482789e6209a80dc6011bd13bce06f901a990f13f464343f389e60fca0a7c14f1de53dee0c18f7a86f718cc1bd505389ea414a81dc4732075431e06a90c6a29313e424f40cd8866033216ec60f05b90dee309837a99e722dc67941e183c2370280ec0d11aa52f9e05f8be69f0f0484092804f180d39e60ce901c826305747c3400b8d3e1b1c0058130996301340904ca580960e4420d83b28a67110429947cd81821f3264ccca519620f4c1e583c5193132966528e7907be0f5c6514e799cf20f9464a4ca5994a39ea8a3c4f90cb61542804c6ef0611118623083009daf3b5c22180a10a5903ee07d90090931451610d9143a0de1804839513d89f21542364d04521ce11cc3644e919f4e36a20e7c0c9039d32966528e9090330d2c1648818a2772e2422e8550a273043c0c55137875e0ed40258edea26b2d2c0b68974a25f2d340b68976a25b111422f5129833606647545127958e043c49d51238b9e172415885e4916f132c45b437f86fe07727c9c0731f25447e191831d024910ee21d85568d931b242aa511d897603bc67850f18a02076a78fcf1f0611426e16c87569a0311ec83146ab8e3a34043ab42eb85d638140738ffb1c0a1aac84d45e78ab6179c87885caa22b38ec887c6011f9544367c787770efa1b8c37b870d1f4636a45808e049be737cc7964f9b958a0c9c4524e3589a63cb22a0c3551f3507ee11c85a10b3e07ec17341cf839e150213fc5631c76330c2a9804904fe38d2883cf391e871ddc37b872d1e8544166998d2f1a2a307469283311a5140a60bc817f036a13aa6bcc0a3205116260118027184616241da46cd9af218e219fc0c906de0cfc3664cd980ea33627afc057052e3d7a881c51d097938067008faa8a4f011c293510181a243fe023808e945f287451750c18a0a430426f50f38b9e0a3c2249114999f333c2db85b516b9333e6678b5ea18b009c13482b1013d3c7641b8f1d0f950cae1d4832a99ef192432790c499df184c5a54ce3804a005c0904cc7998e33dc671826d19dd43b657a85d31689329665883db194943ae2b485630b81438e2399072a1ab043c79d84909dcb183c77250d387fe1722867c30b094e3c92864ceef1f2e0984355c6ab02e938ee1fd85ce9c6b023406a8f049bf3191c2128f7d0851224610d875c910f221c448835906ba224a6f8c0e5054b0c0c1524cc7998e38d41388df8998f09d41378df0998b179422485ce9987158c2c3422d860608b25f7ccc3198a2fba2cfc59f1c7533166628cc304b20f446634c3f882630fa85dc0db1f791f4e3e9820ea13b01cc14f868ca0d73db484e503f83720512005c00b04591b5615082610daa177a3a6c26d0e992fbe5f783d3198938268358f46839f0dbc0cc81ce8b3716742cd4cb19962326c1e78e8099630f0c1e48cb096172c2c26884d311752ab642e8863099e21a2534c8c71c1217545324a35946a2ab41a98a6894cb29945718353155138262ea8a33932228cc1ae8a7893230d641aa8a22930f28d41ac83551449231e463897f130e0d744c848c79c1226141a9898c9123221c46388b2910f221c4484c379a9230da499c4cf13b6133c0878932a06b2b1449c810f13bd265e2e989968f1f1e3c4614f61818a3d827e9cee700193eee064902c8253011c0944e39809e04a2273c1b509ce05f2443ce39110d1e3e3c788829e53119c79484dc815714ac05580b89f0f036477b4c9d94962a4c1a98ac695332a645298353159d13961e783c31939111e1ec8e908833106427284469e9b071479e4bf388e62fca63bc61918ed3c4e81a81609aab1194262848c9a433af47898eb8826f04dc6904bad89fa0e9c74942ab975a14fa055c0ab014e01f403c82aa9a3301dc03d8649051d315e1698c5688d316bc1ea846899b310d4879416982ca05a43454cab8b2632aa1abc3571a310ef62ff83bc994f01f403d85ce97cf06140e546ff8c8e1bfa2a7c4fd074e153c8374519804a120481f8fdb09d50fce1f9851909d52f8e03d807d20011d0e1d6874281a70a3c069808e976f0d3410b828897630d546538da885af0b5c08282ee90830d547a68da88e8f3eec15645ed99b228222bec747228617b42be41ef83ce07bc17646d78c323e1c41b438397aa2f045cb86d7179102f605e8841017a0e0c306810f117d0e0e306860907052106307887e817b355405e80691762183430583b50722096412a815f048e055c5f28be717aa2edc5e48bab00ea10d414b8840976302f46aa825902272f741e28be4817b434c05e8112974f079c33dc297045d044e85d8544817b43241cc8fd30226055475b80bd0cf20f4c34d8ba71efe2f8a089c60d0c160ebc20f840307320f4c05e8bb1172619ec34281129fa70f941e98bde817b182c3068fd307ca0f4c05e8bdf17b2433c5c950d3a1a6355485d8b84a1a743545b8860b0c1235545c285c10b1618341d784030492095c5b98b75052e079c11786c50d0a0c145b590d316f5))) (q (q (ReplayFast.packedGroup 6 0x41e02e817d1a3a01841a5864f0c9a09ac6bc854900123b8c82083671a8e02ec06d8c1d070e2fbc2178d2f005a067c14c842d0ee20ad46a2410582fa0d34092834b08160adc0b68daf020a35e4820875506ce0e1a082c34d08160adc0b6879102fa04941a5864f0c92156409b8f7905020a1c14280d501720a4c6c78db31b3e366c6c980c9007607a402e810510ee21e40e0810719b1041602e810f020a22940e08cd8856f22e4087887a80bf003c886851f02fa0d3409288670696193c324805f1fe20d9c82c81d9056e156409b8f790b99017e007910d0a3e05f428e834d024a0ab4433834b0c9e1934324826b00be156400480bb01ae034406d8387067e1d5620583551c4621da205ca3310e90cfe68e8d151a5e351c60e8bef033e016414c802d085a351415a8771085e34fa15ac40308161c5c69d405f801e05f41a681251d9e04dc03b8f7905020a1c14290c701aa017c05c833f056a173219fc33f054a363c6a88da51b361d546cb42a580e2060c0738d571b8e377c6dc8dd11b7a01641c5803b05490cfe6928d1d1a66018e6938d2b067e34ba02fc12500be018c3ca9104855b0d2c3278649055a1554451d09117110ab6433800f09420d34327864904d6147c0be88b30ab2228c5a688d702da0ab43a981250f1e34723a9c47321250ab62948ecd218e36cc621813719aa013c09080e301de35443a9869d0d0a10241564b4d914622cc007851f02fa219c6c78af782da235a459c00f0a3e4564433834d0696193c326800901a222cc451442d881a10b43b848b38a3e35e41b3854902fa22cc0df8b4d024a1e3c6a38bef1daa2c4486a840d07323b6c57b4b4d837e11cc81d90e702063bd48ad8da502da41547a08b4ca2b7439c08183531daa2964861c62f218545661a688829fab11cc7a04b8997123f528aacf41218618bc19d510d8c9219343278b890aaa0024848c1ab097912de23984b6803b06fc00e500f8192403a82ac3730e0e1c24371876320a93cee79d87a0a01f0d0c1a0816f03d2403a830c64f0c9a19245c4855503520022825c9c31f2e26d27d6d14b1f5a2aa26f6cded1c09021605f8084a0670d4c7f54f7386aa0d4c48c44e99b5232741b9401b838a36a2007c01b0c5e11ec830800e86270c4c25d400f801e22d400d862f08f612ec2748fca9ebb0e7c86a47f78fee2aa20f0c43f03c13a467488f2c9eaf3b1489c4e23821e2292700c56315c716fc3614a3390b2043c44b49db951e249408789ce85d70d4c16c910d0a7d02ae28b8ae28037006c007834d0696193c0554263821e28ca055c0ab15d62c14536847b21023f2c5908b5912ea2ac450a8163038a043c7ab904b031502ae23d80ab14fa2afc51b835d1f96418c0b185011f2e3eb479240ab8156140457140ab81561ddc37186f704c60fec17547e99e02032414b83b99ee61a8a175ca3f15de24f47a489e684c711ec278903302c6098c4e78a8f144e2494551810f16cd098e55489da815714fc51f8a2706aa195c32c83fb0c36176481e8a66803711ec327834d1e820ee41758fdd0c9e0fdc23d8e89069a0d2c324833b20e2388c24b87e9209e38040ae815b0036084420d8413096e148c05580e10516098c05c43b9869a0ee2175c2eb0c9e2ff423d8e01229e3f4424e4f418c4e36ae82784ba8773420c23d862f190612ec0778f8685d7193c60383a505d641c471183b91b550bae327834d05d60d2c32690831f0e158c6b9833a845b0a5c0f38ae7045902ae16382cb0155388e23d8e89159b41c43cfc00117cd003e3cf800f1ed5209e6a9828a801f003c413908294cb237445781c510cd1a065ab868112e5209e3cf800f077311ec3278497074a15fc2c083ad069a0bac744834b0c9a413c0008df5067609245f38267040617fc25d42eb88f6189c8139071075a3fbc25d400f8f3e003c32486270771003e007882705d62a3c2688aae904f0d3450989ed099e280c410ce2b0a2e4242175c00f08060d2c327864905d625cc58f8ae9021e2da462b81bf038a388c5ab42eb86960bac2678f410a02145c56d896516b2043c3d1cf5d22950bae23d864f0c92134c58a8517104e44ea007c79f0806135c1a58821001e2c7c5618a8f22aa0b4c2d7863b16421e8c3b0875f0ed61ecc37b8ec10e1a0baa007c821001e2abc4178924801f20840078a6512e5003e410879f0ba6100c1a5864f04d6086c3ae856322aa16bc169847b0b0e3be4611800f229e3714015882f0f4624dc4b789750c2a0d543dd8671052a2b32175c2d31c0a0bac8abc1831b510bae16983551c0a3ebc8a581a105d530061cc90d490430d34509834d104227b2503c3550f05276e7cb89bc90431e7c1a6856308060d2c32791550b5e18ec3b0875f0ed21bdc38e8ec10e82086c2c38399091617bc4ee89cf142a276c4108e0493b7140428b8c01139a276c8a58a06a2ab158c2c290891db1454e4b48a09163220bc5af4a65873a4352519c1c518ad25b65198a648f3f0d2c1a685d312da3d0428b896915be28245b08b19169e071441a810f0f3e2d7c531832711c54546344904b1551424627484bc92db192432790830fd23d04280896c9e83193c571c47b212213a425b47e99c56145c3f44aa986aa3d1a4b6c5d3069a0d2c841810312da2d3c4b4908302060d341a58adf1412071462b8aa692db174c5718aa912da) (ReplayFast.packedGroup 6 0x472030c34b15d60d2c0078ad3018604f4317806108c612ea030c061069a030c19385010696038c56289d5125a184c169816d09be1cbc39987310e321bf43bd855b208e11ac09ac25d1b75038e030834d0696140449b80d593ba05b407140c3801e14041a6834b01860ce406a412982da119c08ecc331f4504160b68467017d03561a6834b04d6018449b810514620354516410586ba0414562803f1581041630f835d01aa276432b810f1831038e26f810f20d21cba06ac46702da137c39787331e161ad437e8f972096411c7a38a3905a6043c826829f0c260bc438c80371ec9030e51d893b1502278456b8ac7224e119c0b684df0e221cba05fd10b1fd502b650c8f49138501861a58a7c807f05b4883402f9f36277c56a90351e7500360068323007d00b61a689da801b00fc3278649001a15640ea81bf0aa21474280800f19ee05f4250834d06960d8c0ad815502be439c016802f00c2020e60e8d47079e34fa030c061055601964d9890b021e286a030c9d11252043c549402f8a021284017806100be0d4c031ce6b191e0f3c730406186aa36a46d28e6b1ad2323c383870500e2039c08280c70dee3b0432c8657086617ac35482a10681017e4e08919021e292a017cd1d1a66041c1aa835302da2962016c17d00be00b4017890d136a28c4516810f1e7500be1ae8da51cd634cc647802f018e0d7416c8f711f1d017e0be8a7312361fcc3fa89c314ee043c05c8d1d183a34546a38f29052605ac0b38c0e805b2b5c4f08ac7224e3cea00cc1071fad003601f8323001e00fc67b817d001a00641428cd50506364c01b8531069609ac1b18da5005a363c0cc855f017e04dc0a8815d04823a82016c03f069600b200cc03f064600fc0078cf702fa00346cf853106960d8c6d280191b6e00b6257802c8033128413582990032363c0ad815502be34746a88c4301063d540d140198332006202bc211043200a2006c03f0c92193c00680358aaa00b60aa84bc8033032415f901f03a1003601685490a3a147c038805f007e14c4007834d001a015c01a801919ba34947bc8281050e0a1409490c71bbe36fc6dc8dc301c637440f480311ec6427a00cc531007e147c28e8549005a003401a84a1032a030c0308019199639e4351869f1dce3d3c35d867f03a2018c67a82831f163382031c34b213e0dbc6708cfb04fa08fc1b18ced200e33a200cc549007e0034032802d0a62147c28e803500c2058402b805f001e12841a6834b04d601dc7bc8281050e0a1409490c701aa006407180b9052602b40318f8900ae01c46b48e691c6e37f472d8e79071607a40188ff2815b01c47198df71c9e39146b281e91fa639e2031c0c3032a0dbc0e88fc50d76356c34f8e7880c30d2c09e815106c62fbc6998281050e0a14031403580ca003c1a5810301ce00bc0b08061027a436c1b180ad030600d435c86a71e12041c67d8e61218e0f2472d41079ee6041c49d40ad80e237646e3819f19ba015c7bc8281050e0a1486380d501720a4c6ef8dbf1b72370c6e8838b086a07a4062868a806b06540c180c3039500360168549007e14c425080ad023a00347738e7900690476298803f0a9200b405680e700e2003c250834b0d761ae435b869f0d4e39e408e8183026a04f40ab83631806323c140901118f504d661a8ccb1ef20a1c8638d7f1ab635c41c5803b217a091c6af400d8a6200fc2a4802d015a003401ac11d032a060c0e580c9006a055c66582851ac9047662881571aad003636880e7020600b42a4851f00e200fc298800f09420d2c02c812d033a058408e81351ef20a1c14290c70646091c1b182a502e605a46ef8db9001a37420b4c1cb039a03247b98e3e826b058c1a5826b19ba04dc0e580c919ea09e4676825f1f6633ea08ec19d0206058c298811d19ba04dc0e580c919ea09e41418ced03d2338208ec103025a05840ce853106963de41408287050a431c191824706c60a9408e8db9054637da08ec1e903ce3832056c00f0942047473c869f1dce1aec056813502ba300c140828718f607a4631413597de0a041438d2b03d2349a056c0ad023a0674075805900e205a40ae8d25026a0a8e06481ca82d3300c7bc8287218e32b4631800d193504d60388163026e3de414390c71a8a349c0068d3a815b00d40ae8bef050a34ba01acc03050a3212016c03f0a62128413580ad030a0654364855f0d7600d4016869f1cf2047608e815102ba30d208ecd1502ae3072056c549094214c403f8163023a39e46ab815702a2314409b80ac823b01fc0b1869d023a1a140ae8255049e04dc6e186cb1b71017e01f800f069a0d2c327826b209e1d4c294864905461524873853102ba017a083c35d1219017e86384730942017c8748c8306c6041c08e8e79186a355c0c280ac823b1a7c77386bb0cfe1b2480a8c50820f04146178cdd199634246018cfb1a0639e406184350d3e088484e8ce9039233b202fd0c7016235446c78db319aa02fc03a84a1190636bc1b184351b4a04d46cb82491fe900fe1a5834d00be00fa082c19f033a35a202fc64f21ce40ec09080ef08e6455201fc2ad10ce003c1a6864f0c9209ac092910d0a3e14740be805f00c2041468e8d3f00e201740838559026e34947bc8281050e0a1486381951a8a34ac6938d2f1a7610d41c6829503d200fc06481690239)) (q (ReplayFast.packedGroup 6 0x1bdc7f5811109a223f2094c4490801044616c86191e1a05b40c18bb105560784865410d8206439c1a986490c9e0d8c25088e919ee05f40888a1713fe241c3f089ef0c3e04340b6810509123e5c28085110a1e368437e86f70aa2155429490c70efa1c1c0df8da3199a350c1ba840901820a6c3b8411182222c8c087897682230d4c16c861f022236a442082ab0e0e1c1414186f71d82257475c84d904ba179a088c35305b214c40df85550a0214fc8958f8f0eee03240cb8f010dee1a7c7f586bb0506072a084c05f006a01841a982d90c92193c08e816b001e12841a6810902220bbc37086e31d821bac7c687071d723fac242912f0c3e315c6a1853f1b5a3ebc21f82a11b29044650b89ff120e05b47cb86fb0dfa1acc3be8129003a14fa084c05f006a018400786490c9e12841a6826b01d60424088418f877239e2099c64f0c921c1c3bb8373003a452a088c61906a642e431b81bf0ec21d7c2aa86f71d8214047f5914b121205b4500410984d6128401a805f00c203ac2da861906a60b64324864f069a16dc0848111229614042aa81bf1b52432c38387090dee1bbc1f58308822328344488a1082130b643bb87790dee1bbc18483eb061503ae30c835305b2433417786e10dc61bac7c6870718363fac1b98371052e3c3407580c9077204ca030c109006a017c0308501069a2ac44e78c190a7d01861a586490c9e0182084c34d0206439c4ed405f806a0d3408e834b001e00040b58a270c92193c02f8355031e140408881090f46245c52b816d054a2aa2084c355022214c408190e7021104464dc88f5007e26fa084c109021e0a4c52481831f590426169835512221edc3da8917121e184c8a58467021204443bb87790efa1c6437186f70e5a1c3417684dd1b523ebc1c7900e831f19243278555037e063c08190e7137a2454149c10f148605b4420418f86aa315c4dc88f5137e05b479e86130d5a3b043958f8d0caa0d0c83d85d90bde097427183ef0b99017e52c891913821fc402f816d05a63e8c37086e70e563e343598343208e062c0c7825d037e1554443850109be138423383ef08123274520903b21ce1d4c08b85cf074241b20b5c11d001e0d341a5864f0c9205ac1498a2b14b224644e0816d00be3e8c15186e7107a155202fc10321ce017a151c50113820b4c48c8a5902da3e8c370872b1f1a137c1a1846308ce3d0464e429382d600d4007834d05460ce44418353056a3e8c3708f8d05263faa15ac10321ce1e3a156c2d90dc61bdc1778feb020605b487381d085472ac40b5c34b0c9e19240b5829f8a0201820b5c627069a193c0b580350c660034298800f09420d3414f83590a7e187c155912b0eee032437186f705460b647cb8f8f1e1a39e4352869f0e521aec26a81cb020a3ba44fe42a38a7e1ddc371833908163c6443a429f823a00d414f83550672221214fc11d006a003c1a682a3053e0ce409242a380ca0a8c4dc88f5136e05b423384df0e661cc437e877b1bd90a8e16982a3121e290c0b68e05054b1bec37e87310efa200426f42a3821e0ce442b429f823a0d2c1b18035001e0d3432786491a6a147c0be8d17053e287c4d9890b1436119c15186e10e0a1c6c1798373091e15ec0df8cc1144615647bc828120010a8e760872b0cb2195c26e85d90c360fbc81e8a24853f00d408e800f069a0a7c48888f51f461b8437386e31d821cac39087070cb2195c7d7861b121e0a6c23384dd091e0e2c20283f0853f04741a58363001e34d428f817d1a2e05b419c888a85272bdc435428580ee0a2a141c16d161e043c4ff425f86e63e9c7d2411d864604720e8cb11021e28020e6c35518ae0dcc38387050d5e3b0479c812993fe3cf4483411d82e6003c1a6834b0c9e19240d181cd03a20474280886b11ae230c094888283a30d343c741cd869a003c01a8173064a068c0e688e903a214041aa8f390efa1c346d48867056e060c88341d18696193c324811d823a2e220e6c173006a0d541a6834b001e0c940d181250c5e0bfc3278649039a14042aa90a920c22e240538141035a12fc39b8d171a220c6c23f847d048e09041198029182634b40158f60839b0d540e881cd110107463d188c110d223540b6846722162aa20e6c855007e21ea0d1d03b21ce048407790c282e70c8c44f416b88e636aa0b3ca8b0ba62a9a08ec141097900d61a58035023a059c0b986490c9a193c1a6800f1faa439c081903b02d60bbc37086e91f1a1dac0d181d1039a24e20e8c2ef0dd21dac37386b30dc21cac7d2893b15ae3cf40b681bf0aaa140426f85e91e6d068e5408fa514fd05ce16782d105a6152c50c416b8696193c1a680351faa05ac53f81730b6e29e20b5c34b001e00d487381030c9a193c1a68fd5023a059c81d8fa30dc23e340b581a3039b2b54576816d1e8e35246b98c830241068e01a90e70206193c1a5834d001e3f5408e816702d63e8c3708f8d02e616dc4568ad1064605b44b68f4682e716bc0b386c282d716bc1a589390b6e1b0c49a4167a1b615c401a85fb22621d4c1ca90e72076059c014416999de3cda0b3c0ef20f104761a6834b13b9018625e855502aa06ac5c4403580c2193c3248555069600d445140e382da043c7ab403580c2193c324803481ab178c81e4061801e0d341a5850100c222a4452885b1126119c06a40c382da) (ReplayFast.packedGroup 6 0x2d0c0b6816b14be320c46e416b9e3207f4819411d899a1e8208acaa90d122d6a088c841164504368388b16807f0d4c37a9032805b0a0414385872116173a003c10d007e001c016811509a643bc2da85b702220d2c57241118696224456f410d807e001c169802d001a003c7d186e10e563e34088811d021a1ecc79b85e90c2a33bc0b6904709c609741f7900b16a90436007802d007e001c088811d04d61284075800d0b6a16dc08684d102d62c4c52d8c8311b505ae4488b4e821b003c016803f000e044408e8fa30dc23e340068d4119de05b4086411d9f461ba43b586e70d6638d489a8688822300fc0168007001a047408887b312cd047601f802d000e3e8c374876b09a638d431d8f3f023a25c208ac00d06962b6c01f802d000e3e8c3708f8d001a003c4b2810d02da2d02086caa916b104161828f691eed001e0068aa3021a0414016803f000e133c54740078f52247c0e28006821b041401f802d069620ac5394105869629f401f802d020a134c42c810d0ec21b8c17782d11906242a086cf2d1251041601f802d038a134c003c00706ee1f5438385eb2249001e08280070f1a184c5584007838a415414c8579021a18e42f582ef0dce1acc3a0818b032206346028543033e10c420687cd000e0252086c7610ed21abc371874103220b542a1840d012904160e29055053209ac31d88090ec21da43578741031606446028543033e00dc0608431081a1fec3b84099912a174c44e405f8ba62a2a01fc02d001a003c1a6834b0132041401f89cd1386272c02f89c709a6071408a83731e461c2c4d98741021a411208acc8313660d644e8410d8a02301202fc1c5099e415c086403f869a003450181050132003c1a6834b0c6600b401f89d9038a017c08a8501039a280208ad04513720d4c2698f2280bf0264007834d069600fc4ec81c5001a05ac7488a00807f041404c800d001e0d341a5802d02da017c0e28115007e275426787a11e2a3c9a01fc34b069a00b40068099020a003c02f8115038a00fc64189b506ba278201fc34b069a026401f89e0822b07140ba405f9e7a1ac435a86b30e3e1d14385809b00be04540bac50513c10456269853c80bf006c1b9835300be14042698c0480bf017c82289c0820b0264006800f069a0d2c016887510f621f443b816d0d121acc385801b1105026e26787a0813300341a6890109a60d34006890111ee0d2c47c84a104d6026447a835305b23af479190d70ec21dac0e386f70e1a3ae47f58371052a063a04cc34d06462152016c1050136003c1a68099022a00b415b88fe822b0d3404d8105013221e2016c34d001a026c04c887d005a18cc1a585b910ee04544414099864602620b5c9fb099e27a202fc9f106aa017c01f4099813602641a688f5020a26dc00789b9069600344da89bb038a00b40b684cf08ce43044e0413387de0974800409b813602641a58133021e2434191885a826704141a58ac30137026c08180990c9e41c40878a470136040c3279071021e0c8c45f40e786aa097a04dc09b0206193c838809901ce133c82e40e7801a040c32790710132244c4a183230e01026e01682d3001a003c135809b01ce1f0c4b383550c263a445038f2d0a1e37cc3fb81950ec21dac37b84d90e1a0d040f58faf052a03247c940e7805a003c006809b022a25d204dc2d30f7e1f044ab895f06aa3a445038f2d0a121fdc0e181c70ec21dac07381750dee1c347a9834101363eba08ec8910d4104562828a06822316dc2da89611122258a016c1030c9e41c4016410da10a274204cc64f020641c41a6809913b50426081891b1386043c8388a72813300341a5809902060d34327810920e224cc5614109801e0d2c04c8619069a0424086893111f2119c40b8b6d0c7208142bb855b0ec224d438e908f0b0d043608789dc82130d2c04c8ac3020b193c84640bf8a52172204cc2d90c3212841358353017e3af479190d70ec21d7c78086f70dd61a7404c8eb8817f0d4c16c861902060034250834d0c9e09ac83881050dee3ae47f580bf05b218641a981050dee3fac78680e71d721b8c319818302120c2c377870906e2032414a82c10db61b6436e86990d4e1af47f48f7b0396309447e8115007620da084c18301ce01cc37180591e022c0434e86970d7e3fa45028837007607a41078665022a15dc23886aa820b0d4c16c86190dda1c1c184830b06e61fa41b840bf86e6432c3848e790dde1a7404cc3091f02018614e81ed04c1017e4f5850513d100d680081291ecd003600784a1069a0d2c1358531001a00d408e816b00be018416c83530212040c873810d0c32041405f81330dc61bdc41b8eb91fd607a40738f0d022207441758513013243220e8c35302661bdc7f580e70dc620dc75c81e90076186416c81e105060aac0e884d88507193c32481bf0aaa045428086951f1e1a6c78041e186a604cc37188370dee3ae40f486190c9e192423384890d5607440df85550a023eec89541d18c320d4c5d890b9055610fc2c686d4817f1924327810321ce04341a981d112be252c2339135053e02fa0e8c4a10c92193c08190e7020a18641a98363055a0ad408781d10e0e1d8467b84e902da18dc0be81bf0ab2335c86383dd1b4104161a9864f0c9207844848a0113e205b40828feb0a021bdc2aa87070fad07861a985310266))))) (q (q (q (ReplayFast.packedGroup 6 0x1aae23f86a28a13273c50a850913b9145618a8496872716d428a85af0ac61b0c86d90170726160c5fb86ab074e26b235bc4790d59111e2eb89e68727111c1c9866b8b6a2c721c9c5b5088e14542d7901707322d941c9866b16691ad62eb8b048d67267c2eb8af08d63075427544478a2a16bc72643938a2a18bc30590db0b5e158c82490170d4e1b0c5fb86ad088e0e4c15a46ad843e084c01446ab8ac20eb433246a78c16158c6b946a59e8a122a351c62f1cf91a860e28d748d3f141c60241df814a02d40ef46999e5a1dac38687610dee0d546f98ceb1f5d1a5e46c84cf11791a56279865082d705ac59f452388ea13d48a780f109e112fe23d8523097d1a2e0508c468d13309c11d86648d0b183430346838c1a11d4303467f8b6200a2332c60d062a10ca32cd07f0eed144e08f85128bd313f42f38499092e0e843cf45e789fa11dc18a879f0752127a2f1c52d036a13c22b5c4f90c0215ac2d883b3212516c681c84988aa3233c26288c28a2b14542a885b10646239a2dcc0f102fd164e286914a8b1b118c1be45898baa23c22afc5d5136115462d785691049150e28b8846818711b406145158646238a289c1190051144618a879f06f9143e7cc90951f5d14261aa8c408607141c18144e986ba3a94282816d1e85139e2338c791f45139627d855889c30d747608f8d1e4a14047f5816303b5136627c8eea895f17842f180b8891f0c5424c448d94f63e1a080c101065600a2244c2c7059602e223ec0a5016a0762238c60d046a0c540fd41fd8c022092000c00103f905d60008174853b000414e41d5800207520f5c00103d50476000811c80af000402b446b80021622057c001015d11860008c2c88a70004835444780023e72219c0011aed10c60008fd8885f00046e2442d800237d2206c0011af9102e0008c9e85cb00041724409800242ca157c001055d101e0008ee08173000405c4029800200a218ac0011d75052618a8148880b40bc2774401a26e3c121f8c5bb21110fae00081d51f6200a21e1c0011f050ee60d481d8871f0e84799434989f60d221c6c4c91e050d061a082fc87170bf41bcc60506f90dd627a907c86cf3e442fe837c8687135c20043418c0a127219fce771c32164c733432786a6389475c41e183c235aa181c4c908c10bc62628fc285d731fc3b68c8485ab113c3009062858712b46c342c183c235a215fc9a90bae2bf215bced30b950a961528cb51e6a3a5215ac5c90b9e0ac47ff42ad8ba62bea152c37909ca32a20c3c2a5030e061469142a597de060c66d42a392ae253c2868966853f001c144429d80f21c4a14ac00705210a4e1e38446850f3a1c74c83c31d4d0a0e037807519a109860b68c6684bf185c52941fd9d7612720f6c35d14f907ae59b8d8083c3078425684a71cc1078673184a91ce107562418481005107462ac81af0aa107362b181cb81aa448a0e3c5630dbd038603581d501c1070e26588ca83233ba458c418f877e0d5a0c5c34b069a25cc49b8975124a1eec482400b86060b0c14c800b0db505ee2b882670b9505d603d8452820f028405a845e80330064083892882d72ca45a9411d8ade15c45f341159e0a30c483141118c1a404a086cebd1d861f2a084c05900b63582071c867021e21fa058c17b0162139c24c40858946129c6b34055884e0154212403980722bfc2eb89aa807317544cb402f8baa174c4ca400f84ce15c4723400d84ce080a003c039000e25cc0068007001e00e40178191010a2a9432780e3162e05d4081810c81c72d0c0b6810f1dd21b843738f8d0d660452042c00f0072001c5a48039000e02140b68aae810b0644042810f005e0714003800f007244e43588f0b0e3e04747748a9e810b00bc0e28007001e00e40428b0f152205b40038039005e2a440888190810b00bc003800f00720644327808501c60714084816d14ae41c41a98103227d0426838810322a205ac53740e3810a00bc003800f007206443278c8311aa42340c540858072001c450864f20e2040c01c8007005e0644641818e807300bc0c8834d0c9e3f5401c80850212038a0cfcf1f06e5042619c8109021e119c266848d0e461ad47a6889e82130ce445f40e38672219a042c00f010a0ce443040858c9e0d347ea800f010a0ce445c4085869a193c7ea8339024a06440878039005e07141a5800d03ba13346924039801e00341a6802f032209ac01c833911a100e63278fd500720ce444d403980720ce4431403980720ce445d403982da1284233810f01c63ba40e086e10dce1cac7c686b30e42410c26f8aa9209a123c21b84070072021428a87350d0500be006834b15b6003c1a58191000e0d34327802f15aa24c453b8fd51582042456884cd1eb90426017800f0696193c1a6800715aa3f545608a77126206442668c010da500be003834b005e2ba2056cd1f1c7100be327834b069a00bc7ea8ac2805f13340c88007001e0d341a584870c9e02b40848327005e29fa084c1090e461ba43c58fa3112504263c587a0815b121c0568f3b033e40d2056c91b021202b487087a0833f043c19c885a83230d341a58191033e0ce443b419f869a0644006800f033e273c50189fd038a05b443f8327007e26f20cfc34d120906564ec88f902da270a0aac15503b906461a680071425063e5148b671565062e7628f4c82eb) (q (ReplayFast.packedGroup 6 0x233c4448eef113114e67998df90bfa17142d642df913a1e8a084c12306c6221c46140cd86d2201422e40af916621b2037c32d065e0ca4057867904aa093c12385c1101a0104667860f00de033417e90fb0c0a17fc30182df093601142178291056903361b1864f069a41c429c8a691ce501be2e08041199e010c098806d014223dc7c2810911d2333c2e086cb03ba382c7568d0f1caa379c753806f04ea3f3489480cc8cf30cbc0578329065a19e442b85c1118213f4420485785f2215a46cc8df10d1215e2e0860f0cbe404c420467986520cb419780af0b822032057c329065e0cb433c8259048e2034057864f05f2146680d8498815f0ca4197832d0cf209641278247015e0ef417e40af901a43ec32f804305ee01b404e80af0a3214e442b836311ba236473948578c1e404a33cc329065e215c19686790c9e2442420c459066d19e6194832f0cf2215c32f88408223197c08848578cf20cbc194832d101b2c2c48546798b160cbc194832d04ae0944124880d10ae19e21edcdd11bc20f6c628467996160d8c4438e151c7e37f4647829703ce08bc7ad8679213d215e27e885712230be4460d071210614e4460485789fa197c3078650901b0ca4197832d08b2203458583af06c62364456480d922209441978329065a11641b188d9101a14e442b8e6a901b18ac40686f505f92036239880c914721dc452885d03ce228c36286bf112a00dc7f24895912a300a43ac4c312911e563ca887519120f5472c487587c20f1c6454123824621d2499c04500d924a60d580fa83b307440ec8558815315c405442cd854e0b3228ac11f0a29230e499892911850fe680183f9075d24ce72c8c8907a6396a441c3630206220c72e8e65078a39ca498ccf300c524a61ef83c51915246e10e875c87f30ed42fd83f89233077c3d24815902a10a2460c3631181063e00c8293031e1bea054c0a9078524461a6802e921b0754276490b86c6221c484c8dd1ce5240628b84b4900b02dc40248ff98ca2d6247ec5910b1e384a47cce611cd60f3473943f9a18a0fe247bc0a3014a1792149c29315310f8e30f865520121de2149ca2f06ba287453a4287850e0f8c47b8e83079639fa143c28705263a041e68e7a91ef0f5c1e28e9491eb17046678e76912f174c58140d381a60a22441c96d186e1c4443d85b7073e1244390876919be18d243dcc3709a21c42054c07b0152225a2dcc5cf10f617220dec5b9037a183c289856f1106353a46fc8df038a22c246ec8d711d1236e45a85d311c523664b685d3147e2c141ae8a8a91af16dc47148d18ba628fa464cccf0b8223166498e6507a639ca456c8ad191d230644388c09187323c1e48e60918314944628e70917b22cc43748bb9f6a2d1a45ccca703d5225e2b7887903ee17921fcc3f90b9d03562b480d5112d0afe58185d316bd00be01782be84d309a443e48b38baa238a44ac8951a15088671f8d6504423842456ce6b07b6396a406c62b22391e4e26d8cae8a8b36642a2880d0f251c5e38b912290e315a428c486d90da21c2454c025076922966428e51079e3922451d119045e0a5c72b489d8c0a11dc28982fc91370c5424d4897a162173a44ac3e5079e340a42bc85711b9224e46688d50a1a23b242bc451116914e629c8856911713f4214488598da0f146354883895e169a432c86518da163c63a488188ba11142d3487d998a172a43dc2b104d121e62e585cd00fa0f0a43bcc631c0e0f3c7014875809e0ed2435c4151c6121962c88caa90c3218463783cb18d921861e983e51c3d0e361c68c7090bb31c471083cf1c4d048e01280170245216e77d899e871b38741e48e20870b0e34430436b86d6041c763845e854b0e1415247938a8a1e4a42cc4430aa9215e46f84c7119921561d38458908f079c3f0867a90830cdc0888458907b1144581436b816e0daa41dc1d11f4120be26588c8901725a40b68b4490132aa48ab8fa29003134441747fb89962c223fcc93f077e25123fbc3532066060c85c45e7975a0e9c8398c150bcd1ab6356875c8feb2174262885e8f8b0974777478b8ac214620c6c83b031a1f12311c78b1149038e07188be841f1afc107440d8c0a1032264c6170c4512c630e84b088d713245f9401f803e11aa1bfc15b06fd0fde27b83f68fe70374810428380e20a0a3f8c477190d1fa630e90ce88df03b423747e1852e2b9a3ebd0f30b951f5602d8df08f9b017466c47c9818a3d7a3e1c0370f9111ae00a846a8f8313dc850443197c610c2040c081041d1efe432880b11591ede44b84c511311ed62978b888cfb022433e47a3871e144a3cace6519260f2472e43b18c0e3db424983b08f23134446144618c1e11cc873903b023211823b6c4d1117d1d56319853906fa33ca206c2df0a260cac2064745992e236239ac1471f8e11e41be47298cba3ea2391c10f1aa91c7e478898f13622fc44d24713963213145984711951e32741aa8d4c8e17436c2d785fd0ada0c52382c2d1144d1c06026849e82d71fe40b546fb930e28d236ec6150db906560ca904a8deb18141708cf0836f06ec0db84bc8dbb185c30c8a4c8db7043c59246d98a46420a369c5d710dd1b4689a8ab08d97134c46e446987a2322a1c2c469070a32541ec8ca28d9311cc27e838f15991b0e30986548d7b0b6c4fe46bb8666238a35cc5b716c1) (ReplayFast.packedGroup 6 0x19c202ac3fb089e448c47b844500a9103e0bf80031986158c198860b19921d7c37587610e3a0e6420782fb05b60bdc2108517097a04b423085d712f23cc44784461960a2afc6d689e688432bd42eb89a2881f18cc66487610e3a0e64318860708c6122c17d43f9927a3cc44f343c385f6175c42d43bd83be2c6a1bcc3ef06f107e647889a50d42263a0bfc563198618cc824906f0126000c305834f06c607e432f84591e42194413d8717092a008c0ef817f04b204dc00c806283f313e4661856320de000c0fc83b18156413c881871683f318cc8248cc30492158c1d683a517c6000c19d851103ca008c12c81e309f20d8c1a7906f0c1618c41d886830e2e05fc05a80fb1e2607e47688063118e09dc45242d9a08e0d1c16c89bc87172a2c5518a9715ba2aaa1bcc5d920c90dd63b5870d0ec21bdc52c8aa1105a2b5a002c63100090d7e7db8f66869b197434a434585b60d741ac848b14ee118c83a434189a20b6a198c5af20910cbe265829285f30be44c5432d84ce1f5a18ec4fd21a20c5217ec5690b590bee57785d713350be62eb8a8a85ef260c2eb8a3e85eb0bd449f846d12810bd62338465129900fe0e2803e85e313e470742e196a225ac0e28ae08407080c77d82db12990b7e2d79016842f085c4d742cd88163b7a15ac3ab0b0d047e27c811f227909ee13480b70e2d08de13380d2843b44042938558842f175c581419d833a328429b81d8841b337467a8c0319d2332c1988cfa8407243c48f8d21125907e66fe8d931ab60d7c6f541bd8da622d2002cf6d0009067689d80b51711051e43c807b0786434c014412389a21fea08fcca103b1046623a83fb0f82420a084c44b224503562c485d502da268a066c5d51305031655385d5131502be81980af1d71000e18e8002815f09740b1911481432ff436c4003865e0cb400188e8807b36a45d887070bb21bdc4288f6680070cb447583290006246c60b821d209216bc31b87610dee0cb4457803d06ca17647b3825d113e3ae4447406f9fba0fec8914047931e175456f403d86aa0d64513401f8e220a4c1788c3680070cbc00f8ccf0b820cb419482e9008e01bc0208255049e091c1b180a1007a0114534806d1cca37fc67e8e411c2e23dc0f387e1000623d201ec36314d237fc69b8cfd1c82385c72e803d04ea079c10686c10d0e103c182406f86520cbc00f832d06c6221c4644047865e007c66785c1065a0ca417d82f9008e010412a8043026201b41b4829114d2399473783cb11f1011e17c82fb065e007c2e0832d065201bc12081c9015e011c5db808d1efa23dc1528ca50b9902be0e48ccf0b820a3466385450246013c87d8337015e033446388c8815f104c05485ce80df0bec197801f199e1704196832904b601bc03b8f1b04f60b1c43e856f0ae2144c091888280df0cbc00f85c105f6096c17c832d065201bc1478267013a048c02790fb015210bc2e49123088a0cda04ec5c10a8901be2e085450246013c87d80a9059a037c19b401f803e091c1278255065a0964037832f0652010404e80a1869a0a4204ec09d077a010430782fd0c9e0284022851907f102862b480a1015e37a424e40af86c6221c6798e731c7e33ec6fe88d704ea26ba050c56908410276307804302b20bdc098806d013a0284095828707f2124c23085571942148c7e58bfc803f007c057806f021206f486380c5042e0d3487a828f0522099c12080df07160b7c44040c5821206f4037801f015e03141bc8109037a01bc00f80af03f203162b483290c1e0bec17b811f0232124c0ce8606803f03141948363065e0cb40a38887015e01bc3078569037a04241d7841d218e104c2e7825d003e085c1a6829105fa3b4415c860505c240a466b8927122e3cac49c401f8ad216e406a801e837b02bc19b414780de051c0de837900de051c0de80af09f2080c19b81f989f215a41be90830a3217f4294823f046e168c88b82fd069a07e480642038ad20dd424e85fd0b5208d411f823706820d3487a911703f2226c2e5900d00a60a9420b8396837b0ca4197832d015e0d8c443876d1211051e1948569065e02bc037832d0c1e0bec17b82f9018a13e408f811910e2051c08484930c0e0cdc8638363033a43d414782911d963b44133824101be0fac0de419d8406067412d42038ad208d40fc85a1085e17420cecef30b4d04260578544818b0cb405781230a8902be124825104ae01bc194832f065a0424057838b05ea0d34017837d08f211dc30085fd21ce1cd427c849f21060ea40bf85af0b5a43d401481e5040609742e280c5119a13241a240c586c619e44438c8f1c2a38fc6fe8d331ad239a46d28e61018a00c414b80e5033a1f32057c363110e02bc1d788c2815f145417a86030bfe181444383630b16183c0578291118617fc86386f5126102be05782b48a2b183c17e834d06c6221c2c58569015e40f42dc859d002a400c46140af910e0d8c0578e151c7e37f414b81e7045e1f8467d8417194a22b2084c329065e0cb4037825104920bdc17c8257021214e42b58ca70a2a080c133802e8a2b13e4307889d0a2614542cd83910b9114e608f85af0b16183c174856910e2404c87a82df0406097413385390926166c303844f207a106c20988a30cf218441a2c8ed10d2228445888d5112605b41a2467984be18dc3b086f70996))) (q (q (ReplayFast.packedGroup 6 0x1b8c4fb8a971dd2254a047c04b06f60cc431b87610e3a1bdc12f8179058a000c1988cc30732122c77d85ef011e02fc1678b2f12aa20d44fc425f858a000c025837b066218dc3b0871d0dee330c1cc8b211586097c4a389ed1d222aa40c187b282f3012c1bd8331058a18dc3b0871d0006330c1cc8efb06f618dc3b0808f16761c7437b817904f6122c05f84f302c6118c8338a06859f35641aa825d06bd09ee2458efb0bde381405f426988da3cba0bcc2db1df627cc0c7894c817f24840c789c8811f275c0c7892e809702fc3198005058a012c04740bf800a0b1466185630646150c059c71708fa14742ab8445017d012e353856319862f8c003860b0cbe414427f847b1bca0b8c02590fd052212fc2908488811f000c1b6808f19860e641988633161618ec3b0871d059e0bea047c56319860cc41b68ef918460e64134827b016605e471588b7011d0db61918004811f0dec31a87610e3a023a1a6c6d111fd0bbe26982ee868b11cc83885b10d46048209ec13d20f10bbe2658b2e859f038c24842c5863e001212fca8f1df62a5a101c6bd13d9078e2238978831f043c87286770c69031e4cd8f4911e101fe79b912105a6289a002c00506da000c2b98633031e09ac3ba881911220b2411281c9066601fc09281e308b22c2c0718c1d1a8e34a46978d27018e00c40f382970fa60b120f1c07f000a063c199834b00060cc4305834d01c61db466f86350ec21b8c38e81e303ff3c6417787a7148d078e4f687a113f901fe002818f0eea224440c81e30666097403f83310ac6330c6a980a50d960e6431d87610ebe1bdc387871722460fbc0ff8203160a28fc7778a8a8407114420841ff94ba2a8c2708b5883ef040c84141e38c1613620dec4d31405063e0028333037903fe26981fe811f0bec77d83c280ab05b44fe4005800a01542b1875d011e03fc05a80070ac6330c1d1874f074e2f8c319832d005221ec2b18cc30eba001c1d39049066200d420d9065224617642258365097a04e43c840ff998600141d38123011f1d746618005074e01541cc90490ac60cc460b86350ec21bdc38e80b5011e001c3eb825d031e00d420d90650bb2310407f418f998601543af8ec10ec21c7400283a70732000c388801905b63cc41ba8345137102d61fd844f09ee448c22580b50809023e198875d182e18cc31a87610e3a1bdc6618005074e01541cc8563003e023c016841b0fae419412e85d90de603fe1ba82db1a79023e2b18cc300aa0e643ae8005074e18cc00f83630c620cc460b86350ec21c741d1874f17c6182c0f1808f051600a412e8d1f04060e1c8a680fe82ff22540a3c0ab18c6079c63840ab8e8e4052047ccc3074e158c133832d005a0a2a002c0ab00aa00140038cc32092158c3ae8c231df2023c0c740ab8ac601546618005000e4124319875d0156051c38b40ab89ea02aa0a3c00702fd00160a381230009051e66183a50ac601543a1800520922f8c001860b0c661d74318814704be1c5a0a3c0b710fa099c18a81f70c0e347c07c875506fa0ef2002c00300aa330c1c48c23059e182c002847b0ac63be417386070c56001c824808f806a012e025808f11ee051a1c4c055059e001c00286330006330c2b18be30e860e9427a80d304ce2b3419d42cf998618cc00182cf18463be417383630732158c305875d0c620e24303801f008a012c1d8845900c50ec600284f30662330c02a863b0ec21c741cc846309161bdc2b181e305220a2c324825d1a7a310475485d90a0241941fe913a867b0a4c1df86fa859f0014661856300aa18cc001860b0eba18c412fc68304be347c841425f89ea11d4173914f04ce05ec1fe88f71da6209a002c0550ac6330c002800720921d740c7c71702ff02946a9803584ae0a42002ccc30c66000c82485630c1600d46118ef905ce16ec002403599860e9401a825f1986015419886332092158c3a183a504ce0b3c12e86350ec21bdc3b5870d0ece1c545f180290c161d7438b863102fe029468f8d53031e0a42167cbe300520c542b1860b0c660df46088d1e831f0d8c3198717016a077c0be818f19ae062a0ffc4cb13e905fe02a825d0006330c1cc8331057209e40bf837107163fec4ee417f80aa000c661839906620e2c0ff82d9067a05fa0ffc937122a20b41c5417f87160d1c0b68a55105a2b4a02ad0490b760152055cf210156197a02ac00319860e642b1833103fe05fc02a83b1093905fe0bf81ff00060cc41d8417f866233243b487410ec21c740018cc3073207fc24e817f05f63bec1e182cf03f2175c1fc43c387862bc2167c5ff0c0a24020fcc1f9132907fe0bf82cf0006330c2b183310c6641bc1a78c1703fe13d4790865f08c2420c05581031e6e341a230c63b0ebe0be417b84e1081f2c14197c5d7136107fe38b827b016e07fc43e417f80060cc40bf832f0763305c26886370ec21b8c230432f9986158c837817f00060cc419783b1081e175c2698af8876313e41d8432f982e18cc31b87610dee18c43418717065e02dc43e825d05f23fec683440f89a626920bfccc30732158c001833102fe1274207805589ee0152207c33119921dac386817f0006103c17d82f70e3e175c57c893d106a279a24eccc90ec21c7424e82db12b63cc44fe449d99921d843718c1708c32c844cd8a4713da2b0c1ac883704ee) (ReplayFast.packedGroup 6 0x3e943af8ec10ec21cb452a87ed122a297482f85d9111e027c0bd8acd149e3d2c51341ff83060b1204dc90513fa27b404d8a028307042c7d287610dee0fec0c1847520a63f2c28081630e7e17642e6825d05b20ccc44f4183818e060c0858fa50ec21c7437182ef0c0211ec09a8ebf139e276c0ff42ef9f4a1d8437b8fcb02c63e5c5518925139e20d45474183922a26f45238a45031d026e267809b1842060c84240c78216031c27d8eeb0bea19741a58ec904f608cc1a482c59f4a1d8438e86130666038c03f89fd02ce27b213dc44f20c617646b141359f4a1d8437b90dd026a3bba063c10b069217547d287610dc61d7c309898312f2031c217898a821715cc085420f8a0e2532085c0030215059e1cf8340821716dc1c78099040a1b5c46840eb85a61c1204cc18d01322bf401fc003031a026401f816702160e4c1d88969041e185c31b87610dc61cb40758aa71f46040c5a78f4b210643b2107c099031a2cc2085c18d0132059c0858aa7007e0e4c04c818d041e25a45068b3305a6185c79b863702061d84841837d0dee1cb45a384630c0205b4271834707de09742e7410b8c26059c1c98637007e09ec04c818d02160b141778191071d0bbe0c68099154d0b163af8ec10ec21bdc481895112462aa42c9914b02c643c44ac420f8132063407541678006042c13d803f031a02645b0818d01322644531838f02ce2cc4107880b18ce2d12107d08309c2040c370880e83231d843b586e30dee1c34404410b831a026401f80eb8c661c4c8a9403f800609ec08583b1031a02640c885d7007e2d841c98099031a0b1201fc4a1013206341778b4f14c62a9c01f80ea8323042c8738103031a026413d85d7071e06441c98b610f662a9a0c8d0e70206128404c818d14c603ac0b3410b82160e4c0c68099076206445b0410b84f6175c181403f82160714168861906a600fc865819f0dca05946e081e7041e1a72181c099031a1284177838f1632298c08780eb154d0bbe04c818d12d109ee1de818d01322b7a0fbc007069d026600182ef0baa09ec20785d307860e4c1de8fa5080a1d843b4876b0dc61bdc3a0870d0836026427a81f710122afa0fbca71150e2a140e284d3210902661c98fa50ed61c343b0872d0dee1b8c0fb809910121ecc55d8ab902063d2c8388ab683ef0e4c04c81f70f6502660c68a71150e071404c83031505026664180988837106c4e9427b84f60bba217c42f1f4509ee2e9840f07860e4c7d2876b0e1a1d8437b86e3077a09ec7d287610dc61d7c30989d314e21ecc217cf99020615dc2c68f2e881f000c207441b93c6006c4e2440f8ba6103c5824411821e0bcc2bd881a881f0f0c1c98fa50ed61c343b086f70dc617542e983bd080a09ec55a89d30f8e29c2202cfa50ed61c343b086e31256247447d8faf1b521eec7cc80c91edd0fe62b4843287d71bb43718579106d0f0e00185d30786279c1de8abf147e204417782d106b215e42ba88171e3a2ed462d8d910dca31dc253829b087e03b409743c38ba6000c46886190c6e1d843b586e30dee1c3417783bd04f62afa1dec333031a236a1d8c18d071f08ac504438b893216c424b8fd102410e2625084c886f711dc1c74375800611c2080c7f1020107ee00181fa80b30164237402d8ac600b21b6c03b0fa9073603c83ea816f02dc0e6435f89ea1234841432f89a2063a177c5d316090b3e37b8ffa858b3e943af8ec10ec21cb437b86e3169e059c7d18103210643b4405905f208e3ee482d425f927a063c57741919f4a1d843718167032225a2119c60d09b108ae2e989e680f301e403e84ee83f3197441c41a389a208aa0c6c75d000905e6197899881ff10bc35840bf829a40fc2aa408f90b21562025c5d91ea1003664181a2800b012c162800500060cc43198be31986158c1d683a505ca152c1bd86370ec21d7c3b586e30dee3b04386800d011e0bbc3ac80bf01fd023e00680050ac6012c5f18cc3074a0eb4172854b06f60cc416286370ed21d043b38715073205e40478b0516ca2b745ac4179801a00142b1804b17c6330c1d283ad05ca152c1bd8331058a18dc3b5870d0ed21d043b387150ec21bdc3578399000605e4135838b03f206341678e9106aa3ebc16991290de6032414d8a030fb2199c33141f995962b6c6408abe82f30dec31b87690e821acc0fc85d715f22afc34f893c801b00142b1804b17c6330c1d283ad05ca152c0068d05001a00142b1804b17c6330c1d283ad05ca152c0e182c500060034002856300962f8c66183a5075a0b942a583310a2208cc606825d1a0e132c54b87bb15950036002856300962f8c66183a5075a0b940bc825f001a1444475425f881e05e6002856300962f8c66183a5075a0b942a5837b06620b140018179001a144412f427b9516279c404893c84bf18dc3b086f7115e21fc44f82d3059d0036119800c82f300142b1804b17c6330c1d283ad05ca152c1bd8331058a000c359817904be279c4ca86991515097e31b875f0e4a097c1df84b10ec21b8c53889dd157207dc7d1425f93262a244f28699157905e61b686d2817f132c05f8da91012452c29a894e817f134c54a408f95e62cbc56786a112a9012e047804b06f60cc416286370ed61c343b086f70dc6000c5908ac3128e27b44048a8e811f023c0258331000613141bd86370ec2)) (q (ReplayFast.packedGroup 6 0x5fe0e48a0900aa04644fe839302fe18ec3b0872d03a627dc641887e83a724147a589ce83930e9c16f8a1521c6339c4fb83a70c6e1d7c76087610e5a09fc4fe850d08da30241bc84dc837b0e4c4de417f8a6206f20bec5ed1425051e1aa8346826f0d6460540f58bc61492056c41d08b613e41d7409589ae14a2041c125024203d424b407b97461942035d04907f602da034c21b031900b61028330803f086c82485630436182c837858704ae108c01683f504ae16fc00f806b04b2000c305821b0b0e108c1a5833b00d20a2c03d808303a6099405c40838436182c2c384230c9e41bc44880030aaa1054003860b0c6214bc0dc80ad02c101ae10d82570c16161c211800720de16fc035832319e501ae10d906f0006100c135857304b20924191911f00d6038c5f784d91a4d01ae0a38ce103ce33a200fc21b0b0e182c12b8423003e16fc10d906f000e0964191911f00d61134083834b0646077410d906f223e16fc0038b070b5e10540be813712e6217c1c2886280d72c1c0018082803f16fc10d906f0b0e182c12b8423000e2c1c14583f5112201ec1d183990e9e100c13581c9003e0794014825902fe224410d828b0392001c2df8b07069616bc201826b08be1e940838369082a05f417a813701de08340558c43030a314200fc21b04ae16fc83785870c16108c0038b07080609ac2b9801f020e09644528895012a02ac631401f9122086c12b828b039216fc83785870c16108c0038b0706960fd403d83a307321d3c2d7840304d615cc20a826704ca05f401480b906c201ac17a801f070d0bd60038b0712e60bd436e86350ec21c7424589430ff224fc235894080d7000c077812500d60dfc10680ab190a025463143f58c16086c2c382570846193c26483f489b3025469743f587ea3f7c83244c98436161c3058257084641bc016408381c6020a25fc73b1425108e3288423052104ce77486e10e563e348218133208d000627e8000895f1f147b340fd81fa0b9a24ec4130a5214cc7f683af1fa24444841448d986e01544b643f3a1ea12ba160cc3700c7018c24683f2810b0214160449b87260152248c4910936313c1e58c5089370f3c1e98de08923375c62583e51bb112361f283d31cbd1226430885c88e3135c292420b841625ea0ddc1bb055d11be3de8fa288c3187c1848d391e4911467ac85408897128c2568d8488670ce4219444790ee31841f283cb18b910ce2de85fd1f220772217c70d0dd21bf4404441b8446085401444058bf6180c72543c79c42129c6ae4127852e049a0b5c40502d62cca1e1c3c3078e0f8462540b7a00202dc85844159122158c05a404b8ec21d7c3968ec10095103e4098d52880b05ac45d4401882a19420f0c8e1111a0d644554085810a07821f9cc8b079632321e1cdcd07aa31221decdd11bb20f246284357802622a20c3d141030e0f3c1ab43b1852e142a1a9c4fd005d0d3e22285e4800b153c002434d81320afa1a3c39306c9061e0c38d8d030e334c68d430b892e0e943cf420f8a0a083a181c6010e860c5202bc05705150bbe0ea907485c7111489142d989f2144418a83a5092d094e1298586859708e42b085bb184d0b161bd91430d6e41ca142c563089d08ce1d183ab05c9082e4ce810f11e507fe40a84588383338c3f8400f85c6003a0dacff90766126a0cac659159101260248f7c82cb119431085f0826b20f45ab400f8422003a08dd063089e38ec7e5868b036a05d2070d06307f602ba00ac3fb1e0a154c2dc80151ef901a622b808905960382029c06900a5045685185cf0bc20e5a085c01100420ed474940538116046c1d48052821313ec74483f3017101ee03d828481ab15c419640c787f61002057c1090b9101fe23d811480ab000c02a40619cca165c70b40558b6e01fc057826b00aa031c30c82d1226618dc3b0875f0ed61bdc76086eb0e1a035403087f7156218641868cb30f9643dc29f8eff01920a5c21f81c10ffa198a030c6190c6e1d843af86eb22661b5c103820b14fa2bac37b848505a218641ae81351dde3e5c60d830b0ab601840b2875700b21b3a06ac07f0c3218dc3b5870d0ec21bdc36b8019126e0dcc1b880c9124a40b475c40c780aa031c48a8a2714da06447d240c780fe28da02ac07f021619b431b87610dee26f406381ff139e40cc02a8904818f27844e1904b032a04d40b1910e815f01fc08580c70c6e1d843b586e30dee1c3406a85d5046644cc4c780af11e23d243fb8989058a2632057c573015e0312164c569026908ce4c288ef12fe20244be40d580fe031c31b87610dee042c2b989bd046606544e780d5206508ce37b804703ff02bc4e74195832a2782066c50105a9031e3098619019901fe2db8003018e07fc1a582ef021613f41198a1519be29b4558807f0c6e1b5c0818761040a15dc37b872d213641c41648463069a0a247e5825d02c60b62177c2ef018e2c8466f8975021e01fa177c0c7142907fe063855e830717544bc40cd8baa2612025d05f009643e2063c003019a042c0ff84fd0306031c7d287610dee1b8c30982c506960bbc36b82d11e3208142bb81030eae0b24144825d1dde2a742369071152d0bbe48289fd140613a44e742c59f4a1d842ea810b09fa1b8c309897913461b5c1688f190aee040c3ab907108da267a066c1ff0306031c08580cd09fa) (ReplayFast.packedGroup 6 0x1b6408f90c705061ed40c98ce30c1a0ecc20190d904fa09e4068903d064a08f4050829301b6385463483d31c25036e06d810101fa37ec1e98c58820333e41e98bfa81fb00dc08080fd1c7a1f2464541018f860f4c63e40db9bfa38fc67d87c31cc103461a785c30c4a347a053c34b0c92001c3278ee52126020c08086010e860672004c09b02b219243278ee5000e05341a581dd003e00240d681af03a20d7c2948325050a0286443808480130d2c32481dd0c9e001c00f860d0012037408f81191c02028204dc01f069619240ee837d0c0245248418d79000e047c29485c908660d3a00fc34b08fa35e400f90d903ba029c04d827d05023b7c04c8b631122077476f834c814f026c1a586491af2344c00f847d03ba193c77280070a9215347f087b50382029c0d580db02020ea408a82c503b203445b141d98ad21a2208ac5c1058a08e41c241018106022c44540db9db2450a068c34b000e070c324864f1dca070446b80d10b820b1411c8385010e16c2068ce731d323aac6c284ad0f01026e1a58d791a26007c23e81dd000e162c04d91230bca43ac2b185cd199e09f414088e9038618dc04c876711163b7c38a8399089a3ac43c08e72803f1924068801f11d103461a582c503b207ec12183fb01b6034403e834b1af211f408a81fd020104561a58d132176101408a424382b2035c195806c820307ec03e81010c1a096c18886070b8e0a2c652854483fb19241a58d7908fa0404003864f1dca070468981dd04320b9472981ab0f6904061a58d7908fa001c2fd8631022a003c080827d10f907ee324864f1dca0e2a080c5ff062e0c6412d815901ae0a7408041d981b6034403e834b08fa11d41cb8601069635e40ee887d04ce0c541d4914902b2151208ac279056d036e068807d069635e423e81dd0ad2344c0ec85c505fa036c204829d03b607ec2fe847903fa04542d48375048612341d4879483f707ec12242fd81a207642e2834b0ad201f40ee8245046a07ec23a847708f20c5408a808b00ad091661382c483f718342cf81fb01e60df20ecc5690696168c31682c481a30344124834b0b8a0b142e0862d05f9034612282510696095c145864901a2193c0ec81dc848b094403e8649069635e423e81dd0c9e152406e854d1ef214a45c48fbd0516424c0d68245010e0b121c2c2e5214a0c942e0437f89a62ffa1bcc00304550d867d18aa286bb000c501433b8a06257a190c251202d0c76239911c86030f6c62783df1b9d0bd67cc8aa285d7390c17542c580060cea158c3930c6d00b67858763106e00b431b40838106127a0cec65b01420672142c293118509fe0278ce302422fe42bf8d1e837b0f0c0de427b8c3230a204dc615013508ee5d682c48457003450940ef863a3fe205fc0ef017d00f630f803c81ff01e407f40a98ad202a2110c6ff20e1083630c8bb506b208141064005840a040c3ae8004803f086c00f818c841b0cc4338420387263e92100c32f162907967488aa280cf352c72a8cb91a1e39cc0338de683a72da41aa8ae880cf062403341c9970a2f941e48bdc838f16d447341bd9bba374c1e48c54834741bc0c6403f880600fa0bfcfcf17f104ce64783d51cc1019603282f281fb03f421b843f1d1d03f674584391d3d03861108c848137186c3108b3c80ff15942c3406f80de0fa41e98e6480df11a4649406982da04ca00ac37b0cfd003604d8a15139e00344f6801513fa119c034806f06ba0d544de89dd07263e9448281e30ec205b427d872d09be21fc28081f880df285403f80e1137a0d1c2ec806f20c9038650a807f139e00344f684d11e5a31043b085d90dee12ba04dc01500fe00340e3821b11220e641988a0f01364424339820280df0fbc50a8613139e00544fe800d13da24140b690430e5e1ccc3b186fd0c6e3e5c0de406980fe158c00a89fd001a27b45018b2d03923cb200ac07f002a01a40c64015801a005450183fb013601fc14285d90ac638ec27b860b13da1f7c50a827f07320eac1d1819513ee11ec216806f1f5618ac303820101f9005600a809b00fe0a142ec8508802b01fc84089f7050a158c71d82b109ee182c00689ed1dd6005485883990662068a04dc00d09a227b203fca0900fe27dc00689ed098a0c043b0871d0efd01fe504807f1406026c00689ed09a20e7c31d87610e3a174c101908113cd026e24d8a0880ff05fc04d8a090ba6279c02a8a0f103a1da43a087610e5a1c7450a800d13da01fc1cc87870642038a04dca09141e20743b487410ec21cb438e800d13da174c4f384cf0a6218cc50a865f0baa25e4003807f0732080c23d80e10bea3c5a03fc00d13da133c298807f013505fe00689ed099e282402a83930ba618ec4f3817f07321da43a0800d13da133c2b48a15039201fc4fe41c988ce012a0bfc00d13da133c5048055072618ec3b0871d0ba6279c101847b0ad209ec50a40698436078a006c00d03c605fc504800d00d105fe115800d801a0dec0e9400d82fe280c0e48a0900aa003467389f7023227f41c983a91a0e18d43b0872d03ca022c0c141e591160fbc759850d1429074e0e48a0900aa04644fe817f140600344fb8ce70726074c5078d07077e18d43af8725096228520e9c7df0392282402a82e502fe280c0068ce7023227f42b48665047618b44fb83931a0e18d450a84b30ebd)))) (q (q (q (ReplayFast.packedGroup 6 0xdc2d780510182100c11b810b083e080c05c87d082172de41f48bda818300dc2d7860b0c1a0ebc2a240b983fa0f540558bd104ea2ef2053c1fd014e2e445c5826d171d00de01b80510c1618240cc85c10b1603045c08bf516e22e040fe8b750c96182c32686090c1a0ebc20f840302160a445b5820104ea0c1422a845710da1a1c85f86c701722e9c1598b728183182c3048051033217042c5819903fa182c306820f047a03020cccb85178208f45f640378392162c02881fd0c161834107803717da2e04060cbd317c20f245ed83af083e2e544238249178d00de0fe860b0c1a08f45ba8b7716f60a6402e83c516f20ebc209841f08062df45b58435006e030413a87710332069c5b78eb7170508f60fe860b0c1a0f7c1e98bd917a20ebc20f8403172609d4055420f96e22ef41e98bbe8403183409d89a68393182c30485c117ca090c5c24051839208fc2f982510bea01442d482010bea0b8c2e441c984a20724107823787c208da107c25116f2083c5ed42018c1618341c88413076d07f612082010b5e182c2fa85f30c1207f2100c20104ae08f45f2824387a62fb211ec3e907aa2f8211bc3dd1701083e1f483df17b9080e5cb8b9307aa2daa100c25704aa2e120fec5a9199d07ee2bc82e0822f13e408b41f5895604ba002c6d7000a44ca0f6ca0304022582006c1350ec21b8c0068f990189078e12782590b09050e10f814280e70814001807303c5077e4cd85d5163104ee268813a827b081409e41d9a0463acc58441d1a0463acc54641cb8dae0bda0dcc003001906de7518eab09b636d20d6c18f05b6256a0cec253202d017e1c78f9900bd064e04c82050dc60e3c7cc8aa6827b04f40f141878f1a078a0c0c5dd025d01d6432807482f3128c1614169810a2cd4030c061067d036e06d82a3041e255203cc0791219055617a8a0282671f2c29f843f06b20b4438686e90cea0dc41b988371dfe03240cd813280c323f403041519cea14d46e5414d864e20da03fc3a500fd050e15a818c81ef08e419180f7214904fe2eb825e827b3e6417c413587263e9409a8ce5056104d609a804d07263e944d8813d07263e94857413d826a438c09a804d07263e940bc83931f4a1ad209dc4d3162904d61c9863b1f4a1344590406b80d60db202cc06b00b104ce035876e825f01ac097412980d6444a090c06b0d51047e0358692823b01ac346411980d61a4203bc06b0cc5019e03b8066822f0c0c1858498820307b457540d5821e05a2056d019183502a610982d8814f029c13882751795029e5dc826f177501d66398ca90b2e32fa039c81705ed01c6102809880d702b4080806b1086045c02a406b815a0404035883100e23e94429407180061f74056807100ea0e4c19882df0fd6081410d87cf106e175c37088110e560e9c054406b80060354056811900aa0404056806b1092305c2da863680d702b40538fa50b5e210c038807311221d7403582050f0a0be2053c07100e6211440180a70eb9046608080ad022f080c42941018ffa000c3b086f7090a035600680ac816704943069004815b213419c87ae8153410c40f40a7840a1e1203ec3611405005630680070ea6439c81d801521c60e942b1806f01e6045c1ad8821016501be5f1841b046e00a200ac01500fa00641bd908121ce1d4c026800708e61834037862b0ad221c406a8d1f081a0b9a037c753003200542098ca500fa4204873804d000e170419b80a7058a1b2408c824d0659005600c90e7009a005403b808900de147428f80b90396029e2fd811d0006029a037c0190ea6107c87384730875005600c800709f218342138ecb09f2006481d875308e612dc1e080a921b6173c13380148033013400c82c502a2057423990e90202013403785c1199e1234462406f800e20141b481b7055e0aa41464019823e12f483b8fd1210611cc026810121ce047c09081810932050c03787ad03be02940ab801910d611142e4406fa0ee3f44239804d0202439c841811f0242050c0c0849902ae05540038363003202b406f829104a21234037813300cd00661b181870032018a090c4bd02760b1208fc101009a001c08f81b9035e0b143cc8160823f420c873852b009a20147ca8eed20ee35ec23984990832047c1d98051008a0264160411f872a1722080c11f009a43fc1b48527220208940908753180e3bb4152810104a2026461b82e103620ab2090c04d058a054487f80a508e62fe4652839521d2448a08fc225009a41dc08f90c706d20cdc0318251013230da06ac1f501a9040608083db07ae0c02080c1011891047e207907682333f0414841158b9604a42e7404d809a18bc2398312809b046418f804d21ce152c2b888710c5e001c239860d20ee3fe4861813f023e02640ee856308b20c9446c90eb199e045208fcd8908a5046609e854a822b04d46f1404d8a961aac2b180a908e6013c0268f33064a0d32080c3db07ca0c0207ec125092a0d1207cca5107122cf206dc4a10546141c19d4043893e010c04140a188e633c405084ba81a321fc237889e814303e423f80250026028483b408d853e0232053c31d02490286342857f0369026e1c6888507be0f4c70d401f869619240ee864f000e11f400f80090db2026c0ac9031029a35e47f380a701420e9c89d40a18c92193c7728007014e013c09080230696) (ReplayFast.packedGroup 6 0x1cc06780db2106045206dcbe309f207cc24740cf8016030402c80d50152027c00180cf0ac6081408190050c22061a06ac09f01a7086c02c40cf818202a402c8003013e21fc06782050436072a067c073013e2f8c05485af038e160c0e186ad0f1603cc873407380b2027c10d80a90d9603040398058818308ec04f40a9813e179c04f80a908b201640678581066d02a604f805901822f8c05440cf8182016404f80c909f2125c603860108ee2f8c08a81f305b1032622c8c988183016410f809e806713440198340817b158c82480bd031902e64f8894b0fc62a4a02cc09f0662158c0d18633000608ac05c8cdf0c6e1d7c375876b0e1a3b043b086e31986063489980e300b2132c268813b0246251c59084fb21020b5c0608b1d01922b0c3e5820d1b5a43dc2ed8180819307e43948529015d030659082c9151d016638e85630346330c1cc9049031a0cc402c8947035a02f62dd80b480b30cc42b181a3031e2c8402c8333158502e6523832f122902b627b8004814f17ac309861905da270204fc055013e00ac53140598eb6205c01d82d10c320c3438687e7021a0d643c18d83026632cc77f843f0536066c2ca82290192047402c8b6c813f015435d40798a3605dc03c407b85a20d64372406b85a601aa01fcfa50ed61c343af8ec10ec21bdc55487bb01ce452c7d7814703420a84064843f1f2500761398eee80370d6437086e31d821c1c29f801d06e500160028b490672234a002c03f000a2c34400895a800b2a7401f801b00aa04d43b086e31f320b4c0028b4b15a601ae3b5870d0ec21bdc6d48faf1f76356200dc00313fa256c035807b228a01ec00d80990446085441982d911a501ee21085e711a501ae03581350ed600145688a9b085e2d2a03bc0c900ed006e5a0800313fa2a74169800515a6256c0e28b4b00360d542288c570e0e1b945938103021e1bdc10281f7161a356483b825d04e6204c4d190ed075a034a002c31f066a00145a4806b80aa2d12002c335169200fc0028099040a295436b85af1ed61082002c03f14aa256c00282df06620e9c1028b0d00a3134440b400585a2001406a8b0c807f000c4fe402b85fe015456f82ff00aa2d8430c8359007e00ac31b836518be3abc3af876b087e066c375870d06e20a6c022c0c9008a177a015c00305fe015401540458e061ce408f812900b60c1a01fc58b06b218643198003007e04dc65987090ec61bbc7d28591183605f201fc00306b218642da836518be3abc2ee85db0336032417f80550c6620fc115807704ee1b5a015c96d0c6608ac55380eb0056298c319822b15be25b4309803f18160114056403f8c6625b456f822b154e298c07585b5107e184c15d82bd007e011436187ab0eee09b41674045844e18cc56f822b154e16d45ae85690d3216bc2ec8cff09962cc201fc3e3033e118421f85df03361ce408c402b94c62b7c2da802a806f03240cd80768057184c5ae8569005600dc7fd846f1a421be437e86f70dde1df43838c1b04f6195479c87e906e60a5c072843f025d00de12e85cb0bb21eac3a683e28057184c605850f1e5644ac21f81e90da9002e00580370c1618340158045075e027c1da402b801600dc30585f50be61824015803f0226002c01b860b0bea17cc304802b17da00fe66782470b4900ae12c8036801700dc325864d0c8a01440ae825900162e8403d83d1173d002e01590b500a200dc05381fd0c9a01ac1488333048e096406790df04d6055c01f802b0c96182c322860901722ecc5e98bbf17da2ea45e3800b17ae101c2aa81fa814f093c01b406b806e3dd401b805102ba055c01f802b0c12183403580a70182036c5d78b8b177e062443a80bc81b700dc028815d007e00ac505815700d61824306860f04120c8c19989ef120e277c5c390970172036a060c1fd17322e7413a8bee80d717cc304860d0c1e17dc4ce820b1742130c25d89a080a300ac853403f805600dc304815f11d100ae01b803f02be00ac028860b09362392028c037007e057c015825900a218342f985f717da12d42a8402b8bb203046208351006e00fc127815f01ae05640368041002600ac0228259048e042c0a98055024a16d407f8bbf03fa04145e78ba5173a2f0c1cd806a820b0a640ba8bc5171a0e74082417583ce19ec36286bf0ec904960fe8b9717aa2f045e4822d1755042e01b81fd0be617e417f839307060c6a060c051006e00fc0af85f30c1218342fb84b519e5014601b803f02be035c2ec8501035e0144060873e80a307f43268037007e093c06b81af02ea0a240af860b11ca126c439825900a1036e0fe8bd717a60dbc5d9403f807e036c28085d90c16042c09282310d71049601f810b006e09645f6410b899602f201fc0370c961934322803f02ba2e8426880ff04b201ea07fc60b0c1a42da01fc03703fa0104127803f01fe2e745f78b99048e2e6c14b810481ff00dc306860f02ba049206dc1990c1a00dc325860b0be6183c2fb813b02162fac5f481a70cc22f6c58a8a03008a0d5c1da8e39004e12d45d080ff021e036a0d3c60d0276182c3078be90cc20f6458a839f03d9042e08580368333192c32285548217036489640c187e642aa05cc4c3017900de01b80b916fe2dec1e58b80817300dc05c8bdf07a62fa205cc3cf07ca2f82028c1fd17aa2f041368bcc806f)) (q (ReplayFast.packedGroup 6 0xfe012832300e500d601686491a32055c0128073001e00d401284fd0c66127c2f48ef7013900d60128073001e3464324856906f62094332808b006900ce23a8004805b08ec012402b800604f404c4027863e01cc012c02b004a086c1988027037222fc19788668057009c00088e2804f009401383330056000404440278646034a012c025004e0bfc02c8205037204ec40b402780f2009c198821f0426081401283930ac6436c0dc802d162a292c4c0861300660bb42f7803f0c721d7c02585d71d8200141778a3c807f009c1c98025148900ce01383931496009431986e90ed6307c796402d80f2009c16f8399004a0e4c319802d0dce1ba4390876b183e1b32016c079004e0cc410282df07320e4c0dc8003014e0bb417985ef021e1a940138393004a133c489402780f20094013802d026a1d8438e856317c600fc0c68cc304660e642688032807f0814013802d026a1d8438e86e30372134401f8399077500fe1908078806700cc01f8070805b2c840128b1505f60c7c0668ac306aa2a3a013ca4700b2081401281b9122a043c41a82f30f622982012c08d037201447d287610dc6009417f8837040a0162012c051005a01e40128005004e0304661402780660e641904025813602340288fa50ec21b8c03c8563028606e400184f3013e140401280a900b208140324025804e00940e640a980f2158c0a18be3021a0b2c05a86b2813f026c04680511f4a1d8437180790ac6050c5f1802d03721cfc2ec844f1b3a063410282f3021e24540868952813700b426281b9011a01447d287610e3a1c8c3af872500f2158c48a88f1027e0b2c05a896f1ade0012028c02d03720e4c028880112290146016807903720cc41028050811b06e403c808d005a026c102882312e9026e1988cc3017a0e640198004811b1344016cb21005a2b0c18f8059040a000c30981b900ca1ba43b586370cd601e430981b9000600b4561831f00b2081403286e90ed618dc16f80b70ac6197404f83f103ae104c272402d80f22f8c01680a9040a06340468cc30466158c0a1809b022a1d74796875f0e4a02d40028b1d1ade2c22054c1b91be62a3a046c1b900b20814054402d80f200b403c856302862f8c2658a47011a08140c68cc30466026c08a8b08813701e41c981b90ace09743dd8a8e811b04d43b086e303723e640b9402d8372184c01686f90ef21f2c2ec8f6704ba3ae4547407983be02342688078811b06e4087800112d102261918a6280f31ea40dc40718682122c00284630235019641b8f9900c9017e00081350ed21d043df805f009a1d140b5853d02a5017e00087bf000a1a5c02f406b80022d8202fc8e5210a054a02ac0010c6625a4115819115bd00fe0898004801b3404002400180aa000c09a87610dc600042b9807100bd000601f800d043201540078393026a1d840dc82050afa0e7c1cc85ab02061b8c7cc8a8f0ffe000201fc055064600fc03c8797000a01ac44f4079913e06e401f805500f2004c006800f09fa04d43b086e31f46040c247406b807e015409a87610dc606e47cc800d009a1d7c2bb806b119501e60dc82e9007e070402a800d001e04d43b086e300520ea444f8fa3020640da01fc055064605dc2b9808900f200fc1fb80c6807f06e41748055026a1d8438e86e30ed60e4c006826b000a059c5618a8f1f323e8c103878f007e10bc3dc4079801a436c0bb808908ae06e402a8633001e01e404682650816026c00381410a3e0a4439b8edd0116046204dc633001a01541c9808908ae06e40bb8079011a097417481350ec21c743718cf301360a44071818b1f46042204dc00d00820a0486380f31b3206e402a81350ec21b8c006826b0ae618cc2e0858b0472026c17583bd03de0a5c7cf822e811b0a2c0458041011a105c8638cf30b9e43ac6cc4079801a115427d82e9026a1dac38687610e5a1c7431982c700f219240fb827921b20fbc1fd800502ce04142aa850101b6074203cc00d058e115407f8079051e105c86c4079801a0b1c00784fb21b604d43b0871d0dee0e4c12e80b9000a0fec03c82d52102418c27781b31da6181407b40b985d2059c56180b90f76227a082c1bf057204141bb8ac282131044547408983720ba407181b900aa04d43b0871d0dc6022458a84110c662ab43d440898372015409a87610dc63e8c547882b037101e600983fb03aa01e416680890211033609a875f1d820e4c1a38f390f121764066400d801a05de18f805482eb13ac002404783b60012006c5d50ae6011c006805480d7185c134400d826a15cc001800d018a060c03589b082af19f404c40cd819a00120a9cad903ca2d4a0a3c2591bcd04de0878e08826713ec085412f9de2007a094c83b0ab1002e005902a824b002c0bf4123801609fa08fc00b0801047600583f88233002c45c4115801607aa089c00b1bc90436005842c8217002c775410580160e0207fc00b1d9503ce0058ed081d7002c32840db858a23a443f8393026a036c877875f0c461dcc3c740e79c122a8a072c4fd00060c8c04140db826a1dac31987b7114e154421787f48153205c523409f815201641028003013d03061cc8032815301cc3b6409f8c6608ac40b888e8043009c01082d880e70164127809f000602a403980cf00b213e406083ad0e01033e67182f08183027c02c80c10ac6) (ReplayFast.packedGroup 6 0x13400c8007002a044201cc0392092031c337821b014100e60639071018e00e42c090768073032402680c70c9e01fc3378039058a41dc1d680cd044a024c80e8161027201ba066c257052a0134063866f00ad031e871804d0192031c00a8056818f013406480c70cbe000c0fb80ea8193013404840c7818e125427e84f90006053c06440c7818e13f405040c7a0f2125436f40a180ae013619c804d0442189c01c80a0809b0ce4313831d00730c9402690e30071013602680568073000c19280c709fa00e2063d071204e320c07e4039809a00e2062c0590c420efc78740c38026439c01a802b004a01941be8261006503060158069001502fe2248342812f131c3ed40898112025c04e40b58e563b042b48027006a02d41f785c90bb22b2401240bd8102042a05dc02b0026030c01a40b9866a0246199800880cf32f43c98c4480a301446eb8de307aa313a028c051079e0f3462a405198960f9c6ee40118b5e018400886251f22215402884430b5e004403086251f22190c083849d0c8e14b47f1812b044101462d7801100c218947c88051066a2462028c0510022019c19c801080cf0cd42d7801100c218947c88a6480a300443cd805100220244023809500cd024619c8ecc80cf024403383d51baa136c6c540679876136c62640518b5e004403086251f221164083805100ce3fdc01180f101dd024662983d51bb5019e2d7801100c218947c881071c5e12746f7808280a316bc00880610c4a3e441d48458802300441d380611122015a008c001002201842bc805100a6104c2b485cf02660974012801306f23434018401180c2436c42a845909fa0e84209801100a615a42e78267159a0022008c09108be11641d48413074221540138061089a00d438584c700221a2c04140118e1600d4001822b0002436c23685030aea14ec08e873d00ce004205ac0271d6a00d2048c00900c216bc22285a721b6116411a85e88107020c0ba40618122018442a8cce81230cd4030845909fa041c42a80b505fe16bc05e80b9012237bc07d8085017502f60308855017a02d41ac87e4817b2b942d98ade81772cd42d98b3081730da4402845e816f021446540b580c20c9442a8a630b660c94533409186720884313831c811f040c03ac03301061262030c0b50672239c05a83350b5e0d9c7c886291e0e196c27c85b300ea052c0308549171101d61d388e280c3196c04785b30262117447b88e300c20f442c783d51975018657180910b5e3efc7e481310006196c298808f08ba02ec06f88f706d216bc843823f196201d403080f107d236bc6ec8d0301c206140e740b5999e00241d690db0b5e2fdc16c40b3888607c2055c09b015a16e404e817500463f6a002c163000902a6056809b013d029e26b852e800b13b4002409f89de001204ec4f10009026e1fd800481330ff4002409787fe0012046c51b0009022e28b800481131204002408789060012041c4f500090206279800480f311ec0024017802e033a010c4c10329005e00b802080e7158c0ce40719ce612a46b6406d80e201cc036830e80e7163c225407182f20c3c2538e9a80db0f1c25385911d3100463ab82d305a20042035c0e7140500060008b5e80cf000407c40658002074a02fc001097d01660008b6280af000410b405580020afa029c001215901460008896809700043404039800200e2021c001109d00fe00084d4806b000459c403180022ba2016c001160500ae0008972804f00045ab402580022da2009c001155d00460008a28801f0004535400b80022c7a004c8e9000300940398025001208ec01381350002000c03580550189002609a87610dc600ac000c0030002002404c821b01aa04d40c987608013002410d802500e60134000803f105e0864108839305fe13f4001823f04960944127800b0ea23fbc0a48067091d002e01280730726002410d804d000200fc417824f04a232e4013809701ba04bc0054009804a01cc0268001005a0024007882e801300940088073002600c419180088063009403982ff066e111c124825709120ec44524009804a13f40088009006a00b40398393004e000403680d70ab21efc0a34013802200940398393007e004c44a82591a1d004e0018025001213f40418011006a00b403980270252329436c805e80230024012802d00e604d43b3871507260bfc026826b000211340088399218e00fc41783ed0026343c670824904ae00c46748cf503ce02040934013804a01cc1c98009009a00441cc844d026a1d9c38a802d000200fc41783ed080609ac055400f801200941bd802d00e6013400084cb06fe20a40078510802300940728072801300941bd8035005a01cc02684fd004e000c00080110026014c1d4808b0b6220bc021842b0852127c2a28441023e00241de824904ae1efc02b8457017e15540dd8086806b0094039804b0c5a00d41d48003007e01442b480b280a30094039804d1a3200d41d483a105ca012c11c803f00a2192401681350ec21bdc27e8003036a123c28c84792236095c12e8291218e0164852835110fe3fec44f4059804e000481f8145035612442ab87be80a300940398035075219240ab80508097009401a83a90c92055c016807300960146191806c809700fc0128073009a0e4c201826b000218cc41785c1066e32e486380ab1a1d))) (q (q (ReplayFast.packedGroup 6 0x140788066803b0054015801f00ca017c19b844d06d6041c22c8def0a8a0184209800500ce23140b1808d012e232a00cc01f0141003604f800d000600b2006c5db0bba186c168801d0aba00d400685af001200e41ac801900b6008c6d6812d00ba00bc28087070eae118c25584b9006d00360068039803e00f2006c00d00b600d400e855d05a2176c2ee861b06b2008c6d6812d00ba00bc28087070eae118c255803700ae12e2006c035003a0b442ed85dd001a3bfc1f58018801b00741688039009a010c029806f01220032021c39f0aba130c0b24039803a16cc2ae82d10c36005402983bf0b321d2c33a80910611003601c8461001a174c02540358baa007600e8043003a17647b3825d009e1b847c68eef0069013e41b8205004e412200ec01d004e01cc16886e11e161bac0278efe80e720dc1029048809f186c2ee85db009e16540398dad06b20b44384877906e60dc429f819b057a09dc176807f0dc101ce1ac86ed0dde1b8c384884a803b013c168801d1dfe01cc553401d8bb6177430d8595003a1be437780771b59007630d85dd0bb6013c2ca807b003a2a9a03dc2d105da01ec6c88c5b176a1b840cd82bd00ff19a407684ab024101de1ac82d10df21bf437b8f0b0e321df43838f1901d214fc1b981f506e101ce37686ef0dc61bdc384814c805f0dcc017837080bb0aac017912a809f007c027808110dd013e00f88e2806f007c465402f832e01da011c6750dde1df4384865706e600dc1b840198aba0b441ac861b00320c24230819b0de21bbc3a487090b320dc402e8076804309640314007809e000c0108007074e0564001815b01123f8419b8009024500860ad87ee800f027424980130042001c0ad8015006200bc03f4007813a0564249815b00260374209801100e6021c011806700ca03ac00388bc813b000c249815b00260e2a033c1b700ce0f4c04e40a780aa3ff2050c05f0061027e015801f111d02767468e9d09b636c204dc05f0aa902660098015125101b602481690d1e022c0368e2c800f02e4003409381720cf2048c0b90201023605c81e0811702e41494089817211f2043c0b9077100061b38000810702e453240819c02000203fd147000101e605c888680e702e43f9406f9f7e0002034c64300010196320800080bf196c00040598c7a000202bc62700010156312800080a702e4565404d81722b0a025c0b9157d012605c8362808702e456f403d817222ba01cc0b915b500d605c8a7c806302e40ee402f817211f40d780a6805b007c43f402b864a0002013c5bf0001009676680d903fd008e056809c802f004c7e38c3d0931004e27e84f908b2005c19b80010c8e005c32184fd0bf6078c009802e802f00042df8016803f0ce4000401b8b7a000200bc3530027000427e8339002616fc46d401380020ce427e86470c8617ec57188da801318fc0004007803e35e468940018006001c000801b004a158c3a18013008613e400b8009022e008c10a817b04ce01bc2e78649017e026403a913b043a02341458431054e102477e4025800e015a00dc055000f001c009c0b90002005401280390069001e1bc80070002005401280350a1a004a003c001000e000405884fd0006006c01980218136027200dc5010456004e05c8001002a030c08180ba801f187432b85010a1a011a005c4c71d31001e04d80058066020a000c00100ae000c0108001005a00c40098055004a001c007803d00960204115800b00be00d400d8004800f001c01a800300170004012861d005a004c018835500aa158c115805f08de3e8c12e86e11872172a003c001005a004c02a856300160084003807905ba08ac0138081000b00140754027802600c4012802704c600aa016c31f0002008405e8027005a002c007839d099a0ca411582d10db600aa010c3790002004c06080548003004c010800100a60124099804d065208ac005839f21aa00aa024c003004200ac00980650002002c1cf822b00be04dc86a84e702c6130c02680ad0136027c04580348073004c013803100961142010c379012200ac0058021002605b403281368043008401c8007012202b48288013000b01e4015800b00ca197c09b808b000900e601080130ac6030403f40218ac601a4005803508ca008427d803900b2161c012850d00e6176421e87770e5a13741f7842900921092039c069001600d40108039004a14342b185c907de0764034800b006a008401c80250a1a1874398877b0cae02e4032801280b301a40058035004200e41cc84c31df61c6c395805907de201c0124059806a0e6400584c31df61c6c7608069004200e483285d9087a009201cc563013600e401290650b9e130c1cc861d0bb2097477d871b1d823e3432986550a0202a40b1801300ca411c1a4822a804300d40058069004e016404d90650bb200e41cc8021004900e604d8563015a161c01c80490851016601380350a062c1c0058087073201cc3ce805919320efc08380b31d2d021e01380350a063bec38d80b5018901a65f1800b000600ac0098069045500362808505001901fe03c80aa80d301fc03480ac80ff158c3a78ee900d21b8404d8f8d0b9e0974133904702c6022404e80870051013601384cd0015006e78c86490c9e006c0124039815a026c212401985a2187c0cf40158192013401c80530072) (ReplayFast.packedGroup 4 0x2601f87270d3600241e98e631ace3dfc6984009992230ac7bf8c12800f001c01440018092009400e8001005204c400880091189000627c80010036127a012c025003b0054595800f803a003a013c4431bde30fc07a401d802a0074024801f002e3b5c042401d809200740178011006a002400dc4f901360df43008075012a006c0574009800600240248103003e009c12b825101a2049412e841f0a8e0a2c4374035802a00047328fc900e100be0249149005304c4461401d8a920264042400f8092003c00e8021804200040038286803b003c02480150132007404280630d16008e0af8932803b004c00a8497006611c4042400f804a0d740128aa30092121c1748a2100460074014802f02da05bc0b88b590a1a003c7388dc91cda1ddc371815500fa00ec71480ca805f36946d38f470a1a129425386f91e222982014c0152132021200ec025008e01d40b181030039009600c8efc80470054238850105d22d6430e86570eee1b8c047807c803b06c403540198c8e017c00f80190082009400c801f048e0054015801700ca017c02c82871266028c052868b204a029c0364019803a017c00f801900ca020c028401d803a007c00c806500be01642b68023010606f2011c05f0c8e1164868837b002a041c6f78065075200442098029091e)) (q (ReplayFast.packedGroup 3 0xac00f8001000a14c40184005800214c400c80150026001403485fd00aa12647e48007066e05741238ef70146029434585e500d9001e00c800500d2015400985fd092e00042988049002a009c00880070116024c005400782a239ca002c015000214c40248009000e0014238801f002a005c05b4005802600042988049002a00cc03a825900c6009c0238005187e04aa004c013000214c40248015092e00cc12c84711186022c2638503196e3a141e48e9680030004003c01f00f10006024800f0002007424384f90132008406e8549000e01d424f837d012a006c0128023001100967348e7109b6369200dc1a91c5d) (ReplayFast.packedGroup 1 0x180010056007c016803d111e23ac07183591e321b843718ec10dd61c1c3e5853f1b5a0dc41b9800d087e0a6c0d280448003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26800 : (runProg 6 (evenMask 217) (s26800,get4 s26800 0) p26800).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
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
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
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
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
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
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h36 h46 h54 h56 h64 h78 h84 h92 h93 h99 h108 h117 h120 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u100 := (R u36 Z1818 36)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s26800 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4414 u93 93),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),(R Z5396 u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1919,Z6725,Z1919,Z1919⟩,⟨(R u121 Z2961 121),(R Z7547 u99 99),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z268,(R Z4797 u12 12),Z268,Z268⟩,⟨Z1110,(R (R Z5520 u93 93) u127 127),Z1110,Z1110⟩,⟨(R u121 Z2126 121),(R Z6832 u99 99),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3357,(R Z7808 u108 108),Z3357,Z3357⟩⟩,⟨⟨Z436,(R Z4945 u78 78),Z436,Z436⟩,⟨Z1355,(R (R Z5744 u56 56) u120 120),Z1355,Z1355⟩,⟨Z2401,(R Z7017 u99 99),Z2401,Z2401⟩,Z3611⟩,⟨⟨(R Z651 u93 93),Z5212,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1646,(R Z6014 u108 108),Z1646,Z1646⟩,⟨Z2602,(R Z7283 u108 108),Z2602,Z2602⟩,Z3907⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4582,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z908,(R Z5424 u93 93),Z908,Z908⟩,⟨Z1965,Z6746,Z1965,Z1965⟩,⟨(R u57 Z3032 57),(R (R Z7614 u99 99) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4824 u12 12) u93 93),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u7 Z1145 7),(R (R Z5565 u93 93) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2189,(R Z6863 u99 99),Z2189,Z2189⟩,⟨Z3427,(R Z7837 u108 108),Z3427,Z3427⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4970 u78 78) u93 93),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u92 Z1426 92),(R (R (R Z5787 u56 56) u120 120) u127 127),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨Z2438,(R Z7075 u99 99),Z2438,Z2438⟩,Z3713⟩,⟨⟨(R u7 Z720 7),Z5283,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1743,(R Z6154 u108 108),Z1743,Z1743⟩,⟨Z2657,Z7362,Z2657,Z2657⟩,(R Z4012 u12 12)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4682 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u92 (R u84 Z1001 84) 92),(R Z5463 u127 127),(R u92 (R u84 Z1001 84) 92),(R u92 (R u84 Z1001 84) 92)⟩,⟨(R u71 Z2007 71),Z6774,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u92 Z3115 92),Z7703,(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4866 u12 12),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1205 u20 20) u56 56),Z5609,(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2243,Z6892,Z2243,Z2243⟩,Z3491⟩,⟨⟨Z538,(R Z5013 u78 78),Z538,Z538⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R Z5820 u56 56) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2479 u64 64),(R Z7155 u99 99),(R Z2479 u64 64),(R Z2479 u64 64)⟩,Z3762⟩,⟨⟨Z761,(R Z5326 u127 127),Z761,Z761⟩,⟨Z1791,Z6394,Z1791,Z1791⟩,⟨(R (R Z2713 u100 100) u120 120),(R Z7437 u99 99),(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩,(R Z4091 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4743 u12 12) u78 78),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1046 u53 53),(R Z5493 u127 127),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R (R Z2082 u100 100) u120 120),Z6801,(R (R Z2082 u100 100) u120 120),(R (R Z2082 u100 100) u120 120)⟩,⟨Z3317,(R (R Z7778 u99 99) u108 108),Z3317,Z3317⟩⟩,⟨⟨Z386,(R (R Z4888 u12 12) u127 127),Z386,Z386⟩,⟨(R u121 Z1271 121),Z5641,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6955 u108 108),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R Z594 u108 108),(R Z5036 u78 78),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R Z1600 u93 93),(R (R (R Z5861 u56 56) u120 120) u127 127),(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u121 Z2535 121),Z7225,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3859⟩,⟨⟨Z809,(R Z5351 u127 127),Z809,Z809⟩,⟨(R u36 Z1834 36),(R (R Z6638 u99 99) u108 108),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R u117 Z2863 117),(R Z7479 u108 108),(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4305⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4458 u56 56) u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R (R Z5405 u56 56) u120 120),Z882,Z882⟩,⟨(R u54 Z1934 54),Z6732,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7561 u108 108),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z289,(R Z4804 u12 12),Z289,Z289⟩,⟨(R Z1124 u118 118),(R Z5537 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2151,Z6848,Z2151,Z2151⟩,⟨Z3382,(R (R Z7819 u99 99) u108 108),Z3382,Z3382⟩⟩,⟨⟨Z450,(R (R Z4951 u78 78) u127 127),Z450,Z450⟩,⟨(R Z1363 u28 28),(R (R Z5758 u56 56) u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2409,(R Z7023 u108 108),Z2409,Z2409⟩,Z3616⟩,⟨⟨Z663,(R Z5225 u93 93),Z663,Z663⟩,⟨Z1652,Z6042,Z1652,Z1652⟩,⟨(R Z2612 u118 118),Z7298,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3939⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4600,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z932,(R Z5429 u93 93),Z932,Z932⟩,⟨(R Z1975 u118 118),Z6751,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u121 Z3048 121),(R Z7627 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z325 71),(R Z4830 u12 12),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1163 71),(R (R Z5576 u93 93) u127 127),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2198,(R Z6867 u99 99),Z2198,Z2198⟩,⟨Z3445,(R Z7845 u108 108),Z3445,Z3445⟩⟩,⟨⟨(R Z491 u78 78),(R (R (R Z4978 u78 78) u93 93) u127 127),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R u92 (R u84 Z1431 84) 92),Z5796,(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R Z2450 u127 127),(R Z7103 u108 108),(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3732⟩,⟨⟨(R u71 Z733 71),(R (R Z5300 u56 56) u120 120),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1756,(R Z6218 u108 108),Z1756,Z1756⟩,⟨(R Z2663 u99 99),(R Z7370 u99 99),(R Z2663 u99 99),(R Z2663 u99 99)⟩,(R Z4026 u12 12)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4699 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u92 (R u84 Z1005 84) 92),Z5471,(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨(R u71 Z2019 71),Z6785,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3203 126),(R (R Z7714 u99 99) u108 108),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4870 u12 12),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1219 84),Z5618,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2248,(R Z6910 u99 99),Z2248,Z2248⟩,Z3503⟩,⟨⟨Z544,(R Z5019 u78 78),Z544,Z544⟩,⟨(R u126 Z1539 126),(R (R Z5835 u56 56) u120 120),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2489,(R Z7167 u108 108),Z2489,Z2489⟩,Z3789⟩,⟨⟨(R Z779 u12 12),(R Z5331 u93 93),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u36 Z1822 36),Z6442,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7458,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4190⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4749 u12 12) u78 78),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R Z1070 u93 93),(R Z5502 u127 127),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨(R u57 Z2091 57),Z6809,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z3323,(R Z7783 u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u1 Z396 1),(R (R (R Z4901 u12 12) u56 56) u120 120),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1288,(R (R Z5650 u56 56) u120 120),Z1288,Z1288⟩,⟨Z2334,(R Z6967 u108 108),Z2334,Z2334⟩,Z3570⟩,⟨⟨Z605,(R (R (R Z5044 u56 56) u78 78) u120 120),Z605,Z605⟩,⟨(R Z1604 u127 127),(R (R (R Z5872 u56 56) u120 120) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7261 u108 108),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3863⟩,⟨⟨(R u1 Z817 1),Z5374,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u36 Z1838 36),(R Z6674 u108 108),(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R u57 Z2940 57),(R Z7494 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R (R Z4358 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4543 u56 56) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z891 84),(R Z5411 u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1946 u46 46),Z6737,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z3018,(R Z7584 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z296,(R (R Z4812 u12 12) u127 127),Z296,Z296⟩,⟨(R Z1128 u118 118),(R Z5549 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6853,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3388,(R (R Z7823 u99 99) u108 108),Z3388,Z3388⟩⟩,⟨⟨Z460,(R Z4958 u78 78),Z460,Z460⟩,⟨(R u92 Z1369 92),(R Z5767 u127 127),(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨Z2417,Z7044,Z2417,Z2417⟩,Z3651⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5246 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6058,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2620,(R Z7313 u99 99),Z2620,Z2620⟩,(R (R Z3976 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4639 u56 56) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z942 u20 20),Z5435,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1986 7),Z6758,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z3069 u127 127),Z7634,(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4836 u12 12),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u71 Z1171 71),(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2210,(R Z6874 u108 108),Z2210,Z2210⟩,Z3454⟩,⟨⟨(R Z514 u12 12),(R Z4983 u78 78),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u92 Z1436 92),(R (R Z5804 u56 56) u120 120),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2454,(R Z7138 u99 99),Z2454,Z2454⟩,Z3739⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1760 u100 100),(R Z6322 u99 99),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2668,(R Z7381 u99 99),Z2668,Z2668⟩,(R Z4042 u12 12)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5479,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨(R u36 Z2041 36),(R Z6789 u108 108),(R u36 Z2041 36),(R u36 Z2041 36)⟩,⟨(R u126 (R (R Z3210 u118 118) u125 125) 126),(R Z7723 u108 108),(R u126 (R (R Z3210 u118 118) u125 125) 126),(R u126 (R (R Z3210 u118 118) u125 125) 126)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4876 u12 12),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u57 Z1239 57),Z5626,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u36 Z2256 36),Z6926,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3522⟩,⟨⟨(R u92 Z575 92),(R Z5023 u78 78),(R u92 Z575 92),(R u92 Z575 92)⟩,⟨Z1553,Z5841,Z1553,Z1553⟩,⟨(R Z2501 u108 108),(R Z7184 u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,Z3825⟩,⟨⟨(R Z783 u12 12),(R (R Z5339 u93 93) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u36 Z1826 36),(R Z6506 u99 99),(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨(R (R u117 Z2771 117) u125 125),(R Z7464 u108 108),(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4246⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4782 u12 12),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1082,(R Z5510 u93 93),Z1082,Z1082⟩,⟨(R u57 Z2100 57),(R Z6814 u108 108),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3333,(R Z7791 u108 108),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4934 u56 56) u78 78) u120 120),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z5722 u56 56) u120 120),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R Z2346 u125 125),Z6983,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3577⟩,⟨⟨Z618,(R (R Z5050 u78 78) u127 127),Z618,Z618⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5974,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7268 u108 108),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3875⟩,⟨⟨(R u1 Z827 1),(R Z5381 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R Z1894 u53 53),Z6714,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7510,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4562,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z902 84),(R Z5418 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1955,Z6742,Z1955,Z1955⟩,⟨(R u57 Z3022 57),Z7604,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4817 u12 12) u93 93),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u7 Z1137 7),(R (R Z5558 u93 93) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2185 u108 108),Z6858,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3415,(R (R Z7828 u99 99) u108 108),Z3415,Z3415⟩⟩,⟨⟨Z476,(R (R Z4965 u78 78) u127 127),Z476,Z476⟩,⟨(R u92 Z1377 92),(R (R Z5776 u56 56) u120 120),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨Z2429,(R Z7061 u99 99),Z2429,Z2429⟩,Z3672⟩,⟨⟨(R u7 Z713 7),(R Z5267 u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1712,Z6114,Z1712,Z1712⟩,⟨Z2637,(R Z7336 u99 99),Z2637,Z2637⟩,(R Z3990 u12 12)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4662 u56 56) u120 120),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z952 84),Z5441,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1993 7),Z6762,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7669 u99 99) u108 108),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4860 u12 12),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1182,Z5600,Z1182,Z1182⟩,⟨(R Z2238 u108 108),(R Z6879 u108 108),(R Z2238 u108 108),(R Z2238 u108 108)⟩,Z3470⟩,⟨⟨Z523,(R Z4989 u78 78),Z523,Z523⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5814 u56 56) u120 120),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨Z2472,(R Z7145 u99 99),Z2472,Z2472⟩,Z3756⟩,⟨⟨(R u71 Z749 71),Z5319,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1764 u100 100),Z6354,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2694,(R Z7407 u108 108),Z2694,Z2694⟩,(R Z4081 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4737 u12 12) u78 78) u93 93),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u92 (R u84 Z1016 84) 92),(R Z5487 u127 127),(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R (R Z2077 u100 100) u120 120),Z6797,(R (R Z2077 u100 100) u120 120),(R (R Z2077 u100 100) u120 120)⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7769 u99 99),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4883 u12 12),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1248 57),Z5632,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2308,(R Z6939 u99 99),Z2308,Z2308⟩,Z3546⟩,⟨⟨Z583,(R Z5030 u78 78),Z583,Z583⟩,⟨Z1560,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1560,Z1560⟩,⟨(R Z2506 u108 108),(R Z7208 u99 99),(R Z2506 u108 108),(R Z2506 u108 108)⟩,Z3837⟩,⟨⟨(R Z805 u78 78),Z5344,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨(R u36 Z1830 36),(R Z6602 u99 99),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2825,(R (R Z7470 u99 99) u108 108),Z2825,Z2825⟩,(R (R Z4301 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4789 u12 12),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1104,(R Z5515 u93 93),Z1104,Z1104⟩,⟨(R u121 Z2119 121),(R Z6822 u99 99),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3351,(R Z7798 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z427 65),(R Z4939 u78 78),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u92 Z1326 92),(R (R Z5735 u56 56) u120 120),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u126 Z2386 126),(R Z7002 u99 99),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3593⟩,⟨⟨(R (R Z646 u78 78) u93 93),(R (R Z5205 u56 56) u120 120),(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨(R u92 Z1633 92),Z5998,(R u92 Z1633 92),(R u92 Z1633 92)⟩,⟨(R u54 Z2573 54),(R Z7275 u99 99),(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3883⟩,⟨⟨(R u65 Z849 65),(R Z5389 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u117 Z1903 117),Z6719,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u121 Z2953 121),Z7520,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4386 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4419 u93 93) u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R (R Z5400 u56 56) u120 120),Z859,Z859⟩,⟨Z1924,(R Z6727 u108 108),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R (R Z7548 u99 99) u108 108),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z269,(R (R Z4798 u12 12) u127 127),Z269,Z269⟩,⟨Z1113,(R Z5533 u93 93),Z1113,Z1113⟩,⟨(R u121 Z2128 121),Z6834,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3372,Z7810,Z3372,Z3372⟩⟩,⟨⟨Z440,(R Z4946 u78 78),Z440,Z440⟩,⟨Z1358,(R (R Z5750 u56 56) u120 120),Z1358,Z1358⟩,⟨Z2402,(R (R Z7018 u99 99) u108 108),Z2402,Z2402⟩,Z3613⟩,⟨⟨Z653,(R (R Z5219 u56 56) u120 120),Z653,Z653⟩,⟨(R u92 Z1649 92),Z6018,(R u92 Z1649 92),(R u92 Z1649 92)⟩,⟨(R Z2607 u118 118),(R Z7287 u108 108),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3915⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4586 u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z909,(R Z5425 u93 93),Z909,Z909⟩,⟨Z1968,Z6748,Z1968,Z1968⟩,⟨(R u57 Z3034 57),(R Z7615 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z4825 u12 12) u93 93) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z5569 u56 56) u93 93) u120 120),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2194,(R Z6864 u99 99),Z2194,Z2194⟩,⟨Z3428,(R Z7838 u108 108),Z3428,Z3428⟩⟩,⟨⟨(R Z488 u78 78),(R (R Z4973 u78 78) u93 93),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R Z5788 u127 127),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2440,Z7077,Z2440,Z2440⟩,Z3715⟩,⟨⟨(R u7 Z722 7),(R (R Z5289 u56 56) u120 120),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1744,Z6162,Z1744,Z1744⟩,⟨(R Z2660 u99 99),Z7364,(R Z2660 u99 99),(R Z2660 u99 99)⟩,(R Z4014 u12 12)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4683 u56 56) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z1002 84),Z5465,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u71 Z2012 71),(R Z6775 u108 108),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3118 u108 108),(R Z7705 u99 99),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z4867 u12 12) u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R Z1206 u56 56),(R (R Z5614 u56 56) u120 120),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u36 Z2244 36),(R Z6894 u99 99),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3498⟩,⟨⟨Z540,(R Z5014 u78 78),Z540,Z540⟩,⟨(R (R Z1470 u30 30) u61 61),Z5821,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z7156 u99 99),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3763⟩,⟨⟨Z768,(R Z5327 u93 93),Z768,Z768⟩,⟨(R u36 Z1819 36),Z6406,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u117 Z2758 117),(R Z7440 u108 108),(R u117 Z2758 117),(R u117 Z2758 117)⟩,(R Z4093 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4744 u12 12) u78 78),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1050,(R (R Z5496 u56 56) u120 120),Z1050,Z1050⟩,⟨Z2083,(R Z6802 u108 108),Z2083,Z2083⟩,⟨Z3318,(R Z7779 u99 99),Z3318,Z3318⟩⟩,⟨⟨Z387,(R (R (R Z4891 u12 12) u56 56) u120 120),Z387,Z387⟩,⟨(R u121 Z1276 121),(R Z5642 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6957,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3564⟩,⟨⟨Z599,(R Z5037 u78 78),Z599,Z599⟩,⟨(R (R Z1601 u93 93) u127 127),(R (R Z5866 u56 56) u120 120),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7241 u99 99),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3860⟩,⟨⟨(R Z810 u78 78),Z5366,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨(R u36 Z1835 36),(R Z6642 u99 99),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R u117 Z2864 117),Z7481,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4306⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4462,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z884,Z5406,Z884,Z884⟩,⟨Z1937,Z6733,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7562 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z292,(R Z4805 u12 12),Z292,Z292⟩,⟨(R Z1125 u118 118),(R (R (R Z5539 u56 56) u93 93) u120 120),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6849 u99 99),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3384,(R Z7820 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z457,(R (R Z4952 u78 78) u93 93),Z457,Z457⟩,⟨(R Z1364 u28 28),Z5759,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2412,(R Z7027 u108 108),Z2412,Z2412⟩,Z3618⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R (R Z5232 u56 56) u93 93) u120 120),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u1 Z1666 1),Z6046,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2613,(R Z7300 u99 99),Z2613,Z2613⟩,Z3947⟩⟩,⟨⟨⟨Z35,(R (R Z4610 u56 56) u120 120),Z35,Z35⟩,⟨Z935,(R (R Z5430 u93 93) u127 127),Z935,Z935⟩,⟨(R Z1976 u118 118),Z6755,(R Z1976 u118 118),(R Z1976 u118 118)⟩,⟨(R u121 Z3058 121),(R Z7628 u108 108),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4831 u12 12),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1165 71),(R (R (R Z5578 u56 56) u93 93) u120 120),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2202,(R Z6868 u99 99),Z2202,Z2202⟩,⟨Z3446,(R Z7849 u108 108),Z3446,Z3446⟩⟩,⟨⟨(R Z492 u78 78),(R Z4980 u78 78),(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u92 Z1432 92),(R (R Z5799 u56 56) u120 120),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R Z2451 u127 127),(R Z7114 u108 108),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3733⟩,⟨⟨(R u71 Z736 71),Z5301,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1757,Z6226,Z1757,Z1757⟩,⟨(R Z2664 u99 99),(R Z7377 u99 99),(R Z2664 u99 99),(R Z2664 u99 99)⟩,(R Z4030 u12 12)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4722 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u92 (R u84 Z1007 84) 92),(R Z5472 u127 127),(R u92 (R u84 Z1007 84) 92),(R u92 (R u84 Z1007 84) 92)⟩,⟨(R u71 Z2023 71),(R Z6786 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3205 126),(R Z7715 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4873 u12 12) u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1220 84),(R (R Z5622 u56 56) u120 120),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u36 Z2250 36),(R Z6913 u108 108),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3505⟩,⟨⟨Z545,(R (R Z5020 u78 78) u127 127),Z545,Z545⟩,⟨(R u126 Z1541 126),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2490,(R Z7168 u108 108),Z2490,Z2490⟩,Z3792⟩,⟨⟨(R Z780 u12 12),(R Z5332 u93 93),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u36 Z1823 36),Z6450,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7459,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4194⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R (R Z4750 u12 12) u78 78) u127 127),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1076,(R (R Z5506 u56 56) u120 120),Z1076,Z1076⟩,⟨(R u57 Z2093 57),Z6810,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3325,(R Z7787 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z398 1),(R (R (R (R Z4902 u12 12) u56 56) u120 120) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1296,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1296,Z1296⟩,⟨(R Z2342 u125 125),Z6973,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3572⟩,⟨⟨Z606,(R Z5045 u78 78),Z606,Z606⟩,⟨(R (R Z1605 u93 93) u127 127),Z5954,(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u121 Z2547 121),Z7262,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3864⟩,⟨⟨(R u1 Z821 1),Z5375,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u36 Z1839 36),(R Z6690 u108 108),(R u36 Z1839 36),(R u36 Z1839 36)⟩,⟨(R u57 Z2941 57),(R Z7497 u108 108),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4359 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4546,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),(R (R Z5415 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1951,Z6739,Z1951,Z1951⟩,⟨(R u57 Z3019 57),(R Z7598 u99 99),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4813 u12 12) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1129,(R (R Z5550 u93 93) u127 127),Z1129,Z1129⟩,⟨Z2171,Z6854,Z2171,Z2171⟩,⟨Z3390,(R Z7824 u99 99),Z3390,Z3390⟩⟩,⟨⟨(R Z461 u12 12),(R Z4959 u78 78),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u92 Z1370 92),Z5769,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2423,(R Z7046 u99 99),Z2423,Z2423⟩,Z3653⟩,⟨⟨Z705,Z5263,Z705,Z705⟩,⟨(R u65 Z1694 65),(R Z6074 u99 99),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2623,(R Z7316 u108 108),Z2623,Z2623⟩,(R Z3982 u12 12)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4640 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z945 84),Z5437,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u7 Z1987 7),Z6759,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3071,(R Z7639 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4837 u12 12) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u71 Z1172 71),(R (R Z5586 u93 93) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2212,Z6875,Z2212,Z2212⟩,Z3456⟩,⟨⟨(R Z515 u12 12),(R Z4984 u78 78),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R Z5806 u127 127),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2459,(R Z7141 u108 108),Z2459,Z2459⟩,Z3741⟩,⟨⟨(R u71 Z745 71),(R Z5313 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1761 u100 100),(R Z6334 u108 108),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u36 Z2669 36),(R Z7384 u108 108),(R u36 Z2669 36),(R u36 Z2669 36)⟩,(R (R Z4046 u12 12) u127 127)⟩⟩,⟨⟨⟨Z87,(R (R (R Z4727 u56 56) u120 120) u127 127),Z87,Z87⟩,⟨(R u84 Z1012 84),(R Z5480 u127 127),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u36 Z2048 36),Z6790,(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7727 u108 108),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),(R (R (R Z4880 u12 12) u56 56) u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u57 Z1242 57),(R (R Z5629 u56 56) u120 120),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u36 Z2259 36),Z6927,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3524⟩,⟨⟨Z577,(R (R (R Z5026 u56 56) u78 78) u120 120),Z577,Z577⟩,⟨Z1554,(R Z5842 u127 127),Z1554,Z1554⟩,⟨(R Z2502 u108 108),Z7185,(R Z2502 u108 108),(R Z2502 u108 108)⟩,Z3830⟩,⟨⟨Z791,Z5341,Z791,Z791⟩,⟨(R u36 Z1827 36),(R Z6518 u108 108),(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7466,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R Z4250 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4783 u12 12) u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u54 Z1083 54),(R Z5511 u93 93),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2112 121),Z6816,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3337,(R Z7792 u108 108),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z421 65),(R Z4935 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5724 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u126 Z2377 126),(R Z6985 u99 99),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3579⟩,⟨⟨Z620,(R (R (R Z5054 u56 56) u78 78) u120 120),Z620,Z620⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5978,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2560,(R Z7272 u99 99),Z2560,Z2560⟩,Z3880⟩,⟨⟨(R u65 Z843 65),Z5382,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1899,Z6715,Z1899,Z1899⟩,⟨(R u121 Z2949 121),Z7513,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4370 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4570,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),(R Z5421 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1957,Z6743,Z1957,Z1957⟩,⟨(R u57 Z3029 57),(R Z7605 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4819 u12 12) u93 93),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u7 Z1139 7),(R Z5560 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2186 u108 108),(R Z6859 u108 108),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3422,(R (R Z7829 u99 99) u108 108),Z3422,Z3422⟩⟩,⟨⟨Z481,(R (R Z4966 u78 78) u93 93),Z481,Z481⟩,⟨Z1393,Z5777,Z1393,Z1393⟩,⟨Z2431,Z7063,Z2431,Z2431⟩,Z3707⟩,⟨⟨(R u7 Z714 7),(R (R Z5274 u56 56) u120 120),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u36 Z1714 36),Z6118,(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨Z2640,(R Z7339 u108 108),Z2640,Z2640⟩,(R (R Z3994 u12 12) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4663 u56 56) u120 120),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z958,(R Z5442 u127 127),Z958,Z958⟩,⟨(R u7 Z1995 7),Z6764,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R Z7671 u99 99),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z334,(R Z4861 u12 12),Z334,Z334⟩,⟨Z1184,Z5601,Z1184,Z1184⟩,⟨(R (R Z2239 u99 99) u108 108),(R Z6880 u108 108),(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,Z3471⟩,⟨⟨Z526,(R (R Z4990 u78 78) u127 127),Z526,Z526⟩,⟨(R u92 Z1443 92),(R (R (R Z5815 u56 56) u120 120) u127 127),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7148 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3757⟩,⟨⟨(R u71 Z751 71),Z5320,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u36 Z1770 36),Z6358,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u84 Z2696 84),(R Z7416 u99 99),(R u84 Z2696 84),(R u84 Z2696 84)⟩,(R Z4082 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4738 u12 12) u78 78),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1019 84),Z5489,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R Z2078 u100 100),Z6798,(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R u126 Z3302 126),(R Z7772 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4884 u12 12),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1253 57),(R (R Z5635 u56 56) u120 120),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2310,Z6941,Z2310,Z2310⟩,Z3547⟩,⟨⟨(R u92 Z584 92),(R (R (R Z5033 u56 56) u78 78) u120 120),(R u92 Z584 92),(R u92 Z584 92)⟩,⟨Z1562,(R Z5852 u127 127),Z1562,Z1562⟩,⟨Z2507,(R Z7211 u108 108),Z2507,Z2507⟩,Z3840⟩,⟨⟨(R Z806 u78 78),Z5345,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u36 Z1831 36),(R Z6614 u108 108),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2842,(R Z7471 u99 99),Z2842,Z2842⟩,(R (R Z4302 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4791 u12 12),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1105,(R Z5516 u93 93),Z1105,Z1105⟩,⟨(R u121 Z2121 121),(R Z6825 u108 108),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3352,(R (R Z7799 u99 99) u108 108),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z428 65),(R Z4941 u78 78),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u92 Z1328 92),Z5736,(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u126 Z2388 126),(R Z7005 u108 108),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3595⟩,⟨⟨(R Z647 u78 78),Z5206,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨(R u92 Z1638 92),(R Z6002 u99 99),(R u92 Z1638 92),(R u92 Z1638 92)⟩,⟨(R u54 Z2579 54),(R Z7276 u99 99),(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3885⟩,⟨⟨(R u65 Z851 65),Z5390,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u117 Z1905 117),Z6722,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u121 Z2955 121),(R Z7532 u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4409 u56 56) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4430,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,Z5401,Z864,Z864⟩,⟨(R u54 Z1930 54),Z6729,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z2963 121),(R Z7550 u99 99),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z270,(R (R Z4799 u12 12) u93 93),Z270,Z270⟩,⟨Z1116,(R Z5534 u93 93),Z1116,Z1116⟩,⟨Z2131,(R Z6835 u108 108),Z2131,Z2131⟩,⟨Z3373,(R Z7812 u108 108),Z3373,Z3373⟩⟩,⟨⟨Z446,(R (R (R Z4949 u56 56) u78 78) u120 120),Z446,Z446⟩,⟨Z1361,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1361,Z1361⟩,⟨Z2404,(R Z7019 u99 99),Z2404,Z2404⟩,Z3614⟩,⟨⟨Z654,(R Z5221 u127 127),Z654,Z654⟩,⟨(R u92 Z1650 92),Z6022,(R u92 Z1650 92),(R u92 Z1650 92)⟩,⟨(R Z2608 u118 118),(R Z7288 u108 108),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3923⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4590,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z915,(R Z5426 u93 93),Z915,Z915⟩,⟨(R Z1971 u118 118),Z6749,(R Z1971 u118 118),(R Z1971 u118 118)⟩,⟨(R u121 Z3046 121),(R Z7616 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4828 u12 12),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u7 Z1148 7),(R Z5570 u93 93),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2195,(R (R Z6865 u99 99) u108 108),Z2195,Z2195⟩,⟨Z3430,(R Z7843 u108 108),Z3430,Z3430⟩⟩,⟨⟨(R Z489 u78 78),(R (R (R (R Z4976 u56 56) u78 78) u93 93) u120 120),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R u92 (R u84 Z1429 84) 92),Z5790,(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R Z2448 u127 127),(R Z7078 u108 108),(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3716⟩,⟨⟨(R u7 Z723 7),(R (R Z5295 u56 56) u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1746,Z6190,Z1746,Z1746⟩,⟨Z2661,(R Z7366 u108 108),Z2661,Z2661⟩,(R Z4018 u12 12)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4691 u127 127),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1003 84),Z5466,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u71 Z2013 71),Z6777,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u126 Z3200 126),(R Z7708 u108 108),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4868 u12 12),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1207 u20 20) u56 56),Z5615,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2245,(R Z6897 u108 108),Z2245,Z2245⟩,Z3500⟩,⟨⟨Z541,(R Z5016 u78 78),Z541,Z541⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5825 u56 56) u120 120),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨Z2482,(R Z7159 u108 108),Z2482,Z2482⟩,Z3764⟩,⟨⟨Z774,(R Z5329 u93 93),Z774,Z774⟩,⟨(R u36 Z1820 36),Z6418,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u117 Z2761 117),Z7456,(R u117 Z2761 117),(R u117 Z2761 117)⟩,(R (R (R Z4111 u56 56) u78 78) u120 120)⟩⟩,⟨⟨⟨Z141,(R (R Z4745 u12 12) u78 78),Z141,Z141⟩,⟨(R u117 Z1053 117),(R Z5498 u127 127),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u57 Z2086 57),Z6804,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3319,(R Z7780 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4893 u12 12) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1277 121),(R (R Z5644 u56 56) u120 120),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2323,Z6959,Z2323,Z2323⟩,Z3566⟩,⟨⟨Z602,(R (R (R Z5039 u56 56) u78 78) u120 120),Z602,Z602⟩,⟨(R (R Z1602 u93 93) u127 127),(R (R (R Z5867 u56 56) u120 120) u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u121 Z2541 121),(R Z7244 u108 108),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3861⟩,⟨⟨Z811,Z5368,Z811,Z811⟩,⟨(R u36 Z1836 36),(R Z6646 u99 99),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨(R (R Z2876 u120 120) u127 127),(R Z7483 u108 108),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4466 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z885 u20 20),(R Z5407 u127 127),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u54 Z1940 54),Z6734,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7574 u108 108),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R Z294 u78 78),(R Z4806 u12 12),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R Z1126 u118 118),(R Z5542 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6851,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3385,(R Z7821 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z458,(R Z4953 u78 78),Z458,Z458⟩,⟨(R Z1365 u28 28),(R (R Z5765 u56 56) u120 120),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2413,(R Z7031 u108 108),Z2413,Z2413⟩,Z3619⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5234 u93 93) u127 127),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨(R u1 Z1672 1),Z6050,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2614,Z7302,Z2614,Z2614⟩,(R (R Z3963 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4614,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z938 u20 20),Z5433,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1981 7),Z6756,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),Z7630,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4832 u12 12),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u71 Z1167 71),(R (R Z5580 u93 93) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2207,(R Z6870 u108 108),Z2207,Z2207⟩,⟨Z3451,(R Z7851 u108 108),Z3451,Z3451⟩⟩,⟨⟨Z493,(R Z4981 u78 78),Z493,Z493⟩,⟨(R u92 (R u84 Z1434 84) 92),Z5800,(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2452 u127 127),Z7119,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3735⟩,⟨⟨(R u71 Z739 71),(R (R Z5304 u56 56) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1758,Z6234,Z1758,Z1758⟩,⟨(R Z2665 u99 99),(R Z7378 u99 99),(R Z2665 u99 99),(R Z2665 u99 99)⟩,(R (R (R Z4038 u12 12) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4723 u56 56) u120 120),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1008 84),Z5476,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2030,Z6787,Z2030,Z2030⟩,⟨(R u126 Z3206 126),(R Z7716 u99 99),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4874 u12 12),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1232 u120 120),Z5623,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u36 Z2253 36),Z6923,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3519⟩,⟨⟨Z573,(R Z5021 u78 78),Z573,Z573⟩,⟨(R u126 Z1544 126),(R Z5837 u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2495,Z7179,Z2495,Z2495⟩,Z3823⟩,⟨⟨(R Z781 u12 12),(R Z5333 u93 93),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨(R u36 Z1824 36),Z6486,(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),(R Z7461 u99 99),(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4202⟩⟩,⟨⟨⟨(R Z189 u100 100),(R Z4774 u12 12),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1077,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z6811 u99 99),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3326,Z7788,Z3326,Z3326⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4903 u12 12) u127 127),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5652 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2344 u125 125),(R Z6978 u108 108),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3574⟩,⟨⟨Z609,(R (R Z5046 u78 78) u127 127),Z609,Z609⟩,⟨Z1606,Z5962,Z1606,Z1606⟩,⟨(R u121 Z2548 121),Z7263,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3866⟩,⟨⟨(R u1 Z823 1),(R (R Z5379 u56 56) u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1844 36),(R Z6694 u108 108),(R u36 Z1844 36),(R u36 Z1844 36)⟩,⟨(R u57 Z2946 57),Z7503,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4360 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4554,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z897,(R (R (R Z5416 u56 56) u120 120) u127 127),Z897,Z897⟩,⟨Z1952,Z6740,Z1952,Z1952⟩,⟨(R u57 Z3020 57),(R Z7601 u108 108),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4815 u12 12) u93 93),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1132 7),(R Z5552 u93 93),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2180,(R Z6856 u99 99),Z2180,Z2180⟩,⟨Z3412,(R Z7825 u99 99),Z3412,Z3412⟩⟩,⟨⟨(R Z462 u12 12),(R (R (R Z4963 u56 56) u78 78) u120 120),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u92 Z1373 92),(R (R Z5771 u56 56) u120 120),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2426,(R Z7049 u108 108),Z2426,Z2426⟩,Z3656⟩,⟨⟨(R u7 Z707 7),(R (R Z5265 u56 56) u120 120),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u65 Z1695 65),(R Z6086 u108 108),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2626,(R Z7325 u99 99),Z2626,Z2626⟩,(R Z3986 u12 12)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4642,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z947 84),Z5438,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u7 Z1990 7),(R Z6760 u108 108),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7641,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z4856 u12 12) u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u71 Z1174 71),Z5598,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2236 u99 99) u108 108),Z6876,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,Z3458⟩,⟨⟨(R Z518 u12 12),(R Z4985 u78 78),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R (R Z5808 u56 56) u120 120),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨Z2461,Z7142,Z2461,Z2461⟩,Z3750⟩,⟨⟨(R u71 Z746 71),Z5314,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1762 u100 100),Z6338,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2674 36),(R Z7393 u108 108),(R u36 Z2674 36),(R u36 Z2674 36)⟩,(R Z4061 u78 78)⟩⟩,⟨⟨⟨Z88,(R (R Z4735 u12 12) u78 78),Z88,Z88⟩,⟨(R u92 (R u84 Z1013 84) 92),(R (R Z5485 u56 56) u120 120),(R u92 (R u84 Z1013 84) 92),(R u92 (R u84 Z1013 84) 92)⟩,⟨Z2058,Z6791,Z2058,Z2058⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7728 u108 108),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4881 u12 12),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u57 Z1244 57),Z5630,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2265 u12 12),(R Z6928 u108 108),(R Z2265 u12 12),(R Z2265 u12 12)⟩,Z3525⟩,⟨⟨(R u92 Z578 92),(R (R Z5028 u78 78) u127 127),(R u92 Z578 92),(R u92 Z578 92)⟩,⟨Z1557,(R Z5846 u127 127),Z1557,Z1557⟩,⟨(R Z2503 u108 108),(R Z7195 u99 99),(R Z2503 u108 108),(R Z2503 u108 108)⟩,Z3833⟩,⟨⟨Z802,Z5342,Z802,Z802⟩,⟨(R u36 Z1828 36),Z6526,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z7468 u99 99),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4785 u12 12) u93 93),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1088,(R Z5512 u93 93),Z1088,Z1088⟩,⟨(R u121 Z2115 121),Z6817,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3339,Z7794,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z422 65),(R Z4937 u78 78),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u92 Z1315 92),(R (R Z5729 u56 56) u120 120),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u126 Z2380 126),(R Z6988 u108 108),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3589⟩,⟨⟨Z621,(R (R (R (R Z5055 u56 56) u78 78) u120 120) u127 127),Z621,Z621⟩,⟨(R (R Z1630 u30 30) u64 64),Z5986,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u54 Z2561 54),(R Z7273 u99 99),(R u54 Z2561 54),(R u54 Z2561 54)⟩,Z3881⟩,⟨⟨(R u65 Z845 65),Z5383,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u117 Z1900 117),Z6716,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u121 Z2951 121),(R Z7515 u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4578 u56 56) u120 120),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z905 84),(R Z5422 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1961,(R Z6744 u108 108),Z1961,Z1961⟩,⟨(R u57 Z3030 57),(R Z7608 u108 108),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4820 u12 12) u93 93),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z5563 u56 56) u93 93) u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2187,Z6861,Z2187,Z2187⟩,⟨Z3424,(R Z7830 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z482,(R (R Z4968 u78 78) u93 93),Z482,Z482⟩,⟨(R u92 (R u84 Z1422 84) 92),(R (R Z5780 u56 56) u120 120),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨Z2432,(R Z7064 u108 108),Z2432,Z2432⟩,Z3708⟩,⟨⟨(R u7 Z716 7),Z5275,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u36 Z1723 36),Z6126,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2644,(R Z7346 u99 99),Z2644,Z2644⟩,(R Z3998 u12 12)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4666,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z969,Z5454,Z969,Z969⟩,⟨(R u7 Z1996 7),Z6771,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u92 Z3104 92),(R Z7698 u99 99),(R u92 Z3104 92),(R u92 Z3104 92)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4862 u12 12),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1196,Z5603,Z1196,Z1196⟩,⟨(R (R Z2240 u99 99) u108 108),Z6881,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,Z3472⟩,⟨⟨Z529,(R (R (R Z5009 u56 56) u78 78) u120 120),Z529,Z529⟩,⟨Z1459,(R Z5816 u127 127),Z1459,Z1459⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z7153 u99 99),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3759⟩,⟨⟨Z754,(R (R Z5324 u56 56) u120 120),Z754,Z754⟩,⟨(R u36 Z1771 36),(R Z6374 u99 99),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u84 Z2701 84),(R Z7419 u108 108),(R u84 Z2701 84),(R u84 Z2701 84)⟩,(R Z4086 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4741 u12 12) u78 78),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1023,(R (R Z5491 u56 56) u120 120),Z1023,Z1023⟩,⟨(R (R Z2079 u100 100) u120 120),(R Z6799 u99 99),(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u126 Z3306 126),Z7774,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z369 71),(R (R (R Z4886 u12 12) u56 56) u120 120),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1265 121),Z5636,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6942 u108 108),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3548⟩,⟨⟨(R u92 Z586 92),(R Z5034 u78 78),(R u92 Z586 92),(R u92 Z586 92)⟩,⟨Z1566,(R (R Z5854 u56 56) u120 120),Z1566,Z1566⟩,⟨(R u57 Z2509 57),(R Z7220 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3854⟩,⟨⟨(R Z807 u78 78),(R (R Z5349 u56 56) u120 120),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨(R u36 Z1832 36),Z6622,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2843,(R Z7472 u99 99),Z2843,Z2843⟩,(R (R Z4303 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4792 u12 12),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1107,(R (R (R Z5518 u56 56) u93 93) u120 120),Z1107,Z1107⟩,⟨(R u121 Z2123 121),Z6830,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3353,(R Z7800 u99 99),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z430 65),(R Z4942 u78 78),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1339,(R (R Z5740 u56 56) u120 120),Z1339,Z1339⟩,⟨(R u126 Z2391 126),Z7007,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3596⟩,⟨⟨(R (R Z649 u78 78) u93 93),(R Z5208 u93 93),(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨(R u92 Z1643 92),Z6006,(R u92 Z1643 92),(R u92 Z1643 92)⟩,⟨(R Z2584 u58 58),(R Z7277 u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3886⟩,⟨⟨(R u65 Z853 65),(R (R Z5394 u56 56) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u117 Z1911 117),Z6723,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u121 Z2956 121),(R Z7535 u108 108),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4411 u56 56) u93 93) u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4434,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z873,(R Z5402 u127 127),Z873,Z873⟩,⟨Z1931,Z6731,Z1931,Z1931⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7557 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨Z272,(R Z4800 u12 12),Z272,Z272⟩,⟨Z1119,(R Z5535 u93 93),Z1119,Z1119⟩,⟨Z2136,Z6837,Z2136,Z2136⟩,⟨Z3375,(R Z7813 u108 108),Z3375,Z3375⟩⟩,⟨⟨Z447,(R Z4950 u78 78),Z447,Z447⟩,⟨(R Z1362 u28 28),Z5754,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2407,(R Z7020 u99 99),Z2407,Z2407⟩,Z3615⟩,⟨⟨Z657,(R Z5222 u93 93),Z657,Z657⟩,⟨(R u92 Z1651 92),Z6038,(R u92 Z1651 92),(R u92 Z1651 92)⟩,⟨(R Z2611 u118 118),(R Z7289 u108 108),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3931⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4594,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z917,(R (R (R Z5428 u56 56) u93 93) u120 120),Z917,Z917⟩,⟨(R Z1974 u118 118),Z6750,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨(R u121 Z3047 121),(R Z7623 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4829 u12 12),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1158 71),(R (R (R Z5574 u56 56) u93 93) u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2196,(R Z6866 u99 99),Z2196,Z2196⟩,⟨Z3443,(R Z7844 u108 108),Z3443,Z3443⟩⟩,⟨⟨Z490,(R (R Z4977 u78 78) u93 93),Z490,Z490⟩,⟨(R u92 Z1430 92),(R (R Z5793 u56 56) u120 120),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨Z2449,(R Z7091 u108 108),Z2449,Z2449⟩,Z3725⟩,⟨⟨(R u7 Z725 7),Z5296,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1755,(R Z6206 u99 99),Z1755,Z1755⟩,⟨(R Z2662 u99 99),Z7367,(R Z2662 u99 99),(R Z2662 u99 99)⟩,(R Z4022 u12 12)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4698 u56 56) u120 120),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R (R Z5470 u56 56) u120 120),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u71 Z2018 71),Z6779,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 Z3202 126),(R Z7713 u99 99),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4869 u12 12),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1209 84),(R Z5616 u127 127),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u36 Z2247 36),Z6899,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3501⟩,⟨⟨Z543,(R (R (R Z5018 u56 56) u78 78) u120 120),Z543,Z543⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5827 u127 127),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2488,(R Z7163 u108 108),Z2488,Z2488⟩,Z3776⟩,⟨⟨Z778,(R Z5330 u93 93),Z778,Z778⟩,⟨(R u36 Z1821 36),(R Z6434 u108 108),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨(R u117 Z2764 117),(R Z7457 u108 108),(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4114 u78 78)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R (R (R (R Z4748 u12 12) u56 56) u78 78) u120 120),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u117 Z1056 117),(R (R Z5500 u56 56) u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u57 Z2089 57),Z6806,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3321,(R Z7781 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z4895 u12 12) u56 56) u120 120),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u93 93),(R Z5646 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2325,(R Z6964 u99 99),Z2325,Z2325⟩,Z3569⟩,⟨⟨Z603,(R (R Z5041 u78 78) u127 127),Z603,Z603⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5868 u127 127),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u121 Z2542 121),(R Z7258 u99 99),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3862⟩,⟨⟨(R u1 Z814 1),(R (R Z5370 u56 56) u120 120),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u36 Z1837 36),Z6666,(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨(R u57 Z2939 57),(R Z7484 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4542 u56 56) u120 120),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z887 u20 20),(R (R Z5409 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u54 Z1943 54),Z6735,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7581 u99 99),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4810 u12 12) u56 56) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1127 u118 118),(R (R (R Z5548 u56 56) u93 93) u120 120),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6852 u108 108),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3386,(R Z7822 u99 99),Z3386,Z3386⟩⟩,⟨⟨Z459,(R Z4956 u78 78),Z459,Z459⟩,⟨(R Z1366 u28 28),Z5766,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2415,(R Z7032 u108 108),Z2415,Z2415⟩,Z3620⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5244 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1678 1),Z6054,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2619,(R Z7303 u108 108),Z2619,Z2619⟩,(R (R Z3974 u12 12) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4618 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z940 u20 20),Z5434,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1984 7),(R Z6757 u99 99),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3060 121),Z7631,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z328 71),(R (R (R Z4835 u12 12) u56 56) u120 120),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5584 u56 56) u93 93) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2209,Z6872,Z2209,Z2209⟩,⟨Z3452,Z7852,Z3452,Z3452⟩⟩,⟨⟨Z512,(R Z4982 u78 78),Z512,Z512⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5801 u127 127),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨(R Z2453 u127 127),(R Z7124 u108 108),(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3737⟩,⟨⟨(R u71 Z740 71),(R (R Z5310 u56 56) u120 120),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1759 u100 100),Z6294,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2666,(R (R Z7379 u99 99) u108 108),Z2666,Z2666⟩,(R (R (R Z4039 u12 12) u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4724 u56 56) u120 120),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5478 u56 56) u120 120),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨(R u36 Z2035 36),Z6788,(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨(R u126 Z3209 126),(R Z7719 u108 108),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4875 u12 12) u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1235,(R Z5624 u127 127),Z1235,Z1235⟩,⟨Z2254,(R Z6925 u99 99),Z2254,Z2254⟩,Z3521⟩,⟨⟨Z574,(R Z5022 u78 78),Z574,Z574⟩,⟨(R (R Z1547 u78 78) u93 93),(R (R Z5840 u56 56) u120 120),(R (R Z1547 u78 78) u93 93),(R (R Z1547 u78 78) u93 93)⟩,⟨Z2500,(R Z7181 u99 99),Z2500,Z2500⟩,Z3824⟩,⟨⟨Z782,(R (R (R Z5337 u56 56) u93 93) u120 120),Z782,Z782⟩,⟨(R u36 Z1825 36),Z6502,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7463,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R (R Z4243 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R (R Z4781 u12 12) u56 56) u120 120),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1079,(R Z5508 u127 127),Z1079,Z1079⟩,⟨(R u57 Z2097 57),Z6813,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3328,Z7789,Z3328,Z3328⟩⟩,⟨⟨(R u65 Z415 65),(R Z4922 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R Z5714 u56 56) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2345 u125 125),Z6980,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3575⟩,⟨⟨Z615,(R (R (R Z5048 u56 56) u78 78) u120 120),Z615,Z615⟩,⟨Z1614,Z5970,Z1614,Z1614⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z7265 u99 99),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3868⟩,⟨⟨(R u1 Z825 1),Z5380,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z6713,Z1871,Z1871⟩,⟨(R u57 Z2947 57),(R Z7505 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4558,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z901 84),(R Z5417 u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1954,(R Z6741 u99 99),Z1954,Z1954⟩,⟨(R u57 Z3021 57),Z7603,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4816 u12 12) u93 93),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1135 7),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2183 u108 108),Z6857,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3413,(R (R Z7827 u99 99) u108 108),Z3413,Z3413⟩⟩,⟨⟨Z470,(R Z4964 u78 78),Z470,Z470⟩,⟨(R u92 Z1376 92),Z5772,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨Z2428,Z7059,Z2428,Z2428⟩,Z3668⟩,⟨⟨(R u7 Z710 7),Z5266,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u65 Z1703 65),Z6094,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2632,(R Z7328 u108 108),Z2632,Z2632⟩,(R Z3988 u12 12)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4654,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z950 84),(R (R Z5440 u56 56) u120 120),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u7 Z1992 7),Z6761,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7656 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4859 u12 12),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u71 Z1175 71),Z5599,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z6878 u108 108),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,Z3469⟩,⟨⟨Z519,(R (R (R Z4988 u56 56) u78 78) u120 120),Z519,Z519⟩,⟨(R u92 Z1439 92),(R Z5810 u127 127),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨Z2463,Z7143,Z2463,Z2463⟩,Z3752⟩,⟨⟨(R u71 Z748 71),Z5317,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1763,Z6342,Z1763,Z1763⟩,⟨(R u36 Z2680 36),(R Z7404 u99 99),(R u36 Z2680 36),(R u36 Z2680 36)⟩,(R Z4063 u78 78)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4736 u12 12) u78 78),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u92 (R u84 Z1014 84) 92),Z5486,(R u92 (R u84 Z1014 84) 92),(R u92 (R u84 Z1014 84) 92)⟩,⟨Z2071,Z6794,Z2071,Z2071⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7729 u108 108),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4882 u12 12) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u57 Z1245 57),(R Z5631 u127 127),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2295,Z6937,Z2295,Z2295⟩,Z3545⟩,⟨⟨(R u92 Z580 92),(R Z5029 u78 78),(R u92 Z580 92),(R u92 Z580 92)⟩,⟨Z1558,(R (R Z5850 u56 56) u120 120),Z1558,Z1558⟩,⟨(R Z2505 u108 108),(R Z7198 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,Z3835⟩,⟨⟨Z803,Z5343,Z803,Z803⟩,⟨(R u36 Z1829 36),(R Z6586 u108 108),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z7469 u99 99),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4294⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4786 u12 12),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u54 Z1089 54),(R Z5513 u93 93),(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u121 Z2117 121),Z6818,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3341,Z7796,Z3341,Z3341⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4938 u78 78) u93 93),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u92 Z1317 92),(R Z5731 u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u126 Z2382 126),Z6990,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3591⟩,⟨⟨Z638,(R (R Z5056 u78 78) u127 127),Z638,Z638⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5994,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u54 Z2567 54),(R (R Z7274 u99 99) u108 108),(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3882⟩,⟨⟨(R u65 Z847 65),(R (R Z5387 u56 56) u120 120),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1902,Z6717,Z1902,Z1902⟩,⟨(R u121 Z2952 121),(R Z7518 u108 108),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4382 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4579 u56 56) u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),(R Z5423 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1963,Z6745,Z1963,Z1963⟩,⟨(R u57 Z3031 57),(R Z7613 u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R (R Z4823 u12 12) u56 56) u93 93) u120 120),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u7 Z1143 7),(R Z5564 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2188 u108 108),Z6862,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3425,(R Z7831 u99 99),Z3425,Z3425⟩⟩,⟨⟨Z486,(R (R Z4969 u78 78) u93 93),Z486,Z486⟩,⟨(R u92 (R u84 Z1425 84) 92),(R (R Z5786 u56 56) u120 120),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨Z2434,Z7073,Z2434,Z2434⟩,Z3710⟩,⟨⟨(R u7 Z719 7),(R (R Z5282 u56 56) u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u36 Z1726 36),(R Z6142 u99 99),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2652,(R Z7349 u108 108),Z2652,Z2652⟩,(R Z4010 u12 12)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4681 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u92 (R u84 Z998 84) 92),(R (R Z5461 u56 56) u120 120),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u7 Z1997 7),(R Z6772 u99 99),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u92 Z3106 92),(R Z7701 u108 108),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u7 Z336 7),(R (R (R Z4865 u12 12) u56 56) u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1203 u20 20),(R (R Z5605 u56 56) u120 120),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2241 u99 99),Z6883,(R Z2241 u99 99),(R Z2241 u99 99)⟩,Z3489⟩,⟨⟨Z535,(R Z5012 u78 78),Z535,Z535⟩,⟨Z1461,Z5817,Z1461,Z1461⟩,⟨(R (R Z2478 u46 46) u64 64),(R (R Z7154 u99 99) u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3760⟩,⟨⟨Z758,Z5325,Z758,Z758⟩,⟨(R u36 Z1773 36),(R Z6386 u108 108),(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨(R u84 Z2707 84),(R Z7430 u108 108),(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z4089 u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4742 u12 12) u78 78),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1044,Z5492,Z1044,Z1044⟩,⟨(R (R Z2081 u100 100) u120 120),Z6800,(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7777 u99 99),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4887 u12 12),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1270 121),(R (R Z5640 u56 56) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6950,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u92 Z589 92),(R (R Z5035 u78 78) u127 127),(R u92 Z589 92),(R u92 Z589 92)⟩,⟨Z1579,(R (R Z5860 u56 56) u120 120),Z1579,Z1579⟩,⟨(R u57 Z2522 57),(R Z7223 u108 108),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3858⟩,⟨⟨(R Z808 u78 78),Z5350,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨(R u36 Z1833 36),(R Z6634 u99 99),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R Z2848 u53 53) u56 56),(R Z7475 u108 108),(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩,(R (R Z4304 u56 56) u120 120)⟩⟩,⟨⟨⟨Z247,(R (R (R Z4796 u12 12) u56 56) u120 120),Z247,Z247⟩,⟨Z1108,(R Z5519 u93 93),Z1108,Z1108⟩,⟨(R u121 Z2125 121),Z6831,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3355,(R Z7801 u99 99),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z431 65),(R Z4944 u78 78),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1341,Z5741,Z1341,Z1341⟩,⟨(R Z2396 u78 78),(R Z7016 u99 99),(R Z2396 u78 78),(R Z2396 u78 78)⟩,Z3610⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z5209,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨(R u92 Z1644 92),Z6010,(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨Z2589,(R Z7279 u108 108),Z2589,Z2589⟩,(R Z3895 u12 12)⟩,⟨⟨(R u65 Z854 65),Z5395,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u117 Z1914 117),(R Z6724 u99 99),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u121 Z2957 121),Z7537,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4412 u56 56) u93 93) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26800 ok26800)
