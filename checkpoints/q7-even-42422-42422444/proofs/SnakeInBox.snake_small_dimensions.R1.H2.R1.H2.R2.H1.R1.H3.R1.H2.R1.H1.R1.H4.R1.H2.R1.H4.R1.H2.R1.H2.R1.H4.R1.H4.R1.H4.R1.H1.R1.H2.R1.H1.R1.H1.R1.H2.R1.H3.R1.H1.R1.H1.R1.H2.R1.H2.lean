import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s27536 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 981886979388424203) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 123156845821996) (lf 1351717) (lf 1351717)) (node (lf 6375989319) (lf 7231862342004387381256) (lf 6375989319) (lf 6375989319)) (node (lf 16577798361) (lf 8560172060188781084734) (lf 16577798361) (lf 16577798361))) (node (node (lf 684626317392527492) (lf 131950455947364) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1342104577679573002) (lf 1080962875072053300) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 118211661586583) (lf 6051207673089068548108) (lf 118211661586583) (lf 118211661586583)) (lf 3260721)) (node (node (lf 10403111059) (lf 8043744270026546003992) (lf 10403111059) (lf 10403111059)) (node (lf 171527303921688) (lf 1008908579568877626) (lf 171527303921688) (lf 171527303921688)) (node (lf 1008928926708973726) (lf 7231817312605183361044) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3514795)) (node (node (lf 119307280490633) (lf 1080949680932519964) (lf 119307280490633) (lf 119307280490633)) (node (lf 56630687899719) (lf 8855446079352376918102) (lf 56630687899719) (lf 56630687899719)) (node (lf 13282160193960214593576) (lf 8560036937906308562980) (lf 13282160193960214593576) (lf 13282160193960214593576)) (lf 954848888546885643))) (node (node (node (lf 1204359) (lf 119852807815179) (lf 1204359) (lf 1204359)) (node (lf 810742502202318980) (lf 8855392013067104190508) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 123709085556881) (lf 7969759126551875895304) (lf 123709085556881) (lf 123709085556881)) (node (lf 3178761) (lf 8191291225207982391364) (lf 3178761) (lf 3178761))) (node (node (lf 81000834017446539126980612) (lf 8486258962213521129496) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 35737416605737) (lf 126456722931776) (lf 35737416605737) (lf 35737416605737)) (node (lf 53332287348761) (lf 8191048000041778364428) (lf 53332287348761) (lf 53332287348761)) (lf 3162431)) (node (node (lf 117110136283283) (lf 7822176177757792567324) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823216705567) (lf 981896874993221704) (lf 69823216705567) (lf 69823216705567)) (node (lf 15504007363) (lf 7674755343157132083220) (lf 15504007363) (lf 15504007363)) (lf 3391859)) (node (node (lf 8043618172539877081226) (lf 112161460944936) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 48933703852103) (lf 123153758847072) (lf 48933703852103) (lf 48933703852103)) (node (lf 925773) (lf 7231916401692590342182) (lf 925773) (lf 925773)) (lf 1080956278606266408))) (node (node (node (lf 4630683653) (lf 1080976069815566412) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 12080185396) (lf 57727649128487) (lf 57727649128487)) (node (lf 1531272257522516036) (lf 8191237149027105013768) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3162391) (lf 8191327260602071187536) (lf 3162391) (lf 3162391))) (node (node (lf 1187979) (lf 105563317338136) (lf 1187979) (lf 1187979)) (node (lf 132504104607913) (lf 13691027532) (lf 132504104607913) (lf 132504104607913)) (node (lf 1558297154224275530) (lf 8191120057635816423436) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162443)) (node (node (lf 47830836387863) (lf 116558702215196) (lf 47830836387863) (lf 47830836387863)) (node (lf 1581246) (lf 119855223881800) (lf 1581246) (lf 1581246)) (node (lf 128108608643271) (lf 7674728322658879438870) (lf 128108608643271) (lf 128108608643271)) (lf 702645106632753163)) (node (node (lf 4228112411) (lf 864783495888109608) (lf 4228112411) (lf 4228112411)) (node (lf 99135754527527676485877828) (lf 7674476113383164837896) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 62129856913489) (lf 8191246172719034187814) (lf 62129856913489) (lf 62129856913489)) (lf 981883680853491723))) (node (node (node (lf 1122439) (lf 117656804687958) (lf 1122439) (lf 1122439)) (node (lf 128104447402149) (lf 918833286741590068) (lf 128104447402149) (lf 128104447402149)) (node (lf 48934106488855) (lf 5534689831825006821388) (lf 48934106488855) (lf 48934106488855)) (lf 3293473)) (node (node (lf 5436219409) (lf 8486367048604578218008) (lf 5436219409) (lf 5436219409)) (node (lf 1482805) (lf 14362329174) (lf 1482805) (lf 1482805)) (node (lf 1843405) (lf 8191246158425383026700) (lf 1843405) (lf 1843405)) (lf 3359063)) (node (node (lf 1677910025) (lf 981870486714122268) (lf 1677910025) (lf 1677910025)) (node (lf 8338874188302428700867) (lf 8265123246295321624660) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9076870068535266394278) (lf 7969849208440028119066) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 981868290710913048)) (node (node (lf 10625612833327407104016) (lf 8265105207707556298792) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 42336231399437) (lf 7010438362724686807048) (lf 42336231399437) (lf 42336231399437)) (node (lf 679987) (lf 8191210149419573297200) (lf 679987) (lf 679987)) (lf 819207)))) (node (node (node (node (lf 155659) (lf 102263037575179) (lf 155659) (lf 155659)) (node (lf 55528894341157) (lf 11543756844) (lf 55528894341157) (lf 55528894341157)) (node (lf 53331750412361) (lf 7969732104954111623176) (lf 53331750412361) (lf 53331750412361)) (node (lf 16510681304) (lf 8560181067388035842110) (lf 16510681304) (lf 16510681304))) (node (node (lf 1138699) (lf 6346382606463792283672) (lf 1138699) (lf 1138699)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (node (lf 135804116066455) (lf 7453160222693544607756) (lf 135804116066455) (lf 135804116066455)) (lf 3506485)) (node (node (lf 14161240211) (lf 981868288362102808) (lf 14161240211) (lf 14161240211)) (node (lf 34638576050203) (lf 105559827742784) (lf 34638576050203) (lf 34638576050203)) (node (lf 1843297) (lf 7969732111551181389844) (lf 1843297) (lf 1843297)) (lf 3457383)) (node (node (lf 118757524684936) (lf 7822194198753371848744) (lf 118757524684936) (lf 118757524684936)) (node (lf 98531217821732469624815622) (lf 1035945570495938646) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16175145129) (lf 8191210142822503530532) (lf 16175145129) (lf 16175145129)) (lf 85768618082315))) (node (node (node (lf 1335435) (lf 9060515912) (lf 1335435) (lf 1335435)) (node (lf 1324114368157466630) (lf 963864886713696300) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 131955422757008) (lf 8560081958509419560968) (lf 131955422757008) (lf 131955422757008)) (node (lf 3326217) (lf 7674755370644922777670) (lf 3326217) (lf 3326217))) (node (node (lf 112711552835717) (lf 774702703623634968) (lf 112711552835717) (lf 112711552835717)) (node (lf 11215908654132547092496) (lf 14227767368) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 48933972287513) (lf 7305649320498383061004) (lf 48933972287513) (lf 48933972287513)) (lf 3350935)) (node (node (lf 117108257235077) (lf 6641602571436743295004) (lf 117108257235077) (lf 117108257235077)) (node (lf 105565935583390) (lf 1080976068271767624) (lf 105565935583390) (lf 105565935583390)) (node (lf 57731139264549) (lf 8191327227616722354196) (lf 57731139264549) (lf 57731139264549)) (lf 3252619)) (node (node (lf 1946329101) (lf 123156577386536) (lf 1946329101) (lf 1946329101)) (node (lf 48933166964745) (lf 1080990361923141732) (lf 48933166964745) (lf 48933166964745)) (node (lf 630829) (lf 8560081975002093977638) (lf 630829) (lf 630829)) (lf 94567060275244))) (node (node (node (lf 11074084997) (lf 963886874261880843) (lf 11074084997) (lf 11074084997)) (node (lf 3288670245) (lf 119858847760436) (lf 3288670245) (lf 3288670245)) (node (lf 1531272257522401300) (lf 7674737322161552801800) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3293463) (lf 8781650096957661364312) (lf 3293463) (lf 3293463))) (node (node (lf 1302663) (lf 117657945423896) (lf 1302663) (lf 1302663)) (node (lf 1080969475564863656) (lf 117661971955796) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 14967070923) (lf 7453340366678639755276) (lf 14967070923) (lf 14967070923)) (lf 3342667)) (node (node (lf 10256777027746147745798) (lf 10469802012) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 4765294659) (lf 126450683117640) (lf 4765294659) (lf 4765294659)) (node (lf 131407277777063) (lf 7969885235038023893014) (lf 131407277777063) (lf 131407277777063)) (lf 810731504870522904)) (node (node (lf 6375858207) (lf 1008898681950765096) (lf 6375858207) (lf 6375858207)) (node (lf 1663051) (lf 6051198663690790535176) (lf 1663051) (lf 1663051)) (node (lf 7583965233) (lf 7969930279830390702118) (lf 7583965233) (lf 7583965233)) (lf 12886007872))) (node (node (node (lf 1122313) (lf 117656200593419) (lf 1122313) (lf 1122313)) (node (lf 97318121808009) (lf 954862083760619572) (lf 97318121808009) (lf 97318121808009)) (node (lf 103367511432038939215151174) (lf 6272559594774731063308) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3162407)) (node (node (lf 11879456905) (lf 981868287690866712) (lf 11879456905) (lf 11879456905)) (node (lf 1387137825643986964) (lf 131956025983066) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1679517) (lf 8191264172823892541452) (lf 1679517) (lf 1679517)) (lf 3490135)) (node (node (lf 48929945346057) (lf 954848889621086236) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042054213) (lf 8486511196778003169364) (lf 55531042054213) (lf 55531042054213)) (node (lf 1908841) (lf 7674737332057157451802) (lf 1908841) (lf 1908841)) (lf 1008889885857349643)) (node (node (lf 2617548835) (lf 8486511172588747358248) (lf 2617548835) (lf 2617548835)) (node (lf 14027432139) (lf 7969669054559328321544) (lf 14027432139) (lf 14027432139)) (node (lf 2023603) (lf 7969903263730184568880) (lf 2023603) (lf 2023603)) (lf 15436144742)))) (node (node (node (node (lf 548883) (lf 981890277923356683) (lf 548883) (lf 548883)) (node (lf 99517413499043) (lf 1080958476085690412) (lf 99517413499043) (lf 99517413499043)) (node (lf 62127843418185) (lf 7231871349203642138632) (lf 62127843418185) (lf 62127843418185)) (node (lf 1720444884563640382) (lf 8191327250706466537534) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 614411) (lf 702645111464624152) (lf 614411) (lf 614411)) (node (lf 97318390292621) (lf 131953878499386) (lf 97318390292621) (lf 97318390292621)) (node (lf 9076770979996205891734) (lf 6051225687487578062860) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3227961)) (node (node (lf 46731190542357) (lf 1008889886126374936) (lf 46731190542357) (lf 46731190542357)) (node (lf 1414162721943142426) (lf 1008911876358930496) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510288977) (lf 7674728321559367811092) (lf 6510288977) (lf 6510288977)) (lf 3162479)) (node (node (lf 50031738740763) (lf 8486276985408123666472) (lf 50031738740763) (lf 50031738740763)) (node (lf 117661100425350) (lf 8855446081551400173658) (lf 117661100425350) (lf 117661100425350)) (node (lf 16040681643) (lf 7674737337554715590692) (lf 16040681643) (lf 16040681643)) (lf 864783491727163403))) (node (node (node (lf 1597603) (lf 8456306699) (lf 1597603) (lf 1597603)) (node (lf 126455045701766) (lf 1008900882987483180) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107619411) (lf 7674701293364533772296) (lf 6107619411) (lf 6107619411)) (node (lf 3260685) (lf 8560226107782356140102) (lf 3260685) (lf 3260685))) (node (node (lf 7527046280383705464964) (lf 774702705502683160) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91882494649641645356941328) (lf 819272) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 15101272279) (lf 7674593209172499939340) (lf 15101272279) (lf 15101272279)) (lf 3162439)) (node (node (lf 117110136283269) (lf 98966515908636) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819316894) (lf 1035944469373550664) (lf 12819316894) (lf 12819316894)) (node (lf 1892455) (lf 7969741119849947774998) (lf 1892455) (lf 1892455)) (lf 3416479)) (node (node (lf 10537312397) (lf 11275321384) (lf 10537312397) (lf 10537312397)) (node (lf 44535120437257) (lf 5460866824533992112136) (lf 44535120437257) (lf 44535120437257)) (node (lf 1648379043718676558) (lf 7305793449980110340134) (lf 1648379043718676558) (lf 1648379043718676558)) (lf 12080701492))) (node (node (node (lf 13221601413) (lf 116554944118795) (lf 13221601413) (lf 13221601413)) (node (lf 7046766629) (lf 131953475846196) (lf 7046766629) (lf 7046766629)) (node (lf 14564368581) (lf 8781541966586139164680) (lf 14564368581) (lf 14564368581)) (lf 3277083)) (node (node (lf 139277) (lf 126454038577176) (lf 139277) (lf 139277)) (node (lf 1466419) (lf 126458065109076) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 7453367388276404027404) (lf 122610245001371) (lf 122610245001371)) (lf 3293521)) (node (node (lf 711652314142883974) (lf 7822257242551085383708) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 13624713411) (lf 8855392030659290234956) (lf 13624713411) (lf 13624713411)) (node (lf 131407143526599) (lf 7969930271034297679894) (lf 131407143526599) (lf 131407143526599)) (lf 10201686040)) (node (node (lf 12819095703) (lf 7822338313941447966760) (lf 12819095703) (lf 12819095703)) (node (lf 12175256455500754599946) (lf 7674512142180183867400) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 132507192074417) (lf 8560262118987189125158) (lf 132507192074417) (lf 132507192074417)) (lf 1138760))) (node (node (node (lf 79791760533807327459983364) (lf 119855828156506) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 792726454291169416) (lf 8855401024664405458996) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 119311441748167) (lf 7305577262904345001996) (lf 119311441748167) (lf 119311441748167)) (lf 3309863)) (node (node (lf 1204243) (lf 8265060162915189489688) (lf 1204243) (lf 1204243)) (node (lf 99517749035156) (lf 131956428636256) (lf 99517749035156) (lf 99517749035156)) (node (lf 69825498701915) (lf 8560226075896518934540) (lf 69825498701915) (lf 69825498701915)) (lf 3490139)) (node (node (lf 5972893717) (lf 8855401011470265925660) (lf 5972893717) (lf 5972893717)) (node (lf 954875284410613892) (lf 8855473099850629562452) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 62129454243913) (lf 8560226083593100328986) (lf 62129454243913) (lf 62129454243913)) (lf 83571944439832)) (node (node (lf 11476967587) (lf 1035920281728499752) (lf 11476967587) (lf 11476967587)) (node (lf 936861435992506508) (lf 6125012661583527231496) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 135255098540210) (lf 8560262124484747264048) (lf 135255098540210) (lf 135255098540210)) (lf 16107266160)))) (node (node (node (node (lf 1138821) (lf 105561572507659) (lf 1138821) (lf 1138821)) (node (lf 810742502202319010) (lf 8486421102795223040044) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 101553310987325458780586000) (lf 8191102041038283653128) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3252619) (lf 8191246189211708604484) (lf 3252619) (lf 3252619))) (node (node (lf 1663115) (lf 756688305114120216) (lf 1663115) (lf 1663115)) (node (lf 96768634470540) (lf 117660629778496) (lf 96768634470540) (lf 96768634470540)) (node (lf 53332287348821) (lf 7231817308207136849932) (lf 53332287348821) (lf 53332287348821)) (lf 3391803)) (node (node (lf 86321931657363) (lf 83571340247064) (lf 86321931657363) (lf 86321931657363)) (node (lf 104466155454618) (lf 8855473088855513284672) (lf 104466155454618) (lf 104466155454618)) (node (lf 15101272273) (lf 7674737328758622568468) (lf 15101272273) (lf 15101272273)) (lf 3309935)) (node (node (lf 120409073901723) (lf 810740300359565352) (lf 120409073901723) (lf 120409073901723)) (node (lf 44535120453701) (lf 1035947769519194202) (lf 44535120453701) (lf 44535120453701)) (node (lf 15973564586) (lf 7969930278730879074340) (lf 15973564586) (lf 15973564586)) (lf 1008898684568207400))) (node (node (node (lf 2483101701) (lf 981896874993221643) (lf 2483101701) (lf 2483101701)) (node (lf 22542605918217) (lf 8855473077860397006892) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430134419) (lf 7305793433487435923464) (lf 14430134419) (lf 14430134419)) (node (lf 3260687) (lf 8560289158177139441734) (lf 3260687) (lf 3260687))) (node (node (lf 253963) (lf 7527082313574408159256) (lf 253963) (lf 253963)) (node (lf 106114751766673) (lf 116561923440716) (lf 106114751766673) (lf 106114751766673)) (node (lf 15101272217) (lf 7231889365801174908940) (lf 15101272217) (lf 15101272217)) (lf 3293511)) (node (node (lf 7822230218758660702340) (lf 8855247889082935050268) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362592305) (lf 1008923970718318664) (lf 4362592305) (lf 4362592305)) (node (lf 57731273252903) (lf 7969786155846221561878) (lf 57731273252903) (lf 57731273252903)) (lf 3441023)) (node (node (lf 253975) (lf 7896071247040891846696) (lf 253975) (lf 253975)) (node (lf 57730333810761) (lf 6124949611188743929864) (lf 57730333810761) (lf 57730333810761)) (node (lf 16175194343) (lf 8191237165519779430438) (lf 16175194343) (lf 16175194343)) (lf 954862086109429812))) (node (node (node (lf 73735) (lf 981902375571374166) (lf 73735) (lf 73735)) (node (lf 57727649128457) (lf 918833285130944564) (lf 57727649128457) (lf 57727649128457)) (node (lf 972894631594852500) (lf 8560226073697495678984) (lf 972894631594852500) (lf 972894631594852500)) (lf 3178785)) (node (node (lf 3288473609) (lf 8043618169236979400728) (lf 3288473609) (lf 3288473609)) (node (lf 12148170899) (lf 123159664394326) (lf 12148170899) (lf 12148170899)) (node (lf 1794261) (lf 8560172032700990390284) (lf 1794261) (lf 1794261)) (lf 3424597)) (node (node (lf 963857191810515078) (lf 8265006121918684200988) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14161600707) (lf 8855473095452583051340) (lf 14161600707) (lf 14161600707)) (node (lf 135805726941351) (lf 8560262110191096102934) (lf 135805726941351) (lf 135805726941351)) (lf 918817891967762443)) (node (node (lf 6509797401) (lf 7896161319033439420456) (lf 6509797401) (lf 6509797401)) (node (lf 981896882577490058) (lf 6051207670890045292552) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 132507124957360) (lf 7969849217236121141290) (lf 132507124957360) (lf 132507124957360)) (lf 14228217940))) (node (node (node (lf 92918464454789) (lf 1080987064931844192) (lf 92918464454789) (lf 92918464454789)) (node (lf 1044931881915941000) (lf 1035926877187637300) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 135804250415303) (lf 8191020978444014092300) (lf 135804250415303) (lf 135804250415303)) (lf 3309867)) (node (node (lf 10134659219) (lf 8265096191712208519192) (lf 10134659219) (lf 10134659219)) (node (lf 3557105689) (lf 1032292) (lf 3557105689) (lf 3557105689)) (node (lf 69825364451415) (lf 7674521155976508391444) (lf 69825364451415) (lf 69825364451415)) (lf 3375457)) (node (node (lf 5972893705) (lf 1035913683048103964) (lf 5972893705) (lf 5972893705)) (node (lf 116561924366468) (lf 8486484176279750525014) (lf 116561924366468) (lf 116561924366468)) (node (lf 62129453998121) (lf 7305658340891777351716) (lf 62129453998121) (lf 62129453998121)) (lf 10469212171)) (node (node (lf 12013854883) (lf 112161729380396) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 7969687068957837836296) (lf 7449747535) (lf 7449747535)) (node (lf 7986798679) (lf 7305793463174249873470) (lf 7986798679) (lf 7986798679)) (lf 102259413696523))))) (node (node (node (node (node (lf 155653) (lf 981886982677020730) (lf 155653) (lf 155653)) (node (lf 29140078370853) (lf 11543543852) (lf 29140078370853) (lf 29140078370853)) (node (lf 7449731143) (lf 7305649318299359805448) (lf 7449731143) (lf 7449731143)) (node (lf 16510681304) (lf 7674737351848366751806) (lf 16510681304) (lf 16510681304))) (node (node (lf 756683911430455428) (lf 9060728932) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 12550774955) (lf 105565599039546) (lf 12550774955) (lf 12550774955)) (node (lf 135804653068487) (lf 6272568601973985820684) (lf 135804653068487) (lf 135804653068487)) (lf 3309873)) (node (node (lf 12013723795) (lf 8265105198911463276568) (lf 12013723795) (lf 12013723795)) (node (lf 171528109228056) (lf 918839882200711232) (lf 171528109228056) (lf 171528109228056)) (node (lf 123160269373598) (lf 7305604288900155785236) (lf 123160269373598) (lf 123160269373598)) (lf 3457381)) (node (node (lf 84122707067016) (lf 94569274638376) (lf 84122707067016) (lf 84122707067016)) (node (lf 56630687883331) (lf 1035945568885309526) (lf 56630687883331) (lf 56630687883331)) (node (lf 16175145191) (lf 8560081973902582349860) (lf 16175145191) (lf 16175145191)) (lf 963856087935844363))) (node (node (node (lf 1335431) (lf 123151745351687) (lf 1335431) (lf 1335431)) (node (lf 1324080283297005574) (lf 954857687458938924) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 132506252353681) (lf 7231916385199915925512) (lf 132506252353681) (lf 132506252353681)) (node (lf 3227913) (lf 8560226106682844512324) (lf 3227913) (lf 3227913))) (node (node (lf 81000834017453136398098442) (lf 756688308737998872) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 62125695672361) (lf 131954281152576) (lf 62125695672361) (lf 62125695672361)) (node (lf 48934106505241) (lf 8781343810401557757964) (lf 48934106505241) (lf 48934106505241)) (lf 3244351)) (node (node (lf 86321931657349) (lf 7895963154052764991516) (lf 86321931657349) (lf 86321931657349)) (node (lf 1432179870104240158) (lf 1008918473160097864) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 15504007331) (lf 7969930269934786052116) (lf 15504007331) (lf 15504007331)) (lf 3424627)) (node (node (lf 1286173) (lf 116559507521576) (lf 1286173) (lf 1286173)) (node (lf 57729796874311) (lf 8855473106447699329120) (lf 57729796874311) (lf 57729796874311)) (node (lf 925741) (lf 7305703377987562766374) (lf 925741) (lf 925741)) (lf 1080956277062172683))) (node (node (node (lf 4630814725) (lf 112159246762060) (lf 4630814725) (lf 4630814725)) (node (lf 2751782921) (lf 112162266251316) (lf 2751782921) (lf 2751782921)) (node (lf 1531272257522515988) (lf 8560172030501967134728) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3211543) (lf 8560262142076933308496) (lf 3211543) (lf 3211543))) (node (node (lf 1187975) (lf 10201137176) (lf 1187975) (lf 1187975)) (node (lf 132503030800529) (lf 126457528238156) (lf 132503030800529) (lf 132503030800529)) (node (lf 1558297154224275482) (lf 7453277316283856453644) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3195211)) (node (node (lf 47830836371475) (lf 117658213859356) (lf 47830836371475) (lf 47830836371475)) (node (lf 12953567408) (lf 123152013983816) (lf 12953567408) (lf 12953567408)) (node (lf 128108608643239) (lf 8191237156723686408214) (lf 128108608643239) (lf 128108608643239)) (lf 702645114081869848)) (node (node (lf 6375596059) (lf 918826688061177896) (lf 6375596059) (lf 6375596059)) (node (lf 99135164195684672269221896) (lf 7969624018563054534664) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 62129856913457) (lf 8560181054193896308774) (lf 62129856913457) (lf 62129856913457)) (lf 98962757812235))) (node (node (node (lf 1237127) (lf 1035945571099918422) (lf 1237127) (lf 1237127)) (node (lf 97318121824393) (lf 8486421107193269551156) (lf 97318121824393) (lf 97318121824393)) (node (lf 47834326425623) (lf 5682263784414951669772) (lf 47834326425623) (lf 47834326425623)) (lf 3326241)) (node (node (lf 9731940489) (lf 918817891968155672) (lf 9731940489) (lf 9731940489)) (node (lf 3557187621) (lf 123159932829786) (lf 3557187621) (lf 3557187621)) (node (lf 1843357) (lf 8560181039900245147660) (lf 1843357) (lf 1843357)) (lf 3408215)) (node (node (lf 204823) (lf 1008892084880998428) (lf 204823) (lf 204823)) (node (lf 1613893) (lf 981901273710936148) (lf 1613893) (lf 1613893)) (node (lf 8781695141208057757862) (lf 7305793443383040573466) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 981868287690473483)) (node (node (lf 10625756948515482959888) (lf 963862685945610280) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 5436448837) (lf 7231799291609604079624) (lf 5436448837) (lf 5436448837)) (node (lf 1666396739890462770) (lf 7305793455477668479024) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1106020)))) (node (node (node (node (lf 286731) (lf 102263910547514) (lf 286731) (lf 286731)) (node (lf 88253503491431971867082756) (lf 7896071249239915102252) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 62127843434569) (lf 8191093033839028895752) (lf 62127843434569) (lf 62127843434569)) (node (lf 1900760) (lf 7969930293024530235454) (lf 1900760) (lf 1900760))) (node (node (lf 106507) (lf 6641530511643681980440) (lf 106507) (lf 106507)) (node (lf 26941055131685) (lf 123157785346106) (lf 26941055131685) (lf 26941055131685)) (node (lf 9076798002144061571270) (lf 7674521151578461880332) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3522869)) (node (node (lf 7748434236364146507923) (lf 8486484142194890063896) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1414164371814629418) (lf 918839883811356736) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 53332690018385) (lf 7969786154746709934100) (lf 53332690018385) (lf 53332690018385)) (lf 3228009)) (node (node (lf 118757524668552) (lf 7895981175048344272936) (lf 118757524668552) (lf 118757524668552)) (node (lf 98531217821735768226848774) (lf 1080981566769725526) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131957033582760) (lf 7305793448880598712356) (lf 131957033582760) (lf 131957033582760)) (lf 85770362912779))) (node (node (node (lf 1597579) (lf 126452897726536) (lf 1597579) (lf 1597579)) (node (lf 92370185240710) (lf 981879285223211052) (lf 92370185240710) (lf 92370185240710)) (node (lf 131956429430928) (lf 8781442887394336833544) (lf 131956429430928) (lf 131956429430928)) (node (lf 3178765) (lf 8191264204709729747014) (lf 3178765) (lf 3178765))) (node (node (lf 112711552966797) (lf 7527046284777389129752) (lf 112711552966797) (lf 112711552966797)) (node (lf 11216124826914660876304) (lf 14362001480) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53332287234073) (lf 7453223273088327909388) (lf 53332287234073) (lf 53332287234073)) (lf 3547567)) (node (node (lf 117110136316053) (lf 7822194192156302082076) (lf 117110136316053) (lf 117110136316053)) (node (lf 12886466746) (lf 112158642372680) (lf 12886466746) (lf 12886466746)) (node (lf 6778806341) (lf 8560262109091584475156) (lf 6778806341) (lf 6778806341)) (lf 3449251)) (node (node (lf 1279038238836817932) (lf 11275108392) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 57729259986953) (lf 126452293746788) (lf 57729259986953) (lf 57729259986953)) (node (lf 1957999) (lf 7305766428382346068006) (lf 1957999) (lf 1957999)) (lf 954857688062918700))) (node (node (node (lf 13221568645) (lf 981901273039798283) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 123157382692916) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564368595) (lf 7969885227341442498568) (lf 14564368595) (lf 14564368595)) (node (lf 3326231) (lf 8781695136252470034526) (lf 3326231) (lf 3326231))) (node (node (lf 86871083401350) (lf 119856968712216) (lf 86871083401350) (lf 86871083401350)) (node (lf 1080961228892078224) (lf 119860995244116) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 14967070875) (lf 7969849200743446724620) (lf 14967070875) (lf 14967070875)) (lf 3178833)) (node (node (lf 10256777031044749778950) (lf 126454307012636) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 5033730115) (lf 131948912345160) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288199) (lf 8560181045397803286550) (lf 135805324288199) (lf 135805324288199)) (lf 10200743943)) (node (node (lf 10671579287) (lf 92365688209448) (lf 10671579287) (lf 10671579287)) (node (lf 99739700883462732043010058) (lf 7010429355525432049672) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 62129454063665) (lf 8191291208715307974694) (lf 62129454063665) (lf 62129454063665)) (lf 12885426187))) (node (node (node (lf 40133852209157) (lf 1008926169741606923) (lf 40133852209157) (lf 40133852209157)) (node (lf 128104984289445) (lf 8855392017465150701620) (lf 128104984289445) (lf 128104984289445)) (node (lf 103367511432038939215151126) (lf 6493920523659648335884) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3211559)) (node (node (lf 14026940553) (lf 1008889885857742872) (lf 14026940553) (lf 14026940553)) (node (lf 99517816152213) (lf 14630764634) (lf 99517816152213) (lf 99517816152213)) (node (lf 1008926177527169180) (lf 8560199054298754662412) (lf 1008926177527169180) (lf 1008926177527169180)) (lf 3359067)) (node (node (lf 5972893719) (lf 8855392004271011168284) (lf 5972893719) (lf 5972893719)) (node (lf 55531042086981) (lf 1008922873220038740) (lf 55531042086981) (lf 55531042086981)) (node (lf 62129454243941) (lf 7969885237237047148570) (lf 62129454243941) (lf 62129454243941)) (lf 83571944226840)) (node (node (lf 2885984291) (lf 8855446054063609479208) (lf 2885984291) (lf 2885984291)) (node (lf 13758980293) (lf 8191029983444245594120) (lf 13758980293) (lf 13758980293)) (node (lf 1859795) (lf 7969930285327948841008) (lf 1859795) (lf 1859795)) (lf 15435874315)))) (node (node (node (node (lf 548899) (lf 1008911876090232843) (lf 548899) (lf 548899)) (node (lf 99517413531813) (lf 94566456295468) (lf 99517413531813) (lf 99517413531813)) (node (lf 62128917192781) (lf 7305658325498614562824) (lf 62128917192781) (lf 62128917192781)) (node (lf 1720444884563509310) (lf 8781650082664010203198) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 1155211) (lf 8855139800492854706200) (lf 1155211) (lf 1155211)) (node (lf 97318390243469) (lf 12885491776) (lf 97318390243469) (lf 97318390243469)) (node (lf 9076798002144061472918) (lf 6125012663782550487052) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3277113)) (node (node (lf 46732801155093) (lf 8855446045267516456984) (lf 46732801155093) (lf 46732801155093)) (node (lf 105015911276699) (lf 8855446067257749012544) (lf 105015911276699) (lf 105015911276699)) (node (lf 1585320401457315920) (lf 7969876226739257507860) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3244399)) (node (node (lf 85232590831888008332066826) (lf 98967321215016) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 126457193447558) (lf 1035947767908565082) (lf 126457193447558) (lf 126457193447558)) (node (lf 15235375275) (lf 7969885242734605287460) (lf 15235375275) (lf 15235375275)) (lf 92368037019688))) (node (node (node (lf 7158066364012550996100) (lf 954875276826345483) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1384489) (lf 1035922479141126188) (lf 1384489) (lf 1384489)) (node (lf 14430150867) (lf 7969849198544423469064) (lf 14430150867) (lf 14430150867)) (node (lf 3162383) (lf 8191327255104513048646) (lf 3162383) (lf 3162383))) (node (node (lf 7527046286980775231620) (lf 8855211858086892765208) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 106114751766697) (lf 15435874376) (lf 106114751766697) (lf 106114751766697)) (node (lf 14564384921) (lf 7969741114352389636108) (lf 14564384921) (lf 14564384921)) (lf 3211591)) (node (node (lf 6641530511650192507012) (lf 810733699665920028) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1581121) (lf 1080980466318344264) (lf 1581121) (lf 1581121)) (node (lf 57731273482311) (lf 8191102048734865047574) (lf 57731273482311) (lf 57731273482311)) (lf 3359103)) (node (node (lf 86321998758028) (lf 864783492264230952) (lf 86321998758028) (lf 86321998758028)) (node (lf 57730333745221) (lf 5534653800828964536328) (lf 57730333745221) (lf 57730333745221)) (node (lf 1648386740367253582) (lf 7453367402570055188518) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 98965106786356))) (node (node (node (lf 11074183301) (lf 1035944471588290644) (lf 11074183301) (lf 11074183301)) (node (lf 57727112224777) (lf 12080627764) (lf 57727112224777) (lf 57727112224777)) (node (lf 14564368533) (lf 7674755336560062316552) (lf 14564368533) (lf 14564368533)) (lf 3326235)) (node (node (lf 3288473613) (lf 131951596797976) (lf 3288473613) (lf 3288473613)) (node (lf 3959857203) (lf 131955623329876) (lf 3959857203) (lf 3959857203)) (node (lf 120410684874907) (lf 7674728317161321299980) (lf 120410684874907) (lf 120410684874907)) (lf 3342673)) (node (node (lf 7895918115861830975622) (lf 8043618171436002656284) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 14161584323) (lf 963882478899740748) (lf 14161584323) (lf 14161584323)) (node (lf 131407143526567) (lf 8191291199919214952470) (lf 131407143526567) (lf 131407143526567)) (lf 864774695634010123)) (node (node (lf 14966579351) (lf 8265060171711282511912) (lf 14966579351) (lf 14966579351)) (node (lf 13758980291) (lf 7969660047360073564168) (lf 13758980291) (lf 13758980291)) (node (lf 132507191877809) (lf 8781623047872106397734) (lf 132507191877809) (lf 132507191877809)) (lf 13691314252))) (node (node (node (lf 79791760605864921497911300) (lf 119855223881739) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044931881915957412) (lf 981883681524891700) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 119311441748119) (lf 7453151215494289850380) (lf 119311441748119) (lf 119311441748119)) (lf 3326247)) (node (node (lf 1543675923) (lf 918817893578801176) (lf 1543675923) (lf 1543675923)) (node (lf 12148048020) (lf 15033417824) (lf 12148048020) (lf 12148048020)) (node (lf 53332690001999) (lf 8191327223218675843084) (lf 53332690001999) (lf 53332690001999)) (lf 3539291)) (node (node (lf 204809) (lf 981870489130188828) (lf 204809) (lf 204809)) (node (lf 112163408068740) (lf 1035944470984310868) (lf 112163408068740) (lf 112163408068740)) (node (lf 57731273269289) (lf 8191327230915257237530) (lf 57731273269289) (lf 57731273269289)) (lf 83571339624459)) (node (node (lf 12013838499) (lf 98967589650476) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 6272586614173472079880) (lf 5436465227) (lf 5436465227)) (node (lf 2023543) (lf 8781623053369664536624) (lf 2023543) (lf 2023543)) (lf 1106046)))) (node (node (node (node (lf 1204357) (lf 112155286896647) (lf 1204357) (lf 1204357)) (node (lf 774711505958748292) (lf 8855355984270085161004) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 101553901283135817486237712) (lf 8560036922513145774088) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3318163) (lf 8560181070686570725444) (lf 3318163) (lf 3318163))) (node (node (lf 42334217805837) (lf 7822176175558769311768) (lf 42334217805837) (lf 42334217805837)) (node (lf 95119165653132) (lf 119859653066816) (lf 95119165653132) (lf 95119165653132)) (node (lf 48934106603593) (lf 7305604284502109274124) (lf 48934106603593) (lf 48934106603593)) (lf 3440955)) (node (node (lf 99516071190675) (lf 1080947481909264408) (lf 99516071190675) (lf 99516071190675)) (node (lf 102816283967642) (lf 1080969472141819968) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709958062288) (lf 7969885233938512265236) (lf 123709958062288) (lf 123709958062288)) (lf 3342703)) (node (node (lf 6862900449933387776138) (lf 102265856147496) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 48933166964805) (lf 1080983765792981082) (lf 48933166964805) (lf 48933166964805)) (node (lf 15168258218) (lf 8191291207615796346916) (lf 15168258218) (lf 15168258218)) (lf 92368037249064))) (node (node (node (lf 4630585349) (lf 1008918473160097803) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241189) (lf 1035922480751755308) (lf 57727112241189) (lf 57727112241189)) (node (lf 14698569923) (lf 7453367386077380771848) (lf 14698569923) (lf 14698569923)) (node (lf 3293455) (lf 8781650087062056714310) (lf 3293455) (lf 3293455))) (node (node (lf 647179) (lf 810731502521712664) (lf 647179) (lf 647179)) (node (lf 132504104607917) (lf 117661435084876) (lf 132504104607917) (lf 132504104607917)) (node (lf 1008925627905638552) (lf 7305676342096147333132) (lf 1008925627905638552) (lf 1008925627905638552)) (lf 3342663)) (node (node (lf 7822230220957683957892) (lf 102265050841116) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 532529) (lf 1035945568885194824) (lf 532529) (lf 532529)) (node (lf 61029808136231) (lf 7969849206241004863510) (lf 61029808136231) (lf 61029808136231)) (lf 3506559)) (node (node (lf 516127) (lf 8265006128515753967656) (lf 516127) (lf 516127)) (node (lf 48933703852041) (lf 7231754255613330292744) (lf 48933703852041) (lf 48933703852041)) (node (lf 16108085478) (lf 7453376409769309945894) (lf 16108085478) (lf 16108085478)) (lf 954862082686615563))) (node (node (node (lf 188423) (lf 981902372551442443) (lf 188423) (lf 188423)) (node (lf 7046766601) (lf 954862082686779444) (lf 7046766601) (lf 7046766601)) (node (lf 1761367) (lf 8191327221019652587528) (lf 1761367) (lf 1761367)) (lf 3211553)) (node (node (lf 5435957257) (lf 837753102030815256) (lf 5435957257) (lf 5435957257)) (node (lf 12550824099) (lf 14362116182) (lf 12550824099) (lf 12550824099)) (node (lf 1794253) (lf 7453376395475658784780) (lf 1794253) (lf 1794253)) (lf 3473749)) (node (node (lf 1253401) (lf 864776897073512476) (lf 1253401) (lf 1253401)) (node (lf 15235342531) (lf 8043744303011894837332) (lf 15235342531) (lf 15235342531)) (node (lf 131407143297191) (lf 8781650060673777647638) (lf 131407143297191) (lf 131407143297191)) (lf 954846692946640920)) (node (node (lf 6509797393) (lf 954855486690852904) (lf 6509797393) (lf 6509797393)) (node (lf 1679437) (lf 6124994647185017716744) (lf 1679437) (lf 1679437)) (node (lf 132506722107568) (lf 7231979457584931782704) (lf 132506722107568) (lf 132506722107568)) (lf 14362402902))) (node (node (node (lf 92919001325701) (lf 123154363039840) (lf 92919001325701) (lf 92919001325701)) (node (lf 1400875) (lf 1080962874132430900) (lf 1400875) (lf 1400875)) (node (lf 119311441649815) (lf 8559955859918876213260) (lf 119311441649815) (lf 119311441649815)) (lf 3178801)) (node (node (lf 10403094675) (lf 954846690597830680) (lf 10403094675) (lf 10403094675)) (node (lf 4362412057) (lf 131956831289446) (lf 4362412057) (lf 4362412057)) (node (lf 105785658228184424395685918) (lf 6051225691885624573972) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408225)) (node (node (lf 84122774184073) (lf 1080949679992897564) (lf 84122774184073) (lf 84122774184073)) (node (lf 1630279) (lf 8855419057754612645974) (lf 1630279) (lf 1630279)) (node (lf 108807456308923179341512744) (lf 7674593222366639472676) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 85766739034123)) (node (node (lf 15235080355) (lf 116559775957036) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 8559982879317617229832) (lf 5302214727) (lf 5302214727)) (node (lf 2023655) (lf 7674728344649111994430) (lf 2023655) (lf 2023655)) (lf 918836583665713163))))) (node (node (node (node (node (lf 286725) (lf 1008908580441292858) (lf 286725) (lf 286725)) (node (lf 55528357437477) (lf 126455380754476) (lf 55528357437477) (lf 55528357437477)) (node (lf 7449862223) (lf 7453223270889304653832) (lf 7449862223) (lf 7449862223)) (node (lf 2015464) (lf 7969885257028256448574) (lf 2015464) (lf 2015464))) (node (node (lf 756688309476966532) (lf 1080990363466727526) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 12550758563) (lf 12482838586) (lf 12550758563) (lf 12550758563)) (node (lf 122609976533143) (lf 7010438364923710062604) (lf 122609976533143) (lf 122609976533143)) (lf 3326257)) (node (node (lf 14161207443) (lf 963853891597418520) (lf 14161207443) (lf 14161207443)) (node (lf 1405158271601672216) (lf 954868679756546112) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 123160269340830) (lf 7674539170375017906196) (lf 123160269340830) (lf 123160269340830)) (lf 3506533)) (node (node (lf 972861642219094152) (lf 774711499716657192) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 98530627489893313900199942) (lf 1080981565830103126) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404841) (lf 7305766427282834440228) (lf 132506789404841) (lf 132506789404841)) (lf 981870486713761803))) (node (node (node (lf 1597575) (lf 123154362794056) (lf 1597575) (lf 1597575)) (node (lf 10847144904496058220550) (lf 963864884968865836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131956429430988) (lf 7305703361494888349704) (lf 131956429430988) (lf 131956429430988)) (node (lf 3260681) (lf 8191327254005001420868) (lf 3260681) (lf 3260681))) (node (node (lf 112711552868493) (lf 6641602569237720039448) (lf 112711552868493) (lf 112711552868493)) (node (lf 62126769446957) (lf 12885934144) (lf 62126769446957) (lf 62126769446957)) (node (lf 53332287332425) (lf 6125057699778824273932) (lf 53332287332425) (lf 53332287332425)) (lf 3277119)) (node (node (lf 99516339658901) (lf 8264898035527627112476) (lf 99516339658901) (lf 99516339658901)) (node (lf 1432213955031851038) (lf 112156897542216) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 1859779) (lf 8191291198819703324692) (lf 1859779) (lf 1859779)) (lf 3473779)) (node (node (lf 1946378261) (lf 117659019165736) (lf 1946378261) (lf 1946378261)) (node (lf 44535120453641) (lf 1035951068054077536) (lf 44535120453641) (lf 44535120453641)) (node (lf 827469) (lf 7969786164642314584102) (lf 827469) (lf 827469)) (lf 11543085063))) (node (node (node (lf 9463472261) (lf 112158642372619) (lf 9463472261) (lf 9463472261)) (node (lf 7046766631) (lf 116560312827956) (lf 7046766631) (lf 7046766631)) (node (lf 12544182333624451366932) (lf 8781532959386884407304) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3227927) (lf 8560289163674697580624) (lf 3227927) (lf 3227927))) (node (node (lf 1302673) (lf 112160387203096) (lf 1302673) (lf 1302673)) (node (lf 132504104607889) (lf 131955086458956) (lf 132504104607889) (lf 132504104607889)) (node (lf 1558297154224209946) (lf 7674638245168773726220) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244363)) (node (node (lf 10256524826167014998022) (lf 119857237147676) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 1581232) (lf 1035951066443415624) (lf 1581232) (lf 1581232)) (node (lf 135805726957799) (lf 8560172038198548529174) (lf 135805726957799) (lf 135805726957799)) (lf 756688309341978648)) (node (node (lf 4228112407) (lf 954855485617012776) (lf 4228112407) (lf 4228112407)) (node (lf 99135754527523827993837576) (lf 8559919828922833928200) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 62129856716849) (lf 7969903258232626429990) (lf 62129856716849) (lf 62129856716849)) (lf 98964502642699))) (node (node (node (lf 1368199) (lf 1080981567373705302) (lf 1368199) (lf 1368199)) (node (lf 128104984289447) (lf 8855355988668131672116) (lf 128104984289447) (lf 128104984289447)) (node (lf 52232641372183) (lf 6051198665889813790732) (lf 52232641372183) (lf 52232641372183)) (lf 3195173)) (node (node (lf 11879456909) (lf 954846689523990552) (lf 11879456909) (lf 11879456909)) (node (lf 3557187605) (lf 14630551642) (lf 3557187605) (lf 3557187605)) (node (lf 1745101) (lf 8781541968785162420236) (lf 1745101) (lf 1745101)) (lf 3424599)) (node (node (lf 5972893719) (lf 85768618442780) (lf 5972893719) (lf 5972893719)) (node (lf 46734412161093) (lf 8855419056655101018196) (lf 46734412161093) (lf 46734412161093)) (node (lf 9076870068535266164902) (lf 7674728324857902694426) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 1008889885857349639)) (node (node (lf 10625756967207314849808) (lf 8855401018067335692328) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 44535388872717) (lf 7305586267904576503816) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023651) (lf 7969876242132420296752) (lf 2023651) (lf 2023651)) (lf 819211)))) (node (node (node (node (lf 548875) (lf 918839882200645643) (lf 548875) (lf 548875)) (node (lf 88255274378863047984037892) (lf 954857684640268332) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 62128917192783) (lf 8560027915313891016712) (lf 62128917192783) (lf 62128917192783)) (node (lf 69826438225983) (lf 8191291221909447508030) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 221195) (lf 85772107743256) (lf 221195) (lf 221195)) (node (lf 26941055082509) (lf 12483067962) (lf 26941055082509) (lf 26941055082509)) (node (lf 8191327264458147414166) (lf 8191029985643268849676) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3178809)) (node (node (lf 1220629) (lf 8855419023669752184856) (lf 1220629) (lf 1220629)) (node (lf 1414164371814629402) (lf 8855355995265201438784) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6510338137) (lf 7305766418486741418004) (lf 6510338137) (lf 6510338137)) (lf 3309929)) (node (node (lf 1269787) (lf 8264916056523206393896) (lf 1269787) (lf 1269787)) (node (lf 98531217821735768159698950) (lf 1008926170010091610) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040878283) (lf 7674728330355460833316) (lf 16040878283) (lf 16040878283)) (lf 11275395112))) (node (node (node (lf 1335443) (lf 131950455947336) (lf 1335443) (lf 1335443)) (node (lf 1035920284480454790) (lf 1008900881242652716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 5839167571) (lf 7231979435594699227144) (lf 5839167571) (lf 5839167571)) (node (lf 3195149) (lf 7969930297422576746566) (lf 3195149) (lf 3195149))) (node (node (lf 6346382602072256233604) (lf 7822194189957278826520) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124835161333661712) (lf 14630469704) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 123709622509781) (lf 8191093036038052151308) (lf 123709622509781) (lf 123709622509781)) (lf 3195205)) (node (node (lf 99516339626117) (lf 7895981168451274506268) (lf 99516339626117) (lf 99516339626117)) (node (lf 105565935583390) (lf 963886874261880904) (lf 105565935583390) (lf 105565935583390)) (node (lf 57731139018789) (lf 6125057705276382412822) (lf 57731139018789) (lf 57731139018789)) (lf 3187075)) (node (node (lf 10537361557) (lf 126455112319016) (lf 10537361557) (lf 10537361557)) (node (lf 48933703852101) (lf 131949851967588) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826572574823) (lf 7969849215037097885734) (lf 69826572574823) (lf 69826572574823)) (lf 963864887317676076))) (node (node (node (lf 10000375941) (lf 1008922873824018516) (lf 10000375941) (lf 10000375941)) (node (lf 57727649128485) (lf 12080414772) (lf 57727649128485) (lf 57727649128485)) (node (lf 119311307530389) (lf 8191246156226359771144) (lf 119311307530389) (lf 119311307530389)) (lf 3195163)) (node (node (lf 1187857) (lf 123155503644696) (lf 1187857) (lf 1187857)) (node (lf 1080969475564863632) (lf 123159530176596) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 14698504347) (lf 8191210129628363997196) (lf 14698504347) (lf 14698504347)) (lf 3211601)) (node (node (lf 10256777031044682629126) (lf 131951865233436) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 8456536136) (lf 5033746499) (lf 5033746499)) (node (lf 135805324288167) (lf 8781541974282720559126) (lf 135805324288167) (lf 135805324288167)) (lf 10201653272)) (node (node (lf 12819095707) (lf 1080956277062434856) (lf 12819095707) (lf 12819095707)) (node (lf 12175202411205714526218) (lf 7231790284410349322248) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13577312605488242360368) (lf 8560226090190170095654) (lf 13577312605488242360368) (lf 13577312605488242360368)) (lf 12886040640))) (node (node (node (lf 40134926082057) (lf 119853479051271) (lf 40134926082057) (lf 40134926082057)) (node (lf 128104447385737) (lf 8043744285419708792884) (lf 128104447385737) (lf 128104447385737)) (node (lf 103367511405016791359471638) (lf 7010429357724455305228) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3227943)) (node (node (lf 14027202705) (lf 83569595187224) (lf 14027202705) (lf 14027202705)) (node (lf 12148162724) (lf 15033204832) (lf 12148162724) (lf 12148162724)) (node (lf 1826911) (lf 8781559983183671934988) (lf 1826911) (lf 1826911)) (lf 3391835)) (node (node (lf 204821) (lf 954848891365916700) (lf 204821) (lf 204821)) (node (lf 97926681079912863791333380) (lf 1080980466318475348) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273498697) (lf 8560181047596826542106) (lf 57731273498697) (lf 57731273498697)) (lf 1035911486239457304)) (node (node (lf 2886000675) (lf 1008898683964227624) (lf 2886000675) (lf 2886000675)) (node (lf 14027432133) (lf 8559964864919107715080) (lf 14027432133) (lf 14027432133)) (node (lf 1859763) (lf 8191291214212866113584) (lf 1859763) (lf 1859763)) (lf 15436177510)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105559827677195) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 99517145063557) (lf 7896125292435443646508) (lf 99517145063557) (lf 99517145063557)) (node (lf 62128917192777) (lf 7674593206973476683784) (lf 62128917192777) (lf 62128917192777)) (node (lf 3187075) (lf 7674737355146901635140) (lf 3187075) (lf 3187075))) (node (node (lf 1269899) (lf 92369177608216) (lf 1269899) (lf 1269899)) (node (lf 792728653582860428) (lf 112163071557696) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9076798001593970114710) (lf 6272586616372495335436) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3309881)) (node (node (lf 46732801187861) (lf 1008889887871205400) (lf 46732801187861) (lf 46732801187861)) (node (lf 105015911211163) (lf 1035933474257403968) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321433) (lf 8191237155624174780436) (lf 15101321433) (lf 15101321433)) (lf 3260783)) (node (node (lf 85232590957989897410068490) (lf 7527082322370501181480) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 126458200121478) (lf 1080983764853358682) (lf 126458200121478) (lf 126458200121478)) (node (lf 15973761226) (lf 8191246171619522560036) (lf 15973761226) (lf 15973761226)) (lf 954855489039663144))) (node (node (node (lf 1089541) (lf 963882479503720524) (lf 1089541) (lf 1089541)) (node (lf 26940786663461) (lf 1080958476085919788) (lf 26940786663461) (lf 26940786663461)) (node (lf 14698602707) (lf 8191210127429340741640) (lf 14698602707) (lf 14698602707)) (node (lf 3211535) (lf 8560262136579375169606) (lf 3211535) (lf 3211535))) (node (node (lf 139275) (lf 98966247473176) (lf 139275) (lf 139275)) (node (lf 97318390276241) (lf 16107044936) (lf 97318390276241) (lf 97318390276241)) (node (lf 15101272277) (lf 8191102043237306908684) (lf 15101272277) (lf 15101272277)) (lf 3227975)) (node (node (lf 7822122132367603810436) (lf 810733701544968220) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4362592305) (lf 116556688949320) (lf 4362592305) (lf 4362592305)) (node (lf 61029942616135) (lf 8560036930209727168534) (lf 61029942616135) (lf 61029942616135)) (lf 3383707)) (node (node (lf 1302559) (lf 7527136365566029725736) (lf 1302559) (lf 1302559)) (node (lf 48933166948361) (lf 5682227753418909384712) (lf 48933166948361) (lf 48933166948361)) (node (lf 13503584177088541540430) (lf 7674728331454972461094) (lf 13503584177088541540430) (lf 13503584177088541540430)) (lf 98960878764043))) (node (node (node (lf 13221666949) (lf 1080980467862077524) (lf 13221666949) (lf 13221666949)) (node (lf 3288670217) (lf 864790091213045812) (lf 3288670217) (lf 3288670217)) (node (lf 119311307415701) (lf 7969930263337716285448) (lf 119311307415701) (lf 119311307415701)) (lf 3440925)) (node (node (lf 5435957261) (lf 10201579544) (lf 5435957261) (lf 5435957261)) (node (lf 12550840499) (lf 14228111444) (lf 12550840499) (lf 12550840499)) (node (lf 999919527894007962) (lf 7969876222341210996748) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375445)) (node (node (lf 963853893275631750) (lf 837755301054070812) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 15235326147) (lf 1035940071327170636) (lf 15235326147) (lf 15235326147)) (node (lf 127008828350631) (lf 8560226081394077073430) (lf 127008828350631) (lf 127008828350631)) (lf 83571943997464)) (node (node (lf 14966841503) (lf 918826689671823400) (lf 14966841503) (lf 14966841503)) (node (lf 14698520779) (lf 8191020976244990836744) (lf 14698520779) (lf 14698520779)) (node (lf 132506789224625) (lf 8560289140584953397286) (lf 132506789224625) (lf 132506789224625)) (lf 13690830859))) (node (node (node (lf 79791760605869320014209030) (lf 123154362826848) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1044928033423917192) (lf 8486484157588052852788) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 122610110881991) (lf 7674512144379207122956) (lf 122610110881991) (lf 122610110881991)) (lf 3162411)) (node (node (lf 1812127763) (lf 8855355973274968883224) (lf 1812127763) (lf 1812127763)) (node (lf 4362510377) (lf 15435874404) (lf 4362510377) (lf 4362510377)) (node (lf 69825498701911) (lf 8781650055176219508748) (lf 69825498701911) (lf 69825498701911)) (lf 3277151)) (node (node (lf 5972893705) (lf 1008892085149630492) (lf 5972893705) (lf 5972893705)) (node (lf 116561454579844) (lf 1080980467258097748) (lf 116561454579844) (lf 116561454579844)) (node (lf 62129454227529) (lf 6494001601647080685604) (lf 62129454227529) (lf 62129454227529)) (lf 810733703893778460)) (node (node (lf 15235063971) (lf 7822230229749414133804) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 7305604282303086018568) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 8560289146082511536176) (lf 8523800679) (lf 8523800679)) (lf 1032203)))) (node (node (node (node (lf 1335429) (lf 117656804573256) (lf 1335429) (lf 1335429)) (node (lf 810740302977712260) (lf 7896161321232462676012) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 101553901350691461298454544) (lf 8781397851398063046664) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3350935) (lf 8781541999571487998020) (lf 3350935) (lf 3350935))) (node (node (lf 80999653353768227677749252) (lf 7895963151853741735960) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96768634421388) (lf 123158187999296) (lf 96768634421388) (lf 96768634421388)) (node (lf 48934106603545) (lf 7453178237092054122508) (lf 48934106603545) (lf 48934106603545)) (lf 3506491)) (node (node (lf 117108257235091) (lf 92369446043676) (lf 117108257235091) (lf 117108257235091)) (node (lf 1564735) (lf 954875276826345544) (lf 1564735) (lf 1564735)) (node (lf 6913040483) (lf 8191246162823429537812) (lf 6913040483) (lf 6913040483)) (lf 3457393)) (node (node (lf 8043492070650799079562) (lf 105564391079976) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 57729259987013) (lf 1035951066443448416) (lf 57729259987013) (lf 57729259987013)) (node (lf 130857051963562) (lf 8191327236412815376420) (lf 130857051963562) (lf 130857051963562)) (lf 1035920282332479528))) (node (node (node (lf 1409392645) (lf 112159246549068) (lf 1409392645) (lf 1409392645)) (node (lf 3288670247) (lf 1080958477025542188) (lf 3288670247) (lf 3288670247)) (node (lf 14698569875) (lf 7674728314962298044424) (lf 14698569875) (lf 14698569875)) (node (lf 3326223) (lf 8191291228506517274698) (lf 3326223) (lf 3326223))) (node (node (lf 647199) (lf 8855247886883911794712) (lf 647199) (lf 647199)) (node (lf 132503030833297) (lf 119860458373196) (lf 132503030833297) (lf 132503030833297)) (node (lf 1794139) (lf 7453250294686092181516) (lf 1794139) (lf 1794139)) (lf 3408201)) (node (node (lf 7822230220957885309060) (lf 105563585773596) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953567408) (lf 117656200593480) (lf 12953567408) (lf 12953567408)) (node (lf 108203214755541699262988326) (lf 7305793441184017317910) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 9060286475)) (node (node (lf 778271) (lf 864783494143279144) (lf 778271) (lf 778271)) (node (lf 57729796874249) (lf 7305541231908302716936) (lf 57729796874249) (lf 57729796874249)) (node (lf 1974385) (lf 7674737338654227218470) (lf 1974385) (lf 1974385)) (lf 963869285364187188))) (node (node (node (lf 319495) (lf 1008923973335646294) (lf 319495) (lf 319495)) (node (lf 97318121824421) (lf 98962757976116) (lf 97318121824421) (lf 97318121824421)) (node (lf 52232775721031) (lf 8560262102494514708488) (lf 52232775721031) (lf 52232775721031)) (lf 3244321)) (node (node (lf 401425) (lf 864774696171208728) (lf 401425) (lf 401425)) (node (lf 12550824083) (lf 126458199326806) (lf 12550824083) (lf 12550824083)) (node (lf 1794205) (lf 7674737324360576057356) (lf 1794205) (lf 1794205)) (lf 3490133)) (node (node (lf 1677910037) (lf 954848888547246108) (lf 1677910037) (lf 1677910037)) (node (lf 14161633475) (lf 8265105231896812109908) (lf 14161633475) (lf 14161633475)) (node (lf 135805189808295) (lf 6125057707475405668378) (lf 135805189808295) (lf 135805189808295)) (lf 954846689523597323)) (node (node (lf 6510092317) (lf 8486457129393218813992) (lf 6510092317) (lf 6510092317)) (node (lf 44535388921925) (lf 6272568599774962565128) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 7305766433879904206896) (lf 974899) (lf 974899)) (lf 15033491552))) (node (node (node (lf 92919001391241) (lf 123153758814219) (lf 92919001391241) (lf 92919001391241)) (node (lf 10994520700901422022666) (lf 98964503035956) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 135804250415255) (lf 8781316788803793485836) (lf 135804250415255) (lf 135804250415255)) (lf 3211569)) (node (node (lf 12013707411) (lf 8855392002071987912728) (lf 12013707411) (lf 12013707411)) (node (lf 1405158271601672216) (lf 15436071014) (lf 1405158271601672216) (lf 1405158271601672216)) (node (lf 122610245099679) (lf 6125012668180596998164) (lf 122610245099679) (lf 122610245099679)) (lf 3440993)) (node (node (lf 119307280507029) (lf 85770363502620) (lf 119307280507029) (lf 119307280507029)) (node (lf 47833655337027) (lf 1008923970986836054) (lf 47833655337027) (lf 47833655337027)) (node (lf 13282128667113555558440) (lf 7969741127546529169444) (lf 13282128667113555558440) (lf 13282128667113555558440)) (lf 918820090991050763)) (node (node (lf 12013887651) (lf 117659287601196) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 6125057697579801018376) (lf 6375989323) (lf 6375989323)) (node (lf 2023639) (lf 7969876249829001691198) (lf 2023639) (lf 2023639)) (lf 954865381221548043))))) (node (node (node (node (node (lf 548869) (lf 102261292744715) (lf 548869) (lf 548869)) (node (lf 55528894308389) (lf 131952938975276) (lf 55528894308389) (lf 55528894308389)) (node (lf 1712209) (lf 7674584199774221926408) (lf 1712209) (lf 1712209)) (node (lf 2015448) (lf 8191246185913173721150) (lf 2015448) (lf 2015448))) (node (node (lf 756688309946753158) (lf 6198808653873847435288) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 837764100167843978) (lf 116560715481146) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 135804653068439) (lf 7231799293808627335180) (lf 135804653068439) (lf 135804653068439)) (lf 3375413)) (node (node (lf 12013756563) (lf 8265123213309972791320) (lf 12013756563) (lf 12013756563)) (node (lf 1531963) (lf 963875879145504832) (lf 1531963) (lf 1531963)) (node (lf 122610177982622) (lf 7231862348601457147924) (lf 122610177982622) (lf 122610177982622)) (lf 3539301)) (node (node (lf 118757524684948) (lf 7527046293573482151976) (lf 118757524684948) (lf 118757524684948)) (node (lf 98531217785703672605851654) (lf 117656200708182) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257833) (lf 7969849213937586257956) (lf 15638257833) (lf 15638257833)) (lf 1008892084880637963))) (node (node (node (lf 1204363) (lf 123151745351691) (lf 1204363) (lf 1204363)) (node (lf 1324114368224616454) (lf 8855401020266358947884) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 123159329734800) (lf 7969786148149640167432) (lf 123159329734800) (lf 123159329734800)) (node (lf 3293449) (lf 8560262135479863541828) (lf 3293449) (lf 3293449))) (node (node (lf 95118293049477) (lf 94568200896536) (lf 95118293049477) (lf 95118293049477)) (node (lf 62126769446953) (lf 13690830920) (lf 62126769446953) (lf 62126769446953)) (node (lf 53332287332377) (lf 7231862344203410636812) (lf 53332287332377) (lf 53332287332377)) (lf 3309887)) (node (node (lf 99516071190661) (lf 756690507761254428) (lf 99516071190661) (lf 99516071190661)) (node (lf 106115691405471) (lf 1035940071326974024) (lf 106115691405471) (lf 106115691405471)) (node (lf 1859747) (lf 8560226080294565445652) (lf 1859747) (lf 1859747)) (lf 3506547)) (node (node (lf 1946378253) (lf 119858042454056) (lf 1946378253) (lf 1946378253)) (node (lf 57730333745223) (lf 1080987064327864416) (lf 57730333745223) (lf 57730333745223)) (node (lf 827437) (lf 8191147093527231856678) (lf 827437) (lf 827437)) (lf 11543085067))) (node (node (node (lf 10000343173) (lf 963886877550231636) (lf 10000343173) (lf 10000343173)) (node (lf 57727112241161) (lf 117659824472116) (lf 57727112241161) (lf 57727112241161)) (node (lf 1531270608053633044) (lf 7453376393276635529224) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3277079) (lf 8781650092559614853200) (lf 3277079) (lf 3277079))) (node (node (lf 1302667) (lf 116558433779736) (lf 1302667) (lf 1302667)) (node (lf 864788446778294416) (lf 13691240524) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 1558295504352788506) (lf 7305766414088694906892) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3293515)) (node (node (lf 84023517438318590189256710) (lf 123155772080156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1597507) (lf 123153758814280) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 7674737329858134196246) (lf 131407277777095) (lf 131407277777095)) (lf 774702707851493400)) (node (node (lf 6375596055) (lf 963862685005971496) (lf 6375596055) (lf 6375596055)) (node (lf 99135754527527676485861384) (lf 5534689829625983565832) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7584161873) (lf 8191264187117543702566) (lf 7584161873) (lf 7584161873)) (lf 12885426183))) (node (node (node (lf 1630343) (lf 117656804900950) (lf 1630343) (lf 1630343)) (node (lf 128104447402121) (lf 8043735278220454035508) (lf 128104447402121) (lf 128104447402121)) (node (lf 65426780905495) (lf 6124985642184786214924) (lf 65426780905495) (lf 65426780905495)) (lf 3309861)) (node (node (lf 14026940557) (lf 963853888912949272) (lf 14026940557) (lf 14026940557)) (node (lf 3557072917) (lf 126458467762266) (lf 3557072917) (lf 3557072917)) (node (lf 1745053) (lf 7674755338759085572108) (lf 1745053) (lf 1745053)) (lf 3473751)) (node (node (lf 1677910025) (lf 1035913683047874588) (lf 1677910025) (lf 1677910025)) (node (lf 55530505183301) (lf 981901275455766612) (lf 55530505183301) (lf 55530505183301)) (node (lf 9076870067985174806694) (lf 8560172040397571784730) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 1008889888475185176)) (node (node (lf 1335331) (lf 963862687690440744) (lf 1335331) (lf 1335331)) (node (lf 114912724082885) (lf 7674521149379438624776) (lf 114912724082885) (lf 114912724082885)) (node (lf 2023635) (lf 7969885249331675054128) (lf 2023635) (lf 2023635)) (lf 1138788)))) (node (node (node (node (lf 286739) (lf 963875879145439243) (lf 286739) (lf 286739)) (node (lf 99517145063587) (lf 94564711465004) (lf 99517145063587) (lf 99517145063587)) (node (lf 53331750395977) (lf 6494001586253917896712) (lf 53331750395977) (lf 53331750395977)) (node (lf 1720444884563640414) (lf 8560226103384309628990) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 352267) (lf 702645109585575960) (lf 352267) (lf 352267)) (node (lf 97318390292645) (lf 126456320278586) (lf 97318390292645) (lf 97318390292645)) (node (lf 9076798002144061571222) (lf 8781325796003048243212) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3211577)) (node (node (lf 29139004497941) (lf 981868290106933272) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371814563866) (lf 8855401031261475225664) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6510338129) (lf 7305793440084505690132) (lf 6510338129) (lf 6510338129)) (lf 3342697)) (node (node (lf 50031738724379) (lf 774711501595705384) (lf 50031738724379) (lf 50031738724379)) (node (lf 127008023044291) (lf 8486511200076538052698) (lf 127008023044291) (lf 127008023044291)) (node (lf 16040878251) (lf 7969876235535350530084) (lf 16040878251) (lf 16040878251)) (lf 864783496492089384))) (node (node (node (lf 1597587) (lf 9060728904) (lf 1597587) (lf 1597587)) (node (lf 126455112851590) (lf 8855446056262632734764) (lf 126455112851590) (lf 126455112851590)) (node (lf 6107603027) (lf 7305766411889671651336) (lf 6107603027) (lf 6107603027)) (node (lf 3244301) (lf 8191291226307494019142) (lf 3244301) (lf 3244301))) (node (node (lf 7526974222789667537028) (lf 8043555118842196099096) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11216124835161333628944) (lf 15033172040) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 14564384981) (lf 7453232280287582666764) (lf 14564384981) (lf 14564384981)) (lf 3227973)) (node (node (lf 117110136348821) (lf 8486276978811053899804) (lf 117110136348821) (lf 117110136348821)) (node (lf 12886466718) (lf 1008922871206674504) (lf 12886466718) (lf 12886466718)) (node (lf 13134550210374361710628) (lf 7231871356900223533078) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3219847)) (node (node (lf 10537361549) (lf 131952670539816) (lf 10537361549) (lf 10537361549)) (node (lf 57729796874309) (lf 1080990362862747750) (lf 57729796874309) (lf 57729796874309)) (node (lf 69826438291535) (lf 8191210143922015158310) (lf 69826438291535) (lf 69826438291535)) (lf 1035922481355735084))) (node (node (node (lf 11074117765) (lf 116557293060180) (lf 11074117765) (lf 11074117765)) (node (lf 2751766537) (lf 126455917625396) (lf 2751766537) (lf 2751766537)) (node (lf 14295916741) (lf 8560181037701221892104) (lf 14295916741) (lf 14295916741)) (lf 3244315)) (node (node (lf 1140957193) (lf 10201366552) (lf 1140957193) (lf 1140957193)) (node (lf 1080969475564830864) (lf 14227898452) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 122610245066907) (lf 7305793435686459179020) (lf 122610245066907) (lf 122610245066907)) (lf 3244369)) (node (node (lf 118208171548823) (lf 10470015004) (lf 118208171548823) (lf 118208171548823)) (node (lf 13356277955) (lf 126452293746760) (lf 13356277955) (lf 13356277955)) (node (lf 128108608413863) (lf 7674755344256643710998) (lf 128108608413863) (lf 128108608413863)) (lf 10200743947)) (node (node (lf 14966579355) (lf 92367433039912) (lf 14966579355) (lf 14966579355)) (node (lf 12175256455500821782538) (lf 7305577260705321746440) (lf 12175256455500821782538) (lf 12175256455500821782538)) (node (lf 132507192074449) (lf 8191327237512327004198) (lf 132507192074449) (lf 132507192074449)) (lf 1105992))) (node (node (node (lf 79790579942186610048679940) (lf 119853479051275) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128104984289417) (lf 963869283015376948) (lf 128104984289417) (lf 128104984289417)) (node (lf 103367511432038939215052822) (lf 7231790286609372577804) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 3260711)) (node (node (lf 936845489248239752) (lf 1080947480969412632) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12148162708) (lf 126458870415456) (lf 12148162708) (lf 12148162708)) (node (lf 53332690034775) (lf 8191291194421656813580) (lf 53332690034775) (lf 53332690034775)) (lf 3440987)) (node (node (lf 1677893641) (lf 963856088875843612) (lf 1677893641) (lf 1677893641)) (node (lf 116561924366530) (lf 116556689080404) (lf 116561924366530) (lf 116561924366530)) (node (lf 57731273498665) (lf 7969930273233320935450) (lf 57731273498665) (lf 57731273498665)) (lf 1080947482513244184)) (node (node (lf 11208532131) (lf 1035920280117870632) (lf 11208532131) (lf 11208532131)) (node (lf 14027432077) (lf 6051225685288554807304) (lf 14027432077) (lf 14027432077)) (node (lf 1728691) (lf 8560226095687728234544) (lf 1728691) (lf 1728691)) (lf 16107233392)))) (node (node (node (node (lf 1106053) (lf 1080969471201902599) (lf 1106053) (lf 1106053)) (node (lf 99517413499013) (lf 918828888695078956) (lf 99517413499013) (lf 99517413499013)) (node (lf 53331750363153) (lf 7969741112153366380552) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195139) (lf 7969885260326791331908) (lf 3195139) (lf 3195139))) (node (node (lf 1400971) (lf 7084306412609045069848) (lf 1400971) (lf 1400971)) (node (lf 96768634470564) (lf 116561118134336) (lf 96768634470564) (lf 96768634470564)) (node (lf 1777753) (lf 7010456379322219577356) (lf 1777753) (lf 1777753)) (lf 3359035)) (node (node (lf 83418980840614172431630340) (lf 1080947480969642008) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 104466155454634) (lf 1080969471202197568) (lf 104466155454634) (lf 104466155454634)) (node (lf 123710025179345) (lf 8560172037099036901396) (lf 123710025179345) (lf 123710025179345)) (lf 3285391)) (node (node (lf 102815008792731) (lf 810740298614734888) (lf 102815008792731) (lf 102815008792731)) (node (lf 1035945575395639430) (lf 119855223963738) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15973761194) (lf 8560181053094384680996) (lf 15973761194) (lf 15973761194)) (lf 963862688294420520))) (node (node (node (lf 872488965) (lf 963882476215304203) (lf 872488965) (lf 872488965)) (node (lf 2751782949) (lf 94566456524844) (lf 2751782949) (lf 2751782949)) (node (lf 14430134467) (lf 8560145008904202862600) (lf 14430134467) (lf 14430134467)) (node (lf 3244303) (lf 8781623065464292442182) (lf 3244303) (lf 3244303))) (node (node (lf 647185) (lf 810731500642664472) (lf 647185) (lf 647185)) (node (lf 132503030833321) (lf 1032264) (lf 132503030833321) (lf 132503030833321)) (node (lf 14564368537) (lf 7010528436916257636364) (lf 14564368537) (lf 14564368537)) (lf 3260743)) (node (node (lf 7822230220957885309074) (lf 8486313007608072929308) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 532543) (lf 981902372551442504) (lf 532543) (lf 532543)) (node (lf 61029942616103) (lf 7010555464011580047382) (lf 61029942616103) (lf 61029942616103)) (lf 3408255)) (node (node (lf 253979) (lf 7822284270745919422504) (lf 253979) (lf 253979)) (node (lf 57729259970569) (lf 6051162634893771505672) (lf 57729259970569) (lf 57729259970569)) (node (lf 1648386740300070990) (lf 7969876236634862157862) (lf 1648386740300070990) (lf 1648386740300070990)) (lf 918833285130780683))) (node (node (node (lf 13221798021) (lf 116556688949259) (lf 13221798021) (lf 13221798021)) (node (lf 7046832169) (lf 8486367063997741006900) (lf 7046832169) (lf 7046832169)) (node (lf 14295802005) (lf 8191291192222633558024) (lf 14295802005) (lf 14295802005)) (lf 3522845)) (node (node (lf 139273) (lf 7822257240352062128152) (lf 139273) (lf 139273)) (node (lf 12148170915) (lf 119861129461846) (lf 12148170915) (lf 12148170915)) (node (lf 1843419) (lf 8191237151226128269324) (lf 1843419) (lf 1843419)) (lf 3391829)) (node (node (lf 963857191877664902) (lf 864776895194464284) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 13624729795) (lf 1080976068271964236) (lf 13624729795) (lf 13624729795)) (node (lf 135805726941383) (lf 8191327228716233981974) (lf 135805726941383) (lf 135805726941383)) (lf 918817895927611416)) (node (node (lf 4362313753) (lf 8855355982071061905448) (lf 4362313753) (lf 4362313753)) (node (lf 14698504387) (lf 5682272789415183171592) (lf 14698504387) (lf 14698504387)) (node (lf 132507124957392) (lf 8781650069469870669862) (lf 132507124957392) (lf 132507124957392)) (lf 14228185172))) (node (node (node (lf 84122371432581) (lf 1035951068658057312) (lf 84122371432581) (lf 84122371432581)) (node (lf 1044931881915957384) (lf 8855419039062914973748) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 122610110881943) (lf 7969660049559096819724) (lf 122610110881943) (lf 122610110881943)) (lf 3195179)) (node (node (lf 3422740499) (lf 7896161310237346398232) (lf 3422740499) (lf 3422740499)) (node (lf 4362510361) (lf 16107044964) (lf 4362510361) (lf 4362510361)) (node (lf 53332690001951) (lf 7010438369321756573716) (lf 53332690001951) (lf 53332690001951)) (lf 3318163)) (node (node (lf 729113) (lf 8855446047466539712540) (lf 729113) (lf 729113)) (node (lf 954875284410613892) (lf 981902373222563926) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 57731139051561) (lf 7231871364596804927524) (lf 57731139051561) (lf 57731139051561)) (lf 810733698323546123)) (node (node (lf 11476983971) (lf 11543314476) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 7674539163777948139528) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 8781695110963702595632) (lf 8523800663) (lf 8523800663)) (lf 1138814)))) (node (node (node (node (lf 1597573) (lf 119855827861576) (lf 1597573) (lf 1597573)) (node (lf 810742502000967812) (lf 8486457131592242069548) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 132506252353741) (lf 7674611221371986198536) (lf 132506252353741) (lf 132506252353741)) (node (lf 3482023) (lf 7969930296323065118788) (lf 3482023) (lf 3482023))) (node (node (lf 81000833945388945089052676) (lf 8264898033328603856920) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 12885721152) (lf 1450033) (lf 1450033)) (node (lf 53332287348809) (lf 7674539165976971395084) (lf 53332287348809) (lf 53332287348809)) (lf 3522875)) (node (node (lf 99516339626131) (lf 7084306414808068325404) (lf 99516339626131) (lf 99516339626131)) (node (lf 69823350956091) (lf 963882476215304264) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892579) (lf 8560181044298291658772) (lf 1892579) (lf 1892579)) (lf 3482023)) (node (node (lf 8043618171440365453450) (lf 11274879016) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 40136939708425) (lf 1080987063388242016) (lf 40136939708425) (lf 40136939708425)) (node (lf 925797) (lf 8560289139485441769508) (lf 925797) (lf 925797)) (lf 1035920282600914984))) (node (node (node (lf 2483134469) (lf 112156897542155) (lf 2483134469) (lf 2483134469)) (node (lf 26940786663433) (lf 105565196386356) (lf 26940786663433) (lf 26940786663433)) (node (lf 8043744303020015894674) (lf 7969876220142187741192) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3195157) (lf 8191327257303536304202) (lf 3195157) (lf 3195157))) (node (node (lf 9961593097067841011718) (lf 102264782405656) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 106114751733905) (lf 123158993305676) (lf 106114751733905) (lf 106114751733905)) (node (lf 52232909840411) (lf 7674611223571009454092) (lf 52232909840411) (lf 52232909840411)) (lf 3457353)) (node (node (lf 1237015) (lf 10469572636) (lf 1237015) (lf 1237015)) (node (lf 12953567408) (lf 1008926169741606984) (lf 12953567408) (lf 12953567408)) (node (lf 131407277777123) (lf 7453367393773962166294) (lf 131407277777123) (lf 131407277777123)) (lf 702645113813434392)) (node (node (lf 2080595991) (lf 8486367057400671240232) (lf 2080595991) (lf 2080595991)) (node (lf 57730333745161) (lf 7453115184498247565320) (lf 57730333745161) (lf 57730333745161)) (node (lf 7584211025) (lf 7969885243834116915238) (lf 7584211025) (lf 7584211025)) (lf 963869282075574283))) (node (node (node (lf 581639) (lf 1008923970718318603) (lf 581639) (lf 581639)) (node (lf 92919941079177) (lf 7822338320538517733428) (lf 92919941079177) (lf 92919941079177)) (node (lf 52232775720983) (lf 8560289124092278980616) (lf 52232775720983) (lf 52232775720983)) (lf 3277089)) (node (node (lf 663569) (lf 864774698050256920) (lf 663569) (lf 663569)) (node (lf 837768498751226002) (lf 131955757547606) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1843413) (lf 7969885229540465754124) (lf 1843413) (lf 1843413)) (lf 3539285)) (node (node (lf 1677910037) (lf 963856087936204828) (lf 1677910037) (lf 1677910037)) (node (lf 15235375299) (lf 963886876946251860) (lf 15235375299) (lf 15235375299)) (node (lf 9076870068535266394310) (lf 7969741122048971030554) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 963853892201398296)) (node (node (lf 6510092313) (lf 8043744278822639026216) (lf 6510092313) (lf 6510092313)) (node (lf 44535388921869) (lf 6493929528659879837704) (lf 44535388921869) (lf 44535388921869)) (node (lf 811059) (lf 7969849220534656024624) (lf 811059) (lf 811059)) (lf 15033171979))) (node (node (node (lf 6198790635083801870468) (lf 126452897726564) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1342096881098178570) (lf 8855473082258443518004) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 122609976631495) (lf 5682272791614206427148) (lf 122609976631495) (lf 122609976631495)) (lf 3244337)) (node (node (lf 14161191059) (lf 954846692342661144) (lf 14161191059) (lf 14161191059)) (node (lf 171528109326360) (lf 16107159664) (lf 171528109326360) (lf 171528109326360)) (node (lf 123160269373654) (lf 7010456383720266088468) (lf 123160269373654) (lf 123160269373654)) (lf 3490145)) (node (node (lf 119307280507017) (lf 8855473069064303984668) (lf 119307280507017) (lf 119307280507017)) (node (lf 56630151028807) (lf 8486511197877514797142) (lf 56630151028807) (lf 56630151028807)) (node (lf 13282160193960348811304) (lf 8191102056431446442020) (lf 13282160193960348811304) (lf 13282160193960348811304)) (lf 954848891969896476)) (node (node (lf 15235113123) (lf 119858310889516) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 6493992579054663139336) (lf 7449731147) (lf 7449731147)) (node (lf 16577781975) (lf 8191237178713918963774) (lf 16577781975) (lf 16577781975)) (lf 963872580610506763))))))
set_option maxRecDepth 524288 in
private def p27536 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x54a72ac0951ca9067604a819c833702540cd419f812a067a1cac0670729180e2fd86029f370d5c1c84f9981d639aa729c0651ca53e5e02280e301013ce679c806e9e2f14441dd8f169f2b14940194ecf80ba3b3a7a6c0dd1e993cae79581e09e6b070402e8f349e9b0cd4154439780ce0e5a353c6f70d4d19b602e81c11e9a19b476746a3837e19c2336c66d0e521a8a364c6a90d913a3e0248e8e9f2703cc0ae81449f2302540e78f7c9f1f00bc00d83749f1b03a4041c061010539b60248e6c86ef00c41bb4f8b83de086a7c4c0e91f0f098c7c0c0651f0208aa33bc67705013e160258e5c9f0716f4215422980ba08a27c0c01d01053dfe07480ca9277253c49d831f12793df607680ca9ef709bc041463384de17542c540bf80b218cc05f4eeb8b8a106a319c0590c661cb43108eea9ef30ce40f04eeb9dd601ba7bbc6b10c41186e02c80910c363d927bacf2b03c93dce35986c38e5e1b0a77dc09701951ad602c80bf0c661cb43108073000a1cc231bc0bf1df6051a256c0bf0c6618dc39687290c421ad4038800707090dc625683709ee301940654f6f87621062210c42101953c5e03a8f1703c93db60e0808d01ea3c4a7b5c0cd01953da601180ca9ebb03641fd8f5c9ecb0fcc02c834d1ec93d9e02c8f65874a0e1a7b0cf61017d3d8e365841a9ec318dc31180729ebf01640b081468c7b18f405f4e698a1e39a27aec2590756186602c86189eb70a2c1544f2d82c23cb27acc633017d3d5e05f86330e5a3d5633d8f5386760aba77ccef9017d1cc611082248e431cc439085e293370c7c4cd4f518baa0b3a7a7c059047200e40374f4784863d1a7a6c30906453d2e311867e9e93058406b823f0ce13d1e0b080d7036a19c231cc639017d3d1602c803b076e01c27a1c339055d3d0619b83249e7f143c20e4ed982c219c602c8f030dee19c4111800f000a3b62781c0590c4e19247814ef99df2089a352c7170d493b6e05f8edb03c9193e322864e8cf31bdc33c4f3d80c6074c23b81528d5f1ca43574f3b843a07c414c46bb8d521aea31ac635017d39a605f841d1cd218ca79ccf1703c13cde06282c68c5f188c3174f3581ea051213ec30904f93cce21884ef09853cc62778ba09e5f023c13e46998e621a62796c05901ae06e40f081451e57191432e4f29839a0cb2793c061008e03a40414f0f812603941498f0e80ff0314064807e9e4b0c741a04f2389861cdc376c7310dd918ee31d80be9e431ba4380873a8daf1cc436b4f1f8bee13d43094f1d839a0cc278dc26b0c093b7e02380848cd3038c3344ec5818a031c7624677817e3b7c33b46758e5a19d2746c0491d193c66394866c9e2f1974311c7290c453c560b081e09e27016c05f8efb02991cd633d82ae8d2f1cd434b462d8e5e18b2788cecb05553c3e02780ac9e0f1cbc33b4ef99df219b2779c05d1e0d24de069828d055519a60498045015918764978937041225e230dc6bb017e187431e46158cd219c430a861b0c421ae47794f0d8c6e02fa30cc0bf0c6618dc30a86190c421ad4779cef300e53c2e39486b49e1319c437b86b89e0f07b41124f0581ea3bda781c06f00060512735c0491cd53bd677a80be9e0318b4397867c80ff011c03f4eff8132032a77ecefb017d3bde77b80be8c8b1ca43224efb8c8a3be639486369def18e474081449deb18ec15686838c361a0a779c007070d190639686409de3016c01c80d71ddf0584776c06f1d9302fc76486208ca31c5c3284eeb846608aa76aced50cd13ba60df8144810301840404ee786760aa2772c72d0cd13b8e030807e8c9b1cbc32646b18e5a1ac2770c0bf0c9a3b7e39786349dbb078405f8edb9d921962323c6470e2e19ba76cc14500de3b5e3208ed58e5a188231fc72f0c7d3b4e05f86330c2a1a3417f4ed18c3619c2110c671017e186c31d42198432007411041a1812a0682767c1ed0445068608081a09d9b0aa4765c0bf0cf63b2639686329d8f09ac1a24ec5809a02b238ec06503de08aa042c0610109187e30f871c9d87012c7304ec1812a068275fc4af0c0d3af60fc81fb0be13aee2c386049d7317e41c084689d6f07541974eb58db2110a759c5fd0966181a758c1251d5f0b541774ead8a261b5c39886fa9d570b54754c12b05dd3a9e21784428e471c8c2f14ea58caa1b6639586d89d47160c750c5fb0c091a7637887010d393a7e36a86eb8e6a1baa301c5830c053a762348e9b8daa1b8639a86e09d330b140654e9789363a5621684409d2733541468de483e707cc0f8831a9d23121423f810a9d1f0184074826900fd3a36030826d01093a2e1ab83d89d133a2462a83a318953a267418c59074e3122743c133005a0872742c6690e5a19ea350c72d0d413a0e1dc83a1189d39de0338e769d031c5c3234e7f872615042a585f09cfb0b541764e7b83e607d42f8439180ce0e4273cc5fd09fd39de2fd85fd072d39d62fd86089ce703e409a4e718b1639be2fd86069cdb01840748269010539ae030826d010539a639686ca8927046c108803287b302641ec448d8926179c2464e678856399606285029cb702641a88e5a9cc7019c1a783929cc3018407580829cbf01841c94e5d80c203ac0404e5b87ce0f6272cc1f7050d395e2ad8e528e671cd43994e5582120672729c1f7046139462778e4f88621302726c3810781) (q (ReplayFast.packedGroup 6 0x4286063909f86620d0284ec4b12099426e36e8440a133069c6325097885a127422150958d161b7a3fbc03700dd14fe29f85f08f9b1fdc18f87cca0470fec811508b84260a6a67fd08b19fd424e7368344a12313c4261508f9ac2069c665508d8352069464f4cff99fe06a464b508b834a069c6365089804e031c0a88eb302b1200e2788802a10f07dc11649db9dae05124e8c1ef04ba08b20ffc9db13a20d9c4e241fd83fa07fc2f8508583de09841164f7387f60d341c68f7307a1420e07a8636a10302441fe8700a0ff0724786420b847207a4105507d824e0bca0b4c169029541ee0728291016118462fa8610a0f30a3c0f88286985341e461482431b5141e612b823d04aa306a83bc3df07ba31ba80ad015070941d663b816918c1407e1fa83a5203e0e2a317c55b04610276317809ca0e703cc07a8c62a0e3041c760463780b618da837c2b9014a0a6213fc1eb051609fa836c4030a6a0e1a835c01d010541a62e282aea0cf072c0808158a0cb11d41ca4efd83723bf40a5506381ca02c2830c4b90c15417e28d905d89c210a282dcf2520a941662168499088541562169054a0af1bfc39d505589323c7c22186d90e71414e09282eea0a317a4177413d81f6066a09bc13d003604da827cf251e3d0de61ab839286df0dbc00f8378a09b17f4303504b8bce181a824c2d50635411e21686d708810c3e18f830ea08b0b5417850438dae13d437d8512898b13c42625041811a0244815903f885e3ad675a86ee86231784188503d85820d1281dc115035540e615d834486870aec1a150378506165a81ac283062d40ce141903185aa0c5a817c2b3067d40b621180caa05710bc2634f1d862a3c72814c05d0d723c2c7688f0d00160892813c09107fe1c02812c051015d331606d80cf01b23312811c34d075640861c3901f9eee01ca315c6410c55407601d80d904b20edc039501b8a3e165280cc3390c761a9c191501780760e7c1c390159eee01c2809c045015d39560e581010335133e2678e548cb7170429a85b083c7027432d81e2a023041c16a819aa00f03a402590069f6f07140a24f9582a2056423b818a9c7b086410d82d705dd38ae02a8fb68a4f149c7ca4e299c560fdc2008e289c5738f41fa8e2a8aa315442ab85f0a01f0d6c1ac85f0a01b1aec1c24677811e0c2433b4ed59daa0892801d0031e69402e11b900983d2088a767c2431d9d401e1378082a00b07a47a78ed50445400e3248ed1044516be2d783249ea303b47a85001806e0ec41f280710c5e027a7ffc1d302a13ff60e8832e9dc7006c7714ffb80c23fe60658ff78032020a7fac01901013fce2e882ca9fe30d3c7f7c54707253fb62ea842a9fd70c9c0654fe98b3617b40fa82ef04393f9e09a813d01fa0bb27f2c5bb1fc7147c2cd4fe181d202027efc34907093f7607c81589fb714c41c9465b8c5a196a7ecc04901053f5e1a983749fab006c0404fd3844a004c1c34fd1869e0e427e7cee91f9b191c1134fcb860e0cc27d2cfa51d9d3f26018821c9f8f0d3c7e2c47507213f0e01883729f7f1c0431e86210d763efa7e0c3bb00e93efe039800707093ef6232814c9ec71c047b145b38dee16ca7ddc45b0a013ee61a783969f6f11541ba4fb583a2018c0654fb3890a05627d8c02d043d3ebe31180729f5b3c641114fab86920e1a7d4c1d11f4f03e40a84fa58cde1a4c17e4fa39d9e191c7744fa18dd2178a7c9c6411dd13dee071808286530c1c19983289edf188c03a4f67869e0dd21aac1d501950d4e1aa83530be13d7e0378ed71dd13d7637f85129eb301240404f3f82c23ba278bc2271e133c241c340bf80ca02fa77cc0591e2d1cc602e87309de3017477c4e7f80ce39fa744c04701013a1e0488f5c8c370fec30d461580be1852741c1b91de1124e093849284fb023c13e472f81b63dba396c3f71e7d1cae2b48e888e53014c743472783723e4a392c0671ef51c8e0338f7c8e3f06e47af471b83723d2238cc3f51ecd1c5e1dd8e8280e70164039406f80b201ba038c05900e101d602c80748447017411140a18116028213fc08f04fd064e0468192832b02340ca438980be0e221c3c05f070d0276045809c879b02441e6438580be0e121c6c05f07190e2e02f838a844b0174112422780ba089a0a6c05b0299051e02d81468293016c0a4414b80b6052a0a2c05b02890f2e04883ca879f02441e7409f8116027a051c08b01450a06047828087a302441e847118e561c8a372c72b0dc91c2e394870a8d231ca434847018e5a3d62360c72d0e211aae39686c08d3f1aac34f468b8d561a2a32bc6ab0cad1bfe38086fe8de31c0437846e98e021ba236ec7010db91c2638f87088d7f1c7c35f47038e3e1c0a354c6a90e351c3e354870e8da71aa436946f78dee1c62386c6f70e191a5637b86948ccf1bdc33346f58e2e1bd2349c7170d25197e38b865e802b1cbc00a46ad8e5e1ab2332c72f0cc9178e39385e28c2f1c942f140158c2e005279cc0d700b23ce2774c0f500b63ba27cfc0e3008a3b8a75fc5fd1d7d3e76075842a8167024c05940b1812602c272bc0651cad08ae032822a84630194118422d80ca08b2117c065045d0a1e04b82869cb3025c72c439380ce0e4a0a8c06302a1055e031815682b3018c0ac408780c2021a057c093015d02b604980ac82ab018c0aa415380c6) (ReplayFast.packedGroup 6 0x326a3abc1bf210511163e787570f1e11142c4876fa1d61f72222c82b088a1dbc3cc84b70f2a20ac2228799096612dc3e787570f1e019c0328061004a005c3ee87d70fb610543f785830fd21f8c1ba838106d2437461c47998ede1d323cac7cf0eae20ac24b878f0e8a1e643ca84b30f421e6c3cb879d0f1b0da421690e91d711dbe3e4876d85f61e323b3c013000a40823abc76d0f9d11163e9882b0f1e111425b87670eaa103c27287568edb1e3c3028e3b1c8d11163c784450c0a38ec72387ce888b1f4c3a687d30eda04343c7882b179e1114012801706ea0324033806109661dbc2c1882d10aa220420783691082136c2808c41074a38623b7c82b09661f4c3b6810d179e111424b87a9105221fc430876f109d1ea65e787ab105a40e42d387a88f571db441584b3021a1e3c5e78025002e0dd4033806100461eb4429884710aa0e042c490390f2a086c3d582051b160ec460147ad9056125c442836908921b5437090390f5e169c3d6842d1d711ebe2d387ae888b20ac24b8767104a213443a887909660da42c1885d10ee10b475c8e9b08892f3e3c78bcf0b3e21d25e7c41521a5221643c888510ca1dbe2168eb91d3641623b6c06300c21db40c187d30f1e1dbc3a28243179d43761218db08edf16243b78754979f1e3c0338065004a005c3aa83a507620dd46d8476d8fa6018c030876d03061d523b6c7d30f1e019c0328061004a005c5e7875b0ede16242c187450eda0dd43b583691872304411e853b184617446224bcf905612cc5e780c900c2009400b850506ea31025e7c78f0192019c03083990a0a31325e6c067179a0e941d88d0e979b019c0308bcf07322f325f5c06300c2436a3e9c7cf17d61e3c3ee840f09ca1f4a5f5cbeb21b91e862c385830f4143ae20a87eea1bb009400b83750fae1f8c03180610f9e0da480bc16317c52fae3c787cf0762009400b837502ce019c0318beb1a79392e012801706e9391e03380611ab638e41de8c4c9ab70e941d18c5e9a6717f43024c2b822611223b7c767082a1dba415c82b0f1e019c0308c2b18b638cc5f5c3a50f9d1e863c984150f4120ae03380631a6620ac3cc8c2b091a1e5c24f879290571e3c615860700c6019c24685fb0c1616242dd87db17d6356c1dd882d105616b44174d338f1e019c03280631856123480b8e471b82392c699501780c6019c2468061048631345f583a110393fb61a49016886717f42194e4780ce019403083a10776304a219c06700c610cc2484e3b819217f42824beb80ce018c0308c5b17d61184626478f8f1e019c03180611856123471d8c5b17d6313423087da9c771e3c72386069ab7019c0318e491c7611846ad4e4b88c22072723c78f185617ec3058e4b0f1a162472387e89c97030c032824304aa372c7f68da69857032482685048f1f30ac725878ea1b705cc0b68163178d436611486470299392e0648e4b0a05429606190d69c97030c86b90e08f1f1e3c61580c321ce018c03090a48f1f30ac0ad84bb0bfa181472580c321c210ac2ea8589068a1e3c121806300c2433e0b18bea9c97019403180611832059c6994dd79c9637546e085351bad392e7258e390a6e38ea725c5390a76392a852cd5302ce315a615cc2b09661d32615d0cf21ba0324033806500c2141472385891856372c60c8dc10baa369c12a90da9857437486780c90a0a391c2c485310ad2125c87590a50baa43b486c8c2b096e1d12876c531092e439425b8c2aa1d7019c0308c571c5e090c86d4e478a62030c0338065085616ec6e58e2f0a76391a867d0dd219e1db42c190dea19f437406184b7096643ac21590cea1d7160c3f450dd8e9a12cc25b84971d4243743f44f5d8c261dfe7ae873a858f0a3c16347758eea1dfa874ce9b0881439e2728426a1cb1db43aa83810ebd438e09a82f28f631d343c682f90f611e3e3cc81df0f1d4386031806102e6058c5f350df8ede167c3b550dd8f9e1f743ed90d10fad436e3cb83810f25435e26d84269857009400b837500c2435c615885310fe1e741b4823d0486308a615c06121b614ec1c08797047a090c61550dba1b21e5c3ca879b085a0da475c83c10d7e1b9a86cc06700c208f41218c24a1af019c0308793105608f41218c2b0a76309286ac82d21a7167c4144fa18bf23e8475c50d1885a3ae428986e10df1433e0308025002e1f3c3ed87d7219e43441c087e90b0e1e343f1837504860da461e50d18fae1f3c0338025002e1f8c1ba83691c29433e3e7806700ca018401280171b7a30541cf83751b69429606190a4a19b13341ec50cb84de021a864c6250d6e0e941c2800700e1431e2c885930abd185630a8224a18b11ec0bf8152a18707a41124faf9f5e1b3a860c04b010942fe2a79084a17b0d441ec4edd83760cdc76e50bb9d7a08aa363c3cd0b621bdc36350b9866a095c15750b7897e065285ac05b038e18ea859c1c501e6057c0a24969886e0d7e1af85f0917707140a647b98f7222ec448811312d122ee087811511f51ee645d8935022229a23bfc73f0eb604543a447758f721dd4089877e8f73044408787b8a16301941168029019542be27884c09fc7026404b8fe2a15b12dc3034ed59daa01ca855c6d50dc211aa854c099012e17942cd50a78222425a643d0a719160f7464350a787be0f846a050a58b9e10aa851c5870461))) (q (q (ReplayFast.packedGroup 6 0x47260a380090e0138a61fe8e28a38f0d741ec51c5818a141a8e1c4650ead27261ce8c4a938b271482a89c8a3830c7c542499b933626728dfc1050be146f6062832ca37738e46ad8e44a3730a1c2cd4b61823e00ca5adc2d705b200ca518c1d3031128ae23e84730be128a65188a2b09de28a243dcbed08ca313a438cb5b16c1219e43d887109de219a8dbc43109f23ae28dac1810365444609282f295130c7c5444b6196ba13e45b050aba156241c27c89028943444425051b3921e46c6277890493bf13d427889dea35f0cec19b8de0895b017c2564c299852096c12b8245181d44a65968992938303f407f85f09333266489489c08cef07b433b51ad89e246425f1cd4117c60e9469e51ab89223ffc24551a9818a0cba8d3c5e90c0d466e13b8f5904e53a4e8cd82ec9b1f3a4c6c751a587f63fb28d1c5f70bc2183a366c6c30d99468625c8606a1df17fc2f8852121dd467e018821a8bc33c8423544c38bc2130a331c6d30cc5467636b88f6a337083c10a8032a33303842e28f10a32f0dac1b48b28a32b0dac1b48b22a30712bc3044f238bee10c427c8f230c252dee27884f516f545762fb8a46a14709c48518278a15713c427a8900965b460c17b82f5112912ae21690aa894312ac59684a111c912a62548b39093a23aa47bc6fb0e6e4572254c49b0952240a255c49f095623da74bc4a520863a5a8c9c6050c1617f425d519186ca103c2528ead110145762fb84f522b942461b28e9682e310bc848416b82d605c28c7c413082a29628c6c2d5025e0bba8c5c0e5059546268338182a30f14342888e0ca30b382c2878e1085bb0b6c16e8032a307230417c899ca303233417b8a9c9e0b016c782510989f244228a2c431228945fe2598e758b0e39d2890c42f224145f623486e50ddd45ee7108e2f073e315a8bccaf309de2b828a1c4f1228545de02680e5015945d61dc83b3074e38525bec4f916f9426e2f683168e0b426c3825173835e0a6a8aec60f22ba144a8b8c4a506d211028b7c5fd0be145b62328c78a2d71c3435c51698f52319a8b3c4f50c1d0cfe160833ea2471bfc37486dd0bee10b427a9122a2cb12cc2fe860889a7134c2f851638226223a8b0ce990689457e10489fca2bb101c8adc5ab0bad45662f4860486bf0d741af51578b1218128aac04f015d111e38287070d161b7417485e1088d454e07380aea2a3160c896514f856e176a8a6c36b1d29452e08a9040a29317ec2b3514783ba075c488514589f2130246fc8df12b5450e27a8b76a28300bc00f8138a27f007c10e513d85660a7289dc437006544e6378873b0c1d44de34e902aa26b072c080819c9d3f394474f9058a15f129481fd03f215d44ce2fa85ad0c1d44c61598344a25f03b4167512d8bf6157a895c32f063144a617a89b0a24f17ec115856696b713c427a8b5aa223129c888512582a21252857c42f215d448e22084690732144a3e9c4390be11cae39587d2a23f10bc88f902aa24342bc88fce9f08812dfe27c8b7ea23b2f4c0c4511b822a416288cc3691d2d445e1c88566a22b016c77e497792ea167c4bb48df83b2237a889c0fb02754446252849911cd1b1e1ff86c683c703440f14f9583a63e5233bc1c10ced1a8e12186a29df3036c77c50c981b64322879c2431db141a60709068a0ff017483f501f81b6407a773c0dd1dcd196e201865a908f03ac744461b81b6186a3cec4070f3920a601f88468acb0eac2b24825904a20a285bc1c3216d082e01c820aa0030354800472d81be1cb27a1c0dd1e8543b602b90f2a1970fcc876487f839e432a42ac1cf10fd00f601e88548e4f016c393472581d21c92802c543200910ce25784329ef701147bd44cf839e133a887c05706e5443629d8614a217044c84b51098bee183a883c5871d414416016801b043912b62568001001a4052881c1ef0459440606c8614a1ff3b5c03850fd85aa0c6287dc25d0e392f4e0ab8fdd03151d9e1458f4c8c2b1d9c30a4bc783aa140a0b8c17317d2057c5e9416b82e605ac0b88bc6a1f303b428d479d874a2172395c79d0e551f4e3ce8c590e2e31723cec7d30f3943de1b583691385027601b809ca1eb191c0a54f2b82c603d40d380d11e55404e0719012a1e709ac14790f183e2086a877c523006543b61a583dd079543ae18d8330813b033c04e806ea1d304242698ec0a1bb05cc06b806ea1a7010c1d7852d06d93cae0dc83371e560512865c4d10a05420e29283d30b2940860f78230a00b17942f582651d7a08b2327c64f03293a6e02880ac9c8f03a48654e3b810a314e00f8390979f14ec112484f80c6213c1cf83a51a8122161cc8c56910310bc22047a983d21ea243fc4d1033921e60e3887788ca051a43ac3690936385a42ec85d07620edc718485d9c2a0ef470d48558352034404f485380ce01844298c3918920ebc62748538aca310c1cc8c58909f018c0308be3109b0e645f3456587461592423c28d014120b62f785e9092920ae1d383b3187120a64148e17077e386a414c3b5076e38d2412c39f07560ea471347d387520e941d58e428f5f07b439847ad847240123d5cc4f0736310a3d4c2350e611e8662983e117811e763ce83bb077a38d23cece2d077e38c23cdc6b71e163a047868009028d15961ce8c3c8ac715942f285628f3306e46304795801a0e323c7c1a9034a) (ReplayFast.packedGroup 6 0x313c42e80c503a607540e78d4b1ada03d40b08e091e560cdc6718f2d118201440d183430159010e0718e310bb61cfc07480431f2e021c0408ce30582006400d8eb701963ffc70481cf1a963cac6b640439cda010c70d860b01e71324451404382b6365c1d680431c6a05fc25c84b30302352c28286051a3e07542f482e71c120bc407983691499038e2ed873f0fa20fac07480cb06aa074c0e78d0d1ad2132426d8bf51ef60adc07144c98c1612dc2644bf59ac6311c1d78bf51bf1311e6238e02a47b0ebc7164d699146182a686c0e91cda0204023804b0c0a17a41788f971a1a358e6b483af1ac534360d98d0d17ea0ebc623cd471e5633725facccf1e5634f2451c4b9096613fa1f5c72b114631241d78c3901be114428a83eb188e0fcc264850309fe2f1c0e981cf08b630bc5f28f6d17e9228e2eb85b910ba0ef406b84510a2a22846de82470992140c0da81d31db2351a264c4db06dd0fae1f584c921792286118889d803a00c41ba489b9142226c44e88a30bea10b43078f211d71218e62b83ab1c5d214e28b860a8e7f181442984e110a6182c28c85e5004a218c1ec859b10a647a400b85db20f617ec06480670042005c25a84b9247a138c09a8beb0e7e43943c7486389ae214e0338025002e1f7422286050bf617f493a91f70c260dcc429885d10c61194427486390c620d4207886106ce15b47115275888a17f426d8858a117024c04b908aa4e71364013801909ba04d234ec69d098d49c682490a0a4df17a42f6855ea4db026404b903d1fca166284cc5690756217267dd09919f5340e0638c5189b212d425785008fcf14e4628478f8f1e340a3e8c5690c0a17ec3f387ed0ada1f42828d0510c093fd60608ff4a4d731942968c6ea4d3135c2824ff781823fda933c099012e166a932c29b0599412604b80952091498e109911081cb0a6c07280aea4c339f475780530509497e2b38f9b0b29497656d859f15bd496e5c285a7144d496657692578b3e2bc2501c5a3140549562d389f28cd30a4433452538a1e06f40f252518b3e293245cc5a511713f2602b8fc906e9493e2cf88fca49b09bc1a2524b846209c28d9c0db23dd42ae85591b312293b2e0708ecaa493147c2cb428585060a1410d5247856a0a72922c22b03f20bb2921c4751f35364660383a91b213f0e00e8fc2a4830b5c17651d5839e475291fc435238d3d2e912824b1e95178621685f71e3e13d424c85e0a47b135c271819c81c70114071523b9d2a3a762168e9c89a7134c18d4c938352069464952398a72485291bc289060e0a1a886c403221936a60dd80df0c79360e6c1825704a209146ba4d839b0608dc1248da89b07360c11e8d80a46b16243054f09834a06a464c4d039a0631c267eccfd18cd34060d38d009a07069c6814cfd834e33f2102cc6f18ce31c420181e906920e6c7844203840a29341018a02840b081c10289f2a44b00e4912523384b201d2918c03900e148be0b1817302ee2fa2916c23f21910dfe02f837f0e0148ae01681329a570ea41d58d2aa45312f40ce522783fa0a1a7a5cf4b05514896125806ea447197c0f24a0f8b46167c5075221818a10a290fc10502b1486e00d921a8e7f2fac39f4c95811e023464a521d9e32430a765cecb20d1486e01783729eeb06e47ba81449d9b023c1458ecc9b0b03ac0434d0d9a1a36124b3c9670aea25fa686cd0d1116331a8c2d187230948660fb822a80ff03e403f815091170b9c0b681a911153f560ab8155018a3f5290bc357072d48568148387242700340098730a423168c2d8520f9f2e09c2906c0f902a9482e0e88156a41304ac179437780ae0ddc10f441b87e6106a8acd15905d9481e5ad803302360bba4bbc5ef0bd2123a4acc92512b240f44bb49999332294c17a8aa49dd703847754f6180b23d82859caa9155a2aac74f8aae8c7f153c731411784be1c72079d0b301e6190c31f8116a3ff03ac0308354a3f30fec1a683849f7b040442a462b838e3ef201ec03d0c561c9a432c0eb0a2e109a35ec6d70d791ef606c80728f2f1f7422291f723ea47cc3029207088a21643ee87bd23fe48248fc82f90f2e42942c4920b10c9482601080172411481e5f59206a3e71f748f98444a41710548705207888a48148ff92070042005c42c9209896e137409d5207a40a018c0308182a40b1f748fc8444a40713d42225201819e00dc7af51ffa3ea181a8fec40303d23c228fdc42d08d1219e1cf8e2290b31f7443384f509e221628fcc77109ea1d7a8fbc81d09ea20ba8fac5fd0fba11143ed91f389ea1fca8f8c1150891426e81b8283213547a62fe91e89c5313b4714482981a620a277ec05d1df93bde02d8ef6a03306ec80c4fe9851e3fa23cdc05b0f3542e631d868321713c2629d8f09179d47be1d8803b00e14326337862500de0014112501582c243241d28e810e3e004400190148eaf02343ab51ed856e084c13c51eb8572032a8f4c4b10c11479e10982eca3cb0b6417751e3842639f28f0c5971cb2159a4e4c825187e272462e51df8bce17a408540e381c602c28eec3370676377a8c4d1890365476e2ac85f0917f0c7c45f46138186109a2eec5dd0c251f4e2ff87d2a3b3025404b831aa39702648e551d78a0621fc8eac1d50631474e18f830ca3a3031421351cf839604040a851cd839a3b028e5c3510065)) (q (ReplayFast.packedGroup 6 0x7dc634828b18ee31d4288803107220e4c241854f0a3631ec126898c9dab11c41c84ebd86aa45b275ac1ef04be08b2686c4011a1a31e2742c00f0445380611a85450a761ae476890c29b2f391c6354d7181b601ca5a4cd71070d1c5607085cb08391c4e38a8b49176119e61d284030e323d941c5867918e613dc3898c789b0314d4637926b073a41b46b8d16b0af535b602e863d0e621b2400983d08f5f023c3d74d69836a06f40dc8c7918c2145c6b3c4770a0935960478d639df631a26aac241046a08fc63d8c65176235147cc8c749a8b08f46a24d4b8a76100c7858f19070e004c5e74d458a760cec8348e85044d338e06e81bd19c534860ea806101d63bec1aa80990fa231ec2e78fe49a1b0fec1fa8c7318ea02648ff4d0383723184242906699c7170c29b824119c6002c11286730d5216c2671c05d0c761bdc2d84cd998ea14c466c86b507ea0fdc6388c790e3631842428f9a99b300040058ed498a302441f986b4988f3d246304c3798c241d43384c1b837206dc6308c6309d23ef2389c3f5186e1c4c3608f0b0d960e1c775834907b6306c6374c378b8a0fd42d84c1ba17a13445fdc1b718c519e61a68c73069231bc008800d068e171407083f500be18f431c863b1ec61b4c35486510cf20f6c20e85090b6214c429d8c6717f631e485e887f097a318c887819518ca0c1c13f8c691cb2421c144823323312fee2e2872c8cb7095c2e280e10cb60aac29a83f517f61c4c9084bfb8b8a038432d82ab0a6a0e8c38585a70af52fd612f8f8a8cb719ec360865a8aff31ac2e2823301c20e945a48c7b0afe1ae4313906d000e01ca2bfc5350e1a15fa5a4c0e104660e948868c670b8a0fd41308c65007201cc31386290d061b4c15585a91dd51c562e2823301c2099c1368c6718ca14ec8618f190cfe3d4a1bfc1d106fe055c0a88477003631dc1d083a918ea39745d8437f811a07440318715176205fc63b83a107360e9c0db8c7518de31ec0758f991d86401c77d8c650466099c6358c690516319c06e8ee71de60dfc33d471583a201a41d4839f074a31dc6378c7508ee145c7ca8501003600bc26d83728deb08dc63244fb98fa03ac1c88e5f08b6121423d853118f210145a48c6d0c1a07242da87150dea13ec284860308552d260e880eb00c62d245a7cc7b169b1f440654b4998fa0e442428c79080a397c298854f1f32319c63285b1046e48743894b458fa217042e18c750e4631aa5a1ce750725151629d834908060e3229fc5450a7d2cee59d8c3f074a387a59dc399073e3152598c05302692c9e45889f58b5223ca455c5a51155078e0d3803f0a1e078a495ca9f063e2a3223ccaa1063e2a3a238c47908e217c2241c47f09063af2456c8ad045d1c5e38b88d49253035c78a48ada04209e2452c4890be1222644488a51256044c49448a5821e04444fa4889915a222408a88a4960f156c1ca43e1960e34841f08c74960f0f941ee8c72960b036c7d7841a960705840a5496584a2272a4afc1b908c2052a48fc3f50a220e8420e48bf880a1c02450c24300e9227e02a813a88370f7420d489b8096020a44bc4051d05221e843829a90bb0d441ba485390a6360412d8bfc90a7093c1288c1a8e7f0c6c0e683168e2f22fc46040f387d603ca351c5ed0b1e43aa021c0430c0913062178eb50981132618f8a8a87d70fac0ef81d9123d0fae4dd81d7124903ce44f889703ba221a028c1070335010e02188530bfa39e428284db23a1010e30585150086175c2dc85ab09da34cc28284ff03aa136c26c849707d601442fa860f0e6e1b5c2648b2f167203cc74a44c98bea183c39b86d709920d045838b031612453458244c98bea183c39b81dd099101465988051164e0dac5a444c9899213744b244c98d46132426e895c899310b426446a389ba257a264c6d708820dac55343eb965616945a640f3a32a2d0a028cb4516762d3c5988045885a467422040438bb6182c022804301d2012c07980808087182c02284510bae16e4028804309920fac1d183ab0d46073c5fb80451142305429c824502c63f3a351cd330d46182a264c7170bae16e4028804309920eac1d18be689931c5c2eb85b900a2010c26483a517d91c5e30581d308ee1a8a1f5c73f0bae176c2dc80510086182c02283eb09920e9438b8c3706aa0b148d447178e7e175c2ed85b900a2010c305804507d613241d281b901be0fd430285fd02c60cdc38b81cf17f6023478247179d32141425c88c089933164305804507d61cfc30285fd09920314351c5150a0913260b980d701960d540e981cf1c1e35546b884c9066e03d47968f750346142481284db09fd01162eb85b900a2010c022856501c6388c1cf8c5881c70e941cc8c42808b176c2eb85b900a2010c305873f01d2181402290a90102020c0658355114605fc15b81cf09b602c407140458bb603a400c804501960d540e981cf01c7038c26483991a8a380466c8f2b1acd13266b88e0f1aaa3cac67840e3873a0e8c6fd8d411aca3cac6694051a0ca0e5424186088087175c2dc80e31c62010c3958c4f10ba036c028815b097212dc25988a10a0a370c0e981cf1a961a8c6b6405181c61cfc2eb85db00861cac627885d07d638c438b85b90b5613b402880cb0586314445086051b8617f40b9824311350fae00c802b1a060dd2028c0e30086) (ReplayFast.packedGroup 6 0x3e1a7a0c40504ce098c63d8c6b0b86037419d90b5160f1a0c15746b383aa31e420281cd18c602340da8bb101ae470c3598c7096072ec43538e8318f6100c2a78c70910f03142a488871fe51a9e5d8825b0d4e31f45d880d7036a225c63280391ebe01bc6318621039e190463c8b0308b611945838c709e07073c63c425997620964636833901ae225c63280391e960a2c6348e571ca631c42988591204631ca353cbb101ae3da463181cf04b631b463c860d01ae06d478186a71e813e1e0f78c649ed32ec444b8c650072094c7af4ebd8b860aba44bc13f18da43ec635833d03060ce446046b3811a1d5c05f845b0076186e7e88c6e8287075444b8c78802b07dc634808f03de3194630846518f2075422d81e70a6201a413f8c7d0806050c30d8c73002a31d40768c6b04963a0a30dc1f703f207548e284d121d5050e0148f68802b0d3402f80391eca186c3598143002909fe0fb8c6903de319401480231f0e156c13f8ebd18e13e1e0fb8c6903de319422d80310052008c1cb8c7108ca118463c8c7706aa07547648faf01dd36a61aa8c789b0307440ac4b49849e3192388c0db02e6494a35bc5490b751a562e085c518f60994635453398de0d246c0452984c6099c635865b18f5119e7c48c6a88c7058c0dc805f1f0e31d41fa80df2392319c07b823304a2092463d8c6b200e03a40418c6f003a0d241cc822d0a620e1c35b86bb1d02400c6d440f782c60fd406f833701ee118c32486950605118e0dc805f028a002431c40f781be0fd40b181b91d02197c0a581451dd20784232846708c603c400880f720e6068c63c8855035631cc32a82ad0e2231ec29985290b8e0e8c5a451c983d208dc111866f1e323a048dfcf0d200700240a24f8782c606e47c38c6703d208dc11190030cde318c740814b08b6119463c81cf1f5d3e1e18e8f8718de3b0c131826718d60cf463d8233066e058c54f8a930aea3d0c18186930d013e1e0758337063a3e1a584c337063a31ec128839d0a5a272c584826306793e1e7c38c6b067a09244ce8a9304ce0e7463d519da33a397a2bec3b30af9467600f80829f9b3f340a5516b86f231ca86cc393069e31ba80fc1c500b61c347868f131e32003c114470d8012002c86c457b885631d213fc08f0ab631c402f854918f6033406280c104fe2ec40758f7f18ea31ac1fa85cb0516093478882ab037a1a1463c86d31ec6247c63b427f8ab631c42a48c7b019a00e41d5825300e6188433a857b04fe31aa2bdc0ed18ea15ec1fa83f918e2156c63e457b81da31d406680390a62023c2bd8c71203e116c3864f8b82b2040c8df470d80b23a0c7c587008af703b463a80cd00720164047854f18f60ef474187011ae231840de916b0a62080431086271dca1c348ca8c670ab6153c63e8c7b04a60ef42e0857b1fa249aa8cac1eb04720892764c0e9176203b463a80cd1e5e319c764919504613b2606680e917623cbc6338ec918e246668cc82309d9303a45d881610372023c02c80ed18ea03341d28ec9246146660188392a32b0fcc1fa83f718e631c463c8483242d3cbe0dc90f286530a2c7a583291e5d45b61d58c7aa2d7121463c4e6987ee39a28b4c1d5229b49a42835135a1e6319a886c45b21ea089c29b8c7b210f3e648058c64a0db003c11246f5846603ac7ec86f4a0d71b3c3658645239140962a783929eff01847bf419b860e068c0cd4fff8a1e2ce27f2c1bb0e013dde1d5825b070e3ddc03a4fcf811e3c327d7c5170a092fd677f8c728e27215463146c587220e5400f8e7501050ab602f83f30122037c362839907423ebc6378c7718f2012c8038c6b1ec63c3438086351e16196433d86c30e263cb420a833b055e0ab411e82490512319c5fa8c649ec706d40dc81b718c2318c0bf84770202054a362c0df069a017c1f980911f9e31ac7b186c51e1a06ec0de81b9036e31b463c8c611fca318a79ecc7702fe3cf27f2c3f307a212f489a84e3178d3f3e7e78c79200e41dc63780e904de037c1a683f31fca0e1c3598f0b0d861b3c8658419083612f428485bd059e2f1c1a04fe5880e0f2480383f120ee03a413785311cd6020c4e18c65003a08dc1168c669f9f401c83b80df07e6143c20c86cf1e1647e4232845d18c231dc0bf8e469ec70fcc1a68f0b070e14c406f805f01223d8c63c81bd0e021b2c3968fbd8b7a17147ddc5bb18f93d8e78591f908b63d8c0dc8f8b836e31848338c629ec70fcc1a68f0b070e14c48fc845b01be017c04887010c6a196433d86c31ec631947468e6b1e5a0314284833b1d6a140463384bd047a0f2c20982ae9ec7017c04883f301be1c0433d834d1e160e1c298833b04923b2c1578f6318f91c4e1f980910cf63a346328fbd18e23e2c38985092182021c63780c50732432c8fc84bd1f753ef683285310a9e45a27c5ce8d18ca0fcc04886cb0cf61c4c8608c6f20ee0e6420c47138466099c3898f8a9f5f024406f83f500be06f4380850f037a02441cc8c6f074631ec8038c6b0096037c1fa86590cf63cb40428e8d0466099c3898c651f17319c63e81e906761cc41578f738a623d8e2de85ba9e5b056c795c33b03c93c56630817f18ed3c16635824b01c215fc2e2908705563bae1458c688cf319e420e4ed588ca3dca4c6c1ef18ca41ac0fdc03103f607e476a81f7040203ac0748c6b052a)))) (q (q (ReplayFast.packedGroup 6 0x15ec2b0808d0012318c0e58c610afa05a22dac5b503a631822dac1cf18c6075463680d918ce3cd42bec6470af915ee200857b18e115f606c8c670286421c5d8456182862ec47cc8c6501b2319c02e81b50c763b44113c0d92016319a0b4c1b50289050e0a18c6d03a207341138c6118c605a47408ee882d305a463d814318da075463c81cd01ae1584638857b18c6023406c8c6700ba06d431c457b880a0ff463e84fb18e515860a18c6d039a318c04680d703aa31e40e88c61044e0f9e20091c2828705a463d81b5018a0f9c63081cb03a6318c63c808d01ae05cc0a18c6b0baa0cdc2b0865903ca1424215456181b2319c02e81b521021c046398405080231f463884fb86ae3fba0a1c17307ce318406b81cb18c602340e98c7902d231ec06c8c67036a031411f833902860794284842b01b2319c02e81b50b7a173c7a18c7d117e19ea0a1c17307ce318406b81cb18c602340e98c7901b2319c02e81b50cb2197c38090c9080214c40a18c7087cf03647a38c6682d3035c0b441f78ba610aa0b4c1f701b2319c12381b502d231c429c83ab242905a60b98168844f07447814169844e31cc04880d918ce091c0b48c7903ee06d41f38f4500de31bc0028e630a621cc21f3c09101b2319c31086230c8241fc63681d1039a31847748c62844f0d5c06c8c67048e15a41bc8e770a62089c637803b076e01cc3108ee51de631a428f85910ac1089e1f391d109be0dba0fbc0d918ce091c06280b7044e31f40b48c7908020ff46388c7303ee0edc1bc8c6f07ce16e421441f7816e05a463c840118e207dc31083fd18e60d5c03a80731e8200d401d8c6f1f360f9c1b891d082d3036463381b502d1089e05b80d918ce06d42028b0318f2074c61b41f79dca036463381f70a62089a0fbc0b701b2319c0da814318f205a60e98ed918c1050e1fe916a81b303640b481b503ee2ec4133826302c631ec6358c61067603740e881cb03a631b419e8c6318f202340a18c7507ee172c85c85db102d050e06c816903ee2ec40b18c6104c631ac1338c7b04be056c5a480c51f0a020400f814318fa170c29984fb18e1050e0b481f71762097c13380d902b63e14637817718ee058c63081d118da31940a18b0918e107de0b980d88287156c23d839481b305a40da81f718d609941318c7b1762050c7b4805901b231b463c86250c46197c06b833703ca1a9c388850918c231d40e58c63011a09fc2e98c7d080a3c3213fc0c5085507de06e81f6828715f43208169036a07440e6887718c241cc6388143028e31f413f862e83ef0cec2be864102d206d40fb867f0d02188c32f80d91762099c12f8c7b18ca07942da857b18e116d6284829f036a031443b8c6d067a1a8463c850f0b6a3e0c63a46a183a6073c63090731f6d16d602f84010a1a42e463b875308c605fc630457b8a1205a41338c7b0afa1b048cc85310ab615ec63e814318c207440e98c6d18f2183420285b483ef0a7c0b48b491cb207dc63886a118ca09e42a78e531eb631a2350c1ef04c218bc63d8ebd18f907de72c8bb101b2188c02c857d0c8205a40da887718da07dc130902118f614c47b48c7908023c340068f7683ef2ec42be86a1036a07dc6324e598afa19040b48b4904ce097c63d8c651d7a31f44ed8c691cae31c402f887718da1644639809107f63f9243bc1b503a207340ea8c6120e621dc63c457d82d206d431086590cf603645d8826318d60cec06e81e50a1215f24edc28b1dcd15f65a4816904ce31ec1318c6b06760374157857b818a16f42e5857a84bb31bc935857c81b305a412e8c7b04ca09846358c6501b2489212ec1691692276c635825d18ca00e486e49db82d2036480e9233244a31bc1df83ab18ca31dc63890210ab63f4463e847b0286318219acc6f04fb398c63841f781b20cd47a5832305120a2c63483071cb105a60b48f81176105a60b981f702d2035c02c81d318f2072c63181d118da2d240da80c500de188431386230cea1a0c115921903ce07bc6348c650ece3f3c13e8c6b080a0fdc14482cb18fa174c63a445f866e0c0a0fbc0390e3a31920b4cf8118c22d240da8bb102e6035c0fb8c7708be05a4740862500ea01bc1df83a9007231ec63890bf18c9221e0b38bb083ef2ec45a480d702c2276c63e822b03de07dc6328c69007201bc31086270c821a0c7af8c6d0d4e1d9c4434f5f836a073413f9073028d276e5d8816101ae06d458189db0002000c77b49db82c22d2406b81b51ebe01bc00489da9ebf05cc02c8b49036a035c776445f97622d2463b8f4108be118463c8c71039e3da46318c7b01ae42fc7af803918c9314e0628c5301053e060628f809b2f365c63d4b49846608ac00e80c501062d227c3c25718d52d265d8822b03de2d227b4c1d303aa1a9c630488798f6221c6354f4182ea31da781c16718c12c0e201840507fe31c4470cc79248631ca2d7c4650715050e11985af039a07546318c79028602340b08f41176116be11981b518da16bc133826318f631ac0b183390b860374157867f0cf619143508ee9064a318c3068f028b5f31b41198bb10b5e000400480b502c201bc359c6210c823eda2d7cbb102ce2ec46368233027e06d406b86a718f609941308c6b03060cf46328339244a3a0c581862111c21a842d74143839a07546318c79011a3d045d886b30286) (q (ReplayFast.packedGroup 6 0x2fd40a58c7118de0e6c06e829f1f323194075806101b209241108efb04ce31a414a828b1309088663883fb0122017c633820518fa348463681bb044240220a5c0d90296007c12e8c7b06b203ac72e823b064a061a1acc01f0e4a31ac06e835718e602441a78c6f005e036463a83f107c20fcc1ac8c770a220eb420c881b0d961c040dc8fb318c10d6606e90651ec6151c2a78c7d18ce171402e8701067608f439a425d82960d5c6398091069e31bc1a3802b01b2097463a83f107c20fcc1d788e306b23d8c7bf881b18ea037c0308c6b0b96095c85c89c318da01f41aa435998ea0ebc06f856918ee144420c86cf0d5e434c6328e6d18d6172c2ed8b2884bb0364075823b04ba3184192c4850d8909760a580d9047603ac00f8081027e061a11dc4750a2e219426d850082970e4c1c8845b08ea121463b8c610296319c2ad854f18fa31ec11d825d18e908ee1fc823a84bb31ec3e880d901d63dc211dc1b900b6037c28885c1077241ac20e414b87221214630847f08b60e4c29880d9029631d411d80df04ba31ec73f8757203e318c6368313066109760b4825c86473dfc635425d872614c41c8845b090a31840dc8fcc8477052c63a8391090a31840dc845b072614c41fc8c7d1fde31ec7e68169847609046328e6d18d5052e1c8848500c20364075814318fa3fbc5a7414398c206e437a910c81b306d40a18c7501be052c06c8c7903a607540e78c6118da318c839808d02d23bdc204825c82d3036463c81d318c20c8c5d8816918e203140ad8165010231dc00f8fc481b30c8c5d8814b028631d406f816918e2036463381b5018a0fdc1ac815b1eb20204632801f00960e4c6378531075e0c943d48d9686b3050c63a850f07ee037c06c8c6700ba06d41ac8c6103a2072c6368c63011a18e432f833703c90d660a18c7507ee0c8c5d880df02d231c422f81cd18da0d64298839506f2116c63980912229117e631808d20e6050c63a83f701be06d477b43238296050c63a80df02d231c406c8c6707760ec41de8c7718de31ec7318fd11f8e14c422d847b18f231842bd8173203e1d5c63681cd18c5052e0a18c7502960fcc63983f718f205a46388323248631da191c14318ea052c1fb8c7903aa31b40e98c61039e41cc06f851102ca097619b8f748297050c63a80df04ba0c8c5d8814b18da0744630816303aa31e428781cd20e6318c06c8c671dd23dd4324833b1da231ac7368c6503d208dc112414b828631d406f825d06462ec4192816918e20364633805d036a031431c865f06b231840e98c790a1e0cdc0f2815b041a11ec0a5839086b30364633814318ea037c19281b502d231c480f8ef108b608cc6294325828631d406f816918e203646338091011a31cc6318357039607346308c6d203e116c1c84323828631d406f8323011a00040048c63039607346308c6d02c243fc7db4323828631d406f816918e20364633805d036a05cc786862323de01c46378035069e3d9c272837284bb14c412e8bb102d231c406c8c67018a0e4c1ca8379003e116c63980810122056c0a78efd18c10976298816918e2036463381b507260de41a78c7318de024401d82431ec105a606c8c67028631d406f825d17620e941fa82df0a7605a463e42df848618520b4c14318ea05a463080df0396318c04681b501b2319c02e81d318f209745d883a51ee639a212ec0d918ce01740a18c7502d2318406f83f50396318c04681b51e1a3c2c062825d02fe02040258fd518de116c1cc8fde84bb050c63a816918c2074c63c850f18ee146c10683a108ba23ac0a78b38841b05dc63b4169828631d41fa80d918ce01740da80df02d2119463c81cf18c641cc0468f0d1dee3c640ad81611762036463380c51eb2021c6328233201105a60a18c7501be0fd40b48c6d039a318c0b1875682d3050c63a83f501be40545d8816918ee036463380c5203e14e463d8e6b08c631920b4c14318ea0e841fa80df0a22083432586d30832168448f414381b2319c0b48c7b048a050a106c16512bd052e00f80808287052c2b08c6b02862ec406c8c671cda4024632414b836a19bc74086930d4a083463081630b6a3ba463c8c63028a052c0e680f108b611946368c71066e0c8c1ca8391064a0bf4183803106b2183417082df0aa231f2106c16918f6050c5d880d918ce03140e88c6d041a31dc12e85310a72191c638801f072a053c040420d81b2319c0e88c6d0396318c0a18bb10ac231ac7368c6503d219bc352866b0cca05a463d81b5018a05fc7c28081066e19b4935801d006a0c8c63492370419097633786930ce6050c5d8825d1f0a056c22f425d82862ec42b08c6b1cda1c3c0b4825d18f51586062857d0ac1191e29885390c8d15f62de857c8c8f397c638457d81b2319c0a18bb102d231ec12086470afa0a7c139464781ba036463381b5018a3d640ad833b055e19fc34086451e32197c0f285b518f2143463b817f18c23a140a245b583aa1a84636457d81b2319c0b48c7b0482050c5d881b5018a3b0c04380831fb231bc935815b003e31940f489cb073a0ecc6388c77072205fc72f845b18c214c487a822482d315f463580dd02d115f606285d50ac310ac113c4e1244105a60a18bb11f32319406c8c6702d2058c63081d10396074c1138c6d18c631e478c808d0af641fa0b4c5b518f2) (ReplayFast.packedGroup 6 0x319c0808c6301e214fc8a68c788bff154463e854318ce14ec2ff455181b207046368101020a040c2a886a30be115462a885bb0b7a03640808103038231b43508c730846009c01080cb019a318c0788331065e0c1c1998e9918d60abc33e864d216e31e424391688aa303640808103020a070463686a118e614c42a885ff18e11a862c890ea8bff108c013802101b2032c06681c118da150c633810118c603c41fd853f18f206dc1bfc05d011a18ec90a8ed106fd14fe02e808d038618e43288331060e42da211c0270a86319c0828103005e1a0463d84231cfe31c2211c02701b2150c633853f18fa35546358f7f084514fe0818105004e150c633868118f614fc2dd85d1047a31aa211c2431761070635086a50202318c0e0854318ce02340828103004e036421185310aa214fc6388c7b0d021c4463485ff0b2231e46398401097e35b2388c1ed06123bcc3358f0705011a0606c8241048e31ac33bcf7f176117fe2c785f10bfe49a439a4423804e008406c80cb0d421a940808c630a86319c0828103005e108c33b872518e519de01786a10d021c4463886a50202318c04681c10a86319c02e8103020a009c01080d90196108c31e86c9069a017406c83d1097a1cd42f8858f0ced1cd624385068d031a84352810118c602340e0854318ce01740178103020a009c01080d90196108c31e86c90d0219440788c790e6a31cc25f90b7061231a42c785f107a20d346388489072d1cd6631872580ba164433bc67718d1108e2118c7908020ff46388c73072e1634452442381b21c4463883f518ea108c1fd8c72884716ec211858d0be2121c2824711890a0e5a340c6a10d4a040463181c10a86319c02e808d020a040c01786390e4a31e434083f507e631c463984850aa2485a340c02f02060414350810118c60704046854318ce01743528639004e008406c80cb0d0219bc63a8f7d01d631ac5d88339047e0abc2de871118e20fec63985bb0a623bcc3324725880231c4388c55107251a96010802701b23daa350c021004e03647b58c7d0202318c0e0854318ce017404686a10d4a18ec7868ed11e161c4422d872518e214ec1c6801304511c9601783928e23150c633805d0202318c04681c10d4a18ec768802f072e31c429d8ef1201635541218c6518d61c3e7368bb08d4b040c080840508060ffc63c8c7118e63a4490b46a198fa150c633805d020200bc06c86a10bfe055c38784030d491c3e2988c7d18c60704046863b0c721bdc328865f0b6e183463c815b038203c406c85070a0a12f42848195063e0792350c1050206147c2f84619820604040178405080631e46388e910721157620182330a522ec42bf83a504ca186429a8c7a8a870414081802d0462150c63885558aaa15742f8456398fa100c02f837b046602342b1826718d631ec0db833b01ba18ec3418ebc8a870414081802d04621a9c63e822b0042009c06c80cb0a862ec429480eb18e9150e013802101b2032c0668105020600b411886a718fa100c02f822b046614c40808c63011a150c0db86191dda0eac01c8c7b04c231922a1c6a718fa100c298808d01b2056c0ab85ff0be2150c63d83ab0c32070c63c84771e81051e0b380d910f2051c63c845b08c2141463b851701de0afc35046f584c603ac03e8c6b18ea058c2e583a311dd1b2e0b181448d8b31d407680eb18d62ec40b083ab24651b06016862e8d5f008401380eb01951a9e2a991da8d4b0e4463846658b2231a2161c3f908060ffc63a8c7118e602643914011807208cc06f80d904ca31ec3e883bd00e63dc4310862505860afc35886410cbe05cc3528c610d42004433285ba8d4b05cc06f80d9235231b40dd83370e223be40f28c7918ee14246b346a19f6e19b68d48c6c8ccb14c42ad871918e1191e06f91ef18de0d4c03883a5077a0eec6388c7b18ee40142a78471072d16d611f87bc8afb31dc288840708ba31ac27681bd0a360fdc06f857d06ae0de47f785310ab631ec63383b9104e1ea22bec40718e615f4633855b07260d3c63783f120ee0eb4591457d81220fdc06f805d0f52420429886cb07260d3c6379077075a106222ec0d91efe00643e8872518f50e9e3e88c7a840b319c0f48c71179e19bc3398f191da23a0435d83a7040a31e422e84651e2908166338c7103d22f3c3378e811e32100c0ad805d044231d406f820518ee05fc7b191bf18c1081606f8c6718e207a45e786730da6081448f85c50b8231ac8038c7a874f100c29d815b00ba15141c6838b18de0034008804b074e31e41108c7501be0e8431d8f6318ed0e9e0ad81bd10f23c3463080cd01ba05fc0418c6b18ee09bc1d38c7a8af703b413780d91ff5158e13782630ac511fe06c853108fe319c2b0c265216111fe298853b1f75118e06c826f1fee3dfa1f0c3e108bf092463243e1a10a08f4633432581320a5606c80ca8443052c63880eb044231dc7b1851708560a547cc85d518ca31ac12485d518d603742e78c7d08063e6463285bd01d6017c03080d91df631a4047828b1e210a56075825d80c203645a7422181d6018406c8b4f01d6018406c822118d609bc7fc42219f323194075814b18e203741108ec30466099c633833b04ba31f469085cf18da10ac0dd90090a12488c337425d83d2018406c8bcf1e3219fc11dc9db1ac50886075806101b2))) (q (q (ReplayFast.packedGroup 6 0x2dc05e90f2817f02f42828bc708b612f4327871e800b03640138021005e0014638810b18c602fc20083fb07ea31e46398c7509a20f64210887e817f02fc63e837f0d4a041c0808c6101e206e478940bf84c631e435281070216318c0028c7102023184010802701b202fc6358f9118ea405433b40bf800a31c405f8c670a761a94083810118c235540dc818c820f1a940808c6103720404630845b01e2041c63e837f028d041e05f8c6704c631e40858c63000a31c40808c6100b603c4010853b020e3c3477b8ef11e163c640ad8d55045231ac00981e91f220e1c6328c75074a3a3c5d8410784c631e40858c630042009c06c809118e613448e280ca817f042c6318109020e00b42a580bf069a1a940028c71020231842479015176102fe1a6810118c202fc0a08c7d091e221a0a0c10118c202fc0a086a500b603c41bf8148817f0d340858c630212041c01680bf1762123c2a5cc7d0d4e08c2247c00518e200b4294822a817f0014638810118c2116c1a686a5005a123c0dc80be891f001463883a504c631e40858c63005e0364048800118e601c426883d90c5214041ed86d30a12106205fc05b0c7a02fc35d8007046214c438c434d84c631e4352810b18c60014638810118c2016c0178021004e00b406c8c75019606e40758bb102c2123c22d846118ee145c28084bd09a231cc048834d0c6a02fc361803b00720f2c6378c6507b6443a247c26318f2042c631800518e2040463080f10c6e12b4048839f18e631bc2688e5a84c71a940028c7101e20404630862b0c961aec1318c67038e11940168f13001a0e34298823087a314c43ca4263800a31c41318c7d0a76040463081c708ca03c4352870d1e25098e131837f811e024463482c38b2231ca131c6a5020231840e3800518e211940788f12832b14ec6aa818da052484c1c6410b831a042c633810118c206fc01380d90d4a3dfc8798bb0831b31ac0858c67000a31c40808c61031a31b41318d0d0329098e635818d18da03740808c61037e02340028c7101e23c4c22d846522d231e20c6c0dd031a31f40858c67020231840df808d000a31c402d8021004e036413186351eda0b0c361845b08ca31a463c80cb0b2231cc1a683d1097a4712131c00518e204046308021004e03641fa80cb18ea03ac0cac71b17610636352800518e2100c0808c61037e023402d863d0d7618ec768810b18ce14ec0788ef71de208a46aa801303d231ac1c38c6500da1c3a085c10b005a08c2085c02d021608aa0a3c1631ded042e1318c6b031a1a940808c61037e02340028c7100b6051c63e810b0ac6100c1308bb10e02319431081672449051e0ca8c750d4a040463081bf000a31c40788021004e03642a48c7b01961b140758621176219040a341958466098c63581950d4a14c40808c61037e02340028c7100b60fd42ae863b0c7a31f434186bb0a9231ec1d185cb0b5e0abc63c83331d6d098e352810118c206fc046800518e200b41bf8c75045643ec2ae826318ca31f40088bb086ff008401380d91ef90656016819518f60dfc06e848e86ff065463d802d06fe123e635826504550dfe0808c610a6231b40ca8c7b0a9231f402d800518e2100c0df808d0c7603c4789845b08c231dc2328c790dee00b41618c6906fe0c1c14382890b6e00146388403020231840df808d00b6036418f8ef50b8a141428b8c7486ff0404630808d00b64062161c10118c2023402d8309203106560c6800518e204046308021004e03642b4810b032a0fd40658c7501da03ac6358bb102c209620cac1010d4a31840df808d00b603c40a4c6391d021b2a085d1df24de157c2f5810a800b03640028c7502921abc5d84149832a31ac01783910872116c1c9810118c203c40a4847518f2071c0a68e8102ce0374298810118c248b463385550ab6041c63e8c63080a1d5a0a4c19518d6037401783930a620e4421c8e77020231dc247907502923a04312922d18ce153c63d83bf246506560028c75004e03643914005805e0e4c29883910202318406f837f18f211d463b854317620b0c0a49075077631ac3248e81032a3b443128c6700e20014114454382ca052a161c02f07220dfc63c847518ee04040a486491d0241d476883bb0c4a0b0c29f8c6686ff037c01783930a620e4421c845b0202318407881c707ee3c4c046870d18c6319c0838554858703748f7923318de18fc63d419581b20dfc16181948a7f08fc2da8423800a088a0a4c10118c203c422d847520ea05221bfc10118c203c40178021004e036406587231efe033463a8bb102c206e40a28ef71d020234000862518c601c40838109077a39fc63d41958d8231f2082c6b51ec214c401d90d88203154463e86190202318c0db819518e200bc7ed854318ce01740808c63011a009c01080d90196033431d86f7032a31c429f8c730aa231f42118105020600bc3d78c690b2616c42f88b45091231ec0e0c54b072d06562a88c7d0846009c01080d9019603340e08c6d0a86319c02e810118c60234078853b080606dc31c863b06fe40a439886510dee31e4009838d0b6e13e47e581948a7f154463e83ff004e008406c80cb019a0704636854318ce01740808c63011a040c07885ff18e214fc748833118f20c1c0e18ee1216d14fe2a88c7d07fe009c01080d9019603340e08c6d0a86) (ReplayFast.packedGroup 6 0x45c0a18c771eae0fcc1fb88e08287045c0dc805d00b631ec2e580dd077239a42a18c78822f0244639808d18c6023c63480bb01ba3e6c1bc845b0a62407c78e8c6c80b7045c630805b0372050c63a80df02ca08cc137826704da31ac6338c6502c60cec805866f1e323b44740865f0cfe051423382af0012103431d4165828631d406f811718c206e402d837118d6059463e81e118e2151c7f78379003e0d64639808518f2420428786591e59078608b8c6102c6050c63a82ad18e6045c630800501b2078422d846518f208140468c6310aa13442718500840b078408b8c61028631d406f837118d60fd40dc805b1e1a3c2c106820511320e9c7468c67046a3192102c37118d6045c630805b0372050c63a80df07ea1c0432c81e108ca31e422d80d9040908360a18c7501be0fd408b8c6100b606e41b88c6b0e0219642328c7908b603641cc8c6f2182081679685090a09078608b8c61028631d406f83f5222a050c63a816518fa0ab41f08c7282cb0dc4635814318ea037c08b8c610372016c1fc85c5040a31c40f08c7702ca247c230906a83c331c40a18c7503c2319c6aa82c2840b050c63a83f906e231ac06f811718c206e402d81630676052c63c850f08ce198432c86830e0241a4047823d18d248646334143828615ec63541438ad2051c63e811718c203ac0b1822118f210147cc8c650372016c03080d901ba08140a1826718ce402c78c8d651e19050e2b4814718fa045c63080eb02c6020c00f8391204a050a102c0dd0ad2051c63e811718c2058c1108c79080a06e4638820508ca0074025879b18de15141a48c67071a099c298822c822f15a40fe845b022e31d47cc814718ca31f41068c7702fe11ec7238d851f0a31c4635826718de3804633420d822e31d40fe80eb041a31e42318f9918ca018406c81770a1a15ec635824908ce1984341823a88cf037479542058ad2051c63e8f9918ca03ac04080830466099c102420d844211dc1064463837a31e47b1820d0441045e0fe800501b2045c0de81bb036e31e46368c63090a121c63882ad18e6306c26883d91d820c4c4b44117822e118c63543719fee0cf606c8f7e83fb001406c8158822f0e1406f8407000a036408b8c71067607f40ad817f029631e428d83f702b20cec0ad81e50cb20a7c2448481067a1c0402e8c6704ce42ea19ec08f011a204c6348c631e3a0cf20fec0df080e001406c815308f6121463b8c790a3605dc1fb87690eca3b6a08bc2ad18e6001408b8c6f00c2012c8e583f500be037c06c833b06e20e8463b817f1d1a43040a98c65046611f42398ecd03fa31a21b8c33b07ea017c1c280df000a03641b8800d0e0219640f2815b02a10e16002850f0a223cf463c437186760ab46398005022e31bc025835107ea017c06c83711e160e1422fc45b02b10dc606f800501b219743678f0d03ca1064413815b02ee0f6c0a9837118ed045e00280d9022e05fc0a8411787320ab463983f500be037c63b851102ee0cec08b81e518ce197432c823d1a961c0463e83e1811e199208bc39906760a7c13383e10492045c63243e1868a26ca0f0c2ad18e60dec0f08f0b1f1231ac22f8c6f08ce14c41f082c288bf0184002804b239607bc22f82c288cf0fd41cc8faa83c3120c1568c7308ce19740bf8c610372056c1fa805f01be001419d8f2d1e1a0784287808d03461c4c63c44838a520fd47238085074e31ac00e86b90b8a08b437b85310b610b0e63882c31a8a319a161c65b18f60ab463980990b8a01841fa805f01be036429482c30cfe1a0c78583a702fe31840dc833b0c761e8c8b08790874f0fd4860808518de00741cc8349045a14c41c342c3867641a2083c01101b2120c2b083a680e701cc083839680e700c40398233045901ce1a78c6f00760d5c639906518ee0eec06f82c300e5120e06c8f71002305cc4e88c65007203b463a8069019a00141178e53046609940088c6900de31ec63e8ec90c520ef434a8c610da61cb4210cf9518f110760f3832918d10f3611f80dd000a0364311807502b6054483a437f869e037438a841d18f617147f78c7c869b101c11f80dd0a62314466c8c72869731bc01d83bb047e3ef4582916a866b31840e28c368587188435583f31cc631bc83b834b07990aa61ad859484c70ea41da83348287050c633425986f216520c2c5492161051e0a38c6b18f606140758bb10b9e1adc633871b18c2096400280d904c612cc0ac4263800a03640a842598b9e06140758bb10d6e319c635833b18ee098c63482591d9d098e0c280eb18ee173c5d886b718ce31ac12a85bb0a62151c63883a922020fec1614259847a037478c8ee50cfe1884154828b18ca3e645d8817900ea0ed41d48c6f1fe231c20c2c5cf021505266238bb0828f31ec2e7814181da042e21484e10855042602c8e53204231a4632808f00723bb2078cec118c502fe0de9080816f2ec405b80bd01e2040406c8f7d017d040601580990fa231cc63d83fb1fde31c2078c065226902fe5d88c6b01e2319c05f8c6d06722ec40b080b704b2225c63d8c650a923d2c7298eea817f2ec40788c6701b2040428280bf10fe31cc1fd8c710ab6041e2418230817f03648398c631f9602fa080cbb102c204fc06c8517084240b463b81850b76156c2ac854918e234ac1fd846111ce31cc91f849081e3)) (q (ReplayFast.packedGroup 6 0x564242818598f205261fe8bf4820f001406c8107017a0522083c07d18ce041c63a814b00b62ec402e823f030a037430a83a91ad231da0c2c00501b205260a4845f0309052e29d814a830b0524031818507f60c946394185820e31d402e807d18ce016c5d8823f01ba06340ca814b8a72051c63e414980ba01f4633805b0291041e02e807d18ce016c5d8823f01ba03641d283f5020e31a404b80cb00c631840dc873d00b23c347b08f190845041e0838c6d029606e46308fb5012a2fea0a9c4cb0339052e03e8c6703da023c1fa805b1762017411f80dd00b2052a083c07d18ce07b404783f500b62ec402e823f01ba0164083814b9f5a3c32083c3f500b62ec41d2805d00fa319c11f80dd000a03640e28c61044619cc77286210b6a01d4003815b02a6116c806407d80ca036477f8c7300fa31d403280d907923bec06587d1028e166203ec06501b22d3c02e829f00b62ec403e8c71020e14c42a48c7d0afe17140a5825501ba016c5d880f7006a001c01c871918ca1ae40f7868304360a24155414b8b8a0fd402d8bb1074a037431086290d621b4c33c410780fa31c402e829f210a319402d8bb1049600e407b86270d063c1463e80dd0d6e16f40a58e5318d101f62a7919880bb016c5d88c6b00ba31ec0c2807d18ce153c083407d80b62ec41218c6b030a019c06c8bf503d231ac03e81e1030a019c02e8c7b01b20f24065879f0a82151c2ce41e998d6061403380d91df5079e01d83b1160907860f38c7518d60614033807d00ba31ec02d8bb101b208cc135826518ca319c0f086211dca46546b141e180b62ec401c80df000a03646b88f4f0776056c0b381e118ed079e635805d03ce31ea0c2c05d18f606140f3c5d502150616638807d01b231d40f38c73030a31a404b8efb1ee2319c02d8bb11eca1aec31483a501be2fac450418584f6079c6398c7118ea017463d80d903d2319c1329005030a16720f4c07d00b62ec47b286b91da2090c77941e798ea036404c8f7118ce31c403e83f500b62ec41d280df05bd059602d90dd176103de1d28d7080fb14c406c807d02ca03dc638416580ba059416081e683c30784630407d80fa319c298805d18f603640f485d118fa03dc29d8c7083d3017463d816504d603640f48c7100ce3bec93241e980ba079e23f8c7a82cb01f4633853100ba31ec0b285d118fa14ec638816981b203da0b2c05d0a62162c63d41438cce189a07bc067019600ac1c9407d8a62017463d826501b242c202ec05d00ce016c5d88c7107561f3a02ec7d10529016e07b805b18f603a4635825700fa017463e814318ce15642a9805b18f603a463580eb18ea059463883a307ea14c406c816918c20e1438a86cf1e160e2c22d8f8a82d301f40758c7501d231ac066853102ca31c402d8c7b03720e8c1fa805f02d21ac4380800d070d05a62e58f5482870594638805b18f603ac63a83a307ea03a463580cd00fa14c43e8868102d2050a03ec16518e2016c63d87d100fa319c29c80f7019a03a4075868118d631d40a183f5074605a61c28799242901f603e822e82cb016c63d845d18d603dc0758c750b960594632824d03ce1b443418f4318da03741578333235105960b4805b18f6117463580f701d631d42e58eb518ce09040f386d10d0605920f3c16900b631ec22e8c6b01ee03ac63a85cb01ba07ec1c9416980b631ec02e8c7d08ba31ac07b80eb18ea172c06e87d100c20014298855b18ce09040b4867f0d0a3c64369822503ce07a46328049006607ee1a7835718de31cc1d7841a82d3017463e845d18d6016c63d855b18ce090407b80eb18ea172c0b2405d80b631ec02e85310a6e319c0b48eb518c905a602d8c7b00ba14d4638853718ce14c403e816903f608b20b4c05b18f601f402e85310a6a4674638414b85160aaa08bc0eb2339017608b8c7500b631ec02e8c7100fa3b0c637839d00fa3b0c075805b18f63f64632926b12c9045e02e8c7100b631ec32d8c6b01d2170403e8e6d11363194128853280bb016c63d805d1f0e017402d8c7b0fa203640748f7102d2319a02ec07d00ba319c4c6807d0455017602e8c79080a016c63d87d101b2338c191405d80ba06dc6818c6280bb016c63d811718d603742e1816500ba016c63d87d100c2001433f867b1e32409c11290c318e6079c6328357009200ca03ec07d18d6045e02d8c7b0fa20cf207bc05b04b901f603e8c7501b20184075805b169d01f606e823300b631ec3e88061022e319c12f8c650676081463081b902c6052c63880f7041a0884636850f00fa36a20a5c05b18f6172c06e814b03ca2c1c330414b8a1e052c63c4221822e319c1028c6102c606e419d825f18ca0374119805b18f61f4403083a301ee31b4106850f18f20d5437a903d11b908361d183f503ca198c38a4205800a03640a88385022e319c19d825f18ca016c63d85cb01ba08cc0ad817f18ee0ee41028c71123e1b3c36886910e161a0c182858104120ac2102c05b18f631dc1dc8407029631e428d83f7037a15f441388231d9631f208bc05b18f6172c119800501b2045c6308385028631c40b286850da6431463b83b90e5a3ecc63c41e188f6054a0b2c0dd1ea5050e1fa83a30a721c543678f0b1e323f4a08bc0dd0466016c63d81b9022e31c41fa83a32471045e0dc805d00b631ec2e580dd0466) (ReplayFast.packedGroup 6 0x160068c6100b60ffc1fe800480070044633800d18c2016c5d8816100d601746358001002631c4066806f00fa000c6378e631fa214c422d922d1d021c7a008c00d18c2016c5d8816100d631ac000801318e20174066801118ca07bc85f862f18f631f4581801518ee19fc1df8f6e80230034630805b176205840358c6b00ba033406c92250c42189c33a868300e231a43b3801118d901c6313868300d631ac000801318e201740668e531cae153c63e8c7b0b863af47a183330cd901ae00080bd001a318402e80cd00b62ec40768c75226a004c638805b17620fdc1fc8c7918fa156c039401580ba033419d8ebc80270034630805b07ea100c2008c75000b31f405b8c78800300040098c67000a08cc0068c6100ba033402d8bb1045608bc38e8c650496094c6358c7b01da153c63a8c71002a4052002c00d18c2016c5d88167001a31840dc8004802307ac19440058002004c6338005002231ac02e80cd00b62ec402c8eed006a00ec01c810518dd001600280d9011e02440468c6918e6318c18a84cd1d81004e0068c6100ba033402d8f2f176100460068c6100ba06e40768c75019a016c5d880590e023bb43108003007601d431b8c6f074a116c7e88c7080030034630805d019a016c5d8805918da07140008c6b01da31d40b0801118ce19c412387ad18f6004c6324011801a318402d8bb100ba0004635816118da033487d8c6500720044741806f00121aca008c05b176243ec632803900ba00440068c6102c203b463a81c5019a016411982530456486463d81f918d215347e786230c8d000602d8bb10002003e125823f01e231940f78c6680030174066805b176201640068c6118da07140008f0d1e32191438086590c4201f4637810118ce19c4778853f044601c4298806b001e03dc45d8c7108b63ee2080c00d18c231b40e2805b1762016402e80cd00021c04310807d18de040401a8039020b31940f7805d0186030402d8bb1000a08c411585310066472c1a78c7304c231c47438c7a820300346308c6d038a016c5d8805900ba03340008eee80fb016c5d8803b02c90006636800d18c2016c5d8808f00020024634807d18ca07c407881650c4219040b38fb681e3016c5d88233047e08ac633407d98da016c5d8800d18c2059c02d8bb10012003463081c500ba03340a28ed7244901c60068c61038a0174066805b1762016400280d918ea03b46358f3f06724064631819b1251004e00987011e1a3bdc3108f190006003c8f78071045231bc1d2853104f9004e02e80ed18ea003463080cd00b62ec4047800918d205148768e8118de18948f7400d80b62ec40b980d9000a05440fe805b01e2017400680ed18ea07f422d80cd00b62ec400283a507ea12b40de8420801b07f40068c7108f631dc635807d18ce016c5d8823f00ba0334080801304c6197c0ba8531219104060fe800d18e211ec02d8bb118d601f463383cd0cba004e0fe800d18e2121463c847b18ee31ac02d8bb102ea06f42868466801b31ac03e8c6700b62ec411f81fd08b6040431086b11dca0034082814b044a004c1c4410580b603bc02e400d8202188403e8c6703fa116c02d8bb1074a0ea463a8c77029611dc0068c788203016c5d88c6b00fa319c11f81fd08b60174066810118f211dc63b83a902ee01d2080c05b176208fc20081bd00ba033402d8bb100b206340a58c75074a040203ec00501b201f40a841019f7e000407b407d83fa016c03e80f198e211ec0c5407d82b631ac02e80cd00b62ec403e8621244a31940f7822b046609848b6807480fb07f40ad845b00fa31e402d8bb118d6095433a805d019a03640788c6d001a14c445690851ca608c420e8c64801b1004358805d019a016c5d88059071a00340de870081e31004358805d019a016c5d8805903921c041e8810880fb016c0028f9480bb041c638805b176201f463380d900ce3bec634805d0c423b94767405d820203c463a810718e2016c5d8805d00fa319c11f81470c3504060788c75020e31c4033805b1762017403e8c67047e037406c8efb18d204042988ef31dca1884082847b18ee05e47e0410581b2041c6388067020a31840df8c63012a032a080c10501e231d40838c7100b62ec402e807d18ce040463081c718f211d463b8e63069504060788c750202041c638807d18ce017406e805b176211ec2428c7718f20eec2858379079a31cc367841906fe41da0a3c03b076235c2078c10718e2019c06c80f1169a051a078c10718e203c4298816881e305246398c7d020e31c406c8067020a3bec634807d18ce07b4080805d00b62ec411f80051de619ac3398f070d861aa414085b1060e16f421483db079e12f40c880f0820b041c638810100ce017403e8c6700b62ec411f80dd01b204143d78d62820b017403e8c6701ba0524639809100b62ec402c8101020e31c411f81050a62398c1ca826318de31dc01d847b1e063bb20a4c0d9020e31c40338efe820303640838c7100ce040463e83ff17e904060a48c7900ba01f463380dd00b62ec411f8195030a0cd4636810718e2019c08083548293041c638806701b205220c2c10718e2019c06c8185160631f40ca8c61020e31c402d8fc708ea31bc0f080b718e9078602d8bb1017a041c638805d00fa319c1f983b118e60d3490b4195820e31c4033800501b2))))) (q (q (q (ReplayFast.packedGroup 6 0x13b4011802505da117c23e4025a3ea181406180250042005c064858908561e5c2198eb302720dd43e7847f0846057c3a640c988521e5a011c0c9004642743ed4023884203242478021002e1114276843d08aa392c22e845f05de04d42408423004612a40b1841b0ed512a6210848f0042032421e8455002e11142768e4b08ba117c17784e902691226763858a8047123c064843d08aa005c2028e4b08ba17f401191572072086a240c4e90c251176222806700c212ec02e90a510b11156219848108aa1d7a21ec44509da1f74064806700c620742fe8495086a207c278882e88431f3c24780c90fb642742198017004204e472580c3087a10ac211847f02be437a064c0630842018491784210192116c25a87dd088a120422a91f68843116c247920509be03268f98421080a123c064848906820b54198442188b6123c3cb84a109c6392c00b848f004204e4061877508fe1174210810a8943116c20ec7970eaa1ecc17c8793083a4352248c39f1b69123e20c84450fba3acc42c848f09ea220c2d284db1085123e7598419088a216443085a509b620d2244c2ef09be1032243c03902c112160b38d2c890705cc5f6445580c601849178beb08aa058c2114349869247f2240c4e50c25106e20d85a51081108e033806300c2213c5f184231a8d11fe0338061179a3464688839f17a111f620280c90f2e11ce73e909e88cf093c1218d7e88c7306411b8c0a88bf019c031882c88bb005c011821c887b47d43cb915708533acc3d8442387622f92210d03d0809106625c8418883b10140618065246a0b042c484b92335106e2cf85a1107910163f98405083612cc25c87db24061f7220dc4050833018c0308188880b1f3c3f984050f92019c3a6876d0b12161c2dd87ef08361fa484e85ad0fb6128c1c08419096a38da20dc74d0f9e030c215876f21c110663e787e300ce018c0308025002e0dd43eb83691872059c69e440d8042005c2718134880b1f24064832f0fc61f3c30285fb0bfa1fa42b6833700ce38241c087da880708f45ff43ff946a16a45ab43fd8b76165a071c0e318b2219c71843fb9d5217a485643e7a44e166a071c79d01c6313a11cc51d0aee08e21efc3df19f50f860d381a5000105d60ba8a6906ca29821efc1a9034a324204dc09b00010f465c7888116d10f3e1ce923c879b389c71a83991c850f2e8f8811504bd0e9e045809119390e36063904906590db632186ad06d90e2e71685c51bcd0e2604683e6870f183458d4385866e0cec69b437f887a10ec0194185990e061464483e51a9d0dc612790dc84731c0c35f87090a5e0f1411c853c86b32e7c5c284f5175906e643d8c5e836f06dc0dc8bd6869f0a0c14c431384260bca028c1cd062601421a6c3a5220105062ea814086972abc577838115b10b0e28e820705850cf65be8ba0867313c42778b3c823304640d943358bca165a194c52507ae1672192c0491c790c8e0578893022a22f216ec32b05ba44aa186c1d106823cda174c2e903650c1e0d984dd23990ba626e81a085bf023c0458cba858715bc29742b1893e10c42778fa0855f0e4c24a42ad8b3e2b3a155c8291e0224da145c6f30de21a7c39d828a852b3a2c8e38490819f033c3fb428b8bba474a050c0d101410a0620f85da84fb23cc2cf88f484cf164c2f84263911e255c0ef896284bf4254174425d92562be2081c1031b01094e21884f908d109365a985a5170d092e24d9122832716240c942478bee459a071c3a301c507de07681f684770a448c5423583023a220bdc2bb052d01fe0bd807e8397022c64a41a183960682112c5fb222d088e59b8b4109ea2cfa110c1b902c60792106c3fd07ba143c86586cd0e5d08160e68efa82a7073c07d81ad02a5017602e8b3b07520e841cd8c3c80bb017410283b5075a3122102ce15077630e202ec05d1c2d041e2f285ed020d07fe27a8f5c83fb17f48c141fb857e0d120b8c18f02e107e61b4923a80bb017471641ef880614ec78b41ed8b7616520f5c4a109522cbc47c84a316b903e624880f9235507a616982e883c3469c17641c9896a182a0e3c31f1e3d071679d82188203149c2cd40f7820203da0dfd19716660d9c5a8419b87ea40520b0c16103723ce20cac56d070238e20c9c2b70bb1064634c86ed09860c320c6cc3d07be30ea0c2cc871a7d052e0a5816913a905e646182fb152505de00e802d026905d652e816f94b20dac52d416983fe052c1b289ca82cb01547eb414ba1ee07fa0a4c40108ca0e320a3c0ff22750516026915282130b640aa4107a01e0e5a082ca8915310406122885281ef214c1218237181903c6018828681df00b400d821a81b3012404240d585060a6a05ecb5b05e102de017801f026502be0578111022624e2057c96b021e29aa04fc09f19f205bc5f3409f82be059c5e8407d89de2e2a03ac5bf0b92171c6fb407396f213d45c7407197222dec5cd406b82e6433a02ecb3b0762312a02dc0ed0855005657680138b4e2802008c1d50a09003e141859a801b085c09882f0800f0bb417980fd009a06c405784e5026900161fb80d507be12fc0c986530ca21b2431883cb000e027a001c1cd03650006000806b18d6016c0078bb08003000402d806b00ba03bc0028c73002631c40068c611762004463380030c4219047728f9b06f2116c298906d0e3d) (q (ReplayFast.packedGroup 6 0x19de1a28e7120f2180431f858b05d6147c2f8853f0843147c7f1842106ba166a33ace271c3e0ef461f4673981236641d28d928ce301541ba441d883a23b231fc63f068119761c88557201d018e12d824518262f6c60a8063183106e60dc82431b9a370c6ea8d3508ca066a29bc3e9084d06e65e28bed0372034488a43ed8a6e1f9a110c221182d0bf61f6836e844336dc1d88dc883cb090c7d282fd0d2618940678cb9076232fa0dbc1b70d2219740f240d781ae0882336c66d182a0e84609466d87520eec6de466b8cd608f41218c268cd7305c12a8da48ccf305c6df83a51b9112461ca83608907058c24141678922059a332ce710c15198e30285e90ab919868cf83748cb713841b74659805e007c09a46539fce0bca328c2fd1f4a1a345ee8f9317e518d628d84d72389088631e82fd0d2618941108be3236618d2110c6910cba0882327cd81068119361ca80e28c97096c1218dc3074a3732323c44d0c53424c314464384aa093c1218d748c63093c1218ca51af635dc6ae81a7200113466018c070732300201dc63d0c6200dc01c803a82cf190c60a406f8c7a052c0b3806e867305cc3184225a17608920a4c33909a2090c18286310d1a00dc3588c811952052465644d19af20e946bd43398072093c318422389a2088c19c8b4682cf059c5f146458b4a245a321cc110732304a31fc2ef0206060a31ec243092312441d883a51b6112462488dbc8c772eec5e08399177915564e789c5138d09de118827688e7186c23940e38aaa038a31bc1670c6e2f8a06dc16317c501be18286930c4a01bc06780db19ba0e7c6694637876218d61cf8d468c630c14349862521b918ae0b18bb283cb03440f2405780aa015c179462983c20604179447384fe0d141358472807700ec653462797663ba45da4623904a1eaa290cf59010204c4179444d9dbe0364179407da0920b547578521089901c603e80708a47104420a8abe8a4317b429085228c370d1425c81e11cda15fa30cc10d1d5d185627a898080e32e045d384f900e101f65bd807d00e1184e17682ef00a639ca2ffc0551c5600bc09a444d889a17c22dac5b505e514fe1a283410a7e0cc22f5c5a713f517767bd9007053902f610880bc8b9710f417645c98542289a151c2a31415171e2078a648b8b233c191c5a5118902be19180af11f9120615b85c28837106c24089328b870a5c14e8e53241d077e0ef914711be2c42032c2d500c9094e2fb82528337035c0cd437180720dc21d3c08d074d170602c8eec82d30f6c0b445bf81ba3f92002c1c30009077e4ad889103be25d22dbc1d9153916d602a8fe68b6348348f281548a8b167c57c40a5814a491a1b3c36906ce2ae219fc545067d152e1b48ab88a47148c2a545af88560fc2030c43d00c102c6274918903f602c2030c455005a0182149c29320c51606905834080cb0194757457f868215f688e81d1031115ee10a907c8aef3a544b84533a2860cf20ccc1990a6511e623c8afc8adf324c67e407380e613c45bf4565858209e613c902104ed04f602881cd027a0bba2b1c561042a083c2af430d861a0d040ea84948ac30bb4179812d087912360ea81d10919157e21e802305dd157617682ef01df03bc598447f85ae11fa193c3272061156601784548aab42642b28c39075e31222a9c0e722a915465cb84ef170d153621e854b82420bba2a2d03d065510ce19384328a87270409a453f818a0b2a29eccf318b6355c9008d728a67005c26a45298062007c10d433d867a2e32293c0c50a0912fe8238736824304c40904299852e12fc14c40a78036029c18345178a32175a0cfc0fb033d144609f85e082430484019450d8b4628ca12fc42d022a097c221450b886e11f2280c5a714250c9681e812505e640e4192818a89db169455344d1844613c427c8b38899b167c55844cb9526470455b44c388a60bba25fc04f043912b615f80ca89530ad406543dd9396167c4e64185830a059c010c0210f420f741f28bbe89430be4520449394820bdc461448f83a21252139c2751fc209ca240c41b22c511fe0bb82f086ff2ac42cf8ab4802f005c1bf42dd802e0b72102c0170409040600b8100817b005c05e4147802e051a23ec01721dd117e00b8efe88bb005c8f54455802e481a222c0171fd510f600b8b5a8867005c8b04429802e3bea1aac01706a9108e00b8e988843005c24940cb802e032a019c017006510762d288e28837045408888b68833019c81b440d84aa3042202c5a713ed06362d38a0c82bf147c8f041398272167c2d38a108273283c5a540c381860326594859f1649030e2d085a51695019e00b852680cb046c030406388ca3ffa030c0171d25009607480868047005c0968b60804306345dd4017802e008c179802503c212d420c840c802f009484e80250042005c20c806500c212d406185170272392c23f84e30ee9018601284190e9a018c030922e80cb009406480170042106403284e30266137c031806102d61d6c3ba85fb00ce1f6c25090e50936346a032c0250832008c03280610c0209d43d840c9804a1064011806500c2008400b8607096a04e45f587490ebe03240af874508ce2f541738c0a82bf009420c8023080a019c032806104e2441c15990e50ed61d1c1048d948193009420c877109f2135c3b040c3804a106420e4025888a) (ReplayFast.packedGroup 6 0xbfe0be848a844300142fe91571d463afc75983450576157493885ef05b2088400f852921c5088615d842307260c32010c02104410b2e0d6831884ef41c40d9420b8a8211c20f7c20b03de0efc1d983b9187908ee4e488251056188a03ec23b00fa0e7c1d88e02847737ec61683a51bf108ae28f82258fa6142c019420da17a07b2105c1ef04160ed41d68c588417310c1dd8e22805300a4207841513ad00a64f5841113a50016002802921260bca002c029000a04940968edf03f707ec04041c189c612ea014c00509c600140e0802909ce12ea014c60b03c200a4737848883ef0da474b41ef8cea07bc1d783b118b907be62a83b71c8500a6014800509ce13a41b74029800a070427384e3097600a20e0c1250c7d00a6305923502920784002832509c613a426e84e7023e04b41a0834520720b142ea8529043610fc0148e7b038213fc02e8223083a3ed4035415f8b72057a0f2c8ef11c6104c475407d985e0e646184005800a0fec03e852103f611320dac1631ab101f603e81b481df03bc489841111e101f600281e51d8e01f400281e585e6114c0f0407d800a01f422b84510293469c177407d800a04f400283fb00fa137c0a484d91d4616c481c8529072e0794303805d1cf2088c03588c283cb136427286010896114c75782ef0bda0f641f3407d80fa06d6002813d8c0a04f4305407d800a01f42c584511cdd01f60da80050b1617ec737807d0a7d06d600283fb0b620ccc108821709be162c272851f1fc617ec73784d90e3a112c2a6845324be151c1b08591068a3c3c21282e1036a2ad486d85a104f9070e2098aae836b13fc0da8677215601c4291809e81b7070c06d41e3849e090c24286308387058c4268be4837313fc02e82231c66316c7248dcf048607ba068c48302e603420dac1670c6e07920a4c5d50689050e0368630828318f4268413d8bd2130a077c40f082a23d2002c00501de0bb417985e90bda011c314854281df424c00240ad81320f4c030403b86ea0d4401785250b360a1c09a8eae800b0d14002803b05820acc056847f05da39f42f68287220e0ff2069c27f03ee117c80d40ad800a441c10a803b04d618142f482ef026a00bc1cb919309c20dbc15982c1015a1662068c3ed182614d460e40ad800a09ac01d80d080a32cac59084f9163d00ee00280d31cfa0cfc00280d305da0b5c85180d322b2034c0f080d305e605f40028265056615ec15f80ad1cfa0bb416b828724e210f42f6815b04660b8423991070c360d0402883950b76043419990830b3a0ca41b783c92166059c01d865081a7001410780d30582162409e40d3800a083c06980ef027b441c13b40ef800a084c09c861b000a15ec069927100c2035c30285e5220e193442e81ec81af10940fb908281a73b1c00240a38146088c29e40a38cce028c06b8bf918962f0c6138be918b6034c1c440d7874a35ac6a48e331bce070c7a440a398aa35447168d6f1c8233141c44021804230541da8db480430eec1d68c10800b00142268629000b0d1400282bb0146008433140d1a32602ce28c860a81470084051847f000a40e41a282ed1cfa1744031c28700c5028e010800520720d142e880ef1d5e0bbc83c80638bda165a010c02122b200141a0831d068a3c3c162802120a20bac08d8127021a056c021861b0c0a1c7432785e52152028c2e980b3019610cc0e690790b36072c42e80e30aaa034403181b908020fdc71840d180c6032662f82431ba9028e2eb85370b290086010800480df0f5c275402180420bb473e85ed05ae0d1481c85d100cf0a1c2cb4021868a18fc81c85d100a6046c8788548800b019c8ac80050b6a162c1798fe7009a00d400f81e10976138417685ed0bde18042d8847f06660b841a2822b044a151c0a084d707b2008401f8185019100fe476859f11dd00860b3806f09a2008411b89a0800b019c17685e90c0a162c03382ed0bd218142f680051f36151c2ca40058a62019c17981e106820d1417682d7045639f409e831d02fa186c2f48605024e043416c85ed0bde056c2b3814100220cc429f80c7036a0a24019834701ae166c26a823b09d60f6c01f85550446119c002403f85da0b5c179822b02fa056c19982e1007d02860a1820a807f052400283050d1e1a3431686410c4e0284068803f0146069c5f74005800a118a07ac2371831001607a8237180a2f645f78bb7000a301a07acbfd17722fc40f18c1481af16441e980e480cf019c06b80cd85aa3abc029813501f60a1418d40b38cba0e52002c0f5034e0012033c0d720923abc029811b00ce02cc750926107f902ce06b82d506660b842c585310a3e17ec75792610be2043402989c102ca40c4193831b243e133c2a1819d063a1c7426d815b0c36108425e84d3087602cc212834507220b2c06682ff0aaa08340108b1d163e2cac82a8b22841b090c1068db91b8246946e3420d9c5218ec7f68dbd041a36ea31dcdb11a5e3b546d942ff85fe008431d867798822214626463b8c76152e2a58ac08c772f8c61c8ed518750bfe0f2816681af035c17f459981c604e22a4c5970b32026403342ff8c0a3a842f2834520f20ff20dbc59b07a610f206bc3451ce219dc2d884bb0a7e13842848601068204f483c8f0f06660b8410b85190b160dbc28f92490a8615242a390db083a035c31d81b705fd))) (q (q (ReplayFast.packedGroup 6 0x39d41c991ab044207ac0af84db084903e69068b4301f103f6002832b01fa04c4883842b036e06fe265813d007d06de1f88379044104c625d8425036e088423a81310b0e3fbc12c4131884a06dc11082751cae04c20dbc4250656132c09e88e311ca0794476836b1bf504c6212832b02621c5c0778dfb1c1e0edc6184131865601ac2418131027b05cc0b18be0826309742ba81bf02e60cdc1c38c4481fb12ec002847b1f4e09fc07e832b00fa1c5c49d83370b6d03f601f826303b22aba078c213090216148f640d78076479c16a85ef05ae0c4c098854d09b2084c2f48139000a0cac16c85ed01e203f40aa84ff245e39d438b85c302be035c8c388cc827300d47cb80ff81d20a7207ec0f906ae0e3c0f640f18076114c189403b827a0a1c01d40a3897617f48ab403b81fa085415780f105de04f409a80fb09b600bc309820f0076001411981391cea03fc8958319046203148ea827f03f63b1410d8f59072607ac91780a281ff39d410a813501fe00bc002832b072606dc0f5827b108e082a0dbc5fd01f104e609a80ff01f6136c01784bb0bfa08ac1398393092a399c7328f59044204e2078c2d5087a03c40db42af827a050c143c589232509ee0f58215041e00ec002832b04f6132c69d8163007d09ee73a820f00ba09b430482870b760cd2139d12b23aa0aba110c32b00fa00a438b421b85ba0e4c246413d83be162409e420ba45e1c5c0af41fb818a0b320cec19d225507d68e78fa90631077e272814281fb0bb42f4915701f90486619839f1c0903f609085b505e63f9c02380051cfa0cac07e920d097607ac91787171bfa077c0af84db084a0d9c0f28e0a82bf13fc8558e1081fb04841798fe7008e001473e82ed05ae17b42f485ef01fa057c062828702a207d42818597092a16ec317858704e907d626d814282bf0b34851412185da0bcc73e82d70242136409885ed0bd217bc0fa83e707a63a2c0af82310b1209ca0fac2ed05e639f416b8131050e06dc0a1405780ae229a0dbc5ed036d078e5c381c39e622e5a06dc0db00e105de2f485ef03aa123a0a1c1430b4616842cf8a1682870ffc2d285a71435036e06d812d0ad6450c2a8412d80e62e642778b8881b7034c2b5833c81a701cc5d24063a18e0d8202bc5a30b4e245a01acf590102001e02382f2800b001c0028647000e00d48499110806b49c42b1801f03f6001a015cdd1047a37c2011cdef047a3732002c0072126001c00282f305da011c2f485ed1d663afc2a14007800e138c011903924e2001c00280231a6600d4015802f003e10dc2c5847d071e0b542fe83450682427c15c8355091d00d62b08211042e157a015c0070ac6084c15980312145008e1a280051a6600ac9388035058214a4003806305de008c0fa812d21e2015a031c0051a6600d416a85ef0bd2489c2f680578ba2165a01ac02b006a001c002805720a60bbc09680630436198402d81f5209a28ac2388139005202a646980a58b3e233a031c00504d634ca02bc02b05b20b54175805705ae086c0278007060e0d0202bc5e91e3500d62738006805749c400380051cfa0bb42b085ef0bd217b4015803506ae0f9a01ac2c1006900ae73e853f000e0bb49388e7d0ac20b5c14385ed220e00ac1ab85bb0b3900ae00382ed0bd200148888e7d05e617bc1a08fa9092a075484f4007800a427400340298c6e036a003c221000a00ac2fe86051d6600a42c58057042644f4052800680af00142fe86050056162c00285fd0c0a015c7638e7c80af00142fe86051d7e3acc1a2826b0b760bb423f80628057001475f8eb3038600ac17782ed02ee085c0a1402b805200140e184db0bfa441c82684971d7e3acc2f782d10bda0b5485d802b042e015c05482f305360a74086827b0572034c1f883c90b22452423d847506820c740f1820b160225540ec88da8417082c192830b121e07644b9430b9d4e1b5434b830a864b23fc0ec896c83c7078c5458325207e23640ec8952864b235c0ec895083c7082c0f18325207e25840ec88e8864b42bc182430d921a167c484430595d2167c57241e383c613c4035924f11f5082e5668aaf06161a6c36c84491d4e0da45c641e396c6167c5b241cd8b3e2bb2015c0051d6617f42f681c31d7e150c0e6802b06ea03320e6c43d05e6441c1e98fe90689070e8838ebf1d66157416a853e82873f8c11540cd8126026406085ae806b0aec18684228053088400285fd0c0a033401480350b16001482685fd0c0a082c1c782d5068214fc1988217018e10f201ac221019a0c9c014c005209a11ec2fe86051d7e3acc1798fe7003e0e4c883854f068a00147598e7d1d7e0bcc7f380190a7e117402680350b6a0ccc1708341039a00a41ee842503c60c1455a81c3154d00a6212802902860c14077862b202e0f942a54029884a052c01483391879033611083250652033219fc59f135503360028ebf1d66033400285fd1d7e4134759853f042e13ac21a833f092a13f484f433f886a473c84484770c2613541eb843c86530c94193c0050bfa3b1c3024325800a17f43028221064e162c17685ed1d663afc23f9127068a0bcc75f8eb31fce013400c82ed0bde39f42fe853f08ba13ac14d84fd0b220c92193cebf1d660bb42f6847f1cfa441c85182b3050e0ff2192c495239e135217fc2ff09290c1660382371829) (ReplayFast.packedGroup 6 0x8b4881924082732b3c098c59f15a5041604a8af70b422b0204bc097020904be2d38a20825b3a9485341218bee17d45c14017802e00ca077cf091a020002037c0ef03c9005e00b806e820b2e7c2d18a2c81f7167c07cc5a7140d03c657984c91539035e26e907081a7473c89581d10631034618b873f065d030e25b9234813305b40b98bca812f169c2cf8a2e80fb05b40b18cf6807701f401d812080fb37e461683a91bf901ae518911c80c305540b5403b876a0e6c617403584ba0da4049402986763772013c02709c600a2013c029004e412416a918d1cfa3abc2b19053041e04340fa852500c2137401a859507920d5c1af91d70be600ec118807d0b1248d416585d90bae125c18e8269080e01ac85580971eba241447f8e9f121d025e47c84c1120d01ae06880d300d500ee1ab9150806b00a401390490ac60b5403090531d5e463401a807d012e026426e84ff210607d42e281eb0075026673a809780fa009c01482d520a6463425d407d804e0b5401490490ac614940394035804e00a416a90490ac60184841852520a60d1c73e8215041e46341368261006a0dbc2128073097607ac1ca84dd037101ce21b916e806b39d411284ba804f00a401a8563012e006401380610a9100d6014807300c2420c0148061006a0264154403580c214942ca8425006a00a41a8807d0286084c931813880fb038c061403586a200d403e826d03c101f6212805d018500d621283510052139c1eb835d000a00bc1958601006a04c403e80c2806b00a41369111006a12ec0628e65224902b62c3912c813302641ab856280c300a4274806080e748d48ab85e920a60bbc09780a280c30184014926320a617a40784065820a2b82031c05d04da035a030c0fb0052139c05180f880530184824802900ca018c841802900c2018c824806500e60b548078557015a48d42dd40ad85aa403c1ad84712106155c1ca407380c613840318061209200a40328005015a01cc84180fba46a39d42dd40ad805e0b5426d819c80e7018475780290302125c07d80ad00c6043473e8201209201940188eab23c60b542bd91d50332420c29285ab028e179c2f9836106c617ec300823103da09e42e9807281a704b4069407382a6112436d86d50e061ccc0398165031a06142808ab0830b0614431418da3762ada0b2ca290b4e078a039c60f044614cc039856d0a3a14ba0a9c153166a2dcc5af8b6b16de2d9c1c0856d09de38e20a9c8710c1e1cdc39d86d70dfe054c0b28185031a2ac20c2c3bd1ab631320b2ce2f1b96144c29c83d082a746ec554414780c24124014806523c6018c05682d51d5e3b141a9814707e1053e5ba85a31445051e8ab827e81f7018482480290af6019400285fd01f502b603180290af602b207dd0491d5e00c40a382d505fe03968ea81532255018e01480e501b6018a06bc0fb22ea035c71183a11c350396030904900520194755806322ae179c2f285fd0bf60dbc07240fb81f60f3209acab90b4a2b3a07dc3cf1c3e0e8c70b40d7875a0e6c718406f87ae0d82031c0d700c300a42bd806f00c6422c03091e70bd2455c84180f9a20e16ea031c02900de084c03180cd89720782031c0290af601bc10980cd0626479c2f785e90bda4824845806100c6394c8ab800506560dbc212813101f218242dd859507ae0d5c07d901301fb09bc14e40fb846609c415a805d085203ec27f82231b12381c6ff8e13069236ba07dc14f052903e68f385ed0bde12cc072c4eb07ae1242031c5871cea45fc0c0836f04ea018c7cd8e570b290336072829680df00a403780cd01b712e491a40cd81fa01ba049cad5152e0c7c5434079846209d2037c079005201bc049820f042a033405691570bca46e2049c2f305da049c2f785e90bda024a037c02900de036c107821508aa42a4078d157028501be03c806e81b70bcc176811b024e17b416b9267006501be292803100de46e2066c215041e02b48dc85ed0bca14941778165019a1152049c0ad07cd01e61fd802880a3169c4fa403f8b3e246a01dc1b501b6058c6ab4029807600a401a80e900f203ac0498653042609b42ed80fc805300ec002803f05aa39f47578215005248d426f813501f644ac06291d520bd00a601d9107213a00fc16a8eaf03ea39f410a91e7000a12d409a86590ce203ec1cb912b0636475476280510b12138428b84d70a32164401480e3115216a44714051807e0b540028eaf1cfa085401d84b5026a03ec89591e71d8a475418d9107213a19641cb867103ea07ec13c86011382164c28c84d709c202a4014c06b030a00a402840d785aa479c0a1403f807e035c10981e081af00fc01d923501f900fe04980f90626084c7f3801f0b6a03c4002803b213a441c9068397007e035a0dbc27d02bf16843224131812a097207cc03b01f20bbc2f4915701fb13840a140f9812617fc01d84e10076441c84e920d000a024c195814322ae17a41768215026a00bc1cb803f099604f420e40d7865606fa04ac5a50b3e2b12049c4df007500fe28c82208077001401d80c120920e3401a803f24e6422406385030ea204f403587cd100a200c405403fa112024c04a90db0e2e33fc3a1403b800a00ec8f38213062617bc2f485ed05b20b5409c80f101ae3f9c2da801f009a0a6c14e82b501fa03e4917803f245e1c5c19585e90bde)) (q (ReplayFast.packedGroup 6 0x47c56784e703b225220fecaf900a2464c0e4c5a509ca2b1a0d3c5a71411047e25384f50bee058c08f4195954a0bdc17d8a53004e26c20afca9505ee0bec52180271341047e255910a81c7291c01389a481672a8412c8a988137293417b8a9e8087233c021859f11a5010e467809b1186235402888cd03fa232427a80430c0a17ec46883950329026e8c9805181361384028809b0392038c27088e311e60dbc2cf80b311e9038e08f83db013607241b7815f0166169447640b3a3d218142fd83950166176c07182b70049057e04d815e823f026c2d485a51161026e8f4811f09c607247508005026e026c49f894b12862504498838102260e5468f856d1291026e08f81a7207a026c92e429b8b3e2b6a04dc11f1d42069c81e809b050b2bec0cfc59f15e9026e08f8ea1000a138c0e481370136043c30586050be6069c81e849707020e5468f857115a610b40cf9096834f072408f8005021e3a8404d84e3026e18142f9860b092e069c5278a47132615cc1c083951a3d069e17c89a5135a268c0d390a6849f260c17c89f2821f04440878a448137138c002813706fe0d242509039133e27dc160856505023e5c04d8aa6823f138c30581c90c0a17ec24b85f3049e009c142829b00da0bec54c8a97127a2a94550811f214e0e0436d86d50d7e1b841e2825306ca2a6c180c4db15290a6e48e81d713390a160bc899e849f093c2498a92849f093c17b81d71261093e51f8a99152e2a8488581a7885a0e040cfc6d50dc2058c236411f933a15cc55040e1948e294c27c8a48819f48d427280a281433cdc214402b86ea00ac1898285019e30cc0b980a0819f0dd40158313050a0a6c050c895024a0a141af837500560c4c6d680a1186601fc0708d3b133a24740ee89a9019e135c0cf40cf9ac2423c7d186691bb10286142802b06da00ac1ba8313050a0b841af8dad0142332c06786250d260c02050cf0f22ee361c14480a106e10386142836c80570d7c142802b07060e1c1ba80e1024a047c38b922f209a0552070c66b1276038460b824f02e635f438b8f0f031232cc72a81a71abd038611b82431506302483c8c2106122fe472a922f03122302015c0471f1a0e1c142835f00fe1f2c55287c706ea2a0c02382e106ba00ac730838906420e3c6d28dc91a6203841c683f307ea0fe46e283611b7d0e3e1ae802b0f961f1c170823d1a7237ac06f838d07e60fd41fc8de91bce0d8627d8360871b058c76943899b5a08f46ef4387850a4774793828506be0cdc1c1cdad048630ca1bac28524c240c21b6d1dd13390d7612b82451b490a16195835d1cfa3abc029828506ba034419542c7858e03421aed1a906ba0dae8268083010e006c02383679b02061a1b0cdd3047a37ca1aecffd03120d721afce6f045d0d76917835b965a22d21abc49b05250d5628791fa86a73d0c2df867a86a303747bc434d8bd246821a4c41b11ca25740878a5a832313c40c7819081a30b54068434789463ae2123c4f50efe091a19ec4e3084d0ce600e922a866b09bc30542db8682075493684ac853319b4333420f897a13fa0f9c8c305f2267a080c4b92342182c2fd858a809f0a0c15d817b069e0a64882821b009e0b6c0f98101041e433205ed249243202f2198c6731b220eec1d08c028537056c0a88edf00f905460438085018a006c0a8415782ae05540628ee284c710a414d41c3838614cc5c3423b872608ea020c42d0bea13d424c824704c6468c39b87390dae1b9482c846900821c9c1c1836c8653151c1ca41c38a66070a167c0c5059d0c4e4cd89b085470a8c4c589b9054a2792151c31305462c3a193c0e50a350af67cf8087057a0a7213bc0271dbe3e7c043904505e2031426e8276864b0d7c1ec427d84fa26f2189c2a70b910c2e136829c843f00b400d821e85d727bc1758a78860f03bc3c7839907c242346824167860e45ea0a0c16702810c1e33b83a50762386217fc4f11d5a3a9a179c115055d0bae17a8b14847f127c11f42e389ea0b7620a827885b33c84899424b872a38ca0e3c24b0e76071a11fd1b70dd208fa16bc5a3146d0896252822485a3092c11f422589ea092c11290d10e761b8c20b84091e3e1b5c82c81151db90b2e27a8278856b168c51242798a26415c899423f8e7608fa057c8890b4602ba0b3c23702cd03d613c846701e90a2e11e8df482e30c7c2788171031e0a2a157c33720a90a1e88c83810bf20a1a116c36904590aa6125873b209d0a5e7928f2285274464143c2390db509f64db8369136509ee27889e684f3119c60542498492190c2018bfc8493092411b824f181d09ce2d2836914bd09c61b4825884d310540f24263897e091a130c6d50e6608fa12cc4a50bea0e0427a923a847f0cdc78f422d8db61b74381852f05c6178a115c40f1d2d0896252842d09ea3ae20d2c1a51e6508861738448843700c489f42158b3e2bfa109c5ab2035083e141903520de1112099c0531f6204ca105c5a5149907fe013844c83f708fc1fa834c83cb17dc0ff41998b4a2992007c3d9001d06360cc818c80a32c9c02888aa83c7471487c41bf8b52168451e41b980ca132c1c08478836b16cc324419d8b4a169c4fc41998b4a169c4c3418d931e16a44ea418586ca48ea0b6cf9f1b0a0fc205ec51f24bd00ce05e803282cb013c14941538b42167c5854147804e) (ReplayFast.packedGroup 6 0x45041cb83e11c6503e60098231135e0be446940f595be234c24e8ad28027018417086070bce39bc305904d0b12004c07c81c9026a07ac22c84d90252139c39480b709fe0e5c117824901ea17540a08222826b072409a80f9040e004c305858900c20b8402084e309be40e414981370432341c5e483b503e5072609a80f9040e004c305858905c20834020904d0392138c26f9039026e086468441c983e60be446488d50e9e1d2c46685a5044a231427288c681f304d407c860a826b182c2c489ab00260be44674013a0720b843058589043203ec00981c9041a39bc8268ab115b604d457640138392182c2c482e1041a39bc8269039043203e400985a7040e27dc4fe81358702127c1ca8d9281f3162481c835c80c304d407c80610c1503e6305813501f22ac48268e6f1f721624106903915b60b841c0821901f6233c2518d92826b03e41188af681f308c409a80f9226208c409a87f106c60b8410680410c0e179473789af0586081c383868b03d20fb45484135a0720d14826860b0b1204d47378fb905c2086407d85d50662101211cc38d243508c62a285bd06fe08c410682e30b3e2bb42d084e1158108c6826829a82530d147238459068a04a41378f8c80630e5c0188230841b39bc106923504722eac2cf8bae847341347378239041a48d41a1835106ce167c5198b83156240bc18e826886cf44c451c4269893e09a21a8c36717390d0e2d3836a841b39bc10685a715e90836737820d132227bc81c8350841b08e410682e10082181c2f28e6f209a1fb456e8afd15ea2bbc502820706860fb4547434383d21a1c34487330dba3c7c82c831d15a20d0c272809487db013c2dd903686d7168c5d443678b3e2e8a149c1c90c161624012c025068907263058589209a072403584d7068247141b54239847239bc270829306ce28642d38b5486cf16942d48a3285270a4c2d2903917510a4e81c8b58847339bc2d0859f09c22d52106c0051cde293a0e4ce6f0c16413428d83450c6615fa09ad007068901862c48060823329c42cf8a6e821f25bc2cf897080c341341a0857f068a03a41b5404180c201040878119022a253430385e9021a0bbc2cf83e6823304d403081388083083409a806103924134271804115922b4c1f98acc8083138c08680610232083408781c9209a044c46480411199083609a810f021a39bc56881150226252c08c88d0826b181c2f3810d09b2139422c80610bca39bc106410f8c0e17a408682ef00c2294430385e905de4942030c6070bd2043417785f31cde182c8268589021e291c5278993148229341c0806105262912030c60b0b12181c2f482ef0bce41342728459026a22e490d90c100c1043e3058589021a181c2f3904d021e139422c921b026a43040aa816b0b8904d630385e709ca116490d904d06cd043e0e486070be639bc826823915922b445548acf070204d42748941021e04fc2708acd07da127c23783f10dd20c7439d8f1e826b04d411cc60b0b12181c2f4810d05de17cc737904d07fa08e455d85a515b508e630585890392181c2f98e6f04722bd42d28ac2847308e41ffc4ed156108e608a823912922b04271822b15d908e624d8381085a14742d28369134208e4172861687fb0454274891d1296250c1f3893f07020a4e24d83690525072630385e9021a0bbc5298af903922b5408a85a5129e13a456341198c0e17a48268341068a061c1b3906703a2006c08c84e920f643aa020c113021a01044698341063a14440c3404189ea12642d682e304f2104c2cf8040821f181c2f4810d05de043c1fe818711690ff630385e9021a0bbc0878115030e231a1f9c2e315510fc62cf85a715a60d0c4fd43ed89ea13bc56a84d915d50f9e526811512910d9e1b3834087cb15ac2b68ab487c32bec1c08ade87bb268c1b489aa87af0bec1e9c59f153d0f464d788d305f62a8a152c987054a26d21e7c3e50555047e08f88c6879b0f3461182431b410f3611e840c877f16248a743b9957e169457643b38b4a13a455f438fa4ae40e400940bd8b4202b62cf83b30bf60e3c28f845b1562105424f82470b56420c1c880ad01790ece0cf859f05c62ac21c7c59f15810b8e24f82e2871b13947c7434786ca0d1a1c4c02711290d6e45382e10086162481c835a8503162415b8280868f133455a834711ba001445a81f30137162404d434789260ccc0138179112900ee032803b15550b6621884f905b20d1a1c3c00511690d462cf89ae867b06ec1a8415182fe0542115c365045505b6860816c81cf154c073833c857b036415e417ba206394c0bd438388a20dba0c7c18f0d3a0c3a1bac9a906db2a7417a8a4a86c30da411c435f86be259c4bc435f8ada15c44bd40cf965a033c51f4309a12e30ac101c365155503ee1018993130608244d540cf85f644a204dcea100a20b042b285db01d6033c213404380a2010c04d80fb23022a7452582fb004e26a207dc051013603ec81c925881f7014400a809b808603ec184809a86bb169c4c1409b81362a7c01382fb13550d264d7802714a10c2602180fb00a216940af84e5232507f62cf8aa2823f2a5c17d89a281f7001402181fd061218142fe859f01f640e408f8ade81f7169c0218051049e03ec067819c823f167c81c809514a2139408f8ad2864312844cf43098c0a17f456d8005149a)))) (q (q (ReplayFast.packedGroup 6 0x13a43ea4001815600d41d3808b0122023c65e800f000233248de82048003024401a808b0156000467684e909ba003c1d381a1191202246748009017602e406a860d08b621140a685a10369000627484dd001e02ac01a83a703420224048808b19d23ca4664800b0bfa3afc000849508723b048e88ce70a1e04b443e400188b6024404583a703423224674808f197a01c42c781ad07260004017807302ba3b044bb91d10966339c287876880e302d405d8091011614c42ad901f195d002e055808b012200d400783a71e52332426e81a11912022467482890392119466d8fd119a20e540e1808b0122023c65e800b0a62156c2a38caf19d614b41148cab1e3241e433f8cc304823d3201ac089001e137405580350396022c0478f29196e13a4047808b039606846418cc11d16044416f8465039100d6044800f09ba02ac0458591006a17f42fd832b0fd6485c729811301f206840384035801e13742c88035065a044c83890e904cd044e04480ab011a022c6508ca3192e18343fa40358b2213a401a4071832e05da01ac089001e1374055808b1d1642f41ec8325005e00d40d091cd022205dc0e4819719c2335c038811303ce204a089c1130df2144c1cc813507c6211209ac4e7026a20820cbc1c9011603546728465191d05de0458ccd198e3214232885f10d213c442d40358112003c26e80ab011a022c6508ca3193200d406a832b192d035630681c910fa13bc4394035811a022c75f8177192e00d4265408989ba02ac046808b1cf2022406281cf03a60e9c27481b318fe3a2c64d84ff08b60a5411a8537176a066c64f408989ba140a007c4e903d20a0c26e80ab0396065c197808901aa0d3c141909b2066072c2c68197001e12a410d41e98156022c048808f050632f20f3c4c910f907264078869063e1ffa0a0c5a5107102ae05581378faa16943f241358f96023404884c50de61a7c047830f0ff61ff48d687f8825b0234048808f102621ac5458acd226e0c3a089c08d011e1a5c089881110e60c3c40041138d2e1bac0468091011e13142638311101104460d08e8b0bfa20b419240f9996a33d429d8ce081eb018c45a40cf819e138c0678013000a12e424b80f501f222d43bb811109ae41043e040f9802612c425c849709c203e426b81130e82452c3b14113811a022c089904106121e1436f8657207503e6046808b0efa1d6441b812d207503d60678013097212d400280630eb9033e06787df000a03d4031874e81eb03d400984b710962084759885b055221ca07ac013096e3acc0ad8497011a024404580f50de6195c09a81371092447c81d80f909d21e0a09bc013096e023409b829710ad04de27784311d66004c25b80f50de6195c37786e50db2125c046808b207604dc3f58eb9052e20c209bcea306fe45c4848878909d220fa09ac0f50dde1b643df87b50f7610c48b887c281eb0234048902b1ca22122067c08d0116004c00280cf01ea292c3b48eb3096e217c4138acd09ba136c3c3883b20763a9484840f5819e001407a84dd09b604d43a0878b0efa3acc3c1822b0ef504d626e84d90f0103d626c84db01ea04d441985a510a104d60098497011a022c08a903b0caa1b64224905901f303e475983470eb103e6101883681eb1f143dd87b7116a3acc3df822b0f69033e0028062816f0df4363406380c6056c02180b70b12161c14240b7819e018c4d68ea3067e26ba031c15b01ea0bdc09b8141213a02dc067813501f2018c24b81c9136226944d190a70daa1b848db84d7134d07260ad82f702824274021858903922bdc57c8adb05b2135c57241c982b6010c2b4851d0b3e2bfc56f8ad30bea429c216822c81f303e40214141808612d400980f9965a162407c413782b6010c05b81370b1205020ccc21515f105060ec9258826f02dc06781d9135104d60ad8043064216241bf4129953a0e3c57640b782b6010c05b858901ea0bdc07c80430b1244c4094859f140504a650385a715ed03fe0d38af8816f033c05b891d01fe26ac2d39039049d03fe06789af09d216844d040f987a62a8a07ac0cf1326056c021858924a20d22067c15b046602dc01282f90466033c10584e91485033e17c815b016e004c49880cf21b6160425881d91495033e0ad80b70026114c09b40b782b6033a040cf9701fe0202038cc8d08c23382030c5f9135901263958fb903dd008614e80490389004e0108005002640e4020d255149900860028013149a167c0098021000a29ea010c0050042004c0208a8100c2292c0cc84e520b629aa030c01309c20662010c013209a001453840138042004c03082311cde413456f8ad3156a2bdc1f0849b06d20e5470b402180260184118860b0c0e179c737904d156a137c26c84ff00e21394094842502ce0de40188021016e316c7208e251c7e090c0f340b7816e0ed41d68c56816f38841dd8c4080c7004c030823105c2181c2f38e6f0c16413455a806309be116427284d909ce04a4212807109fe02dc1cb816680c708c4009904d01ea08c40098ab500c20b84020806309c604dc0f48af680c708c4009860b01f22ad403082e1008239bc826813500c607241ac814103d3344c1b48ad280c72ad41198527072a10ac031805d04de3e5c7448d0b0002344c69183cf1a1107260208d290283137409b4135956a0b8403884ff1a52) (q (ReplayFast.packedGroup 6 0x17ec25c909d000a005c0a38095015715f48d085e90972427418c906703110256004909d153246842fd802306562a241ca8c2f048636aa00bc233001201d48d085fb028e005a03ad061019a3e6425c909d03c218d47ec4017801246842fd909d072a002425c90610466005c12a82430532368c2ea8100802f00248d085e507f612e4830909d000a08cc6258c13093608f411b87d9184a300c03a8eaf01a20b1c093811b21da07c400b81e280eb0cac0498c2e804700241198023000a065446a909d234212e41fd8ae10bd22b54036c49b00560bba011c02f14a50026017800914a600245798005032a23541fd8ad5094a008c57f8ea315fa2be47598369050e2b82004c023017201b41fd800915e22b347518aef0bea2bb4759836915b20d2c1ab4009817201b41fd80b5004600245518a97153e3a8c1b48eb30165002605c806d0012008c03a8af709b6025203ac3fb1d463acc03a8af515ba2b44044c261223101d675983fb00ea2b3c1688ada80eb0fec26d85a515722aec2a5825880db002405a80ab05f6233c26d8322801302d40118233006a02241e880751d4613c405d8ebf09fe023c00482fb047e2342004c23315422a7c460838100121694036815f079205b41ca8c4c817700d405a808900ea08cc08f91ad0176230454a81d909d224f205dc2fb118a13a40ee888c811f232417d8a98811300d405c802307f602ec5788acd1d462bbc2fa8aed1d662b641a58089011d02ee05c83fb006a02d401180bb15462b4c8d68ac503ba13a44a640bb806a02e405a8ea307f63acc05d8a99159246b455d80c989d207744a140bb886202ec57a8aa115a209848b840bb8bee127c1c091b7047e1b9c54b8361153d02e605a802f0046018c51f836d116a29447518a4f1d6602e4523823f006902e652685a509b6290a05ac02f004600140098063149622d452884b3096e3a8c5238a45149e09c45264023804600140179250804715e4017802307ae029203ac8cd05f62a72011ceb3004617ec85685bd00ea073492885450b3e2a7c56d8acf038e0abc30c8a8c80eb00140454023846608bc01180051496294c05a8a46804716f4119858b017230a46c18fd90b7603ac03a8022817316f411982c9059e44bc1ca864b01723dec73680e904c502e66278c59082a0d2a05ac2e3149d00be05a80b9005e2be481c81a6805f0b8405a80bb005e032455885a509b62a9a064c08d016a02ec0278eb301723a8c17c80c90fc22b6c567807115e9032604680b50176013c75980b91d460be481c80c90b4e2812064c5a70f4a27f403889fa817702e475180b505f20b8411988c3119e02ec46383690b4e229c15d817b057a0f347e4824881770be446785a509ca231205cc2f90152066404682e1016a00bc0278eb306fe02e457b8adb159e10541158e9709b6152a05cc0b5011a0b84017804f1d660dfc2cf8adf15a608ac26d8ac4816b0bd454f81fd05ea02341198b2d154a2a4c54f87c705f23a8c5508eb3153201c42d28a9709ca2a52055ca9f0b4a0c02046c2e1046602341ba84d705ea0234170823306ea427454c8b2d234217ec5508a9307022a9401a84f90be62a7c047809189be2a5a047c49b03f1023617c82e1011a00bc466801305f212e4467859f11a6169c1ad408d85f2023446682f9011e136c81c81b6811f0be445385a909c22312046c0130972136c1dc404f896e004a017c01302b600d424b802f0ad23acc25b84b9009e2bb45258acd155e2b64103836922320ecc36d89470e060232027c569009e0dfc92e84ef0116023c5678af7082a46442898ac10df61b5c27483e71d4d023e09882070b3e0da488c85a50db62b142748703129a023629785df04bd022e9288a50809f3a8c04584ef009e29145278a410f1a2932027c04f1562169c81c89f6809f3a8c0458233011a1f645688acf0a3a0ac41698a870b4e013c4fd408d9d46022c0468af50fc201c457c408d86d2446436d85a70e060b0c81c8a0481172aac56d8add148e2b2410383690a3a10bc382852e805f00d475984b91d42228c0458233045e00ba045d179011313c427c8ad8805f02241228237005e367a044cdd504a2096c12b8d7f183239b46d34035860a00d4039c0131d462b9c5758ae5155a001403188cb1d6612e425b8ad715c609c456540718002089201ac03511962b940398ae300e24682039ca9b060a3a8c57382f514922bac01a88cb00e617a42fe8ad705de043409582af159501ce5728aeb215a2b2c5568eb306d2096456b40718b4a2af403884e115c501c601a88cb0bd22a6c17a8a4920a607744a2403585f62a6a017c0c91baa39b414540219ef60082007c4b50025002e1788561202100262778e51086217e41c0849f22f900060058001019e0234048808b005e0024439878b103221f4007885720561bcc32b81d7207606ac3b987c5021a0d34177400f805e002426f887c801300bc3ef800b001221bc00584e102810026004808d0122022c0478035001e169426f8851205610bc379818f0cae201c81d81ab0c321f0a007c0cf001d00d6067803509c2203201ac08d0116023c03886f30cae1a7c0d5830f021a023404584e1006a1fec81d8eaf0f6d01c60468091205600d627084df106500be0008779019e07743e5400f8b4a2052005c4db026d00263bc8001819e138c00087a70b52) (ReplayFast.packedGroup 6 0x5540b588b5165a48d40db404d803e0154029804d00ba0a7421285d50c0605da0f9c4e5243605520eac1d5016907c607c8e0c80e30f24890807083df13c409a41ed9d2a1af40f241e98bf216f42d681ed079201c48a284f92271079e0a6846883cb053405681b483c7161c02741d997a2349c0738d1883af04ac8c28374824f053491d4057804e018c093913100ad072e68e8d15034e3492093c58900a102be09384e3001e07240139131207a02ba093c127039312e4009404f809e049a0e3cb1901ba2c5a0e1d1a9085502ce1e180b283730f1405941b5878202ca0d5c3c70165069e1cc80b283430e8c059419b882e02ca0ccc40b0165065e1d080b2832b0e7c0594193875e02ca0b6c39d016505a61db80b282a30e6c059414d870202ca08bc49f016502de25280b2816b12f4283407187aa01c2050c4d700e100ae013802a8047009c011409380123e8a043c0090605019e03188d2807b1054059403581d600d426f90e6806b101c76180351d46045c03385cf0baa3e646c28e61008e00f47bd8087001202cc2de80930702028424f849b13122b3420f814b029902866c98e171bce337c0b482aa812727bc4c889dd06d2126c6c74087806a00246c28eb3014100f67bd849702a212dc25984b9001202cc1a28087012600f41c080a0807b02cc70e8d4d02d200f2050c98b0b4e278a043c0b3010e3abc1958313014202d454c89d902da278a05ac38113590286014827d1bf1021e2de899906ea02d430689a50a26063437d86fd07b6136c37686e5016e01c2033c03501d6101c03380870012181430585e9092e36140c084b901663f64178899906ea02d418e8313134a091c2d585d901420c5a043d165010d019e03385d30689024e56e89f1048e27a2033c0930c0a17940758083003a00d4033403d87ba343c01e8cce812703ac0418019088a0d0201ad039012600d48b282bc806b024c0c98d851d46045c11780eb1fb200d47bd829d0ba6101c28c81811d5e435c25b8071114600244cc837513be06546eb8adc832b02cc2778dd70012266417581f713b9064e049860a806b024c07584070166361404191650032007c30584b9006a064a049c5d51f323dec14e4065816601940dc809310ea097205ac009016a0dd20c9c00913320dd418980b5816a26920c8c0090319012602480b2831f162405d4185896e02ea0bdd157017505360a68de281bb15b4059409581ba02520bcc57712d505de11d80b282e3136403840b78862094c75c80b71c9d05be1b280b282db0da40a04033893602ca006c00d0065059e20780b282bf3934059415d8b12050a0a6cd8b051a333a02ec05d0165051e1af80b282830cec6ed4137a2be2b6a09ac4db00e104c68ec90a0825b0a841538a1a825700241894127800a02ea061c027017102b62b880b2811315d40594073882202ca038cae50b4e27fc2d2859f00e2002457489a705022af2038c07315ca2bac038830500122b8c75989a701662b5c0618089159501c654d801300e212e4039c131119501c605981270256013c7598ae300e2299c536807314ee105453981f715d501ce5338ea314e629d41b4825915d501c605680b302562b8c039812d1d66056c5bb886d172a3a8c5c9807115d502b6059812b15c601cc0968eb315d62ddc11580ac825b013c5b140738b3e01cc574412b824e018c009812b095e002444a80a3061904ae095812d15d504ae093812a825b04b427a80b30026125c0988009112a441c48582dd121a40e448485a7115d04c60938062825b049c03189068257018c4804127804e00244d3411f875a02ca08dc3a90165044e1da80b282230ec40594101801226ba07cc3a5016503a61de80b281cf0eac05940d986d202ca06bc57d21f902ce06c8ab3156e0dfc05980e91562035c81c83bf056e064c2d580e70996184439b84ed09d20a045578a85127e064426d8aac81cf0d3c1f780e681d302cc55880d70b4a2a9c15b83bf07de0a7206bc0d713ed0386830805081b313347518ab481af169c55840d580c6231a068ca210b4e2db2067c589036d033616d83448177002403188948173002444a4029866e00a205ac49f03c902560dd833d0cbe0252059c009133d00060008352815700042e04095800218e2047c0011de1023638e9244810b0dfc8c785c680eb167c588406d818a414c75880d680773acc1c34035806a172c1088454806b085c83e402f862a0ba2011c32b23520b1a005c27302dd0026011800900160fec554802f09d224fc55b800515263acc55584db006a138455782af02e204347578a84805f00241ff4023801600240028178801700240178a40801300242848023011a002c84e8a4700c622d48d085fb149e0e048ae803b01c2138426f8a43148a126c0c2403b89ae002200bc4df0cb5002e01d80170012427400282331ef6021c7fa90c1010a3b7c06c8e3b1b0a031400f827700160c1c44682fb127900ee01d8233000a005c00484b5023e125c011909d011e17dc26b80350a32138432d84f90a2a059c1bd923b06ca152a01dc00909be002430385e9000a427400b808f046601b408f4017801242740028233234212e41fd85fb00ea005c56e8ad1093600ac0c540178466002403a83fb09724274002801706f60e0404a832b0cb600ea04ac23300ea12e484e80aa802f08cc00480752342))) (q (q (ReplayFast.packedGroup 6 0xec09a8a81221201c4109403b800e22d40e48a4b000a29ac06c80550026125c0118a71085a110436d86bf0e0600ec2c58a7f046617e40a6851d247606d40dc852f09e613dc0cd8039807202aa02ac005000e29ac0118a710026125c7508605150229fc2f9804f89ea049a01dc0070ad20f940448ea114fd008e00380630075006601e8278800b004c2288004801f00b410f8078800b004c25b8019000a391c1a240058032003c0278589000a13942124005803205c40f18013000a12dc0078ebf00463e6c19481070b29008e107802280330d14027910709ce004c00284b7001e3afc15f82c100aa3e5c1ca8e8f1d1213940b88063041e10940378019039633bc4458d9a80ab013c1608013096e003c75f8341241601cc0b884e521b6083c212806f00a901ce0279131220e139c0098005096e0ce4099807880ab027c00c805480db05b4624402b805603a40c981a1187100ae0158c43034e313a015c11101f2386a011c023005501567108e4502d2315a029cc1f182a2f9c0498bf6805700ac6208c57034e3132015c02b022203e470c402b9c420654717402380c60062010c03d00e6274a00fc063000f0024013801f000e3acc44a4007800a0024036802707d6009c002801f1d7e008c19580530042001c00484e90706052c0b98c2c8043413400fc07d010201dc1fd801f20ce04fc004805300da001c0468055072a01fc0be802123a213a41f7802a804302041ca808d000e014c0108c2d1bf603e46fc40218102014c02a8077003e074c1fd800900da0e540138021029500ae029806d004e33fc0158923124e1784490408d80ee0fec00f808d1f1e0562046c0811f7201dc1fd801f0012014c03681d306de00841fd82fc8043001c09a8021186a07c47034081810201dc1fd801f000a0024029806d004e14c4751800700aa074c13f82cf011a02647e8836f026a00846d78c351bc2381c0fd8e0c81330014004805300da009c0a08dfb1bfe143c4dd408d803e01540e980771d460fec002806d004e0b3c004827d029646bc010813480ab015400f4077803e00240298027112a483403b405582b23f748f2401f804e002402a889507f601b4003801f0305015602980548103009c046407d800a01f200cc0192362245200cc4f9003101b6029806c80ff01fc0408c2f02263812040c151032a30ca03fcdfd185a046c6fc406da13a001c002806d234217ec25c8023065600241fd802709c20dbc0a58dfd185a046c1ca8df880db01b403ec023065501de03e8157013101b684e80c300da0bbc084807c80db030c84e920d00ab001c09e4021804e008413d89e08043009c27784f913d9001e013802101d6001a010c1ff004e3dec0109111024a3f6403681b28043009c01080079fb2001c04140219d660082015c00500460cac01380f119fe00244924021818a008429380b50141008602a83fb004e001428d807700422b34004802b00662782010c00500460cac013802080ef015403b80c50182061c0ac802d0ab10156062818105de06040138f7b000a008c195901100a633fc01380091239014e0118005004e04aa011c02300aa4594029405580fe01541fd8eaf003f043400f405580aa0024002802701e501fe01180e080ab3ac4029c0230085013627184e9084900d62c1904d0729008e01a80231d5e0b540fa8eb31d5e009c03f82d503ea419c06b4035804600d4026818900460b541768eaf00a600140138e61064d0136757803507f6008c08686070bfa007a01ac023001207fc917838880473abc08682d5000a180401a80d3004500d625991a1096e007a011c005004e00244ce82d505da07fc1c4817302c60cec19b8bdf004604f200fc009000a009c17089b1133a038c4d482af13450036006860a803313c4481400d803e13941fd8035009a162430385e7001a00641b98457043617740c5404d9ce200d430385e70032115c27384e50316404c803830a806b05c426f8ebf00260134040820f006a2a740098ebf153205c426f84e509de045c02a8603072a2c540a68e3280ab004c21280b91c8100d675f817109be083c00984e501fa00d421282c9019e059c02a8e411bda045c151405589e206fa01ac0fd1d7e05c426f820f07f6139430183950432015407d8d951b3a046c0cb8c0b006a366a02ac4f100a903f626f83fb00260dd2067cac500260b24067812d0549033e01e85a31bd6045c50a40b982ce00f4586408189ca0672026c4e502b9011e014815123b9007e272801f02ba011c30385e708b23afc9068edf0099011e22b801f0c0e17a4177818f03bd007e02384570292007a023d04b0031007e2728ebf089e115c7e1800d03e6007c10e826d0b1205ac0db401f89ca113c0068ebf03e6115c040816b019e02ea00ccebf09be139c272801f008e182c73a8019202609b407e4047a46a109200fc4e508b2139c006801f028a3afc009860b1cc23d4414e81c507f64834026401f89be11642738047003d013691780b8808f3afc02383fb03fe483491780c2808f181c2fd85e91d7e05c4107860b002600647358edf018a46a408e92290632075a010c12b2309007e0f0800d1d7e181c2fd80191f1a008200cc39500b9003626f84e5003e3afc0068459008e0e44026400d8096115c00c801b09ca007c006860680ab13bc126400d9d7e004c2f4800d0316) (ReplayFast.packedGroup 6 0x151400e801301460084009849705fe007c09a81b6803b167c0028ace801f3a5436d86bf0b3e079401e8ba080170154005800f01b22bdc005800f01b201b402991311d660b5c15a802f0026125c039850c801f01b402991311d66001400e800f1446169c5b7400f800a003c011401d800a014c02a913101a1002e029913100aa001400580d1000a014c898800b1d660074011c5a314390076036800b000a014c8988055029e003e002802f0026125c03985a3143d002e036805322620154759802f0006004c24b800f003a18142f9800b004625fc4b8804f1301008e001803d0046168c4964023805e000c009849703da168c497400b80da003c00e86050be6014c89880551d6600bc0058013092e47c436b86fb004600f42d1851313fa13d4504402395fe2bec0278ade803b0154759802f0016004c24b8569003a04541e584470bbe14bc57c8adb15ea01cc57b401d8ad201547598005005e000c0098497004625fc00e8178804700bc0018013092e00f42cf897912fa0b2c4b7400f80da014c89880551d6600bc001800b0026125c0038023001e15a430e8221003b1b6c36a86bf0dc2043c21685f9029a06d4234803d0c29003e011820100aa00bc001800b0026125c1738449001e1b6c00e86bf00d200940a381aa8047002c009849723e21b6c35f811500da014c89880551d6600bc038802b0be6006c3028023007a00c2011c569040201b402a8eb300a6015c0098497035601a402c802300ee35040ed837104fe1094310850507d2350c05f8d3e80ef0154759805300ae004c0be90671a2203bc1f784248047014c8988eb302b600bc0018007000a0ccc7c7889d113e492c0c182bf04ca419c74d802280e3004c24b800b23e21b6c35f86d50e6604fc038820100fa007403480b300da014c8988eb300ee04da00ec053005e000c0c1801d00f101f609f800b0026125c8f886db0c3e1afc100806d00a644c402a8eb3005e000c2b481ab036a01a40c1801d24960a7c03b8add24b6167c2e685ad170d01de36b86fb0026125c232851280e3002c036805322620154759803d24b60d0418e8f1f006328f41048bac8057002c009849723e21b54370806d00a644c402a8eb3006210b4015846c8063496c2cf82b4805700bc0058013092e10b4235814d09ea28ec1048baa801f004c0be817f1d66014c017800504ea01e40078031113a00aa036c0532262014c02b8055012d003e0c18eb3005e003c0ec8d2717a23ee40b48d10801f014c8988eb300aa015c017800704fe003c0ac4055a07a014a012c01303023acc029802500aa40f430285f300a644c40028057005e004c24b806d00ee01c41b18fb924b601f45b68ba906b2049a03ecaff0c0a17cc002802f0026125c27a807d01ba068491d8b7080fb347c2d3814d147101de029913100da01c492d8af70c0a17cc0299131000a004c24b812f20b2036436a8d170dc206841aa407180a6015c578406d80a6015c01e809680ab49340294025868a014c1198025007a002c00282c100aa0454569405580a608cc0128003007a2532029c007017600240e489a900a6002401780030016004c24b8005134626c44d6891d00c213d40a68e9d2235014e0048eb3134900de27a81e6805f441c75181010b3e441c016c009135500960578003001600141998acd022a2562011c3df0ade402c3378693010d00760038005003a00b409d402180c6244200dc5f50bee2b72001c00309d2138c2128023068a13a40b284e31cda000c00480251d66006c4d780212312004c003817d043243ec00380630012068c144828f035a014c04e8c9f1962322c0498cbe80370d140118e6d09d20594271802500363acc00380630012068c00280130666441c159826b019a02c40be839506ee00ac0178c3d00da3162017c037005e337201bc0f901ce33c4017c03700e100960038005017609ac8c94023868a001c03b82b30176008c03b834506823acc0128291035e06c40c181d102060c6c84f402580260d0403b8023004a05f400184e909c60d1415981a3001200141b7842506660152012c1b3030600bc8b94023868a01dc15c82b30682004c01282350106008c053831522e501564d7814b0042015203bc00309d2050a038cf3902c206f46a94055987a35042438d8c8037006c1a08eb3024636040c1400389d2001c0018055013602ea02aceb3207a00ee00489a4800740e400140239ef646d2001c0030b120642001c45b004640e481e8ea3045e001c10c800301ee0632001c345058a0d0481e86050bd204c40098f7b0302000c0654023800a0704009400b8046001c038903d0232001c02a81c9149600ec038903d010a441c0028013092e002c03b8a6514be07b45314077800e01540e48a4b001601c488380050026125c2d08a6b14fe17e40a6923b09ea2a02038c0090076001c4ca85a5132d002e01d8007000a002c0ba406f800e02ea01dc4e90076001c0388ea314f616f401d8023000e29f4270806f149501c601d8007000a29a401d8023000e29bc49a8a7914fa04840a6807109c2292a038c42d0026125c27a91fb0dc61b5c3768071088501ce01e82ca80e3069409a40578392015a037ca6f017a29ea01dc03b207a001c004899280ab001c07a403b8b3e001c00f88b50392292c00280230026125c5388a6b085a036422086d50e66)) (q (ReplayFast.packedGroup 6 0x340178001004612cc00d92590002125c27a800700e6053491d80d915ed001e57a8001092e036400c8008800b0034017800b0002008c259801b0006003c00284970022016400381290b12004c06c805311ee1b5c88d84e9009d004e2c48044800f000424b8007149600ac01384f5029a036491d40118002008c006801101b200142598003005e125c0098ad91d2a1b6c2d386bf14022bbc1a583bf01ba101c0da40138002008c006801101b2002c00285890966125c02285a51576002c0088001004612cc24b800d000a162406c804501910046006802f0016000401184b30036000c24b800715b62bd45768a4d029a13d4179923b129205bc2748ac0801b003c009400b800e018c00280010016004400691570bfa2b82008cb8709662462006c03f0966167c5c5400b8002002c25b88d48017002c0a685f90006000424b8af915aa03642d2923b158e015c09a400b805e2bf2004d0431d2900160008007030a000c0008497000e002405d8079001600b425980d900763a5421686d50dc2167c4d78ea30042001403080368007000425c80510006162400084b9003d000e00084b900dd000682680030002001c737803b000a005430580350c0e00b40a685e900220034005803301b2196c70b4011800a00ec0a6800900f2045c27a8e330022141470281cf063201da00ac0010cc9001600489ac80070084000d04d000201640018e750c0e179400280011cea0092002c01503d201d2000d235002e01b4000810b0009005e8268e75246a0e5400b91dd005200740188fd5070a118492e4031803a01ec00080051cea0e5400b8047246a001c00686070bd20bf40a08065063201348339113030d00760008005246a007488e80c50215007600b91dd003a003427081ea803b0004002923524422f4c91781b6802f00040028e75246a03b400b92210b76117c30385e50b29005e19a80030002001491a84e104fe44745e9922f0149000e0008005246a001c00b80670006182c84e8adf001a020c00e91dd04de089c88e401da46a000c000800500da4172001c007246a019c00b8001000a09fc0018ebf1f3a4472001c00315e22b4c05b805b23b9005e91a801c800341342038e75246a001c0318001002e146c30584e10c0e0e5400684e3014217a402e901324ba09bc04181d500fe02048ee807100a6017a00bc017010e2bc200bc0310116101c01e8adf029a045c27a8011002e0cdc00e40118022092a00bc39500fd000673a9235002e0004044803195de006601e8afa8003001c91a8407002e01a473a80851f72018c11980df0002006470281bb066e00c40248c4b00d609ac7198d9307ee00e2018d0071f1238d46df807d033202b40474019846648d473a80171f72001c042800100d208e4021806d0afa00c402085bb0096031c20c40019bce0cec00085bb1c6d00066f3840707f20e2c00c80550a1e000471980111c090216042925c81172bcc01e8afe8113053492e4087807a0732042c11724b1020e01981388103019403f405f9c3e344c70b8de519aa017c1fa81a9012901fe03f8e051c16069c6fe407f80fe380c0a88dfa80ff047c0cb8df880d3018c03388b5007a01a202bc4ef09f22bca029c05701b205bc02940038006070a03ec003038d0196001806480f3000c1ba407780060c4a03ac00302a501c600180e480db000c8d440698006460202cc0031531015e0018a9680ab000c40b405380062c2a027c00312b5010e001832a8083000c166403180060cba015c00314ad009e0018a54803b000c551401980062c4a00ac0031549004e0098acf0b4a13a455c401380262502002c005001e00541568ad3077e0072007c00f0045005601180050016003e25b800c800b002400380051326003c1df8040801f001c0458005801e0054002400fa20e00640118005004e12e4019802b15fa2be406c800e805700cc2cf8af500e62bb2013c019000a00cc22d83951c5a05340cf4019800a005414d8005004642748bf85450b7a167c5768af5016e00640f78104802b002419f40058012005401389af000a2692013c015004e00141df8adb0b4e27f2013c023002a3acc56f4015806610b40138023001200ac8308031002a2bfc57885f7055e13d417285130df61b5c3908e950a562bda00ac02320c20efc00a80330bae16ac12380fe8063000c01190610012001c4d7899906ea456c123402b806615a401889af1d4626ac01589ac806315a401985890b0e2bec57b802b81b2053474a86bd0369009e0018031004600ac2598027153100c600480030bf63aec4ce402b9cde4134001802b15320e54716814d154100ae001802b00623afc84e8a97016e01d4589403180062a64019800d152d00ae00180230012001c75180051532009c91a802b022e00cc04883748057000c54c89bf029a38b47dc800d04fa387a013c003092e12dc54b8a9f01b23a5436d86bf004a03740af402580062a82011c0070176007c2c48042803f007c05440218006001c4cc40138026000c56681dd152d00762f58ace8027002c00980db0271004e01380d4801700244d14005800e17f4759817a8007000c0298057000a002c00980a3000e00740318916803b0014029801300ae002c05180030b4e007c89888b28007167c001800b00a6015c003803d0041000e001800b00a6015c00280070f72) (ReplayFast.packedGroup 0 0x401184b3000a4974001800b000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27536 : (runProg 6 (evenMask 217) (s27536,get4 s27536 0) p27536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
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
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2881 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3989 := (m.poolC true [11, 26] [2] 0 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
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
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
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
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h16 h23 h27 h28 h46 h54 h64 h80 h87 h91 h94 h100 h103 h114 h117 h124 h127 h128
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u53 := (R u117 Z2719 117)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u60 := (R u124 Z3071 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u30 := (R u62 (R u54 Z3192 54) 62)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have u110 := (R (R u126 (R (R (R (R Z3210 u94 94) u118 118) u122 122) u125 125) 126) u128 128)
  have good : Claims4 f s27536 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4391,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R (R Z5215 u27 27) u91 91),Z864,Z864⟩,⟨(R u7 Z1995 7),Z6798,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u124 Z3105 124),Z7774,(R u124 Z3105 124),(R u124 Z3105 124)⟩⟩,⟨⟨(R Z189 u100 100),(R Z4682 u114 114),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R Z1049 u23 23) u53 53),(R Z5416 u127 127),(R (R Z1049 u23 23) u53 53),(R (R Z1049 u23 23) u53 53)⟩,⟨Z2230,Z6903,Z2230,Z2230⟩,Z3548⟩,⟨⟨(R u65 Z424 65),Z4868,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R u28 (R Z1418 u27 27) 28) u60 60),(R Z5571 u127 127),(R (R u28 (R Z1418 u27 27) 28) u60 60),(R (R u28 (R Z1418 u27 27) 28) u60 60)⟩,⟨(R Z2449 u103 103),Z7060,(R Z2449 u103 103),(R Z2449 u103 103)⟩,Z3763⟩,⟨⟨Z587,(R Z5055 u127 127),Z587,Z587⟩,⟨Z1773,Z5799,Z1773,Z1773⟩,⟨(R Z2692 u60 60),Z7499,(R Z2692 u60 60),(R Z2692 u60 60)⟩,Z4083⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4483 u100 100),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z916 u114 114),Z5274,(R Z916 u114 114),(R Z916 u114 114)⟩,⟨Z2071,Z6825,Z2071,Z2071⟩,⟨Z3351,Z7809,Z3351,Z3351⟩⟩,⟨⟨Z270,Z4763,Z270,Z270⟩,⟨Z1193,(R (R Z5438 u27 27) u91 91),Z1193,Z1193⟩,⟨Z2249,Z6929,Z2249,Z2249⟩,Z3606⟩,⟨⟨Z476,Z4911,Z476,Z476⟩,⟨Z1569,(R Z5655 u100 100),Z1569,Z1569⟩,⟨(R u121 Z2547 121),Z7158,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3835⟩,⟨⟨Z651,(R (R Z5091 u27 27) u91 91),Z651,Z651⟩,⟨Z1823,(R (R Z5842 u114 114) u127 127),Z1823,Z1823⟩,⟨(R u62 (R u54 Z2786 54) 62),Z7580,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩,Z4178⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4542,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,(R (R (R Z5315 u27 27) u91 91) u100 100),Z977,Z977⟩,⟨(R (R Z2157 u46 46) u58 58),Z6860,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3422,Z7843,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4800 u27 27) u91 91),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1226,(R (R (R Z5458 u27 27) u91 91) u114 114),Z1226,Z1226⟩,⟨(R (R Z2316 u46 46) u61 61),Z6979,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3661⟩,⟨⟨Z500,(R (R Z4956 u27 27) u91 91),Z500,Z500⟩,⟨(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R Z5686 u100 100) u127 127),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1655 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2642,Z7267,Z2642,Z2642⟩,Z3975⟩,⟨⟨(R u7 Z719 7),(R Z5126 u127 127),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1839,Z6726,Z1839,Z1839⟩,⟨Z2884,Z7615,Z2884,Z2884⟩,Z4283⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4598 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1000,(R Z5367 u114 114),Z1000,Z1000⟩,⟨Z2198,Z6884,Z2198,Z2198⟩,Z3473⟩,⟨⟨(R u7 Z344 7),Z4833,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1288,(R (R (R Z5480 u27 27) u91 91) u127 127),Z1288,Z1288⟩,⟨(R u126 (R u110 Z2388 110) 126),Z7019,(R u126 (R u110 Z2388 110) 126),(R u126 (R u110 Z2388 110) 126)⟩,Z3716⟩,⟨⟨(R u16 Z551 16),(R Z4994 u100 100),(R u16 Z551 16),(R u16 Z551 16)⟩,⟨Z1706,Z5761,Z1706,Z1706⟩,⟨Z2661,Z7366,Z2661,Z2661⟩,Z4018⟩,⟨⟨(R u16 Z779 16),Z5158,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1931,Z6755,Z1931,Z1931⟩,⟨(R u57 Z2947 57),Z7702,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R (R (R Z4345 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4419 u127 127),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z882,(R (R (R Z5221 u27 27) u91 91) u127 127),Z882,Z882⟩,⟨Z2035,Z6802,Z2035,Z2035⟩,⟨(R u124 (R (R Z3121 u92 92) u122 122) 124),Z7780,(R u124 (R (R Z3121 u92 92) u122 122) 124),(R u124 (R (R Z3121 u92 92) u122 122) 124)⟩⟩,⟨⟨Z194,Z4734,Z194,Z194⟩,⟨Z1076,(R (R Z5422 u27 27) u91 91),Z1076,Z1076⟩,⟨Z2235,Z6911,Z2235,Z2235⟩,Z3569⟩,⟨⟨(R u65 Z431 65),(R Z4877 u114 114),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1461,(R (R Z5592 u100 100) u114 114),Z1461,Z1461⟩,⟨Z2454,Z7091,Z2454,Z2454⟩,Z3789⟩,⟨⟨(R (R Z597 u80 80) u92 92),Z5063,(R (R Z597 u80 80) u92 92),(R (R Z597 u80 80) u92 92)⟩,⟨Z1789,(R Z5810 u127 127),Z1789,Z1789⟩,⟨(R u124 Z2710 124),Z7536,(R u124 Z2710 124),(R u124 Z2710 124)⟩,(R Z4099 u114 114)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4490 u100 100) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z943 u23 23) u27 27),(R Z5284 u127 127),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R (R Z2079 u100 100) u103 103),Z6837,(R (R Z2079 u100 100) u103 103),(R (R Z2079 u100 100) u103 103)⟩,⟨Z3359,Z7818,Z3359,Z3359⟩⟩,⟨⟨Z292,(R Z4772 u100 100),Z292,Z292⟩,⟨(R Z1203 u23 23),(R (R (R Z5444 u27 27) u91 91) u100 100),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z2257,Z6952,Z2257,Z2257⟩,Z3613⟩,⟨⟨Z481,Z4921,Z481,Z481⟩,⟨(R (R Z1600 u87 87) u91 91),(R Z5660 u100 100),(R (R Z1600 u87 87) u91 91),(R (R Z1600 u87 87) u91 91)⟩,⟨Z2564,Z7167,Z2564,Z2564⟩,Z3854⟩,⟨⟨(R u16 Z663 16),(R (R Z5095 u27 27) u91 91),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1827,(R Z5854 u114 114),Z1827,Z1827⟩,⟨(R u62 (R u54 Z2792 54) 62),Z7586,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,(R Z4206 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4555,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u28 Z981 28),(R (R Z5319 u27 27) u91 91),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6864,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3428,Z7850,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4804 u27 27) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R Z1230 u87 87),(R (R Z5464 u27 27) u91 91),(R Z1230 u87 87),(R Z1230 u87 87)⟩,⟨(R u110 Z2323 110),Z7003,(R u110 Z2323 110),(R u110 Z2323 110)⟩,Z3670⟩,⟨⟨(R Z517 u27 27),(R (R (R Z4960 u27 27) u91 91) u114 114),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u1 Z1663 1),(R (R Z5693 u100 100) u114 114),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2646,Z7274,Z2646,Z2646⟩,Z3986⟩,⟨⟨(R u7 Z725 7),(R Z5131 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1871,Z6734,Z1871,Z1871⟩,⟨(R u54 Z2894 54),Z7623,(R u54 Z2894 54),(R u54 Z2894 54)⟩,(R (R Z4318 u27 27) u91 91)⟩⟩,⟨⟨⟨Z141,(R Z4619 u127 127),Z141,Z141⟩,⟨Z1008,(R Z5376 u114 114),Z1008,Z1008⟩,⟨Z2210,Z6889,Z2210,Z2210⟩,Z3498⟩,⟨⟨(R u71 Z366 71),(R Z4841 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1313 u30 30) u58 58),(R (R Z5485 u27 27) u91 91),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R u126 (R u110 Z2394 110) 126),Z7024,(R u126 (R u110 Z2394 110) 126),(R u126 (R u110 Z2394 110) 126)⟩,Z3722⟩,⟨⟨Z555,(R Z5015 u114 114),Z555,Z555⟩,⟨Z1726,Z5769,Z1726,Z1726⟩,⟨Z2666,Z7378,Z2666,Z2666⟩,Z4023⟩,⟨⟨(R u1 Z814 1),Z5173,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u110 Z1952 110),Z6760,(R u110 Z1952 110),(R u110 Z1952 110)⟩,⟨(R u121 Z2957 121),Z7719,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R Z4350 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4439,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z895,(R Z5255 u100 100),Z895,Z895⟩,⟨Z2042,Z6810,Z2042,Z2042⟩,⟨(R (R Z3233 u61 61) u64 64),Z7791,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4745 u114 114),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1105,(R (R Z5428 u27 27) u91 91),Z1105,Z1105⟩,⟨Z2239,Z6918,Z2239,Z2239⟩,Z3583⟩,⟨⟨Z453,(R Z4883 u114 114),Z453,Z453⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5632 u114 114),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u16 Z2472 16),Z7147,(R u16 Z2472 16),(R u16 Z2472 16)⟩,Z3818⟩,⟨⟨Z615,Z5068,Z615,Z615⟩,⟨(R (R Z1813 u100 100) u103 103),Z5820,(R (R Z1813 u100 100) u103 103),(R (R Z1813 u100 100) u103 103)⟩,⟨(R u117 Z2761 117),Z7547,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4139⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4511 u100 100) u127 127),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z969 u87 87) u91 91),(R Z5297 u127 127),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u57 Z2095 57),Z6851,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3376,Z7825,Z3376,Z3376⟩⟩,⟨⟨Z296,(R Z4778 u114 114),Z296,Z296⟩,⟨Z1208,(R (R (R (R Z5448 u27 27) u91 91) u100 100) u114 114),Z1208,Z1208⟩,⟨(R u124 Z2274 124),Z6966,(R u124 Z2274 124),(R u124 Z2274 124)⟩,Z3642⟩,⟨⟨Z486,(R (R Z4937 u27 27) u91 91),Z486,Z486⟩,⟨(R (R (R Z1605 u87 87) u91 91) u127 127),(R Z5667 u100 100),(R (R (R Z1605 u87 87) u91 91) u127 127),(R (R (R Z1605 u87 87) u91 91) u127 127)⟩,⟨Z2613,Z7223,Z2613,Z2613⟩,Z3875⟩,⟨⟨(R u110 Z696 110),(R (R (R Z5101 u27 27) u91 91) u127 127),(R u110 Z696 110),(R u110 Z696 110)⟩,⟨Z1831,Z6713,Z1831,Z1831⟩,⟨(R (R Z2848 u23 23) u53 53),Z7605,(R (R Z2848 u23 23) u53 53),(R (R Z2848 u23 23) u53 53)⟩,(R (R Z4254 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4567 u114 114),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z985 28),(R (R Z5324 u27 27) u91 91),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u110 Z2173 110),Z6868,(R u110 Z2173 110),(R u110 Z2173 110)⟩,Z3446⟩,⟨⟨(R u16 (R u7 Z336 7) 16),(R (R Z4808 u27 27) u91 91),(R u16 (R u7 Z336 7) 16),(R u16 (R u7 Z336 7) 16)⟩,⟨Z1235,(R (R Z5468 u27 27) u91 91),Z1235,Z1235⟩,⟨Z2336,Z7010,Z2336,Z2336⟩,Z3694⟩,⟨⟨(R Z540 u91 91),Z4969,(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u65 Z1692 65),Z5714,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2651,Z7283,Z2651,Z2651⟩,(R (R Z3992 u27 27) u91 91)⟩,⟨⟨(R u71 Z748 71),Z5138,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1897 u53 53),Z6743,(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨Z2911,Z7628,Z2911,Z2911⟩,(R (R (R Z4324 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨Z163,(R Z4646 u127 127),Z163,Z163⟩,⟨(R Z1017 u92 92),Z5387,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨Z2217,Z6894,Z2217,Z2217⟩,Z3505⟩,⟨⟨Z387,Z4852,Z387,Z387⟩,⟨(R (R Z1339 u94 94) u122 122),(R (R Z5491 u27 27) u91 91),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨Z2404,Z7029,Z2404,Z2404⟩,Z3739⟩,⟨⟨(R u28 Z562 28),Z5026,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R Z1760 u100 100),Z5780,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2672,Z7390,Z2672,Z2672⟩,(R Z4046 u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z5186 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1973 u118 118),Z6766,(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7728,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R Z4360 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4467 u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z912 u114 114),Z5263,(R Z912 u114 114),(R Z912 u114 114)⟩,⟨Z2052,Z6815,Z2052,Z2052⟩,⟨Z3322,Z7800,Z3322,Z3322⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4756 u100 100),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5434 u27 27) u91 91),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨Z2243,Z6924,Z2243,Z2243⟩,Z3591⟩,⟨⟨Z467,(R (R Z4893 u114 114) u127 127),Z467,Z467⟩,⟨(R (R Z1496 u94 94) u125 125),Z5644,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u110 Z2491 110),Z7153,(R u110 Z2491 110),(R u110 Z2491 110)⟩,Z3824⟩,⟨⟨Z641,(R Z5087 u127 127),Z641,Z641⟩,⟨Z1819,(R Z5831 u127 127),Z1819,Z1819⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z7557,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩,Z4162⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4523,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z973,Z5304,Z973,Z973⟩,⟨(R u121 Z2125 121),Z6856,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3386,Z7830,Z3386,Z3386⟩⟩,⟨⟨(R u7 Z308 7),Z4788,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1222,(R (R Z5454 u27 27) u91 91),Z1222,Z1222⟩,⟨(R u124 Z2287 124),Z6974,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3649⟩,⟨⟨Z490,Z4949,Z490,Z490⟩,⟨(R u16 Z1614 16),(R Z5673 u100 100),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2623,Z7244,Z2623,Z2623⟩,Z3883⟩,⟨⟨(R u16 (R u7 Z710 7) 16),Z5118,(R u16 (R u7 Z710 7) 16),(R u16 (R u7 Z710 7) 16)⟩,⟨Z1835,Z6718,Z1835,Z1835⟩,⟨(R u117 Z2852 117),Z7609,(R u117 Z2852 117),(R u117 Z2852 117)⟩,Z4274⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4590,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z989,(R Z5352 u100 100),Z989,Z989⟩,⟨(R Z2186 u122 122),Z6876,(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3469⟩,⟨⟨(R u7 Z340 7),Z4818,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u121 Z1271 121),(R (R Z5474 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 (R u110 Z2380 110) 126),Z7014,(R u126 (R u110 Z2380 110) 126),(R u126 (R u110 Z2380 110) 126)⟩,Z3710⟩,⟨⟨(R Z545 u91 91),Z4984,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u65 Z1700 65),Z5744,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2657,Z7288,Z2657,Z2657⟩,Z4007⟩,⟨⟨(R u16 Z771 16),Z5148,(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R Z1919 u103 103),Z6750,(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R (R Z2926 u118 118) u128 128),Z7656,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩,(R (R Z4332 u27 27) u91 91)⟩⟩,⟨⟨⟨Z179,Z4662,Z179,Z179⟩,⟨(R Z1022 u92 92),(R Z5403 u114 114),(R Z1022 u92 92),(R Z1022 u92 92)⟩,⟨Z2223,Z6898,Z2223,Z2223⟩,Z3524⟩,⟨⟨(R u65 Z415 65),Z4861,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u28 Z1408 28),(R (R (R (R Z5498 u27 27) u91 91) u114 114) u127 127),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2413,Z7048,Z2413,Z2413⟩,Z3758⟩,⟨⟨(R u28 Z566 28),(R Z5042 u114 114),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R (R Z1764 u100 100) u114 114),Z5791,(R (R Z1764 u100 100) u114 114),(R (R Z1764 u100 100) u114 114)⟩,⟨Z2685,Z7494,Z2685,Z2685⟩,(R (R Z4063 u27 27) u91 91)⟩,⟨⟨(R u65 Z851 65),(R (R Z5211 u27 27) u91 91),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),Z6775,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3032 57),Z7769,(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R Z4375 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4392,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z875,(R (R (R Z5216 u27 27) u91 91) u114 114),Z875,Z875⟩,⟨(R u7 Z1996 7),Z6799,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u124 (R Z3118 u122 122) 124) u128 128),Z7777,(R (R u124 (R Z3118 u122 122) 124) u128 128),(R (R u124 (R Z3118 u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z190 u100 100),(R (R Z4690 u114 114) u127 127),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u117 Z1058 117),(R (R Z5418 u27 27) u91 91),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2232,Z6905,Z2232,Z2232⟩,Z3550⟩,⟨⟨(R u65 Z427 65),Z4869,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R u28 (R Z1419 u27 27) 28) u60 60),(R Z5587 u100 100),(R (R u28 (R Z1419 u27 27) 28) u60 60),(R (R u28 (R Z1419 u27 27) 28) u60 60)⟩,⟨(R (R Z2451 u103 103) u127 127),Z7061,(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,Z3780⟩,⟨⟨(R (R Z593 u80 80) u92 92),(R (R Z5058 u27 27) u91 91),(R (R Z593 u80 80) u92 92),(R (R Z593 u80 80) u92 92)⟩,⟨Z1779,(R Z5802 u114 114),Z1779,Z1779⟩,⟨(R u124 Z2697 124),Z7520,(R u124 Z2697 124),(R u124 Z2697 124)⟩,Z4087⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4485 u100 100),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z938 u23 23) u27 27),(R Z5276 u127 127),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z2076,Z6831,Z2076,Z2076⟩,⟨Z3353,Z7810,Z3353,Z3353⟩⟩,⟨⟨Z271,(R Z4767 u127 127),Z271,Z271⟩,⟨Z1195,(R (R Z5440 u27 27) u91 91),Z1195,Z1195⟩,⟨Z2251,Z6931,Z2251,Z2251⟩,Z3609⟩,⟨⟨Z477,Z4912,Z477,Z477⟩,⟨(R (R Z1574 u23 23) u27 27),(R Z5656 u100 100),(R (R Z1574 u23 23) u27 27),(R (R Z1574 u23 23) u27 27)⟩,⟨(R u121 Z2548 121),Z7163,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3837⟩,⟨⟨Z652,(R (R Z5092 u27 27) u91 91),Z652,Z652⟩,⟨Z1824,Z5844,Z1824,Z1824⟩,⟨(R u62 (R u54 Z2787 54) 62),Z7581,(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩,Z4179⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4550 u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u28 Z978 28),(R (R Z5316 u27 27) u91 91),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6861,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3424,Z7844,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4801 u27 27) u91 91) u100 100),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1227,(R (R Z5459 u27 27) u91 91),Z1227,Z1227⟩,⟨(R (R Z2318 u46 46) u61 61),Z6986,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3663⟩,⟨⟨Z506,(R (R Z4957 u27 27) u91 91),Z506,Z506⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R Z5687 u100 100) u114 114),(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,⟨Z2643,Z7269,Z2643,Z2643⟩,Z3976⟩,⟨⟨(R u7 Z720 7),(R Z5127 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1840,Z6727,Z1840,Z1840⟩,⟨Z2885,Z7616,Z2885,Z2885⟩,(R Z4291 u114 114)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4602,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1002,Z5368,Z1002,Z1002⟩,⟨Z2204,Z6885,Z2204,Z2204⟩,Z3475⟩,⟨⟨(R u71 Z361 71),(R Z4838 u100 100),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u28 Z1290 28),(R (R Z5481 u27 27) u91 91),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u126 (R u110 Z2390 110) 126),Z7020,(R u126 (R u110 Z2390 110) 126),(R u126 (R u110 Z2390 110) 126)⟩,Z3718⟩,⟨⟨(R u28 (R u16 Z552 16) 28),(R Z4995 u100 100),(R u28 (R u16 Z552 16) 28),(R u28 (R u16 Z552 16) 28)⟩,⟨Z1712,(R Z5762 u114 114),Z1712,Z1712⟩,⟨Z2662,Z7370,Z2662,Z2662⟩,Z4019⟩,⟨⟨(R u16 Z780 16),(R Z5159 u114 114),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u54 Z1936 54),Z6756,(R u54 Z1936 54),(R u54 Z1936 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7705,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R (R (R Z4346 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4420 u127 127),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z885,Z5238,Z885,Z885⟩,⟨Z2036,Z6803,Z2036,Z2036⟩,⟨(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),Z7787,(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3123 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4735,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1077,(R (R Z5424 u27 27) u91 91),Z1077,Z1077⟩,⟨Z2236,Z6912,Z2236,Z2236⟩,Z3570⟩,⟨⟨Z436,Z4878,Z436,Z436⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z5602 u114 114),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2459,Z7124,Z2459,Z2459⟩,Z3795⟩,⟨⟨(R (R Z598 u80 80) u92 92),Z5064,(R (R Z598 u80 80) u92 92),(R (R Z598 u80 80) u92 92)⟩,⟨Z1790,(R Z5815 u127 127),Z1790,Z1790⟩,⟨(R (R Z2715 u100 100) u114 114),Z7539,(R (R Z2715 u100 100) u114 114),(R (R Z2715 u100 100) u114 114)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4494 u100 100),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z964 u87 87) u91 91),(R Z5291 u127 127),(R (R Z964 u87 87) u91 91),(R (R Z964 u87 87) u91 91)⟩,⟨(R (R Z2081 u100 100) u103 103),Z6838,(R (R Z2081 u100 100) u103 103),(R (R Z2081 u100 100) u103 103)⟩,⟨Z3372,Z7820,Z3372,Z3372⟩⟩,⟨⟨Z293,Z4773,Z293,Z293⟩,⟨(R Z1205 u23 23),(R (R (R Z5445 u27 27) u91 91) u100 100),(R Z1205 u23 23),(R Z1205 u23 23)⟩,⟨Z2260,Z6953,Z2260,Z2260⟩,Z3620⟩,⟨⟨Z482,Z4927,Z482,Z482⟩,⟨(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R Z5662 u100 100) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127),(R (R (R Z1601 u87 87) u91 91) u127 127)⟩,⟨(R u54 Z2566 54),Z7168,(R u54 Z2566 54),(R u54 Z2566 54)⟩,Z3861⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R (R Z5096 u27 27) u91 91) u114 114),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1828,(R (R Z5856 u114 114) u127 127),Z1828,Z1828⟩,⟨Z2825,Z7598,Z2825,Z2825⟩,Z4214⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4559,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z982,(R (R Z5320 u27 27) u91 91),Z982,Z982⟩,⟨(R u110 Z2163 110),Z6865,(R u110 Z2163 110),(R u110 Z2163 110)⟩,⟨Z3430,Z7852,Z3430,Z3430⟩⟩,⟨⟨(R (R (R u71 Z333 71) u87 87) u103 103),(R (R Z4805 u27 27) u91 91),(R (R (R u71 Z333 71) u87 87) u103 103),(R (R (R u71 Z333 71) u87 87) u103 103)⟩,⟨(R Z1231 u87 87),(R (R Z5465 u27 27) u91 91),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u110 Z2325 110),Z7005,(R u110 Z2325 110),(R u110 Z2325 110)⟩,Z3689⟩,⟨⟨(R Z518 u27 27),(R (R Z4961 u27 27) u91 91),(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u1 Z1666 1),(R (R Z5695 u100 100) u114 114),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2647,Z7276,Z2647,Z2647⟩,(R (R Z3989 u27 27) u91 91)⟩,⟨⟨(R u71 Z742 71),(R (R Z5132 u100 100) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1893,Z6739,Z1893,Z1893⟩,⟨Z2897,Z7624,Z2897,Z2897⟩,(R (R Z4319 u27 27) u91 91)⟩⟩,⟨⟨⟨Z156,Z4623,Z156,Z156⟩,⟨Z1009,Z5379,Z1009,Z1009⟩,⟨Z2212,Z6890,Z2212,Z2212⟩,Z3500⟩,⟨⟨(R u71 Z367 71),(R Z4842 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1322,(R (R (R Z5487 u27 27) u91 91) u127 127),Z1322,Z1322⟩,⟨(R u110 Z2396 110),Z7025,(R u110 Z2396 110),(R u110 Z2396 110)⟩,Z3733⟩,⟨⟨(R u28 Z556 28),Z5018,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨Z1729,(R Z5773 u127 127),Z1729,Z1729⟩,⟨Z2667,Z7379,Z2667,Z2667⟩,(R Z4026 u114 114)⟩,⟨⟨(R u1 Z817 1),Z5175,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u110 Z1955 110),Z6761,(R u110 Z1955 110),(R u110 Z1955 110)⟩,⟨(R u121 Z2961 121),Z7723,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4351 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4443,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z901,(R (R Z5257 u100 100) u127 127),Z901,Z901⟩,⟨Z2044,Z6811,Z2044,Z2044⟩,⟨(R (R Z3234 u61 61) u64 64),Z7795,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4748,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1114,(R (R (R Z5431 u27 27) u91 91) u100 100),Z1114,Z1114⟩,⟨Z2240,Z6919,Z2240,Z2240⟩,Z3585⟩,⟨⟨Z456,Z4886,Z456,Z456⟩,⟨Z1485,Z5635,Z1485,Z1485⟩,⟨(R (R Z2475 u46 46) u64 64),Z7148,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3821⟩,⟨⟨Z621,(R (R Z5073 u27 27) u91 91),Z621,Z621⟩,⟨(R (R Z1814 u100 100) u103 103),(R Z5823 u114 114),(R (R Z1814 u100 100) u103 103),(R (R Z1814 u100 100) u103 103)⟩,⟨(R u117 Z2764 117),Z7548,(R u117 Z2764 117),(R u117 Z2764 117)⟩,(R Z4142 u100 100)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4515,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z970,(R Z5298 u114 114),Z970,Z970⟩,⟨(R u121 Z2112 121),Z6852,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3382,Z7827,Z3382,Z3382⟩⟩,⟨⟨Z298,Z4781,Z298,Z298⟩,⟨Z1219,(R (R (R Z5449 u27 27) u91 91) u100 100),Z1219,Z1219⟩,⟨(R u124 Z2278 124),Z6967,(R u124 Z2278 124),(R u124 Z2278 124)⟩,Z3644⟩,⟨⟨Z487,(R Z4940 u100 100),Z487,Z487⟩,⟨Z1606,(R Z5669 u100 100),Z1606,Z1606⟩,⟨Z2616,Z7224,Z2616,Z2616⟩,Z3880⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z5115 u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1832,Z6714,Z1832,Z1832⟩,⟨(R (R Z2849 u23 23) u53 53),Z7606,(R (R Z2849 u23 23) u53 53),(R (R Z2849 u23 23) u53 53)⟩,(R Z4266 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4570,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z986,(R (R (R Z5326 u27 27) u91 91) u127 127),Z986,Z986⟩,⟨(R u110 Z2175 110),Z6869,(R u110 Z2175 110),(R u110 Z2175 110)⟩,Z3449⟩,⟨⟨(R u7 Z337 7),(R (R Z4810 u27 27) u91 91),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u57 Z1242 57),(R (R Z5470 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2339,Z7011,Z2339,Z2339⟩,Z3696⟩,⟨⟨Z541,Z4971,Z541,Z541⟩,⟨(R u65 Z1694 65),(R Z5724 u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2652,Z7284,Z2652,Z2652⟩,Z3999⟩,⟨⟨(R u71 Z749 71),Z5141,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u117 Z1903 117),Z6744,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2914,Z7629,Z2914,Z2914⟩,(R (R Z4326 u27 27) u91 91)⟩⟩,⟨⟨⟨Z164,(R Z4647 u127 127),Z164,Z164⟩,⟨(R Z1018 u92 92),(R Z5391 u114 114),(R Z1018 u92 92),(R Z1018 u92 92)⟩,⟨Z2219,Z6895,Z2219,Z2219⟩,Z3506⟩,⟨⟨(R u1 Z389 1),(R Z4853 u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z5493 u27 27) u91 91) u127 127),(R (R (R Z1340 u92 92) u94 94) u122 122),(R (R (R Z1340 u92 92) u94 94) u122 122)⟩,⟨Z2406,Z7031,Z2406,Z2406⟩,Z3741⟩,⟨⟨(R u28 (R u16 Z563 16) 28),(R Z5035 u127 127),(R u28 (R u16 Z563 16) 28),(R u28 (R u16 Z563 16) 28)⟩,⟨(R (R Z1761 u100 100) u114 114),(R Z5782 u127 127),(R (R Z1761 u100 100) u114 114),(R (R Z1761 u100 100) u114 114)⟩,⟨Z2676,Z7392,Z2676,Z2676⟩,(R Z4047 u127 127)⟩,⟨⟨(R u65 Z845 65),(R (R Z5193 u27 27) u91 91),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),Z6767,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3018,Z7729,Z3018,Z3018⟩,(R (R (R Z4366 u27 27) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4469 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z913 u114 114),Z5265,(R Z913 u114 114),(R Z913 u114 114)⟩,⟨Z2053,Z6816,Z2053,Z2053⟩,⟨Z3326,Z7801,Z3326,Z3326⟩⟩,⟨⟨Z267,Z4758,Z267,Z267⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R Z5435 u27 27) u91 91),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨Z2244,Z6925,Z2244,Z2244⟩,Z3593⟩,⟨⟨Z469,(R Z4902 u127 127),Z469,Z469⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5651 u127 127),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R (R Z2505 u80 80) u128 128),Z7154,(R (R Z2505 u80 80) u128 128),(R (R Z2505 u80 80) u128 128)⟩,Z3825⟩,⟨⟨Z646,(R (R Z5088 u27 27) u91 91),Z646,Z646⟩,⟨Z1820,(R Z5836 u127 127),Z1820,Z1820⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),Z7558,(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩,(R Z4166 u114 114)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4527,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z974,(R Z5306 u127 127),Z974,Z974⟩,⟨(R u121 Z2126 121),Z6857,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3388,Z7831,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z310 7),(R Z4793 u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1223,(R (R Z5455 u27 27) u91 91),Z1223,Z1223⟩,⟨(R Z2290 u100 100),Z6975,(R Z2290 u100 100),(R Z2290 u100 100)⟩,Z3651⟩,⟨⟨Z491,(R (R Z4952 u27 27) u91 91),Z491,Z491⟩,⟨(R u28 (R u16 Z1623 16) 28),(R Z5675 u100 100),(R u28 (R u16 Z1623 16) 28),(R u28 (R u16 Z1623 16) 28)⟩,⟨Z2632,Z7261,Z2632,Z2632⟩,Z3885⟩,⟨⟨(R u16 (R u7 Z713 7) 16),Z5120,(R u16 (R u7 Z713 7) 16),(R u16 (R u7 Z713 7) 16)⟩,⟨Z1836,Z6723,Z1836,Z1836⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z7612,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,Z4275⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4591,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u28 Z990 28),(R Z5353 u100 100),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2189,Z6878,Z2189,Z2189⟩,Z3470⟩,⟨⟨(R u7 Z341 7),(R Z4825 u127 127),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u121 Z1279 121),(R (R (R Z5475 u27 27) u91 91) u114 114),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u126 (R u110 Z2382 110) 126),Z7016,(R u126 (R u110 Z2382 110) 126),(R u126 (R u110 Z2382 110) 126)⟩,Z3712⟩,⟨⟨Z546,(R Z4985 u114 114),Z546,Z546⟩,⟨(R u65 Z1701 65),Z5753,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2658,Z7291,Z2658,Z2658⟩,Z4010⟩,⟨⟨(R u16 Z773 16),(R Z5151 u114 114),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1924,Z6751,Z1924,Z1924⟩,⟨(R (R Z2930 u118 118) u128 128),Z7697,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩,(R (R Z4334 u27 27) u91 91)⟩⟩,⟨⟨⟨Z181,(R Z4670 u127 127),Z181,Z181⟩,⟨Z1023,(R Z5405 u114 114),Z1023,Z1023⟩,⟨Z2224,Z6899,Z2224,Z2224⟩,Z3545⟩,⟨⟨(R u65 Z418 65),(R Z4862 u114 114),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u28 Z1411 28),(R (R Z5500 u27 27) u91 91),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨Z2426,Z7054,Z2426,Z2426⟩,Z3759⟩,⟨⟨Z574,(R Z5044 u114 114),Z574,Z574⟩,⟨Z1765,Z5793,Z1765,Z1765⟩,⟨Z2689,Z7496,Z2689,Z2689⟩,(R Z4075 u100 100)⟩,⟨⟨(R u65 Z853 65),(R (R Z5212 u27 27) u91 91),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),Z6777,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u124 (R u121 Z3046 121) 124),Z7771,(R u124 (R u121 Z3046 121) 124),(R u124 (R u121 Z3046 121) 124)⟩,Z4379⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4396,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z877,(R (R Z5217 u27 27) u91 91),Z877,Z877⟩,⟨(R u7 Z1997 7),Z6800,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),Z7778,(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3119 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z191 u100 100),Z4698,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u117 Z1067 117),(R (R (R Z5419 u27 27) u91 91) u100 100),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2233,Z6908,Z2233,Z2233⟩,Z3551⟩,⟨⟨(R u65 Z428 65),(R Z4875 u127 127),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R u28 Z1420 28) u60 60),(R Z5588 u100 100),(R (R u28 Z1420 28) u60 60),(R (R u28 Z1420 28) u60 60)⟩,⟨(R (R Z2452 u103 103) u127 127),Z7063,(R (R Z2452 u103 103) u127 127),(R (R Z2452 u103 103) u127 127)⟩,Z3782⟩,⟨⟨(R Z594 u80 80),(R Z5061 u100 100),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1787,(R Z5804 u114 114),Z1787,Z1787⟩,⟨Z2699,Z7532,Z2699,Z2699⟩,Z4091⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4486 u100 100),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z940 u23 23),(R Z5279 u114 114),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R Z2077 u100 100) u103 103),Z6832,(R (R Z2077 u100 100) u103 103),(R (R Z2077 u100 100) u103 103)⟩,⟨Z3355,Z7812,Z3355,Z3355⟩⟩,⟨⟨Z289,Z4768,Z289,Z289⟩,⟨Z1197,(R (R (R Z5442 u27 27) u91 91) u127 127),Z1197,Z1197⟩,⟨Z2253,Z6946,Z2253,Z2253⟩,Z3610⟩,⟨⟨Z478,Z4914,Z478,Z478⟩,⟨(R (R Z1578 u23 23) u27 27),(R (R Z5657 u100 100) u114 114),(R (R Z1578 u23 23) u27 27),(R (R Z1578 u23 23) u27 27)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7164,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3839⟩,⟨⟨(R u16 Z653 16),(R (R Z5093 u27 27) u91 91),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1825,(R Z5846 u127 127),Z1825,Z1825⟩,⟨(R u62 (R u54 Z2789 54) 62),Z7584,(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,(R (R Z4193 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4551 u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z979 28),(R (R Z5317 u27 27) u91 91),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R Z2160 u58 58),Z6862,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3425,Z7846,Z3425,Z3425⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4802 u27 27) u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1228,(R (R Z5461 u27 27) u91 91),Z1228,Z1228⟩,⟨(R (R Z2319 u46 46) u61 61),Z6987,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3665⟩,⟨⟨(R Z514 u27 27),(R (R Z4958 u27 27) u91 91),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R Z5688 u100 100),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128),(R (R (R (R Z1658 u80 80) u92 92) u94 94) u128 128)⟩,⟨Z2644,Z7270,Z2644,Z2644⟩,Z3978⟩,⟨⟨(R u7 Z722 7),(R Z5128 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1842,Z6729,Z1842,Z1842⟩,⟨Z2888,Z7619,Z2888,Z2888⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4610,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1003,Z5370,Z1003,Z1003⟩,⟨Z2207,Z6887,Z2207,Z2207⟩,Z3489⟩,⟨⟨(R u71 Z363 71),(R Z4839 u100 100),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u28 Z1291 28),(R (R (R Z5482 u27 27) u91 91) u114 114),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u126 (R u110 Z2391 110) 126),Z7021,(R u126 (R u110 Z2391 110) 126),(R u126 (R u110 Z2391 110) 126)⟩,Z3719⟩,⟨⟨(R u16 Z553 16),(R (R Z4996 u100 100) u114 114),(R u16 Z553 16),(R u16 Z553 16)⟩,⟨Z1723,Z5765,Z1723,Z1723⟩,⟨Z2664,Z7372,Z2664,Z2664⟩,Z4021⟩,⟨⟨(R u16 Z783 16),Z5162,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1937,Z6757,Z1937,Z1937⟩,⟨(R u121 Z2955 121),Z7708,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4347 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4427,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z887,(R Z5248 u100 100),Z887,Z887⟩,⟨Z2038,Z6804,Z2038,Z2038⟩,⟨Z3231,Z7788,Z3231,Z3231⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4736 u27 27) u91 91),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1088,(R (R (R Z5425 u27 27) u91 91) u114 114),Z1088,Z1088⟩,⟨Z2237,Z6914,Z2237,Z2237⟩,Z3581⟩,⟨⟨Z440,Z4880,Z440,Z440⟩,⟨(R (R Z1470 u30 30) u61 61),Z5605,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u16 Z2461 16),Z7138,(R u16 Z2461 16),(R u16 Z2461 16)⟩,Z3799⟩,⟨⟨Z599,Z5066,Z599,Z599⟩,⟨Z1791,(R Z5817 u114 114),Z1791,Z1791⟩,⟨(R u117 Z2757 117),Z7541,(R u117 Z2757 117),(R u117 Z2757 117)⟩,(R (R Z4130 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4502 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z966 u87 87),(R Z5292 u114 114),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u57 Z2086 57),Z6848,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3373,Z7823,Z3373,Z3373⟩⟩,⟨⟨Z294,Z4774,Z294,Z294⟩,⟨(R Z1206 u23 23),(R (R (R Z5446 u27 27) u91 91) u100 100),(R Z1206 u23 23),(R Z1206 u23 23)⟩,⟨Z2269,Z6956,Z2269,Z2269⟩,Z3633⟩,⟨⟨Z483,Z4928,Z483,Z483⟩,⟨(R (R Z1603 u87 87) u127 127),(R Z5663 u100 100),(R (R Z1603 u87 87) u127 127),(R (R Z1603 u87 87) u127 127)⟩,⟨Z2576,Z7202,Z2576,Z2576⟩,Z3866⟩,⟨⟨(R u110 Z685 110),(R (R Z5097 u27 27) u91 91),(R u110 Z685 110),(R u110 Z685 110)⟩,⟨Z1829,(R (R Z5861 u114 114) u127 127),Z1829,Z1829⟩,⟨Z2830,Z7601,Z2830,Z2830⟩,Z4218⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4562,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z983,(R (R (R Z5321 u27 27) u91 91) u114 114),Z983,Z983⟩,⟨Z2166,Z6866,Z2166,Z2166⟩,Z3443⟩,⟨⟨Z334,(R (R Z4806 u27 27) u91 91),Z334,Z334⟩,⟨(R Z1232 u87 87),(R (R Z5466 u27 27) u91 91),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u110 Z2330 110),Z7006,(R u110 Z2330 110),(R u110 Z2330 110)⟩,Z3690⟩,⟨⟨(R Z519 u27 27),(R (R Z4963 u27 27) u91 91),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u1 Z1672 1),(R (R (R Z5697 u100 100) u114 114) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2648,Z7277,Z2648,Z2648⟩,(R (R Z3990 u27 27) u91 91)⟩,⟨⟨(R u71 Z745 71),(R Z5135 u100 100),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1894 u53 53),Z6740,(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2903 u64 64),Z7625,(R Z2903 u64 64),(R Z2903 u64 64)⟩,(R (R Z4320 u27 27) u91 91)⟩⟩,⟨⟨⟨Z161,(R Z4625 u114 114),Z161,Z161⟩,⟨Z1012,Z5382,Z1012,Z1012⟩,⟨Z2213,Z6892,Z2213,Z2213⟩,Z3501⟩,⟨⟨(R u71 Z370 71),(R (R Z4843 u100 100) u114 114),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z5488 u27 27) u91 91) u114 114),(R (R (R Z1336 u92 92) u94 94) u122 122),(R (R (R Z1336 u92 92) u94 94) u122 122)⟩,⟨Z2401,Z7026,Z2401,Z2401⟩,Z3735⟩,⟨⟨(R u28 (R u16 Z558 16) 28),(R Z5020 u127 127),(R u28 (R u16 Z558 16) 28),(R u28 (R u16 Z558 16) 28)⟩,⟨Z1735,(R Z5776 u114 114),Z1735,Z1735⟩,⟨Z2669,Z7381,Z2669,Z2669⟩,Z4030⟩,⟨⟨(R u1 Z823 1),(R Z5177 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u110 Z1961 110),Z6762,(R u110 Z1961 110),(R u110 Z1961 110)⟩,⟨(R u121 Z2962 121),Z7724,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4352 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4447 u114 114),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z904,Z5259,Z904,Z904⟩,⟨Z2047,Z6813,Z2047,Z2047⟩,⟨Z3318,Z7798,Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4753 u27 27) u91 91),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1123 u94 94),(R (R Z5432 u27 27) u91 91),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2241,Z6920,Z2241,Z2241⟩,Z3586⟩,⟨⟨Z459,(R Z4888 u127 127),Z459,Z459⟩,⟨Z1487,(R Z5638 u114 114),Z1487,Z1487⟩,⟨(R u110 Z2481 110),Z7149,(R u110 Z2481 110),(R u110 Z2481 110)⟩,Z3822⟩,⟨⟨Z625,Z5077,Z625,Z625⟩,⟨(R (R Z1816 u100 100) u103 103),(R Z5825 u114 114),(R (R Z1816 u100 100) u103 103),(R (R Z1816 u100 100) u103 103)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),Z7549,(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩,Z4150⟩⟩,⟨⟨⟨Z35,Z4518,Z35,Z35⟩,⟨Z971,(R Z5300 u114 114),Z971,Z971⟩,⟨(R u121 Z2121 121),Z6853,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3384,Z7828,Z3384,Z3384⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4784 u27 27) u91 91),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1220,(R (R (R Z5451 u27 27) u91 91) u100 100),Z1220,Z1220⟩,⟨(R u124 Z2280 124),Z6968,(R u124 Z2280 124),(R u124 Z2280 124)⟩,Z3645⟩,⟨⟨Z488,(R Z4946 u114 114),Z488,Z488⟩,⟨(R u28 Z1611 28),(R (R Z5671 u100 100) u127 127),(R u28 Z1611 28),(R u28 Z1611 28)⟩,⟨Z2619,Z7225,Z2619,Z2619⟩,Z3881⟩,⟨⟨Z705,Z5116,Z705,Z705⟩,⟨Z1833,Z6715,Z1833,Z1833⟩,⟨(R Z2850 u23 23),Z7607,(R Z2850 u23 23),(R Z2850 u23 23)⟩,(R Z4267 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4578,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u28 Z987 28),(R Z5346 u114 114),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2177,Z6874,Z2177,Z2177⟩,Z3454⟩,⟨⟨(R u7 Z338 7),(R (R (R Z4812 u27 27) u91 91) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1268 121),(R (R (R Z5472 u27 27) u91 91) u127 127),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2347 u125 125),Z7012,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3707⟩,⟨⟨(R Z543 u91 91),(R Z4978 u127 127),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u65 Z1695 65),(R Z5738 u114 114),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2655,Z7285,Z2655,Z2655⟩,(R Z4002 u100 100)⟩,⟨⟨(R u71 Z751 71),(R Z5142 u114 114),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u117 Z1905 117),Z6745,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2923,Z7630,Z2923,Z2923⟩,(R (R Z4327 u27 27) u91 91)⟩⟩,⟨⟨⟨Z166,(R Z4650 u114 114),Z166,Z166⟩,⟨(R Z1020 u92 92),Z5392,(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2220,Z6896,Z2220,Z2220⟩,Z3517⟩,⟨⟨(R u1 Z398 1),Z4856,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u28 Z1405 28),(R (R (R Z5494 u27 27) u91 91) u114 114),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2407,Z7035,Z2407,Z2407⟩,Z3754⟩,⟨⟨(R u16 Z564 16),(R Z5036 u114 114),(R u16 Z564 16),(R u16 Z564 16)⟩,⟨(R (R Z1762 u100 100) u114 114),(R Z5787 u127 127),(R (R Z1762 u100 100) u114 114),(R (R Z1762 u100 100) u114 114)⟩,⟨Z2678,Z7490,Z2678,Z2678⟩,Z4058⟩,⟨⟨(R u65 Z847 65),Z5198,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),Z6772,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z7730,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R (R Z4367 u27 27) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4478 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z914 u114 114),Z5268,(R Z914 u114 114),(R Z914 u114 114)⟩,⟨Z2055,Z6817,Z2055,Z2055⟩,⟨Z3328,Z7802,Z3328,Z3328⟩⟩,⟨⟨Z268,Z4759,Z268,Z268⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5436 u27 27) u91 91),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2246,Z6926,Z2246,Z2246⟩,Z3595⟩,⟨⟨Z470,(R (R Z4906 u27 27) u91 91),Z470,Z470⟩,⟨Z1553,(R Z5653 u100 100),Z1553,Z1553⟩,⟨(R u57 Z2509 57),Z7155,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3829⟩,⟨⟨Z647,(R (R Z5089 u27 27) u91 91),Z647,Z647⟩,⟨Z1821,(R Z5838 u114 114),Z1821,Z1821⟩,⟨(R (R u117 Z2771 117) u125 125),Z7561,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,Z4170⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4530 u114 114),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u28 Z975 28),(R Z5311 u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u121 Z2128 121),Z6858,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3390,Z7834,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z315 7),Z4796,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1224,(R (R Z5456 u27 27) u91 91),Z1224,Z1224⟩,⟨Z2295,Z6976,Z2295,Z2295⟩,Z3653⟩,⟨⟨Z492,(R (R Z4953 u27 27) u91 91),Z492,Z492⟩,⟨(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R Z5679 u100 100) u127 127),(R (R (R Z1653 u80 80) u92 92) u94 94),(R (R (R Z1653 u80 80) u92 92) u94 94)⟩,⟨Z2637,Z7265,Z2637,Z2637⟩,(R Z3927 u100 100)⟩,⟨⟨(R u16 (R u7 Z714 7) 16),(R Z5121 u114 114),(R u16 (R u7 Z714 7) 16),(R u16 (R u7 Z714 7) 16)⟩,⟨Z1837,Z6724,Z1837,Z1837⟩,⟨Z2878,Z7613,Z2878,Z2878⟩,Z4278⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4594,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z997,(R (R Z5357 u100 100) u114 114),Z997,Z997⟩,⟨Z2194,Z6879,Z2194,Z2194⟩,Z3471⟩,⟨⟨(R u16 (R u7 Z342 7) 16),(R Z4826 u100 100),(R u16 (R u7 Z342 7) 16),(R u16 (R u7 Z342 7) 16)⟩,⟨(R u121 Z1280 121),(R (R Z5476 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u126 (R u110 Z2384 110) 126),Z7017,(R u126 (R u110 Z2384 110) 126),(R u126 (R u110 Z2384 110) 126)⟩,Z3713⟩,⟨⟨(R u16 Z547 16),(R Z4992 u100 100),(R u16 Z547 16),(R u16 Z547 16)⟩,⟨(R u65 Z1703 65),Z5754,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2659,Z7307,Z2659,Z2659⟩,Z4011⟩,⟨⟨(R u16 Z774 16),Z5152,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1925,Z6752,Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z7698,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4342 u27 27) u91 91)⟩⟩,⟨⟨⟨Z184,(R Z4671 u127 127),Z184,Z184⟩,⟨(R Z1044 u23 23),(R (R Z5407 u114 114) u127 127),(R Z1044 u23 23),(R Z1044 u23 23)⟩,⟨Z2225,Z6900,Z2225,Z2225⟩,Z3546⟩,⟨⟨(R u65 Z421 65),Z4865,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u28 (R Z1415 u27 27) 28),(R (R (R Z5502 u27 27) u91 91) u127 127),(R u28 (R Z1415 u27 27) 28),(R u28 (R Z1415 u27 27) 28)⟩,⟨Z2440,Z7055,Z2440,Z2440⟩,Z3760⟩,⟨⟨Z576,(R (R Z5046 u114 114) u127 127),Z576,Z576⟩,⟨Z1767,(R Z5796 u114 114),Z1767,Z1767⟩,⟨(R Z2690 u60 60),Z7497,(R Z2690 u60 60),(R Z2690 u60 60)⟩,Z4079⟩,⟨⟨(R u65 Z854 65),(R (R Z5213 u27 27) u91 91),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),Z6793,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u124 (R u121 Z3047 121) 124),Z7772,(R u124 (R u121 Z3047 121) 124),(R u124 (R u121 Z3047 121) 124)⟩,Z4383⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4399 u114 114),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z879,(R (R Z5219 u27 27) u91 91),Z879,Z879⟩,⟨Z2030,Z6801,Z2030,Z2030⟩,⟨(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),Z7779,(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128),(R (R u124 (R (R Z3120 u92 92) u122 122) 124) u128 128)⟩⟩,⟨⟨(R Z192 u100 100),Z4733,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R Z1070 u87 87),(R (R Z5421 u27 27) u91 91),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z2234,Z6909,Z2234,Z2234⟩,Z3563⟩,⟨⟨(R u65 Z430 65),Z4876,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1447,(R Z5589 u100 100),Z1447,Z1447⟩,⟨(R (R Z2453 u103 103) u127 127),Z7087,(R (R Z2453 u103 103) u127 127),(R (R Z2453 u103 103) u127 127)⟩,Z3783⟩,⟨⟨(R (R Z595 u80 80) u92 92),Z5062,(R (R Z595 u80 80) u92 92),(R (R Z595 u80 80) u92 92)⟩,⟨Z1788,(R (R Z5806 u114 114) u127 127),Z1788,Z1788⟩,⟨(R u124 Z2701 124),Z7535,(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4487 u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z942 u23 23) u27 27),Z5282,(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R (R Z2078 u100 100) u103 103),Z6835,(R (R Z2078 u100 100) u103 103),(R (R Z2078 u100 100) u103 103)⟩,⟨Z3357,Z7813,Z3357,Z3357⟩⟩,⟨⟨Z290,(R (R Z4769 u27 27) u91 91),Z290,Z290⟩,⟨Z1200,(R (R (R Z5443 u27 27) u91 91) u100 100),Z1200,Z1200⟩,⟨Z2255,Z6951,Z2255,Z2255⟩,Z3611⟩,⟨⟨Z480,(R Z4920 u127 127),Z480,Z480⟩,⟨Z1582,(R Z5658 u100 100),Z1582,Z1582⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7165,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3840⟩,⟨⟨(R u16 Z654 16),(R (R Z5094 u27 27) u91 91),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1826,(R Z5851 u127 127),Z1826,Z1826⟩,⟨(R u62 (R u54 Z2790 54) 62),Z7585,(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,(R (R Z4195 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4554,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z980,(R (R Z5318 u27 27) u91 91),Z980,Z980⟩,⟨(R (R Z2161 u46 46) u58 58),Z6863,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3427,Z7847,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4803 u27 27) u91 91),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1229 u87 87),(R (R (R Z5463 u27 27) u91 91) u127 127),(R Z1229 u87 87),(R Z1229 u87 87)⟩,⟨(R (R Z2320 u46 46) u61 61),Z7002,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3668⟩,⟨⟨Z515,(R (R Z4959 u27 27) u91 91),Z515,Z515⟩,⟨Z1659,(R (R Z5692 u100 100) u127 127),Z1659,Z1659⟩,⟨Z2645,Z7273,Z2645,Z2645⟩,Z3982⟩,⟨⟨(R u7 Z723 7),(R Z5129 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1844,Z6731,Z1844,Z1844⟩,⟨(R u54 Z2890 54),Z7620,(R u54 Z2890 54),(R u54 Z2890 54)⟩,(R (R Z4317 u27 27) u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4618 u127 127),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1006,Z5374,Z1006,Z1006⟩,⟨Z2209,Z6888,Z2209,Z2209⟩,Z3495⟩,⟨⟨(R u71 Z364 71),(R Z4840 u100 100),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u28 Z1302 28),(R (R Z5483 u27 27) u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u126 (R u110 Z2393 110) 126),Z7022,(R u126 (R u110 Z2393 110) 126),(R u126 (R u110 Z2393 110) 126)⟩,Z3721⟩,⟨⟨(R u28 Z554 28),(R Z4997 u100 100),(R u28 Z554 28),(R u28 Z554 28)⟩,⟨Z1724,(R Z5767 u127 127),Z1724,Z1724⟩,⟨Z2665,Z7375,Z2665,Z2665⟩,Z4022⟩,⟨⟨Z811,(R Z5164 u127 127),Z811,Z811⟩,⟨Z1951,Z6759,Z1951,Z1951⟩,⟨(R u121 Z2956 121),Z7714,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R (R Z4348 u27 27) u91 91) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4435,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z892,(R (R Z5252 u100 100) u114 114),Z892,Z892⟩,⟨Z2041,Z6807,Z2041,Z2041⟩,⟨(R (R Z3232 u61 61) u64 64),Z7789,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4739 u100 100),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1103,(R (R Z5426 u27 27) u91 91),Z1103,Z1103⟩,⟨Z2238,Z6916,Z2238,Z2238⟩,Z3582⟩,⟨⟨Z452,(R Z4882 u127 127),Z452,Z452⟩,⟨(R (R Z1471 u30 30) u61 61),Z5622,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u16 Z2463 16),Z7145,(R u16 Z2463 16),(R u16 Z2463 16)⟩,Z3800⟩,⟨⟨Z609,(R Z5067 u114 114),Z609,Z609⟩,⟨Z1805,Z5818,Z1805,Z1805⟩,⟨(R u117 Z2758 117),Z7542,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4138⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4510 u100 100) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z968 u87 87) u91 91),Z5295,(R (R Z968 u87 87) u91 91),(R (R Z968 u87 87) u91 91)⟩,⟨(R u57 Z2089 57),Z6849,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3375,Z7824,Z3375,Z3375⟩⟩,⟨⟨Z295,Z4776,Z295,Z295⟩,⟨(R Z1207 u23 23),(R (R (R Z5447 u27 27) u91 91) u100 100),(R Z1207 u23 23),(R Z1207 u23 23)⟩,⟨(R u124 Z2271 124),Z6965,(R u124 Z2271 124),(R u124 Z2271 124)⟩,Z3635⟩,⟨⟨Z485,Z4932,Z485,Z485⟩,⟨(R (R (R Z1604 u87 87) u91 91) u127 127),(R Z5665 u100 100),(R (R (R Z1604 u87 87) u91 91) u127 127),(R (R (R Z1604 u87 87) u91 91) u127 127)⟩,⟨(R Z2584 u58 58),Z7219,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3868⟩,⟨⟨(R u110 Z687 110),(R (R Z5099 u27 27) u91 91),(R u110 Z687 110),(R u110 Z687 110)⟩,⟨Z1830,(R Z5867 u127 127),Z1830,Z1830⟩,⟨Z2842,Z7602,Z2842,Z2842⟩,Z4234⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4566 u114 114),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u28 Z984 28),(R (R Z5322 u27 27) u91 91),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u110 Z2167 110),Z6867,(R u110 Z2167 110),(R u110 Z2167 110)⟩,Z3445⟩,⟨⟨(R u7 Z335 7),(R (R (R Z4807 u27 27) u91 91) u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1233 u87 87),(R (R (R Z5467 u27 27) u91 91) u114 114),(R Z1233 u87 87),(R Z1233 u87 87)⟩,⟨Z2334,Z7009,Z2334,Z2334⟩,Z3691⟩,⟨⟨Z526,(R (R (R Z4965 u27 27) u91 91) u127 127),Z526,Z526⟩,⟨(R u65 Z1689 65),(R (R Z5701 u100 100) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2649,Z7278,Z2649,Z2649⟩,(R (R Z3991 u27 27) u91 91)⟩,⟨⟨(R u71 Z746 71),(R (R Z5137 u100 100) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1895 u53 53),Z6741,(R Z1895 u53 53),(R Z1895 u53 53)⟩,⟨Z2910,Z7627,Z2910,Z2910⟩,(R (R (R Z4322 u27 27) u91 91) u100 100)⟩⟩,⟨⟨⟨Z162,(R Z4627 u114 114),Z162,Z162⟩,⟨Z1015,(R Z5384 u114 114),Z1015,Z1015⟩,⟨Z2214,Z6893,Z2214,Z2214⟩,Z3503⟩,⟨⟨(R Z386 u80 80),(R Z4846 u100 100),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R Z5489 u27 27) u91 91),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,⟨Z2402,Z7028,Z2402,Z2402⟩,Z3737⟩,⟨⟨(R u28 Z560 28),(R Z5023 u114 114),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R (R Z1759 u100 100) u114 114),(R (R Z5778 u114 114) u127 127),(R (R Z1759 u100 100) u114 114),(R (R Z1759 u100 100) u114 114)⟩,⟨Z2670,Z7388,Z2670,Z2670⟩,Z4038⟩,⟨⟨(R u65 Z840 65),(R Z5178 u114 114),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u110 Z1965 110),Z6765,(R u110 Z1965 110),(R u110 Z1965 110)⟩,⟨(R u121 Z2963 121),Z7725,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4358 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4457,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z907,(R Z5262 u114 114),Z907,Z907⟩,⟨Z2048,Z6814,Z2048,Z2048⟩,⟨Z3319,Z7799,Z3319,Z3319⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4755,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5433 u27 27) u91 91),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2242,Z6923,Z2242,Z2242⟩,Z3589⟩,⟨⟨Z464,(R Z4891 u114 114),Z464,Z464⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z5640 u114 114),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2485,Z7150,Z2485,Z2485⟩,Z3823⟩,⟨⟨Z628,(R Z5082 u114 114),Z628,Z628⟩,⟨(R Z1817 u103 103),(R (R Z5827 u114 114) u127 127),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z7550,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩,Z4154⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4519,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u28 Z972 28),(R (R Z5302 u114 114) u127 127),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u121 Z2123 121),Z6854,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3385,Z7829,Z3385,Z3385⟩⟩,⟨⟨(R u7 Z306 7),(R Z4787 u100 100),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1221,(R (R (R (R Z5453 u27 27) u91 91) u100 100) u127 127),Z1221,Z1221⟩,⟨(R u124 Z2284 124),Z6973,(R u124 Z2284 124),(R u124 Z2284 124)⟩,Z3647⟩,⟨⟨Z489,Z4947,Z489,Z489⟩,⟨(R u28 (R u16 Z1612 16) 28),(R Z5672 u100 100),(R u28 (R u16 Z1612 16) 28),(R u28 (R u16 Z1612 16) 28)⟩,⟨Z2620,Z7239,Z2620,Z2620⟩,Z3882⟩,⟨⟨(R u16 (R u7 Z707 7) 16),Z5117,(R u16 (R u7 Z707 7) 16),(R u16 (R u7 Z707 7) 16)⟩,⟨Z1834,Z6717,Z1834,Z1834⟩,⟨(R (R Z2851 u23 23) u53 53),Z7608,(R (R Z2851 u23 23) u53 53),(R (R Z2851 u23 23) u53 53)⟩,Z4271⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4587 u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z988 28),Z5347,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨(R u110 Z2180 110),Z6875,(R u110 Z2180 110),(R u110 Z2180 110)⟩,Z3458⟩,⟨⟨(R u16 (R u7 Z339 7) 16),Z4816,(R u16 (R u7 Z339 7) 16),(R u16 (R u7 Z339 7) 16)⟩,⟨(R u121 Z1270 121),(R (R Z5473 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 (R u110 Z2377 110) 126),Z7013,(R u126 (R u110 Z2377 110) 126),(R u126 (R u110 Z2377 110) 126)⟩,Z3708⟩,⟨⟨(R Z544 u91 91),(R Z4979 u100 100),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u65 Z1698 65),(R Z5740 u114 114),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2656,Z7287,Z2656,Z2656⟩,Z4006⟩,⟨⟨(R u16 Z770 16),Z5145,(R u16 Z770 16),(R u16 Z770 16)⟩,⟨(R u117 Z1914 117),Z6748,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R (R Z2925 u118 118) u128 128),Z7631,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩,(R (R Z4330 u27 27) u91 91)⟩⟩,⟨⟨⟨Z178,Z4654,Z178,Z178⟩,⟨(R Z1021 u92 92),Z5394,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨Z2222,Z6897,Z2222,Z2222⟩,Z3519⟩,⟨⟨(R u1 Z401 1),Z4859,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u28 Z1406 28),(R (R (R Z5496 u27 27) u91 91) u114 114),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2408,Z7044,Z2408,Z2408⟩,Z3756⟩,⟨⟨(R u28 (R u16 Z565 16) 28),Z5039,(R u28 (R u16 Z565 16) 28),(R u28 (R u16 Z565 16) 28)⟩,⟨(R Z1763 u114 114),(R Z5790 u114 114),(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨Z2682,Z7493,Z2682,Z2682⟩,Z4059⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5210 u27 27) u91 91) u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),Z6774,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z7732,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4368 u27 27) u91 91) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4482 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z915 u114 114),Z5272,(R Z915 u114 114),(R Z915 u114 114)⟩,⟨Z2070,Z6824,Z2070,Z2070⟩,⟨Z3335,Z7808,Z3335,Z3335⟩⟩,⟨⟨Z269,Z4761,Z269,Z269⟩,⟨Z1182,(R (R (R Z5437 u27 27) u91 91) u114 114),Z1182,Z1182⟩,⟨Z2247,Z6927,Z2247,Z2247⟩,Z3596⟩,⟨⟨Z472,Z4908,Z472,Z472⟩,⟨Z1557,(R Z5654 u100 100),Z1557,Z1557⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7156,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3830⟩,⟨⟨Z650,(R (R (R Z5090 u27 27) u91 91) u100 100),Z650,Z650⟩,⟨Z1822,(R Z5840 u114 114),Z1822,Z1822⟩,⟨(R u62 (R u54 Z2783 54) 62),Z7564,(R u62 (R u54 Z2783 54) 62),(R u62 (R u54 Z2783 54) 62)⟩,Z4172⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4531 u114 114),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z976,(R (R Z5314 u27 27) u91 91),Z976,Z976⟩,⟨Z2131,Z6859,Z2131,Z2131⟩,⟨Z3413,Z7837,Z3413,Z3413⟩⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R (R Z4799 u27 27) u91 91),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨Z1225,(R (R Z5457 u27 27) u91 91),Z1225,Z1225⟩,⟨Z2310,Z6977,Z2310,Z2310⟩,Z3656⟩,⟨⟨Z493,(R (R (R Z4954 u27 27) u91 91) u100 100),Z493,Z493⟩,⟨(R (R (R Z1654 u92 92) u94 94) u128 128),(R Z5680 u100 100),(R (R (R Z1654 u92 92) u94 94) u128 128),(R (R (R Z1654 u92 92) u94 94) u128 128)⟩,⟨Z2640,Z7266,Z2640,Z2640⟩,Z3974⟩,⟨⟨(R u7 Z716 7),Z5122,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1838,Z6725,Z1838,Z1838⟩,⟨(R u54 Z2881 54),Z7614,(R u54 Z2881 54),(R u54 Z2881 54)⟩,Z4279⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4595,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z999,Z5363,Z999,Z999⟩,⟨Z2196,Z6881,Z2196,Z2196⟩,Z3472⟩,⟨⟨(R u16 (R u7 Z343 7) 16),(R Z4832 u114 114),(R u16 (R u7 Z343 7) 16),(R u16 (R u7 Z343 7) 16)⟩,⟨(R Z1282 u91 91),(R (R Z5478 u27 27) u91 91),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u126 (R u110 Z2386 110) 126),Z7018,(R u126 (R u110 Z2386 110) 126),(R u126 (R u110 Z2386 110) 126)⟩,Z3715⟩,⟨⟨(R u28 Z549 28),(R Z4993 u100 100),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u65 Z1704 65),(R Z5760 u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2660,Z7328,Z2660,Z2660⟩,Z4014⟩,⟨⟨(R u16 Z777 16),Z5157,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1928,Z6753,Z1928,Z1928⟩,⟨(R u57 Z2946 57),Z7701,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R (R Z4343 u27 27) u91 91)⟩⟩,⟨⟨⟨Z188,(R Z4674 u114 114),Z188,Z188⟩,⟨(R (R Z1046 u23 23) u53 53),Z5409,(R (R Z1046 u23 23) u53 53),(R (R Z1046 u23 23) u53 53)⟩,⟨Z2226,Z6901,Z2226,Z2226⟩,Z3547⟩,⟨⟨(R u65 Z422 65),(R Z4867 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R (R Z5507 u27 27) u91 91) u127 127),(R (R u28 (R Z1417 u27 27) 28) u60 60),(R (R u28 (R Z1417 u27 27) 28) u60 60)⟩,⟨(R (R Z2448 u103 103) u127 127),Z7059,(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,Z3762⟩,⟨⟨Z581,Z5048,Z581,Z581⟩,⟨Z1771,Z5797,Z1771,Z1771⟩,⟨(R Z2691 u60 60),Z7498,(R Z2691 u60 60),(R Z2691 u60 60)⟩,Z4082⟩,⟨⟨(R u65 Z856 65),(R (R Z5214 u27 27) u91 91),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z6795,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3058 121),Z7773,(R u121 Z3058 121),(R u121 Z3058 121)⟩,Z4387⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27536 ok27536)
