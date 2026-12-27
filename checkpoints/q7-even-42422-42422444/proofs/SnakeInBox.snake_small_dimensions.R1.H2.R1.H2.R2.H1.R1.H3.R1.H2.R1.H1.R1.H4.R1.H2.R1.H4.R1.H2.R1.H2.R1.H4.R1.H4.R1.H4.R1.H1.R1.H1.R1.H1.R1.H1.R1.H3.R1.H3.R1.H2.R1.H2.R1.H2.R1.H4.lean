import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def s29463 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1117002666804314136) (lf 90117) (lf 90117)) (node (lf 12282388627) (lf 9371900858127027437632) (lf 12282388627) (lf 12282388627)) (node (lf 5973401673) (lf 1130512370872401982) (lf 5973401673) (lf 5973401673)) (node (lf 3211543) (lf 828759099465662500) (lf 3211543) (lf 3211543))) (node (node (lf 9961593105863934033926) (lf 13422477384) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 11732696719070832541742) (lf 1026940568519524438) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 15504023779) (lf 7969732104954111623176) (lf 15504023779) (lf 15504023779)) (node (lf 3293511) (lf 1044943972181082182) (lf 3293511) (lf 3293511))) (node (node (lf 2214813709) (lf 954857684774584364) (lf 2214813709) (lf 2214813709)) (node (lf 125907571875973) (lf 1130507969470382092) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772442827) (lf 7969732107153134878732) (lf 15772442827) (lf 15772442827)) (lf 3375485)) (node (node (lf 126456052375714) (lf 9371927874227233570870) (lf 126456052375714) (lf 126456052375714)) (node (lf 14698504387) (lf 1130507970812559392) (lf 14698504387) (lf 14698504387)) (node (lf 206716307161192) (lf 828750302432985110) (lf 206716307161192) (lf 206716307161192)) (lf 981901273039798283))) (node (node (node (lf 1597603) (lf 1144034160575987736) (lf 1597603) (lf 1597603)) (node (lf 100617327796375) (lf 8634112159970596012096) (lf 100617327796375) (lf 100617327796375)) (node (lf 136903762026697) (lf 138002265931850) (lf 136903762026697) (lf 136903762026697)) (node (lf 3522845) (lf 828759099599880230) (lf 3522845) (lf 3522845))) (node (node (lf 14161191059) (lf 15435874390) (lf 14161191059) (lf 14161191059)) (node (lf 1441187619047604256) (lf 9150639022727563657306) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 13134550210374361710628) (lf 7969876220142187741192) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3408215)) (node (node (lf 1826967) (lf 8486529189186280128556) (lf 1826967) (lf 1826967)) (node (lf 127007083520195) (lf 1130507970007253012) (lf 127007083520195) (lf 127007083520195)) (node (lf 974931) (lf 7453178241490100633620) (lf 974931) (lf 974931)) (lf 100059182202891)) (node (node (lf 26941055131685) (lf 8633941019886220738618) (lf 26941055131685) (lf 26941055131685)) (node (lf 6376005711) (lf 1130507971080994852) (lf 6376005711) (lf 6376005711)) (node (lf 2089211) (lf 828750302701420570) (lf 2089211) (lf 2089211)) (lf 1144050653250650119))) (node (node (node (lf 11074117765) (lf 139649520484396) (lf 11074117765) (lf 11074117765)) (node (lf 1531963) (lf 1053952271081717832) (lf 1531963) (lf 1531963)) (node (lf 122610245066955) (lf 5903624711100845686792) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211569) (lf 909831590682116158) (lf 3211569) (lf 3211569))) (node (node (lf 116558232961156) (lf 136355146301546) (lf 116558232961156) (lf 116558232961156)) (node (lf 869298094524989600) (lf 1130491476527284232) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 16577798375) (lf 5682263784414951669772) (lf 16577798375) (lf 16577798375)) (lf 3391845)) (node (node (lf 12013838499) (lf 9150422830154240180278) (lf 12013838499) (lf 12013838499)) (node (lf 57729259986953) (lf 1130512368188047382) (lf 57729259986953) (lf 57729259986953)) (node (lf 2023635) (lf 6125057704176870785044) (lf 2023635) (lf 2023635)) (lf 14227767307)) (node (node (lf 103915460059277) (lf 981886979388653626) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698569875) (lf 1130514568285077542) (lf 14698569875) (lf 14698569875)) (node (lf 1720444884831944766) (lf 828752502127362080) (lf 1720444884831944766) (lf 1720444884831944766)) (lf 864785690750451736))) (node (node (node (lf 13422895236) (lf 119859250413626) (lf 13422895236) (lf 13422895236)) (node (lf 9224218816401005428890) (lf 1117009263874195540) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 69825364451407) (lf 693629114774667272) (lf 69825364451407) (lf 69825364451407)) (node (lf 3522875) (lf 122058139484240) (lf 3522875) (lf 3522875))) (node (node (lf 48929945346057) (lf 8633913990591875072044) (lf 48929945346057) (lf 48929945346057)) (node (lf 55531042054213) (lf 1103500665089097736) (lf 55531042054213) (lf 55531042054213)) (node (lf 15638257893) (lf 6125012663782550487052) (lf 15638257893) (lf 15638257893)) (lf 3482023)) (node (node (lf 125355869642914) (lf 8633977046484216512566) (lf 125355869642914) (lf 125355869642914)) (node (lf 119310502125705) (lf 1130507970409906202) (lf 119310502125705) (lf 119310502125705)) (node (lf 8121147447) (lf 101165002522644) (lf 8121147447) (lf 8121147447)) (lf 954865381221548043)) (node (node (lf 1450033) (lf 9371999934020294885434) (lf 1450033) (lf 1450033)) (node (lf 9003002018649834406036) (lf 1130512369932877872) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227913) (lf 7305793446681575456800) (lf 3227913) (lf 3227913)) (lf 1053944574500093976)))) (node (node (node (node (lf 155659) (lf 1026937269984591896) (lf 155659) (lf 155659)) (node (lf 20669939748) (lf 1053947873035206720) (lf 20669939748) (lf 20669939748)) (node (lf 48934106505241) (lf 1103500668712976446) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326231) (lf 891813892295540772) (lf 3326231) (lf 3326231))) (node (node (lf 2214731785) (lf 128656283091016) (lf 2214731785) (lf 2214731785)) (node (lf 12953575607) (lf 1053967664244621398) (lf 12953575607) (lf 12953575607)) (node (lf 15504007331) (lf 828759097586614280) (lf 15504007331) (lf 15504007331)) (node (lf 3195211) (lf 999917870841004112) (lf 3195211) (lf 3195211))) (node (node (lf 156132798840852) (lf 8634031084182186917932) (lf 156132798840852) (lf 156132798840852)) (node (lf 125908377182341) (lf 1103503963892465676) (lf 125908377182341) (lf 125908377182341)) (node (lf 7315742821) (lf 7969786150348663422988) (lf 7315742821) (lf 7315742821)) (lf 3473789)) (node (node (lf 90068884478223274941366282) (lf 9371972910223507357750) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 128657491845314) (lf 134700912476192) (lf 128657491845314) (lf 128657491845314)) (node (lf 136905775456441) (lf 828752501456273430) (lf 136905775456441) (lf 136905775456441)) (lf 1144030862041055243))) (node (node (node (lf 1409359877) (lf 1144040757645852696) (lf 1409359877) (lf 1409359877)) (node (lf 9076653869361651925158) (lf 9371999937318829768768) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006204616) (lf 118755510911056) (lf 136354006204616) (lf 136354006204616)) (node (lf 3260711) (lf 909828290939273254) (lf 3260711) (lf 3260711))) (node (node (lf 12013756563) (lf 125358956118106) (lf 12013756563) (lf 12013756563)) (node (lf 106115691421857) (lf 9150639028225121796196) (lf 106115691421857) (lf 106115691421857)) (node (lf 125909316706469) (lf 7969885227341442498568) (lf 125909316706469) (lf 125909316706469)) (lf 3391835)) (node (node (lf 4362346521) (lf 8634112148975479734316) (lf 4362346521) (lf 4362346521)) (node (lf 15436677319) (lf 972858891627593748) (lf 15436677319) (lf 15436677319)) (node (lf 1007667) (lf 6051252713483388846100) (lf 1007667) (lf 1007667)) (lf 116553869885451)) (node (node (lf 26941055082509) (lf 900822185827434554) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465225) (lf 134701180911652) (lf 5436465225) (lf 5436465225)) (node (lf 1007725) (lf 720660608143589402) (lf 1007725) (lf 1007725)) (lf 12482723864))) (node (node (node (lf 13221798021) (lf 116560447045686) (lf 13221798021) (lf 13221798021)) (node (lf 11585104751532957843482) (lf 8634058121173113978952) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9224371956933029609626) (lf 666607517010395144) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3326257) (lf 891820490707484740) (lf 3326257) (lf 3326257))) (node (node (lf 47832446984211) (lf 7822239236948668891180) (lf 47832446984211) (lf 47832446984211)) (node (lf 5033746499) (lf 1130496974085505032) (lf 5033746499) (lf 5033746499)) (node (lf 15504007367) (lf 6272559594774731063308) (lf 15504007367) (lf 15504007367)) (lf 3539301)) (node (node (lf 15235080355) (lf 864791189785149494) (lf 15235080355) (lf 15235080355)) (node (lf 57730333745221) (lf 1103500666028621846) (lf 57730333745221) (lf 57730333745221)) (node (lf 2056371) (lf 7305649324896429572116) (lf 2056371) (lf 2056371)) (lf 16643981323)) (node (node (lf 103915460010125) (lf 1116994970223034426) (lf 103915460010125) (lf 103915460010125)) (node (lf 1531272257522516036) (lf 1130525563401519142) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1148555360443547838) (lf 7969732118148251156512) (lf 1148555360443547838) (lf 1148555360443547838)) (lf 981879282806915096))) (node (node (node (lf 106507) (lf 136351925076026) (lf 106507) (lf 106507)) (node (lf 12953559213) (lf 8634058127770183745620) (lf 12953559213) (lf 12953559213)) (node (lf 6376071249) (lf 6272613635771236352008) (lf 6376071249) (lf 6376071249)) (node (lf 3375425) (lf 1044957171689521246) (lf 3375425) (lf 3375425))) (node (node (lf 48930482233353) (lf 7822284272944942678060) (lf 48930482233353) (lf 48930482233353)) (node (lf 11953940565910847266820) (lf 1130525561388253192) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 15638257865) (lf 693631313797922828) (lf 15638257865) (lf 15638257865)) (lf 3506547)) (node (node (lf 1368103) (lf 8412670160794827784246) (lf 1368103) (lf 1368103)) (node (lf 128106595131529) (lf 1130514567479771162) (lf 128106595131529) (lf 128106595131529)) (node (lf 7986798679) (lf 7969849205141493235732) (lf 7986798679) (lf 7986798679)) (lf 1053944574500093963)) (node (node (lf 11215908654132681342992) (lf 8043681241621995257920) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232775721031) (lf 1103500667773452336) (lf 52232775721031) (lf 52232775721031)) (node (lf 3178765) (lf 8560172043696106668064) (lf 3178765) (lf 3178765)) (lf 105558888153112)))) (node (node (node (node (lf 548883) (lf 1144030862041055256) (lf 548883) (lf 548883)) (node (lf 1499191) (lf 8486484164185122619456) (lf 1499191) (lf 1499191)) (node (lf 5973385241) (lf 1130525565414785092) (lf 5973385241) (lf 5973385241)) (node (lf 3162395) (lf 882795692287361060) (lf 3162395) (lf 3162395))) (node (node (lf 5436088337) (lf 119860995244116) (lf 5436088337) (lf 5436088337)) (node (lf 140200551866551) (lf 1144040757645852758) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876069) (lf 891813890416492552) (lf 1876069) (lf 1876069)) (lf 3342673)) (node (node (lf 1319067) (lf 1026915279752052780) (lf 1319067) (lf 1319067)) (node (lf 47834058006599) (lf 1103469879568367636) (lf 47834058006599) (lf 47834058006599)) (node (lf 2089195) (lf 828744804740546580) (lf 2089195) (lf 2089195)) (lf 3383707)) (node (node (lf 129205167038635) (lf 9371999931821271629878) (lf 129205167038635) (lf 129205167038635)) (node (lf 14832672909) (lf 1130525562998865952) (lf 14832672909) (lf 14832672909)) (node (lf 1121531563521933496) (lf 882806692101259286) (lf 1121531563521933496) (lf 1121531563521933496)) (lf 1026940568519524363))) (node (node (node (lf 2483134469) (lf 109962706092076) (lf 2483134469) (lf 2483134469)) (node (lf 9076653868811560468630) (lf 8412670170690432434248) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 52232909840411) (lf 1103503968992739416) (lf 52232909840411) (lf 52232909840411)) (node (lf 3244331) (lf 1044936279760633894) (lf 3244331) (lf 3244331))) (node (node (lf 172051) (lf 139652607492186) (lf 172051) (lf 172051)) (node (lf 106115557171377) (lf 9372063008604333998182) (lf 106115557171377) (lf 106115557171377)) (node (lf 9003056068993060733092) (lf 8560199052099731406856) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3318163)) (node (node (lf 4362346521) (lf 7084387493895012302902) (lf 4362346521) (lf 4362346521)) (node (lf 48933166964805) (lf 1103469879702585366) (lf 48933166964805) (lf 48933166964805)) (node (lf 13651140118577370775602) (lf 828750302298767380) (lf 13651140118577370775602) (lf 13651140118577370775602)) (lf 128649974185995)) (node (node (lf 11068262641749675245580) (lf 9371846811632964010042) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 5839167571) (lf 1130496976098770982) (lf 5839167571) (lf 5839167571)) (node (lf 2007261) (lf 828753601236353050) (lf 2007261) (lf 2007261)) (lf 704536))) (node (node (node (lf 581639) (lf 126456051843126) (lf 581639) (lf 581639)) (node (lf 103916399648939) (lf 9371972920119112007752) (lf 103916399648939) (lf 103916399648939)) (node (lf 1810651) (lf 828744803935240200) (lf 1810651) (lf 1810651)) (node (lf 3473717) (lf 1044942878038360132) (lf 3473717) (lf 3473717))) (node (node (lf 10256777044238822162438) (lf 8633895976193365557292) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 15235326147) (lf 138001058430984) (lf 15235326147) (lf 15235326147)) (node (lf 15503777959) (lf 7231790286609372577804) (lf 15503777959) (lf 15503777959)) (lf 3457383)) (node (node (lf 1351717) (lf 8633941017687197483062) (lf 1351717) (lf 1351717)) (node (lf 48933703852041) (lf 1130491477735243802) (lf 48933703852041) (lf 48933703852041)) (node (lf 9224480056518695862450) (lf 8560027921910960783380) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 1116987273641295883)) (node (node (lf 846771849111306380) (lf 8634058113476532584506) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1531272257522401300) (lf 1130507971483648042) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3252619) (lf 828759099197227040) (lf 3252619) (lf 3252619)) (lf 100061329932312))) (node (node (node (lf 1155085) (lf 12885606464) (lf 1155085) (lf 1155085)) (node (lf 35738356244527) (lf 8634103163766457532500) (lf 35738356244527) (lf 35738356244527)) (node (lf 193520355442768) (lf 7305631303900850290696) (lf 193520355442768) (lf 193520355442768)) (node (lf 3522881) (lf 972885277557784644) (lf 3522881) (lf 3522881))) (node (node (lf 1269787) (lf 9150449846254446313516) (lf 1269787) (lf 1269787)) (node (lf 14295802051) (lf 1130485979237498892) (lf 14295802051) (lf 14295802051)) (node (lf 136904835899593) (lf 828750301761896460) (lf 136904835899593) (lf 136904835899593)) (lf 3408249)) (node (node (lf 10847144912192639614982) (lf 981884780365398070) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1044945627757707400) (lf 1130531060154433562) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16712130791) (lf 8560172037099036901396) (lf 16712130791) (lf 16712130791)) (lf 105558888153099)) (node (node (lf 1466419) (lf 9150485886046581620800) (lf 1466419) (lf 1466419)) (node (lf 103367511432038939215151174) (lf 134702926594110) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3326221) (lf 8560181050895361425440) (lf 3326221) (lf 3326221)) (lf 1053947873035026456)))) (node (node (node (node (lf 1335429) (lf 136347495612440) (lf 1335429) (lf 1335429)) (node (lf 105015777091751) (lf 8486529200181396406336) (lf 105015777091751) (lf 105015777091751)) (node (lf 8120901705) (lf 972886379418288198) (lf 8120901705) (lf 8120901705)) (node (lf 3391773) (lf 8191246171619522560036) (lf 3391773) (lf 3391773))) (node (node (lf 1812127763) (lf 136353669906516) (lf 1812127763) (lf 1812127763)) (node (lf 1581121) (lf 8634103167064992415834) (lf 1581121) (lf 1581121)) (node (lf 57731139018789) (lf 999900281473581064) (lf 57731139018789) (lf 57731139018789)) (lf 3473749)) (node (node (lf 1269911) (lf 8412697176895033917484) (lf 1269911) (lf 1269911)) (node (lf 98531217785703672605851654) (lf 1130494775867523092) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908913) (lf 6125012668180596998164) (lf 1908913) (lf 1908913)) (lf 3506559)) (node (node (lf 128655344107691) (lf 864793388808405050) (lf 128655344107691) (lf 128655344107691)) (node (lf 120959836651660) (lf 1130496975964553252) (lf 120959836651660) (lf 120959836651660)) (node (lf 1040507) (lf 999900282413105174) (lf 1040507) (lf 1040507)) (lf 1117018059967332363))) (node (node (node (lf 10000343173) (lf 125355869110316) (lf 10000343173) (lf 10000343173)) (node (lf 136352328261814) (lf 9371900862525073948744) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696388194831515674) (lf 5903588682303826657288) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3457325) (lf 7969885249331675054128) (lf 3457325) (lf 3457325))) (node (node (lf 696341) (lf 139653278580836) (lf 696341) (lf 696341)) (node (lf 869299194305118384) (lf 1130484879457419272) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 57731273252903) (lf 8191327221019652587528) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)) (node (node (lf 2885984291) (lf 8043618185729653817398) (lf 2885984291) (lf 2885984291)) (node (lf 57729796874311) (lf 1130500273559961622) (lf 57729796874311) (lf 57729796874311)) (node (lf 2007251) (lf 720657309608706068) (lf 2007251) (lf 2007251)) (lf 11543085067)) (node (node (lf 103915728511147) (lf 8486457139288823463994) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698586323) (lf 1130507971215212582) (lf 14698586323) (lf 14698586323)) (node (lf 2089087) (lf 8560181047596826542106) (lf 2089087) (lf 2089087)) (lf 15704342552))) (node (node (node (lf 9740205138888510980100) (lf 105565599039546) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 102816351084699) (lf 981901273039814740) (lf 102816351084699) (lf 102816351084699)) (node (lf 8523604059) (lf 8559964864919107715080) (lf 8523604059) (lf 8523604059)) (node (lf 3391803) (lf 999907981276201030) (lf 3391803) (lf 3391803))) (node (node (lf 13745439023113) (lf 7379535393577343860780) (lf 13745439023113) (lf 13745439023113)) (node (lf 14161633475) (lf 1130512367248523272) (lf 14161633475) (lf 14161633475)) (node (lf 57731273498697) (lf 7969660049559096819724) (lf 57731273498697) (lf 57731273498697)) (lf 3441003)) (node (node (lf 10773348923200854310916) (lf 900819986804178998) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 119310502125765) (lf 1130496975293464602) (lf 119310502125765) (lf 119310502125765)) (node (lf 2023543) (lf 7969786154746709934100) (lf 2023543) (lf 2023543)) (lf 954863182198259723)) (node (node (lf 4228259887) (lf 9371972912422530613306) (lf 4228259887) (lf 4228259887)) (node (lf 121510599237829) (lf 1130525563669954602) (lf 121510599237829) (lf 121510599237829)) (node (lf 3514795) (lf 101165807829024) (lf 3514795) (lf 3514795)) (lf 900822184887795736))) (node (node (node (lf 139275) (lf 128655746220096) (lf 139275) (lf 139275)) (node (lf 69823216705591) (lf 9150621005030519259220) (lf 69823216705591) (lf 69823216705591)) (node (lf 1859683) (lf 828752500516749320) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 8560262135479863541828) (lf 3162439) (lf 3162439))) (node (node (lf 14698373275) (lf 8043681230626878980140) (lf 14698373275) (lf 14698373275)) (node (lf 15369576645) (lf 1130494775330652172) (lf 15369576645) (lf 15369576645)) (node (lf 13355992207901063921738) (lf 7969714092754625363980) (lf 13355992207901063921738) (lf 13355992207901063921738)) (lf 3506553)) (node (node (lf 12215181474) (lf 1116992771199778870) (lf 12215181474) (lf 12215181474)) (node (lf 58829979639883) (lf 1130500274231050272) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781943) (lf 999880487445594132) (lf 16577781943) (lf 16577781943)) (lf 1144019866924613643)) (node (node (lf 417811) (lf 8412670166292385923136) (lf 417811) (lf 417811)) (node (lf 5973401685) (lf 16845832272) (lf 5973401685) (lf 5973401685)) (node (lf 3260687) (lf 8191327234213792120864) (lf 3260687) (lf 3260687)) (lf 109956934729752))))) (node (node (node (node (node (lf 155653) (lf 1144024264971190296) (lf 155653) (lf 155653)) (node (lf 12550824099) (lf 981890277923536960) (lf 12550824099) (lf 12550824099)) (node (lf 8120901719) (lf 1130514569895690302) (lf 8120901719) (lf 8120901719)) (node (lf 3227927) (lf 792723699739787300) (lf 3227927) (lf 3227927))) (node (node (lf 1140957193) (lf 119860189937736) (lf 1140957193) (lf 1140957193)) (node (lf 106115691405495) (lf 1053962166686400598) (lf 106115691405495) (lf 106115691405495)) (node (lf 15772459235) (lf 8191093033839028895752) (lf 15772459235) (lf 15772459235)) (node (lf 3342663) (lf 8191327255104513048646) (lf 3342663) (lf 3342663))) (node (node (lf 1812111373) (lf 8043735273822407524396) (lf 1812111373) (lf 1812111373)) (node (lf 15369674949) (lf 1130512367516958732) (lf 15369674949) (lf 15369674949)) (node (lf 15772442795) (lf 828753600296828940) (lf 15772442795) (lf 15772442795)) (lf 3391869)) (node (node (lf 1400875) (lf 8486529194683838267446) (lf 1400875) (lf 1400875)) (node (lf 15772246211) (lf 891800695404544032) (lf 15772246211) (lf 15772246211)) (node (lf 206716307161176) (lf 720658409120333846) (lf 206716307161176) (lf 206716307161176)) (lf 1026937269984591883))) (node (node (node (lf 106663500726404) (lf 1035953265466703896) (lf 106663500726404) (lf 106663500726404)) (node (lf 105015642742935) (lf 9150620994035402981440) (lf 105015642742935) (lf 105015642742935)) (node (lf 136354006204616) (lf 1103500669518282826) (lf 136354006204616) (lf 136354006204616)) (node (lf 3309861) (lf 855785095410728998) (lf 3309861) (lf 3309861))) (node (node (lf 10403111059) (lf 15704342614) (lf 10403111059) (lf 10403111059)) (node (lf 175926222913568) (lf 9371999951612480929882) (lf 175926222913568) (lf 175926222913568)) (node (lf 13134568224772871192612) (lf 8560172030501967134728) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3424599)) (node (node (lf 1827007) (lf 8634103141776224976940) (lf 1827007) (lf 1827007)) (node (lf 13423403202) (lf 1130512368053829652) (lf 13423403202) (lf 13423403202)) (node (lf 974899) (lf 693635711844433940) (lf 974899) (lf 974899)) (lf 102258473893899)) (node (node (lf 26941055131661) (lf 9150449853951027707962) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 1103489671851704356) (lf 5302214727) (lf 5302214727)) (node (lf 2056427) (lf 7231844337501482516506) (lf 2056427) (lf 2056427)) (lf 1144050653250650123))) (node (node (node (lf 13221601413) (lf 102266795671606) (lf 13221601413) (lf 13221601413)) (node (lf 34638576050203) (lf 1117002666804428872) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610245001371) (lf 6051198663690790535176) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244337) (lf 104465953325118) (lf 3244337) (lf 3244337))) (node (node (lf 14228299908) (lf 139653681234026) (lf 14228299908) (lf 14228299908)) (node (lf 1597507) (lf 1103472077786349576) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 5903624713299868942348) (lf 15638257863) (lf 15638257863)) (lf 3424613)) (node (node (lf 15235063971) (lf 9371783759039157452854) (lf 15235063971) (lf 15235063971)) (node (lf 48933703852101) (lf 1130514567211335702) (lf 48933703852101) (lf 48933703852101)) (node (lf 2023603) (lf 6493992585651732906004) (lf 2023603) (lf 2023603)) (lf 704523)) (node (node (lf 103915728511141) (lf 1026922976333447226) (lf 103915728511141) (lf 103915728511141)) (node (lf 981901281160872082) (lf 134701315129382) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 17114783967) (lf 7231862355198526914592) (lf 17114783967) (lf 17114783967)) (lf 900814488306286616))) (node (node (node (lf 13422895236) (lf 125356808634426) (lf 13422895236) (lf 13422895236)) (node (lf 9224227823600260169882) (lf 1144030862041071700) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 69825364418639) (lf 8559982879317617229832) (lf 69825364418639) (lf 69825364418639)) (node (lf 3244351) (lf 127555697705040) (lf 3244351) (lf 3244351))) (node (node (lf 18143619751945) (lf 9150422824656682041388) (lf 18143619751945) (lf 18143619751945)) (node (lf 55531042021381) (lf 972852294557827080) (lf 55531042021381) (lf 55531042021381)) (node (lf 136904835916005) (lf 828747003226963980) (lf 136904835916005) (lf 136904835916005)) (lf 3359091)) (node (node (lf 125355399856260) (lf 9150485880549023481910) (lf 125355399856260) (lf 125355399856260)) (node (lf 128106595147913) (lf 1103489671180615706) (lf 128106595147913) (lf 128106595147913)) (node (lf 8523800679) (lf 972878684514615316) (lf 8523800679) (lf 8523800679)) (lf 102260353220619)) (node (node (lf 11215908654132681342992) (lf 9372062984415078187066) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9002984002601856041108) (lf 1130514568956166192) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260681) (lf 882793493264105504) (lf 3260681) (lf 3260681)) (lf 1144016568389681176)))) (node (node (node (node (lf 286731) (lf 1035944469373550616) (lf 286731) (lf 286731)) (node (lf 20669939732) (lf 1116998268757917760) (lf 20669939732) (lf 20669939732)) (node (lf 66526426882073) (lf 1130525565012131902) (lf 66526426882073) (lf 66526426882073)) (node (lf 3408153) (lf 101166076264484) (lf 3408153) (lf 3408153))) (node (node (lf 3288473609) (lf 136352864600136) (lf 3288473609) (lf 3288473609)) (node (lf 140200686117047) (lf 1117018059967332438) (lf 140200686117047) (lf 140200686117047)) (node (lf 15772442819) (lf 7969786148149640167432) (lf 15772442819) (lf 15772442819)) (node (lf 3244363) (lf 1044953867785797712) (lf 3244363) (lf 3244363))) (node (node (lf 156132798840844) (lf 9150539918246993887276) (lf 156132798840844) (lf 156132798840844)) (node (lf 8412670170696942895236) (lf 1130525561656688652) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315742765) (lf 101164465651724) (lf 7315742765) (lf 7315742765)) (lf 3506557)) (node (node (lf 90068884532267569981440010) (lf 9150620988537844842550) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14832722117) (lf 137999447359520) (lf 14832722117) (lf 14832722117)) (node (lf 136905775325369) (lf 7969732112650693017622) (lf 136905775325369) (lf 136905775325369)) (lf 119852807929867))) (node (node (node (lf 2483101701) (lf 100067101294636) (lf 2483101701) (lf 2483101701)) (node (lf 9076653869361651925142) (lf 9372062987713613070400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644776136) (lf 134705073340496) (lf 16644776136) (lf 16644776136)) (node (lf 3309863) (lf 101166210482214) (lf 3309863) (lf 3309863))) (node (node (lf 14161240211) (lf 126458467762266) (lf 14161240211) (lf 14161240211)) (node (lf 106115691389105) (lf 9371999957110039068772) (lf 106115691389105) (lf 106115691389105)) (node (lf 128108474179749) (lf 8191246156226359771144) (lf 128108474179749) (lf 128108474179749)) (lf 3440987)) (node (node (lf 270361) (lf 9150638997438796218412) (lf 270361) (lf 270361)) (node (lf 15436669122) (lf 1103503964429336596) (lf 15436669122) (lf 15436669122)) (node (lf 811091) (lf 6125039689778361270292) (lf 811091) (lf 811091)) (lf 5771558923)) (node (node (lf 59926672416805) (lf 8043681238323460374586) (lf 59926672416805) (lf 59926672416805)) (node (lf 5436416017) (lf 137999715794980) (lf 5436416017) (lf 5436416017)) (node (lf 25502367852) (lf 7969714100451206758426) (lf 25502367852) (lf 25502367852)) (lf 12885426200))) (node (node (node (lf 73735) (lf 12214517814) (lf 73735) (lf 73735)) (node (lf 11585104749883086422042) (lf 9150566955237920948296) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 9224362949183415074970) (lf 7969660047360073564168) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3375413) (lf 107764488208452) (lf 3375413) (lf 3375413))) (node (node (lf 10256632912558071889926) (lf 819749695953223724) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 13356277955) (lf 1103478674856214536) (lf 13356277955) (lf 13356277955)) (node (lf 15504007335) (lf 6493920523659648335884) (lf 15504007335) (lf 15504007335)) (lf 3359079)) (node (node (lf 12013887651) (lf 8043645207327418089526) (lf 12013887651) (lf 12013887651)) (node (lf 48933166948361) (lf 1130522263792844822) (lf 48933166948361) (lf 48933166948361)) (node (lf 1859795) (lf 738671708118220820) (lf 1859795) (lf 1859795)) (lf 17046683659)) (node (node (lf 846773498580123812) (lf 1144016568389910586) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 1531272257522515988) (lf 1130531060959739942) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3162371) (lf 8191093047033168429088) (lf 3162371) (lf 3162371)) (lf 1144008871808172056))) (node (node (node (lf 221195) (lf 139650460008506) (lf 221195) (lf 221195)) (node (lf 105565801365676) (lf 9150566961834990714964) (lf 105565801365676) (lf 105565801365676)) (node (lf 6376071201) (lf 828750301493461000) (lf 6376071201) (lf 6376071201)) (node (lf 3408193) (lf 891820483728162884) (lf 3408193) (lf 3408193))) (node (node (lf 10330573015638421454868) (lf 864785692227010604) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 13490495683) (lf 1130531058946473992) (lf 13490495683) (lf 13490495683)) (node (lf 136904835915977) (lf 7969687071156861091852) (lf 136904835915977) (lf 136904835915977)) (lf 3539315)) (node (node (lf 56628540203047) (lf 8486457137089800208438) (lf 56628540203047) (lf 56628540203047)) (node (lf 128107668906121) (lf 134700509823002) (lf 128107668906121) (lf 128107668906121)) (node (lf 7986798647) (lf 882786896194338836) (lf 7986798647) (lf 7986798647)) (lf 1116994970222805003)) (node (node (lf 1369129474381430800) (lf 8412616123096857378880) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 52232775720983) (lf 1103503966308384816) (lf 52232775720983) (lf 52232775720983)) (node (lf 3195149) (lf 891800692518862880) (lf 3195149) (lf 3195149)) (lf 981890277923356696)))) (node (node (node (node (lf 548899) (lf 119852807929880) (lf 548899) (lf 548899)) (node (lf 34638307581975) (lf 8634058116775067467840) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526426865737) (lf 134703462613062) (lf 66526426865737) (lf 66526426865737)) (node (lf 3195163) (lf 8191237164420267802660) (lf 3195163) (lf 3195163))) (node (node (lf 5436219409) (lf 125358553464916) (lf 5436219409) (lf 5436219409)) (node (lf 17114325179) (lf 1117021358502264918) (lf 17114325179) (lf 17114325179)) (node (lf 59930162520101) (lf 909828288926007304) (lf 59930162520101) (lf 59930162520101)) (lf 3375445)) (node (node (lf 1319063) (lf 1053936877918928940) (lf 1319063) (lf 1319063)) (node (lf 56630687899719) (lf 720657312494387220) (lf 56630687899719) (lf 56630687899719)) (node (lf 2089191) (lf 675621313334919188) (lf 2089191) (lf 2089191)) (lf 3408255)) (node (node (lf 129205167022243) (lf 9372062982216054931510) (lf 129205167022243) (lf 129205167022243)) (node (lf 14765605060) (lf 1130531060557086752) (lf 14765605060) (lf 14765605060)) (node (lf 1121531563521802424) (lf 891813891356016662) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 1053962166686400523))) (node (node (node (lf 4630618117) (lf 116559775957036) (lf 4630618117) (lf 4630618117)) (node (lf 136902151184567) (lf 8486457146985404858440) (lf 136902151184567) (lf 136902151184567)) (node (lf 12765696389844703002698) (lf 1130531064717836382) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 3309867) (lf 8560262118987189125158) (lf 3309867) (lf 3309867))) (node (node (lf 204821) (lf 126459138850916) (lf 204821) (lf 204821)) (node (lf 106115557171361) (lf 9372063010803357253738) (lf 106115557171361) (lf 106115557171361)) (node (lf 1099004218327990436) (lf 972852292208951304) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3375457)) (node (node (lf 1573025) (lf 7379535399074901999670) (lf 1573025) (lf 1573025)) (node (lf 57729259987013) (lf 1130491477466808342) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023669) (lf 7010483405318030360596) (lf 2023669) (lf 2023669)) (lf 136347495104523)) (node (node (lf 11068532857727317475340) (lf 954865381355978810) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6107603027) (lf 1130500274633703462) (lf 6107603027) (lf 6107603027)) (node (lf 2007229) (lf 891813891624452122) (lf 2007229) (lf 2007229)) (lf 14630469656))) (node (node (node (lf 1122313) (lf 128655075131446) (lf 1122313) (lf 1122313)) (node (lf 103916399583387) (lf 9150620998433449492552) (lf 103916399583387) (lf 103916399583387)) (node (lf 1810645) (lf 7305586267904576503816) (lf 1810645) (lf 1810645)) (node (lf 3506485) (lf 909835988728627270) (lf 3506485) (lf 3506485))) (node (node (lf 12282159251) (lf 9150404810258172526636) (lf 12282159251) (lf 12282159251)) (node (lf 13624729795) (lf 1130507969201946632) (lf 13624729795) (lf 13624729795)) (node (lf 9076843046387410583718) (lf 7305577262904345001996) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3309929)) (node (node (lf 6778298403) (lf 9150449851752004452406) (lf 6778298403) (lf 6778298403)) (node (lf 57729796874249) (lf 1130493676758532122) (lf 57729796874249) (lf 57729796874249)) (node (lf 2040053) (lf 828753600833699860) (lf 2040053) (lf 2040053)) (lf 1144008871808172039)) (node (node (lf 846773498580074636) (lf 9150566947541339553850) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 119311307530437) (lf 1130512369530224682) (lf 119311307530437) (lf 119311307530437)) (node (lf 3293443) (lf 855785095008075808) (lf 3293443) (lf 3293443)) (lf 981884780365135896))) (node (node (node (lf 9887652990688889487364) (lf 119859653066816) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 69823350956091) (lf 9150611997831264501844) (lf 69823350956091) (lf 69823350956091)) (node (lf 193520355442720) (lf 720650712538939400) (lf 193520355442720) (lf 193520355442720)) (node (lf 3547567) (lf 999906875724660804) (lf 3547567) (lf 3547567))) (node (node (lf 6107389979) (lf 9371810775139363586092) (lf 6107389979) (lf 6107389979)) (node (lf 15369543875) (lf 1130488178260787212) (lf 15369543875) (lf 15369543875)) (node (lf 16712016073) (lf 7231844329804901122060) (lf 16712016073) (lf 16712016073)) (lf 3424633)) (node (node (lf 10847144912193109417990) (lf 1026920777310191670) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1044953874296258696) (lf 1103473178908606496) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16712130743) (lf 891794095449096212) (lf 16712130743) (lf 16712130743)) (lf 981890277923356683)) (node (node (lf 450611) (lf 9371846814931498893376) (lf 450611) (lf 450611)) (node (lf 103367511432038939215151126) (lf 138001461477438) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3162383) (lf 972865486348484640) (lf 3162383) (lf 3162383)) (lf 1116998268757737496)))) (node (node (node (node (lf 1597573) (lf 139646433148952) (lf 1597573) (lf 1597573)) (node (lf 101717107859607) (lf 8634103152771341254720) (lf 101717107859607) (lf 101717107859607)) (node (lf 5973286937) (lf 1103503967784779846) (lf 5973286937) (lf 5973286937)) (node (lf 3440925) (lf 8560181053094384680996) (lf 3440925) (lf 3440925))) (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (node (lf 35738356162593) (lf 9150612001129799385178) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162274341) (lf 1044936277747367944) (lf 59930162274341) (lf 59930162274341)) (lf 3490133)) (node (node (lf 1564827) (lf 8634058105779951190060) (lf 1564827) (lf 1564827)) (node (lf 98531217821732469624815622) (lf 134702523645972) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1900720) (lf 828747003763834900) (lf 1900720) (lf 1900720)) (lf 3539327)) (node (node (lf 1053944578930204834) (lf 8043645209526441345082) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 14765555852) (lf 1103478676735262756) (lf 14765555852) (lf 14765555852)) (node (lf 1007723) (lf 882787995705966614) (lf 1007723) (lf 1007723)) (lf 1144039658134208523))) (node (node (node (lf 11074084997) (lf 126455380754476) (lf 11074084997) (lf 11074084997)) (node (lf 16644513974) (lf 981894675970048072) (lf 16644513974) (lf 16644513974)) (node (lf 122610379350219) (lf 828739306377019400) (lf 122610379350219) (lf 122610379350219)) (node (lf 3506477) (lf 972874282441506864) (lf 3506477) (lf 3506477))) (node (node (lf 10000416900) (lf 128658296356966) (lf 10000416900) (lf 10000416900)) (node (lf 869299194305118368) (lf 1130485978969063432) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13208400238713586335814) (lf 8560262102494514708488) (lf 13208400238713586335814) (lf 13208400238713586335814)) (lf 3514795)) (node (node (lf 2886000675) (lf 8412553067204515938358) (lf 2886000675) (lf 2886000675)) (node (lf 44535120453641) (lf 134702523662358) (lf 44535120453641) (lf 44535120453641)) (node (lf 2007219) (lf 7969714097152671875092) (lf 2007219) (lf 2007219)) (lf 12214255627)) (node (node (lf 97318390292621) (lf 8634031091878768312378) (lf 97318390292621) (lf 97318390292621)) (node (lf 14295916739) (lf 1130511269750145062) (lf 14295916739) (lf 14295916739)) (node (lf 1720444884832141406) (lf 8191327230915257237530) (lf 1720444884832141406) (lf 1720444884832141406)) (lf 16643981336))) (node (node (node (lf 9740205143287027277830) (lf 109963645616186) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 9224227824150620029098) (lf 1026937269984608340) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6376054863) (lf 5903651732698609958920) (lf 6376054863) (lf 6376054863)) (node (lf 3440955) (lf 1044943977549987910) (lf 3440955) (lf 3440955))) (node (node (lf 48929945346069) (lf 7822257251347178405932) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235375299) (lf 1130514566271811592) (lf 15235375299) (lf 15235375299)) (node (lf 66527500755017) (lf 8191020978444014092300) (lf 66527500755017) (lf 66527500755017)) (lf 3457387)) (node (node (lf 125905692565667) (lf 8043681236124437119030) (lf 125905692565667) (lf 125905692565667)) (node (lf 128106595147973) (lf 1130500273828397082) (lf 128106595147973) (lf 128106595147973)) (node (lf 8523817079) (lf 855785094202769428) (lf 8523817079) (lf 8523817079)) (lf 100061329932299)) (node (node (lf 3154468903) (lf 9150620990736868098106) (lf 3154468903) (lf 3154468903)) (node (lf 121510599237781) (lf 134702523875376) (lf 121510599237781) (lf 121510599237781)) (node (lf 3383707) (lf 972878685319921696) (lf 3383707) (lf 3383707)) (lf 954865381221548056))) (node (node (node (lf 385035) (lf 136352327729216) (lf 385035) (lf 385035)) (node (lf 69823216705583) (lf 9150639019429028773972) (lf 69823216705583) (lf 69823216705583)) (node (lf 6913040483) (lf 7231862342004387381256) (lf 6913040483) (lf 6913040483)) (node (lf 3211591) (lf 8560199086184591867974) (lf 3211591) (lf 3211591))) (node (node (lf 120409073868947) (lf 8486403088396713525292) (lf 120409073868947) (lf 120409073868947)) (node (lf 13490495621) (lf 1130496974353940492) (lf 13490495621) (lf 13490495621)) (node (lf 13355992207901063921706) (lf 8560009903114404757516) (lf 13355992207901063921706) (lf 13355992207901063921706)) (lf 3539321)) (node (node (lf 15436406946) (lf 1144014369366655030) (lf 15436406946) (lf 15436406946)) (node (lf 58829979607107) (lf 134702523744288) (lf 58829979607107) (lf 58829979607107)) (node (lf 1144050661371723958) (lf 1044916484390387732) (lf 1144050661371723958) (lf 1144050661371723958)) (lf 1026930672914726919)) (node (node (lf 3959873587) (lf 8486457142587358347328) (lf 3959873587) (lf 3959873587)) (node (lf 48934106603593) (lf 134704671424600) (lf 48934106603593) (lf 48934106603593)) (node (lf 3293455) (lf 8560289137286418513952) (lf 3293455) (lf 3293455)) (lf 981894675969933336))))) (node (node (node (node (node (lf 286725) (lf 116554004594712) (lf 286725) (lf 286725)) (node (lf 12550824083) (lf 1026926274868330560) (lf 12550824083) (lf 12550824083)) (node (lf 5973401625) (lf 134702925742142) (lf 5973401625) (lf 5973401625)) (node (lf 3277079) (lf 7969786163542802956324) (lf 3277079) (lf 3277079))) (node (node (lf 3288473613) (lf 125357748158536) (lf 3288473613) (lf 3288473613)) (node (lf 12953575611) (lf 1117012562409111638) (lf 12953575611) (lf 12953575611)) (node (lf 15369789635) (lf 828753600028393480) (lf 15369789635) (lf 15369789635)) (node (lf 3424585) (lf 8560262136579375169606) (lf 3424585) (lf 3424585))) (node (node (lf 2214764557) (lf 8412670155297269645356) (lf 2214764557) (lf 2214764557)) (node (lf 14295801989) (lf 134699570298892) (lf 14295801989) (lf 14295801989)) (node (lf 15772246187) (lf 7969759128750899150860) (lf 15772246187) (lf 15772246187)) (lf 3416479)) (node (node (lf 58827831877675) (lf 8634103147273783115830) (lf 58827831877675) (lf 58827831877675)) (node (lf 15772377291) (lf 1130512368859136032) (lf 15772377291) (lf 15772377291)) (node (lf 206716307046488) (lf 7969714098252183502870) (lf 206716307046488) (lf 206716307046488)) (lf 1053958868151468043))) (node (node (node (lf 1089541) (lf 1144039658134208536) (lf 1089541) (lf 1089541)) (node (lf 135802505322647) (lf 9371981922920320254016) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564360392) (lf 1130525565817438282) (lf 14564360392) (lf 14564360392)) (node (lf 3162407) (lf 882806693175001126) (lf 3162407) (lf 3162407))) (node (node (lf 12013723795) (lf 16643981398) (lf 12013723795) (lf 12013723795)) (node (lf 106115691421881) (lf 9372063002007264231514) (lf 106115691421881) (lf 106115691421881)) (node (lf 128108474425541) (lf 7453376393276635529224) (lf 128108474425541) (lf 128108474425541)) (lf 3490135)) (node (node (lf 999903581619568790) (lf 9150611975841031946284) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 126457260597442) (lf 134700107169812) (lf 126457260597442) (lf 126457260597442)) (node (lf 1007715) (lf 7969687075554907602964) (lf 1007715) (lf 1007715)) (lf 105557411430411)) (node (node (lf 24741897609229) (lf 9371810782835944980538) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 1103490771363348516) (lf 6375989323) (lf 6375989323)) (node (lf 2056411) (lf 7305631313796454940698) (lf 2056411) (lf 2056411)) (lf 11543085080))) (node (node (node (lf 11074183301) (lf 105565330604086) (lf 11074183301) (lf 11074183301)) (node (lf 11585104751532957909034) (lf 1144024264971305032) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 9224371956933029675210) (lf 828743704423596040) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260721) (lf 972881985465417790) (lf 3260721) (lf 3260721))) (node (node (lf 1237015) (lf 139654620758136) (lf 1237015) (lf 1237015)) (node (lf 4765294659) (lf 1130493675550572552) (lf 4765294659) (lf 4765294659)) (node (lf 15638257831) (lf 6051198665889813790732) (lf 15638257831) (lf 15638257831)) (lf 3457381)) (node (node (lf 11476983971) (lf 7379562420672666271798) (lf 11476983971) (lf 11476983971)) (node (lf 57729796874309) (lf 134700241387542) (lf 57729796874309) (lf 57729796874309)) (node (lf 2056419) (lf 828752501322055700) (lf 2056419) (lf 2056419)) (lf 15301640203)) (node (node (lf 97318390243469) (lf 1035930175722405946) (lf 97318390243469) (lf 97318390243469)) (node (lf 1744981) (lf 137999850012710) (lf 1744981) (lf 1744981)) (node (lf 17114783935) (lf 7305649331493499338784) (lf 17114783935) (lf 17114783935)) (lf 954857684640038936))) (node (node (node (lf 1638537) (lf 126456320278586) (lf 1638537) (lf 1638537)) (node (lf 12953559227) (lf 8412697198885266473044) (lf 12953559227) (lf 12953559227)) (node (lf 17114587355) (lf 6051252706886319079432) (lf 17114587355) (lf 17114587355)) (node (lf 3277119) (lf 999917876880851032) (lf 3277119) (lf 3277119))) (node (node (lf 48930482233365) (lf 9371783753541599313964) (lf 48930482233365) (lf 48930482233365)) (node (lf 11953868501719538221060) (lf 1130522262853320712) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 128108608659657) (lf 7231817308207136849932) (lf 128108608659657) (lf 128108608659657)) (lf 3391859)) (node (node (lf 1026915284114751620) (lf 9371846809433940754486) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107668906181) (lf 1103490770692259866) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523800663) (lf 999900282278887444) (lf 8523800663) (lf 8523800663)) (lf 981886979388424203)) (node (node (lf 1369129474381430828) (lf 7822320312737077985344) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 9003002017000365523092) (lf 134701986218032) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293449) (lf 7969876233336327274528) (lf 3293449) (lf 3293449)) (lf 900825483422728216)))) (node (node (node (node (lf 548875) (lf 1053958868151468056) (lf 548875) (lf 548875)) (node (lf 169328146415636) (lf 1144019866924793920) (lf 169328146415636) (lf 169328146415636)) (node (lf 5973385289) (lf 1130531062570352702) (lf 5973385289) (lf 5973385289)) (node (lf 3490073) (lf 972878685588357156) (lf 3490073) (lf 3490073))) (node (node (lf 5435957257) (lf 139651399532616) (lf 5435957257) (lf 5435957257)) (node (lf 17114341567) (lf 1144039658134208598) (lf 17114341567) (lf 17114341567)) (node (lf 15772442787) (lf 855785093397463048) (lf 15772442787) (lf 15772442787)) (node (lf 3178833) (lf 1044957166320730192) (lf 3178833) (lf 3178833))) (node (node (lf 156132396138508) (lf 9371900847131911159852) (lf 156132396138508) (lf 156132396138508)) (node (lf 1630279) (lf 1130485979774369812) (lf 1630279) (lf 1630279)) (node (lf 7315693613) (lf 972878683977744396) (lf 7315693613) (lf 7315693613)) (lf 3539325)) (node (node (lf 102815948431523) (lf 9371981917422762115126) (lf 102815948431523) (lf 102815948431523)) (node (lf 13624713357) (lf 1103500666699710496) (lf 13624713357) (lf 13624713357)) (node (lf 136904835801273) (lf 828753600967917590) (lf 136904835801273) (lf 136904835801273)) (lf 136347495612427))) (node (node (node (lf 4630585349) (lf 102266124582956) (lf 4630585349) (lf 4630585349)) (node (lf 9076626847213796245654) (lf 954873077937373256) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136354006204616) (lf 138003608223824) (lf 136354006204616) (lf 136354006204616)) (node (lf 3162411) (lf 972878685722574886) (lf 3162411) (lf 3162411))) (node (node (lf 7748434236364146507923) (lf 128657491050586) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 106115691389089) (lf 9372063007504822370404) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099005867797004484) (lf 8560181037701221892104) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3490139)) (node (node (lf 4362346513) (lf 9371999926323713490988) (lf 4362346513) (lf 4362346513)) (node (lf 1646665) (lf 1130525562193559572) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 6272613642368306118676) (lf 811059) (lf 811059)) (lf 119852807421963)) (node (node (lf 59926672416781) (lf 8412616119798322495546) (lf 59926672416781) (lf 59926672416781)) (node (lf 1513254010252492816) (lf 1103503965503078436) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 2056413) (lf 8560009910810986151962) (lf 2056413) (lf 2056413)) (lf 13422362648))) (node (node (node (lf 188423) (lf 119858981978166) (lf 188423) (lf 188423)) (node (lf 105016045559987) (lf 9371927884122838220872) (lf 105016045559987) (lf 105016045559987)) (node (lf 9224371956382669815962) (lf 8559955857719852957704) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3391797) (lf 972885284000301124) (lf 3391797) (lf 3391797))) (node (node (lf 10256777027746147745798) (lf 8043600165833586163756) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 13624713411) (lf 1130500272620437512) (lf 13624713411) (lf 13624713411)) (node (lf 16577781959) (lf 828743704692031500) (lf 16577781959) (lf 16577781959)) (lf 3408231)) (node (node (lf 15235113123) (lf 8412580088802280210486) (lf 15235113123) (lf 15235113123)) (node (lf 57729259970569) (lf 1130525562327777302) (lf 57729259970569) (lf 57729259970569)) (node (lf 1859763) (lf 7969732111551181389844) (lf 1859763) (lf 1859763)) (lf 837764092583575563)) (node (node (lf 792728653582860428) (lf 8412697184591615311930) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12544182333624451366932) (lf 1130500274902138922) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3187075) (lf 828753601639006240) (lf 3187075) (lf 3187075)) (lf 900819985864507416))) (node (node (node (lf 352267) (lf 109964048269376) (lf 352267) (lf 352267)) (node (lf 1564735) (lf 9371927890719907987540) (lf 1564735) (lf 1564735)) (node (lf 6376005665) (lf 7010483398720960593928) (lf 6376005665) (lf 6376005665)) (node (lf 3440961) (lf 7969885260326791331908) (lf 3440961) (lf 3440961))) (node (node (lf 10330573015638421454856) (lf 8412580083304722071596) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 117111478853827) (lf 1103463281961631756) (lf 117111478853827) (lf 117111478853827)) (node (lf 16712016101) (lf 8559982881516640485388) (lf 16712016101) (lf 16712016101)) (lf 3252619)) (node (node (lf 10846928735012479320070) (lf 8634031089679745056822) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1044953874296258756) (lf 137999044706330) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7986667575) (lf 7969876226739257507860) (lf 7986667575) (lf 7986667575)) (lf 1144016568389681163)) (node (node (lf 12953460909) (lf 8486403099391829803072) (lf 12953460909) (lf 12953460909)) (node (lf 48934106488855) (lf 1130525564072607792) (lf 48934106488855) (lf 48934106488855)) (node (lf 3244301) (lf 7969885240535582031904) (lf 3244301) (lf 3244301)) (lf 1026926274868150296)))) (node (node (node (node (lf 77978150488493595035746308) (lf 125351037157400) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101717107957927) (lf 9150566950839874437184) (lf 101717107957927) (lf 101717107957927)) (node (lf 48933972287513) (lf 138001997496390) (lf 48933972287513) (lf 48933972287513)) (node (lf 3244315) (lf 891802891542118436) (lf 3244315) (lf 3244315))) (node (node (lf 1204243) (lf 126458065109076) (lf 1204243) (lf 1204243)) (node (lf 17114325175) (lf 1144042956669141078) (lf 17114325175) (lf 17114325175)) (node (lf 59930430971973) (lf 101164197216264) (lf 59930430971973) (lf 59930430971973)) (lf 3391829)) (node (node (lf 1564833) (lf 1116987273641639980) (lf 1564833) (lf 1564833)) (node (lf 56630687948871) (lf 1130491477332590612) (lf 56630687948871) (lf 56630687948871)) (node (lf 17114685671) (lf 7969669061156398088212) (lf 17114685671) (lf 17114685671)) (lf 3441023)) (node (node (lf 102266125508770) (lf 7379562422871689527354) (lf 102266125508770) (lf 102266125508770)) (node (lf 13557596300) (lf 1130494776941264932) (lf 13557596300) (lf 13557596300)) (node (lf 1121530463204868280) (lf 101165136740374) (lf 1121530463204868280) (lf 1121530463204868280)) (lf 1117012562409111563))) (node (node (node (lf 4630814725) (lf 11543429164) (lf 4630814725) (lf 4630814725)) (node (lf 12886417590) (lf 8634031099575349706824) (lf 12886417590) (lf 12886417590)) (node (lf 12765696389844703002650) (lf 5460866824533992112136) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3375405) (lf 7969786166841337839658) (lf 3375405) (lf 3375405))) (node (node (lf 5704458261) (lf 128658162139236) (lf 5704458261) (lf 5704458261)) (node (lf 106115557105825) (lf 1130480481410842632) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099005867796758692) (lf 999873890375827464) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3408225)) (node (node (lf 1335331) (lf 7822257256844736544822) (lf 1335331) (lf 1335331)) (node (lf 40136939708425) (lf 1130494776001740822) (lf 40136939708425) (lf 40136939708425)) (node (lf 2056437) (lf 7231844334202947633172) (lf 2056437) (lf 2056437)) (lf 139646432641035)) (node (node (lf 11068532859376786243596) (lf 8043735281518988918842) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6107619411) (lf 134702523793446) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 101165405175834) (lf 1810621) (lf 1810621)) (lf 15301640216))) (node (node (node (lf 9739988966106397196292) (lf 136351656640566) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 105015911276715) (lf 9150639012831959007304) (lf 105015911276715) (lf 105015911276715)) (node (lf 1826911) (lf 675614716265152520) (lf 1826911) (lf 1826911)) (node (lf 3522869) (lf 108863999836230) (lf 3522869) (lf 3522869))) (node (node (lf 12215050386) (lf 9371765739143089799212) (lf 12215050386) (lf 12215050386)) (node (lf 14161600707) (lf 1103489669972656136) (lf 14161600707) (lf 14161600707)) (node (lf 1908841) (lf 7453151215494289850380) (lf 1908841) (lf 1908841)) (lf 3359083)) (node (node (lf 6778363941) (lf 9371810780636921724982) (lf 6778363941) (lf 6778363941)) (node (lf 57730333745161) (lf 1103473178505953306) (lf 57730333745161) (lf 57730333745161)) (node (lf 2007269) (lf 828755799856988180) (lf 2007269) (lf 2007269)) (lf 837769590141796363)) (node (node (lf 3288719403) (lf 9371927876426256826426) (lf 3288719403) (lf 3288719403)) (node (lf 119311307530389) (lf 1130514568553513002) (lf 119311307530389) (lf 119311307530389)) (node (lf 3318163) (lf 882806692772347936) (lf 3318163) (lf 3318163)) (lf 1026920777309929496))) (node (node (node (lf 11610988677) (lf 125357211287616) (lf 11610988677) (lf 11610988677)) (node (lf 69823350956087) (lf 9371972926716181774420) (lf 69823350956087) (lf 69823350956087)) (node (lf 193520355377184) (lf 7969714090555602108424) (lf 193520355377184) (lf 193520355377184)) (node (lf 3195205) (lf 1044942872669454404) (lf 3195205) (lf 3195205))) (node (node (lf 10404369013426299748362) (lf 7822320301741961707564) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 125908377182403) (lf 1103469879031496716) (lf 125908377182403) (lf 125908377182403)) (node (lf 1117020816129425608) (lf 7305631306099873546252) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3449251)) (node (node (lf 88859811120685952352403462) (lf 1035927976699150390) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1044953874296242312) (lf 1130494776672829472) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 17114783975) (lf 7969885233938512265236) (lf 17114783975) (lf 17114783975)) (lf 1026926274868150283)) (node (node (lf 483379) (lf 954868679890862144) (lf 483379) (lf 483379)) (node (lf 103367511432038939215052822) (lf 134703731900490) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211535) (lf 999887084515360800) (lf 3211535) (lf 3211535)) (lf 1144019866924613656)))) (node (node (node (node (lf 1335443) (lf 1026940568519524376) (lf 1335443) (lf 1335443)) (node (lf 135802102669479) (lf 9150611986836148224064) (lf 135802102669479) (lf 135802102669479)) (node (lf 8120901657) (lf 1130525565549002822) (lf 8120901657) (lf 8120901657)) (node (lf 3473693) (lf 972867685371740196) (lf 3473693) (lf 3473693))) (node (node (lf 10403094675) (lf 14630469718) (lf 10403094675) (lf 10403094675)) (node (lf 175926223028272) (lf 9371972930014716657754) (lf 175926223028272) (lf 175926223028272)) (node (lf 13134568226422340206660) (lf 7305793433487435923464) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3539285)) (node (node (lf 1826971) (lf 9150566939844758159404) (lf 1826971) (lf 1826971)) (node (lf 98531217821735768226848774) (lf 101165002874900) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1007735) (lf 7231817312605183361044) (lf 1007735) (lf 1007735)) (lf 196619)) (node (node (lf 128655344099490) (lf 8412580091001303466042) (lf 128655344099490) (lf 128655344099490)) (node (lf 5436465227) (lf 1130500274499485732) (lf 5436465227) (lf 5436465227)) (node (lf 1007707) (lf 6051252716781923729434) (lf 1007707) (lf 1007707)) (lf 1117021358502264843))) (node (node (node (lf 13221568645) (lf 128654404042796) (lf 13221568645) (lf 13221568645)) (node (lf 136352328261814) (lf 1026930672914841672) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350171) (lf 5534689829625983565832) (lf 122610379350171) (lf 122610379350171)) (node (lf 3522861) (lf 882809992917844030) (lf 3522861) (lf 3522861))) (node (node (lf 14228299922) (lf 136354877866086) (lf 14228299922) (lf 14228299922)) (node (lf 869299194305052832) (lf 1130488177992351752) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 13208400238713586335782) (lf 8560289124092278980616) (lf 13208400238713586335782) (lf 13208400238713586335782)) (lf 3539297)) (node (node (lf 11208532131) (lf 8486340043499488362550) (lf 11208532131) (lf 11208532131)) (node (lf 57730333745223) (lf 138001058545686) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056439) (lf 8191075026037589147668) (lf 2056439) (lf 2056439)) (lf 12482723851)) (node (node (lf 103915460059301) (lf 9150539925943575281722) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916691) (lf 1103490771497566246) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884832141374) (lf 6272631663363885400096) (lf 1720444884832141374) (lf 1720444884832141374)) (lf 17046683672))) (node (node (node (lf 1122436) (lf 116560715481146) (lf 1122436) (lf 1122436)) (node (lf 9224227824150620029082) (lf 1035944469373567060) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8523604055) (lf 828747002958528520) (lf 8523604055) (lf 8523604055)) (node (lf 3473723) (lf 111063023091786) (lf 3473723) (lf 3473723))) (node (node (lf 18143619768329) (lf 837764094462738476) (lf 18143619768329) (lf 18143619768329)) (node (lf 8338874188302428700867) (lf 134699301863432) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 66527500738633) (lf 8559955859918876213260) (lf 66527500738633) (lf 66527500738633)) (lf 3539307)) (node (node (lf 125905692565637) (lf 8412616117599299239990) (lf 125905692565637) (lf 125905692565637)) (node (lf 110514274869385) (lf 134702523695130) (lf 110514274869385) (lf 110514274869385)) (node (lf 8121147495) (lf 882806691967041556) (lf 8121147495) (lf 8121147495)) (lf 981884780365135883)) (node (node (lf 4228243499) (lf 9371981919621785370682) (lf 4228243499) (lf 4228243499)) (node (lf 119311307415701) (lf 1130507971886301232) (lf 119311307415701) (lf 119311307415701)) (node (lf 3178761) (lf 999900283084193824) (lf 3178761) (lf 3178761)) (lf 102260353220632))) (node (node (node (lf 647179) (lf 139650862661696) (lf 647179) (lf 647179)) (node (lf 11732417495893935570990) (lf 9371999948313946046548) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 7181475939) (lf 7305649318299359805448) (lf 7181475939) (lf 7181475939)) (node (lf 3227975) (lf 972886377069412422) (lf 3227975) (lf 3227975))) (node (node (lf 119859250946194) (lf 8633977040986658373676) (lf 119859250946194) (lf 119859250946194)) (node (lf 125908377215173) (lf 1130500272888872972) (lf 125908377215173) (lf 125908377215173)) (node (lf 109412288167125515646877738) (lf 6272631652368769122316) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3187075)) (node (node (lf 126456052375714) (lf 8412697182392592056374) (lf 126456052375714) (lf 126456052375714)) (node (lf 12175256455500754599946) (lf 138001058627616) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 2039929) (lf 8191327227616722354196) (lf 2039929) (lf 2039929)) (lf 1026930672914726923)) (node (node (lf 12550856883) (lf 8634031095177303195712) (lf 12550856883) (lf 12550856883)) (node (lf 66526426882133) (lf 134705074077790) (lf 66526426882133) (lf 66526426882133)) (node (lf 3326223) (lf 828753601907441700) (lf 3326223) (lf 3326223)) (lf 1026930672914726936))))) (node (node (node (node (node (lf 548869) (lf 981901273039798296) (lf 548869) (lf 548869)) (node (lf 837769598262853778) (lf 1035933474257289280) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426882121) (lf 138001460625470) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293463) (lf 855785095276511268) (lf 3293463) (lf 3293463))) (node (node (lf 5435957261) (lf 126457259802696) (lf 5435957261) (lf 5435957261)) (node (lf 140200686117051) (lf 1035953265466703958) (lf 140200686117051) (lf 140200686117051)) (node (lf 15369789603) (lf 6494019600652427411464) (lf 15369789603) (lf 15369789603)) (node (lf 3162443) (lf 8560289158177139441734) (lf 3162443) (lf 3162443))) (node (node (lf 1279039888104259596) (lf 8486457131592242069548) (lf 1279039888104259596) (lf 1279039888104259596)) (node (lf 15369543813) (lf 137998105182220) (lf 15369543813) (lf 15369543813)) (node (lf 1126029114627145898) (lf 828759097855049740) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3441021)) (node (node (lf 90067113590792198824411146) (lf 9150611981338590085174) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 129207314768067) (lf 1130514567882424352) (lf 129207314768067) (lf 129207314768067)) (node (lf 136905775456473) (lf 8560009908611962896406) (lf 136905775456473) (lf 136905775456473)) (lf 1117009263874179083))) (node (node (node (lf 872488965) (lf 1053968763756265496) (lf 872488965) (lf 872488965)) (node (lf 7010591510958326464662) (lf 9150639008433912496192) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 16644776148) (lf 134704670638160) (lf 16644776148) (lf 16644776148)) (node (lf 3227943) (lf 891813892429758502) (lf 3227943) (lf 3227943))) (node (node (lf 14161207443) (lf 17046683734) (lf 14161207443) (lf 14161207443)) (node (lf 106115691421873) (lf 9371981942711529554020) (lf 106115691421873) (lf 106115691421873)) (node (lf 128108474425509) (lf 891787498379329544) (lf 128108474425509) (lf 128108474425509)) (lf 3359067)) (node (node (lf 1318945) (lf 9371972904725949218860) (lf 1318945) (lf 1318945)) (node (lf 126457260597442) (lf 1103500665894404116) (lf 126457260597442) (lf 126457260597442)) (node (lf 1007699) (lf 8559982885914686996500) (lf 1007699) (lf 1007699)) (lf 109955994812427)) (node (node (lf 59926403964965) (lf 7822320309438543102010) (lf 59926403964965) (lf 59926403964965)) (node (lf 6375989319) (lf 1130512369127571492) (lf 6375989319) (lf 6375989319)) (node (lf 2056379) (lf 7453205266386399789082) (lf 2056379) (lf 2056379)) (lf 12214255640))) (node (node (node (lf 13221666949) (lf 109963377180726) (lf 13221666949) (lf 13221666949)) (node (lf 11585104751532957909018) (lf 8412697192288196706376) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 9224371956933029675162) (lf 7305577260705321746440) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3309873) (lf 1044939579503476798) (lf 3309873) (lf 3309873))) (node (node (lf 47832447000599) (lf 7379517379178834346028) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033730115) (lf 1130494775062216712) (lf 5033730115) (lf 5033730115)) (node (lf 135805324288167) (lf 6124985642184786214924) (lf 135805324288167) (lf 135805324288167)) (lf 3506533)) (node (node (lf 12013854883) (lf 7822284278442500816950) (lf 12013854883) (lf 12013854883)) (node (lf 44535120437257) (lf 137998776270870) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056403) (lf 7231862348601457147924) (lf 2056403) (lf 2056403)) (lf 15435874315)) (node (node (lf 103915728511117) (lf 1053944574500323386) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933972254741) (lf 1103503965637296166) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114587327) (lf 738678305187987488) (lf 17114587327) (lf 17114587327)) (lf 94563771711512))) (node (node (node (lf 13422895236) (lf 128655343566906) (lf 13422895236) (lf 13422895236)) (node (lf 12685107373) (lf 8486484175180238897236) (lf 12685107373) (lf 12685107373)) (node (lf 17047478490) (lf 6125039683181291503624) (lf 17047478490) (lf 17047478490)) (node (lf 3350935) (lf 1044953873154637912) (lf 3350935) (lf 3350935))) (node (node (lf 48929945329673) (lf 7379562415175108132908) (lf 48929945329673) (lf 48929945329673)) (node (lf 11953940559313576148996) (lf 1103503963624030216) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16712016103) (lf 7305604284502109274124) (lf 16712016103) (lf 16712016103)) (lf 3424627)) (node (node (lf 125355869642884) (lf 8043735279319965663286) (lf 125355869642884) (lf 125355869642884)) (node (lf 119310502109321) (lf 1130512368456482842) (lf 119310502109321) (lf 119310502109321)) (node (lf 8523800631) (lf 1044936278552674324) (lf 8523800631) (lf 8523800631)) (lf 1026922976333217803)) (node (node (lf 1369121227842879504) (lf 900825484362317888) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 9003002018649834291348) (lf 138000521101360) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3326217) (lf 8191237162221244547104) (lf 3326217) (lf 3326217)) (lf 954868679756480536)))) (node (node (node (node (lf 286739) (lf 1117009263874179096) (lf 286739) (lf 286739)) (node (lf 20669825044) (lf 8412697187890150195264) (lf 20669825044) (lf 20669825044)) (node (lf 8120901717) (lf 138001863278660) (lf 8120901717) (lf 8120901717)) (node (lf 3522841) (lf 7305793448880598712356) (lf 3522841) (lf 3522841))) (node (node (lf 3288604689) (lf 14227783764) (lf 3288604689) (lf 3288604689)) (node (lf 12819325111) (lf 1117019159478976598) (lf 12819325111) (lf 12819325111)) (node (lf 8634112179769926238370) (lf 882806691161735176) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244369) (lf 8560289168072744091736) (lf 3244369) (lf 3244369))) (node (node (lf 156132798791692) (lf 981879282807259180) (lf 156132798791692) (lf 156132798791692)) (node (lf 56629748359235) (lf 1130488178797658132) (lf 56629748359235) (lf 56629748359235)) (node (lf 1925351) (lf 5903633724897170210836) (lf 1925351) (lf 1925351)) (lf 3359103)) (node (node (lf 129204227498147) (lf 9150639002936354357302) (lf 129204227498147) (lf 129204227498147)) (node (lf 14832722061) (lf 1103503965234642976) (lf 14832722061) (lf 14832722061)) (node (lf 1121531563521933528) (lf 828759098526138390) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 139646433148939))) (node (node (node (lf 1409392645) (lf 105564659515436) (lf 1409392645) (lf 1409392645)) (node (lf 9076653869361651826838) (lf 8043735289215570313288) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 138004279394384) (lf 1794139) (lf 1794139)) (node (lf 3195179) (lf 999900283486847014) (lf 3195179) (lf 3195179))) (node (node (lf 1220629) (lf 136354072559706) (lf 1220629) (lf 1220629)) (node (lf 106115691323553) (lf 9150639029324633423974) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004452) (lf 909801896888844296) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3539291)) (node (node (lf 532513) (lf 9372062976718496792620) (lf 532513) (lf 532513)) (node (lf 44535120453701) (lf 1130488178931875862) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 6493974571253223391252) (lf 679987) (lf 679987)) (lf 125351036649483)) (node (node (lf 59926403915789) (lf 9150485882748046737466) (lf 59926403915789) (lf 59926403915789)) (node (lf 1728595) (lf 1130525563267301412) (lf 1728595) (lf 1728595)) (node (lf 2056381) (lf 7453223280784909303834) (lf 2056381) (lf 2056381)) (lf 14227767320))) (node (node (node (lf 319495) (lf 125356540198966) (lf 319495) (lf 319495)) (node (lf 105016045559963) (lf 9150611991234194735176) (lf 105016045559963) (lf 105016045559963)) (node (lf 14832853205) (lf 5903633718300100444168) (lf 14832853205) (lf 14832853205)) (node (lf 3424565) (lf 999906881764573252) (lf 3424565) (lf 3424565))) (node (node (lf 10256777044238889312262) (lf 8412535047308448284716) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 14161584323) (lf 134702523547656) (lf 14161584323) (lf 14161584323)) (node (lf 16577781927) (lf 7010429357724455305228) (lf 16577781927) (lf 16577781927)) (lf 3424615)) (node (node (lf 8338730055520019054755) (lf 8486367065097252634678) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57730333810761) (lf 1130531059885998102) (lf 57730333810761) (lf 57730333810761)) (node (lf 1728691) (lf 8191093040436098662420) (lf 1728691) (lf 1728691)) (lf 954857684640038923)) (node (node (lf 846773498580123788) (lf 8486484160886587736122) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1531270608053633044) (lf 138001058709546) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3195139) (lf 828755800662294560) (lf 3195139) (lf 3195139)) (lf 954863182198259736))) (node (node (node (lf 614411) (lf 116561118134336) (lf 614411) (lf 614411)) (node (lf 35738356244535) (lf 8486529211176512684116) (lf 35738356244535) (lf 35738356244535)) (node (lf 5973352481) (lf 7231844327605877866504) (lf 5973352481) (lf 5973352481)) (node (lf 3506497) (lf 8560181070686570725444) (lf 3506497) (lf 3506497))) (node (node (lf 10330573015638421438472) (lf 8633941012189639344172) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 125907571876035) (lf 1130484879725854732) (lf 125907571876035) (lf 125907571876035)) (node (lf 15638241481) (lf 6125039685380314759180) (lf 15638241481) (lf 15638241481)) (lf 3375481)) (node (node (lf 10847144907794593103878) (lf 9371900852629469298742) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 972888033719779464) (lf 1130525562596212762) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 17114800375) (lf 8191237155624174780436) (lf 17114800375) (lf 17114800375)) (lf 954868679756480523)) (node (node (lf 12886352044) (lf 8633977051981774651456) (lf 12886352044) (lf 12886352044)) (node (lf 52232641372183) (lf 1130531061630828592) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293453) (lf 8191246169420499304480) (lf 3293453) (lf 3293453)) (lf 1035933474257109016)))) (node (node (node (node (lf 1204357) (lf 128649974693912) (lf 1204357) (lf 1204357)) (node (lf 101717107957911) (lf 9371927879724791709760) (lf 101717107957911) (lf 101717107957911)) (node (lf 66526426865689) (lf 1103500669249847366) (lf 66526426865689) (lf 66526426865689)) (node (lf 3375389) (lf 7969885242734605287460) (lf 3375389) (lf 3375389))) (node (node (lf 1543675923) (lf 128657088397396) (lf 1543675923) (lf 1543675923)) (node (lf 1144019871287689398) (lf 1144050653250650198) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 59930430971941) (lf 972878683709308936) (lf 59930430971941) (lf 59930430971941)) (lf 3424597)) (node (node (lf 1826977) (lf 1144008871808516140) (lf 1826977) (lf 1826977)) (node (lf 98530627489893313900199942) (lf 738671711003901972) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 17047568614) (lf 8559964871516177481748) (lf 17047568614) (lf 17047568614)) (lf 3473791)) (node (node (lf 128654404575394) (lf 7822284280641524072506) (lf 128654404575394) (lf 128654404575394)) (node (lf 14765605004) (lf 1103475378200330276) (lf 14765605004) (lf 14765605004)) (node (lf 2056315) (lf 972878684648833046) (lf 2056315) (lf 2056315)) (lf 1144034160575987723))) (node (node (node (lf 9463472261) (lf 119858310889516) (lf 9463472261) (lf 9463472261)) (node (lf 136352328261814) (lf 9150539933640156676168) (lf 136352328261814) (lf 136352328261814)) (node (lf 12765696389844702937114) (lf 5682227753418909384712) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 3440941) (lf 101166881570864) (lf 3440941) (lf 3440941))) (node (node (lf 5704458261) (lf 136354743648356) (lf 5704458261) (lf 5704458261)) (node (lf 106115288670369) (lf 1103463281693196296) (lf 106115288670369) (lf 106115288670369)) (node (lf 1892455) (lf 1044909887320621064) (lf 1892455) (lf 1892455)) (lf 3440993)) (node (node (lf 2617548835) (lf 837769592020877366) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852103) (lf 1130496975025029142) (lf 48933703852103) (lf 48933703852103)) (node (lf 2007267) (lf 7305631310497920057364) (lf 2007267) (lf 2007267)) (lf 11543085063)) (node (node (lf 97318390292645) (lf 8412670162993851039802) (lf 97318390292645) (lf 97318390292645)) (node (lf 5839151171) (lf 138001058676774) (lf 5839151171) (lf 5839151171)) (node (lf 137455329837244) (lf 8560172040397571784730) (lf 137455329837244) (lf 137455329837244)) (lf 15435874328))) (node (node (node (lf 79791760533807327459983364) (lf 139650191573046) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 105015911211163) (lf 9372062992111659581512) (lf 105015911211163) (lf 105015911211163)) (node (lf 6376087639) (lf 7969669054559328321544) (lf 6376087639) (lf 6376087639)) (node (lf 3359035) (lf 972886383511928902) (lf 3359035) (lf 3359035))) (node (node (lf 18143619768341) (lf 7084387488397454164012) (lf 18143619768341) (lf 18143619768341)) (node (lf 15235342531) (lf 1130511267736879112) (lf 15235342531) (lf 15235342531)) (node (lf 66527500755045) (lf 666609716033650700) (lf 66527500755045) (lf 66527500755045)) (lf 3391851)) (node (node (lf 6778298373) (lf 7822320307239519846454) (lf 6778298373) (lf 6778298373)) (node (lf 99135754527523827993837576) (lf 1130494776270176282) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 2007253) (lf 828759098391920660) (lf 2007253) (lf 2007253)) (lf 864791188308672523)) (node (node (lf 3288719399) (lf 8634103149472806371386) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 138000118448170) (lf 117112149942421) (lf 117112149942421)) (node (lf 3449251) (lf 891813892027105312) (lf 3449251) (lf 3449251)) (lf 1053942375476805656))) (node (node (node (lf 11543879812) (lf 126456722931776) (lf 11543879812) (lf 11543879812)) (node (lf 34638576148527) (lf 8634112170965712289876) (lf 34638576148527) (lf 34638576148527)) (node (lf 193519952724000) (lf 8560009900915381501960) (lf 193519952724000) (lf 193519952724000)) (node (lf 3227973) (lf 8191327254005001420868) (lf 3227973) (lf 3227973))) (node (node (lf 14698111123) (lf 900814489246040108) (lf 14698111123) (lf 14698111123)) (node (lf 14295834821) (lf 1130491476795719692) (lf 14295834821) (lf 14295834821)) (node (lf 1925227) (lf 720652911562194956) (lf 1925227) (lf 1925227)) (lf 3473785)) (node (node (lf 127005875298467) (lf 1053942375477067830) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1130496975696117792) (lf 1663051) (lf 1663051)) (node (lf 17114783927) (lf 972858889278717972) (lf 17114783927) (lf 17114783927)) (lf 1116998268757737479)) (node (node (lf 417827) (lf 8043735284817523802176) (lf 417827) (lf 417827)) (node (lf 1777753) (lf 16443179088) (lf 1777753) (lf 1777753)) (node (lf 3244303) (lf 1044923081460154400) (lf 3244303) (lf 3244303)) (lf 954873077803057176)))) (node (node (node (node (lf 1597587) (lf 1053962166686400536) (lf 1597587) (lf 1597587)) (node (lf 105015642841255) (lf 9371972915721065496640) (lf 105015642841255) (lf 105015642841255)) (node (lf 66526426767385) (lf 1130531063107223622) (lf 66526426767385) (lf 66526426767385)) (node (lf 3490077) (lf 828755801064947750) (lf 3490077) (lf 3490077))) (node (node (lf 12013707411) (lf 15301640278) (lf 12013707411) (lf 12013707411)) (node (lf 175926223028256) (lf 9371981937213971415130) (lf 175926223028256) (lf 175926223028256)) (node (lf 13134568226422340206628) (lf 882780299124572168) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3359063)) (node (node (lf 1564823) (lf 9371927868729675431980) (lf 1564823) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 138001058529300) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947)) (lf 94560952975371)) (node (node (lf 1417261) (lf 8486367067296275890234) (lf 1417261) (lf 1417261)) (node (lf 5436465223) (lf 138001058660388) (lf 5436465223) (lf 5436465223)) (node (lf 1007675) (lf 6125039693076896153626) (lf 1007675) (lf 1007675)) (lf 1144042956669141003))) (node (node (node (lf 10000375941) (lf 136350985551916) (lf 10000375941) (lf 10000375941)) (node (lf 16644571321) (lf 1035937872303800392) (lf 16644571321) (lf 16644571321)) (node (lf 121510733373595) (lf 5682263782215928414216) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178801) (lf 891817192172601406) (lf 3178801) (lf 3178801))) (node (node (lf 116558232961156) (lf 139653412798566) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194036617376) (lf 1103469878763061256) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 128108608643239) (lf 5534689831825006821388) (lf 128108608643239) (lf 128108608643239)) (lf 3375461)) (node (node (lf 11476967587) (lf 8633913996089433210934) (lf 11476967587) (lf 11476967587)) (node (lf 48933166964745) (lf 1130507970141470742) (lf 48933166964745) (lf 48933166964745)) (node (lf 2023651) (lf 8560009907512451268628) (lf 2023651) (lf 2023651)) (lf 12885426187)) (node (node (lf 95119232770189) (lf 9371900854828492554298) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698569923) (lf 1130512369261789222) (lf 14698569923) (lf 14698569923)) (node (lf 14093884496544902398014) (lf 6493992592248802672672) (lf 14093884496544902398014) (lf 14093884496544902398014)) (lf 837764092583575576))) (node (node (node (lf 13422895236) (lf 12482953274) (lf 13422895236) (lf 13422895236)) (node (lf 9224227824150619963546) (lf 1053958868151484500) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 69825364451415) (lf 7305604282303086018568) (lf 69825364451415) (lf 69825364451415)) (node (lf 3506491) (lf 118759604551760) (lf 3506491) (lf 3506491))) (node (node (lf 48930482233367) (lf 8043618180232095678508) (lf 48930482233367) (lf 48930482233367)) (node (lf 1613893) (lf 137997836746760) (lf 1613893) (lf 1613893)) (node (lf 1621353597059760200) (lf 6051225687487578062860) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 3285391)) (node (node (lf 94569074278532) (lf 8486403093894271664182) (lf 94569074278532) (lf 94569074278532)) (node (lf 128107668906183) (lf 138001058578458) (lf 128107668906183) (lf 128107668906183)) (node (lf 8121147479) (lf 891813891221798932) (lf 8121147479) (lf 8121147479)) (lf 864793387331960843)) (node (node (lf 4228243495) (lf 9150639005135377612858) (lf 4228243495) (lf 4228243495)) (node (lf 9003002018649834406084) (lf 1103490772168654896) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3211529) (lf 1044936279357980704) (lf 3211529) (lf 3211529)) (lf 981886979388424216))) (node (node (node (lf 647215) (lf 116561655005256) (lf 647215) (lf 647215)) (node (lf 11732696719620923899950) (lf 9372062998708729348180) (lf 11732696719620923899950) (lf 11732696719620923899950)) (node (lf 7181492323) (lf 738665111048454152) (lf 7181492323) (lf 7181492323)) (node (lf 3260743) (lf 999907975236288582) (lf 3260743) (lf 3260743))) (node (node (lf 2214813717) (lf 9150485875051465343020) (lf 2214813717) (lf 2214813717)) (node (lf 117111478853765) (lf 134702523580428) (lf 117111478853765) (lf 117111478853765)) (node (lf 13355992207350703931434) (lf 7453223273088327909388) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 3219847)) (node (node (lf 15436529831) (lf 9150566945342316298294) (lf 15436529831) (lf 15436529831)) (node (lf 12175328513094792527882) (lf 1103486373048336416) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1693419988264484952) (lf 8560262109091584475156) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 1117002666804314123)) (node (node (lf 12282388643) (lf 9150539929242110165056) (lf 12282388643) (lf 12282388643)) (node (lf 48934106603545) (lf 138003608961118) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162391) (lf 7969759141945038684196) (lf 3162391) (lf 3162391)) (lf 1035937872303685656))))))
set_option maxRecDepth 524288 in
private def p29463 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c143814fc980ba005c07e4fbd813603522ecc5d90d353eb677484729e2f16842d382ab052d1bce2ad85808d531c4c32bc7050d5116fe78b86568b2f169c2d185bf10ce165c43c85a1118609cc093829f1f7a19aa2cbc5bf0b2e1bcc5b082ad16bd1bce08885be8b2f3eb406285bf0b46169c43385a11186152429e826d04f2214c1158233056e230408885968c9b1bd437945978b46169c43381f50b42230c2ad85af0b2e2d6c7e485830de21c1432686590412092c0a881a10306072c41e4fc98b461ee47d685ad0a6a151c1fb8417083e038444b8889157a0f7c17f805c9f8f17ec0404fc396c2046459f4fad8b46169c43381f51f5a3f0c1054fad9f5a168c2d088c30b4e219c0fa85970c961c4432b824704e621e47d788530caa19cc37d823311821ee47e2c55b1f8d16fe2d185a710ce168446185af0b7e09b4139827910f2214c15d823311821ee42ad81f51f8a082c32a86730df63f1e20e85829f8b168c7e1c0b30f713eb659e811916bd16fe2d185a710ce169445685a11186165c451856508be16fc38987050cb23eb234ac7050d293ef638286591f793f060fa820a9f7b168c2d388670b2e3eb27ddc19d17a13ade14c85a30b4e3ef47dd8eb69f7f013c2d185a71e9a05b47c48b589f7b16842d18fbd04de09e45144fbd8b42168c4c8827312a13eee13a893e9f73159422e85be9f6f07d41044fb58b4a169c7d84fb38b4a169c0148b211f63027407e4faf83f609e41234fad83ea091a387c7110e1e3caa7d5c1f5048e195c38886ef0b013e7e01d805c9d673acc55e473783aa075c5d845c1874e0e947cf44618f4a118408d85a5106e169c416811501e63e942ea85c088c31e942d288370b4e20b408d8461007203cc2e0c115157a2d4406e811f165d118608a805d1f3602bc39b87390b4a20dc2d3882d0b422104136859703ea082c32a864b0ce61c4438d8657048a07547a484610b813e967d28fab15de03fc5794fab820a0404587462d8dfa18b27d4c5a50b462f5476c8bd29f4f1bb43134fa595ee2c540818b509f471bb42f04fa18b4a168c56d8ed915b13e7e5e08ed9177d3df602680811efa03427cec7110cad3e6e047808b15813e6679385809f2f00e402f4f499e92079a757c5310b563abc37145db8bb616fa7cac5db1e553e4e37f862e8bd317cc37e85e89f2302140d481e68bab00dc03b45cd8c4a18ac2e685d50bba1a047bb4f8f8bee02022e8c0810be617dc2e685d10bba19f47bbcf7700b13e3604083190bee3e2e376867c9f1304d40ce4f87827605ba18fc2c907de0c7a7c2cb671db22da2320c0550006032a2f5c5eb0dfe19027c1c03900b92bf60808afc9f0304045bb4f7b9ef602027bfc6ed0c053df630186ed0bed3dee2fc8ec701953de62ea86469eef001c18c4f7580d601b45ac4f738126022c56f4f718dfa17fa7b7c04d0056022406e8f4780aa02047a385dc9edb08640bc4f6b8b4e16841558219052d3d567aa86249ed316bc2d385a3039e074c7b3c13f03393d9637e86789ec70e7c02880810bee174433e8457062d3d8637f85f49ebf010403b4f5d8c0a3d6e36f86289eb3032c02a8f578bfe3d5637e85dc9ea7169c2d181989ea317543154f4f806e017236bc7050dad059e31580810baa17ea0b0c1610032059a7a6c13b02d93d2e0f18f49810218fc7a3c6fd0be53d1601f80769e8704f40bc4f41827a05ea79fcea50afd3cf616583269e77006c010815e8bb71c3c2ed87018e0216aa753c55b1d4d3ce62d185a10a2d3cde2ab82f708a60f7a786cf0d0cad05260a381490aa13cd62a9842109d6163a799c3cb1e631a6c2c185d98bb21be2797c12b08e53cb607981089e57156c3274eff9dfe195a794c20b1e4f1bc4792c7050c993c8e0f0829c9e43173434683ac9e2715a418983f088eb16ac23a8f130e053c7e2b985530466164a77ec5531df93c760a180229e37159c2df4f1982620a7a78bc5db0cd20a7a78ac6951e271c1435a4f11825e0a7a327c5990b7d175e327829f0bae19b2787c70f1e1b1c443254f0b84163b0e2d58ec30c9d3c2622885b68dcf1b9c2984f078c361a5e37a86968d4f1a9c38886168c1b17643064f058d263c0e38886a69e031a9c77fc7110ddd3bf6273858e9df7154c279858e9df30fc4349869f8e221a7a77bc5a704ba097c10181969deb186c779c6f50c9d3bc600e801f091d3bbe0a681969ddb114c18183929dd711441c283929dd31bcc37a86b69dcf15542564ee587f63b8e1d883c89dc3050409f8ed09dbf04fc0cb4edd827e06f40ca4edb850e097276cc2d307113b5e04d80ba9dab3b54659833919513b567658cb7067a329a769c6250dfa18fa130c5a704ce0982768c5a704c13b3e2d08ecd84d216da765c34f066e32b2764c67f1d8f1b7c3024ec58b561b0c761c6f50e0d050e0a081430aa13b062b784669d7f16342164ebd81420f0a75dc36700bd16562a985949d73154c2b785929d6f16842d185a713c13ad61b480609d672b6c2188ae89d6316ac14e87030e0a19aa757c7110e013ab60a281949d57160424f8ea98de21b0638286c09d4f16042de8ea58dde3a8e388870e9d43157c20585829d3f15842c14e9d87760ef40114e9b8b06148c1044e998b3e07ec13782449d2f167422b83b508653a56201841913cd3a4e201841912b13a46505840113e1) (ReplayFast.packedGroup 6 0x266c22f89988bff02545ba81151772077408b8bc90b8217fc5d982b7176d17fe0648b5700d6012c0458f4b033e068c0d08af91ebe2e5204acbbb024618a404a8171979211b45e2409582e2048c04480950bfe1bf431f864703ae07aa323cbed03c711b45f34095811203740f1817102460324025809500d6026459680cd0c86191c5fc86ed0d622fb42f085fb03ae016c04083a9185902565a98b6f17f2033404a80971fb22c3a0f1c5a702e2037404480c90096168c39b85dd0bc21bf437685ff0c862cb45ad81d703c6067c0d0819916b12cb6091809901fe04040668bf917da2c2c59681d703c6067c7a24bf98b4a168422b845d116105c60b8821102463c5c5ff846d17f11cde025873697332bec7ea8b989eef07b415e4eb7848609f2314c5a10b4e0a643148211052e2eee0648127018a0494590c5a50b42119a58cc359064519062d185a7026a04ec7dd462981ba022406280c9009605c45ab806b1fe617fc30286fd0dbe17742fc8629010219045ca873780560152320c08900960154012802715f23f5403b8bb3037e1cda314c5a50a92151429e85a10b4617045e48517024608c45dc901505363adc1bc8bb31782146476c84d282e3037404480c915e218a45ad817116a63fec5ac81db1eb105c606e8089009616842d181370c821ac4315817095e3037404481d71eb118a602580dd1fe617fc30286fd0dbe177431480dd0112012c2d085a300aa00140b8c1710b9712dc28b40c98b4a168c2d3811d15e2032458c8bc8819304442d085a31fce172c59080c907420e9c28b84d118292c860368b208193172c08880c91fce2c865bb831f88da2f5a064cf77022204640648fe301ba3f82064cb210b9603247bb811b009616942d185a701fa007400f80950712032c30286df0bf219fc04081dd02f6300c25b84d1063e30025d7c1dd03aa2f72590c111201d172e7f380c91eee044408e811b0096302c5c88bd9011201b40ee85cb010217dc37686032015172e08e85a50b46169c7bf8b21184903267bb8af10222047408d804b0b4a168c1088bbb1792302c5c88fe7011203745ec806d03ba3d0c5d7802b02723dbc02a85dd0dfa19e42e58f7f184a3b641c48c1d00420b0c1668181002a304425b80c9066a0c6a7bfc5a10b460e8c60e8bcb89a2145a5ddcaf10b4a168c2d38fb316332c647bf8bb096332bc458c85c11eee04445ba80dd02362ee47ff804b0b42168c03681dd010217cc2fb86fd0dda177433e8bbb1782145c25b831f177e130c5e5805706a62f1258cc0291f6a2c62804c04b005a0d3402b4bbb95e217047bb804b0b4a168c76c8389177e0b0c16683ef062e0cd45dd45c18b4a168c2e04ff9853607aa7d9c2110b4a169c7fc81789f630cd418c4f77823204745a6900702362cfc5788b351fce2cdc0ee811116660224025806d010217dc376867d0be61bf42ee804b0b42168c28b84d1162a12dc5a08b4f06823dda590c389003e03f258ac5a10b46131428b4af1962a2bc45904f898b46169c7a6816d1f122cda590c11902362c5459f81df02222ccc0448b210a9214f40b48231009616bc15e8b3905361d5c8044b158222014c58a8fb101123e6c5bc4fb19642044408c85a50b4e3ecc0ef8f591fc603747d850198b46169c7a6816d1fcb3e245bb4f5980961904358862b02da003c0028f58962b2c84088811d0096168c2d38fb303be2c547f28b9101ba1904358862b1e9a05b480bcf8917b1190602585e50c0e190258acfb303be2c84088804b0112020c57b8fb520062c545bb80d9012e3d347ae80ca9fcb2c8408c811b0a9214f40b482310b423f9422c88569fcb2c8408c811b0a9214f40b482310b4a21327d9cb210236044402585a50b4e3ecc5c0808901ba01542ee86fd0bfe3f925c9c519172540562d285a10b4e26041398938a0272e1c76c8b84a0231b7c332500f811240360468b8aa017012c2d285a701ba3f967f280ca96432c84088811b0232012c2d785a10b4e2ccc59f808903be2bc415e8f67053640243af82790ef1402608c81111666046c59f829b023a2d348038081161b17cc37e863f03d52bc608c811d169a401c08d8b3f03be0444599808900962bc404085f30dfa17747da8b0d0052038c02a4af180da01a459b900315e1401e2d285a3074a0e9c5a18ed916812c86088811b009616942d185a704263ecc5c0808901ba01542ee86fd0be617fc59081db17a23dfe7fc819c9643046c0888b8101ba022408e8c0b009616942d18fb51642025c06683ef18023b64601806f074a02027b3cbdd04262ce230acf7f0c293d8600a80811ec2173a319c6b10c652e762d185a7173a3d9c5e64ffb827e3fea33bc6ed0ced40160b08163027e073a341c6670d05400e2d185a7037606622f4c5e90101400609f815e9fff02240888b749ffb3f4c1514ffb8b46169c0db819a9fc703647f14ff9803a03f27b6c13d1ed93fde2be823a9feb040457c4ff38132032a7f8c243030d3fbe1da845708693fb603681869fd716bc2d185a71fd306740e84fe78b46169c7e84fb19f622c527f2c09501f9196638286589fc7038c5994fe19f6a2c527efc6f31fbb07d479445f18d22199c2f84fdb85960c8a7ecc04501753f5e0e281ee9fab07147af4fd38c9a19b27e8c14503393f3e05980b91019174e35885d29f9b16047e5c5ab0de2)) (q (ReplayFast.packedGroup 6 0x168428b84b700960d045978b3516722e046038113167e0fbc18e8f210cf12ce630280951ed604545be4b3597922e52597c5a10b4a119c3028095165e302c7b58bfe965f0d042d185a10a2e12dc599811f165e2c3e04c8b0e966711b46034b2f824e181404a80c9024a3dac59e4b0f809603741f780cd1d920c7257ecafd16f1191e2d085a317950dee0ee82430022004c07a837b0315174602585d08c87012c2d285a3184a3b641c48c1d05860b343234605812a118e58a851a83d717cc04041e38536090c46b4171975e07645e8409588c6044c04a8b7503d605c204ac6050b42168c28b84b708c6044c0f580c90096169c04a81e316de2e440358089161e2cbc5f6829b17f204d409d8642965f168c2d085170b4a151429e851909a630b476c839d18492c3e04085f70dda189c2d185a702ce3e1c80b4643833a2f620f1c6050b42168c28b84b708c6044c064804b0b4a169c0f18b510112190c586819d004204d41c4816700de2da2586cf7516b204ec0b346438b4a168c1d283a71f09078e30285a10b46145c25b84630226012c2d2806b03c6190c8068167074a0e9c80946438b46169c09a813b1715078e03586050b42168c28b84b7009616942a2853d0b4e02240f184d509a60c3476c8643026a001409d819d1f520e9404085f30dfa177409580548c87059c1d083a51841078e044806b012a18140258643161e078c040829b16192c3e2d085a30a2e169c1d283a7161e0a6c5fc8135027606747d44b0f97de130c5f041e388c6044c0f18af997262de20f1c1e30c8714642368c2e812b18142d085a30a2e12dc2318113023e07ac04a804b1f862e043208c0b00d602240b385a50b460e941d38c031db23002302c4630226047c04a860503be075c0ed8fc317022f443218bdc8c0b118c089811f01922d5c5ba8bb903ba07645d886051765191e7d88c108c87400c312c101160118168018ff488c702540648b2f03d62d342d18b35200e118c035804b0b42145c25b85c102ce077c59f8115166611b45a3416782ce05ba2e0c08d168d07ae04a8121166a118c0648b2f00d6048c59f81df022e2ccc044853d009616942a285a10b4607ac14d8b390a2e12dc28c816f09a62d1c3158ed90d622d0c2fd839d010107ae04a8121166a118c0918b3f03be012c2d085a303d62f12231c5a30b4e04d409d819d166d07ae02580950242048c59f80c9165e2cd408b8b330112118c0ef86250dfa18fc2e081eb1ecd17060908095022e2ccc04480c9165e01ac59a8123167e077c025862b0d6217ec04085a50a8a14f42d085a30a2e14642698b471db20e745a1446380d6077c2d285a30b4e3e2431586270d621bb42fd8663010209f41218b37033a00841c48b43073a2d1a04ac5490a7a031404a85c1161e1814136821304622be4321846301062c8410980c516b6026410981df0096168c2d38647048609fc0b68135026e06745cc8b9c84ff18ac31386b10dda181c33180d108ba09fa231c21315f2026403581df04da0314064804b164204945ad8b9f026e05b431586270d621bb42fd86070cc60204068846304fd2d6e13680c90b4e04945ff8bed056e18a407989308c87170458786050426077c025808b0b42168c28b84b70c8605ca57cc1df01922be47df862b0c4a1ac437e85fb0bca18fc5b88b5b011607aa5b8c0c9009614645b68b71011a0e841a98081000201625cfc64704862e745cf82b701e618a25cfcbcf1ff62e7a323c5a50b4e191c49c4605819218145b080951702170432080c517922e54587804b177e2fcc7ad8ed30b46168428b85a50a8a14f428c84d31db2300c21888729eb7190402582b71da73d9c0458bf983ae16842d18517096e05bc321ced303d5181604a8bc9172a2c3c2e080c9022a2d44302864303ae076c5bc8b7717cf07b47a94643809616842d185a716fa0aac5bc808b0a2e12dc0f586430dda189c0b78f871fc92e2e0ce8b76961f02540648b8b17922c3c5b0811516a12f2608b812317012c3e062809517162e5414c85c10b5a16942d185a70c0a2efc5e481d703b62c3c7b34bc98c8201ac02585a10b46301c04683a1010217dc3768627178b172c0b746e58e0a1b942984bbf8c820264035804b0b4a168c5df816d0c561ac42fd860701a20fbc6008ed918060e94040808d180d2efe2d685a50b46169c0eb81db17ba2c3e5e8819d200600841c483968c0b02642e08095009616b42d085a7022a0a5c1088605161e075c0ed8b7916ee2eee8018396961f012c04c8605170e0e940358b0e8c0b16942d185a71db20e245c2802107de06740688b770c0a076c7ad8f4c972b302c08a8b909717170406285490a7a09b4109823116a716842d38857165b09cc4214187833e061a587cb8b011a02042fb86ed0c4e406257ccb6f022e2d42323c5a10b4e250c22f89368b83025406280c90b4a152429e85a10b46169c5ab8b75022a045c1188bb9179217042ff843117823b641c48bbf00420fbc0ce8bb1048624dc13a89ca8bff16942d085a7202a09bc13a89d48b8302545ba81171792170406281151772152429e823101922d5c035804b0b4a168c2d385ff176206740cc8021033e0e245e084310c5207b45d9808b03b23d2a314c5a50b42169c4a58a1704f2266a2ffc09516ea045c5e48115177203245ab85a50b42169c12185ff134a) (ReplayFast.packedGroup 6 0x17ec28d417382ce152429e85a10b46145c25b817317822f540f18113022e08c45a1893f1849078e5ea813b009e2f8c5c3829b011e2fe20b9c5a30b42145c0b385490a7a078c0898117046212b40b98af716e905ce08b8113096e2c545d88bd9166e013c2188099042617fc13f817283c7168c2d0851702ce16bc2a4853d057a078c0908231095a2efc1218af315ef190428d4af380fe169c5638acd15822aec14d82131261190601b85fb89d201820f1c5af02ce0af42fd8f4f0b5e169c0e78afb04862bf432084311722078c58546418b4a169c4cd88df0536068c57b45fb80fe16942d38ac9159a2b04759824316f10de67a784ac82cf0de45b08b5703be013c5b4806f0b42168c2d3851716da12dc1ce85fb20060674579813502cd17ee5b48b6d073a16842d18517096e2ce45ab807f157a17ec043864115e517ee0ef804f16190de62d68bbb170a0de42d085a30a2e12dc6038bb9180601fc5698b390bf62c04320c0370b5a2e7a2fdc39d0c82013c0358167810e059a1bcc5490a7a16842d18517096e0de45e0804f03be17ec1188b430132084c57c813b127e05d4612862b0c4e045c35886ed170e181c33180cb02523ada57cc5a30b4e2f540cc81ed16a6211249fc2130132077c02785a50b42169c121813b1272250c0ba845f174e18aa2fdcc21022604845c3846d18490de62d68bbb0a9214f45d98231167201ac03f85ad170a2be42568bbf04860de45638037173d0de608b807f06f2084c7a78aba86f304ec02785a10b46145c25b85ad0b4a169c49f893902ea0e4c1bc862b00861ac42fd8081173a2e4a5dfc07f1e9e2b2257cc5490a7a2ecc1188b3900fe16b42568af90c523acc1c9835d1fb52be60f68af89767168c2d381131766400c0ce801900ba01fc55a810115812ece09085ad17663d3c1cb4b9984862e625d9c07f1d662ba4564824316b52ebe80184ac9757006402e45e98bd201ca5d3c6b10c0e03425cfc393173b0d740304b758a9214f4118807f0b4a169c5638abb15a63acc5ba4b9988622d6a5c9c07f1582024456f4067807a019a5c2cb8503ba076c5dc4b85970a2f425c5c43117fd05c65d7817117992e160ef8bb096fb3d942ee4b798536266a314c5ff0c512dd6121821312712dc625d86e50d992dbe1218860967f02041648b3f0be92d461218b5096cf2a8c22e8a8296b716942d085a713aa11744e04b5188da2dda5a7cb8103ba2dda5a6c1db1e991a2637f8688968f012c04085f30dfa177402c800502cd2d067ea8396967f1bfc344837c967b16942d183889673151429e85a10b462ce2583c06b160d2ce628b851909a52bee7c08afa965f084c7ac4b23873a305258ac1d903be2eca583c09904263df2581c02700e51816610846d170d17867d186308b83020479085f2812b025404041e38346078a256c5ad072d061e0d084608193169c2d1819d004216941c440958bee3e8c02c407f819201fc0468b6d00fe023404a81870c8e30520c3c187022e044c08a807f011a02547f385c117ae12b42d285a7180e30b412183ef138112b604a8fe700fe02345eb8187022a301c1218187022601fc2e08095162a045c186808d0106014c2d38c2d160e30bc21883ef068230844d4838d06e1061e807807f812a0324256807f0c8e2d9a03fc4ad019202547f38f75009601fc0c38113022a045c2f08b35010217d437f86130c8e2d045e98c010132090c07a4187812a12b459781230bc204847f3864717a63004121818680ff032404a8fe71eea12b403f81150bc2012c08b8b35010217cc37e868d162a191c60f8c1506a60eb22f0c5e103ba191c60045e19fce191c5e9407f965e04840798b0300fe061e2568605019202547f38f7500962c543238c1f170a2d045e98c1506a603740c386310dda1782581cb2f0242048c59c4187970a03fc0808b2316063f547a28187174d2ce62568605019202547f38f750c8e2e145a08bd3180204040ee8b031faa3dbc5d345e18bc2016a59ac647183a0e8460a4b2f895a02543238b0f983a2e142368c1495f316b42d285a300ee006c021867987120e4a321c3dd0849061e09c81868bfb012c06e80cc8ba305fc0f78211053209f229ac101161512b61868605012a3f9c06480530b5a14d42d285450b46169c58a85d1074e0e8c1cf8c2d17ae2db46178c2102460d041c48c07059a090c1b884ad181e0e6c4d684991faa2eaa2e8c5a30b42145c25b8095162a03247f38f75009619e42e88c2f06762be41d645d18cf2168c2d08517096e032404a8fe71eea012c2d2834115f217442fe8643063a0c641f782c305920e245a18113170d190e7ba867d0dda17dc04081dd075a2f5a2fec04b012a3f9c0648f750b42168c28b84b70cf20d0432181170bfa2f62321c5d1009602547f380c91eea16842d18517096e19e41a08b770bfb077404085fd0d06190a2e8c04b012a3f9c0648f750b42168c28b84b70cf20d042d285d10c8619f437685f7010207742338bd88c87012c2d285a106320b2423386428ba302547f380c91eea16842d18517096e19e41a0846d17ae07742e84af98b4a168c34786910dda199c33e85fd0632020416182c903ba0e245ea46798c0a0254064867916c23dac5af46798c0a168c2d08517096e025458a81e10cf230346178115023e048c19d8af9169e2c3c61946798b46))) (q (q (ReplayFast.packedGroup 6 0x2ae60358f628bd301a42f445db8b32176a55ac5611f55173602885cc83c7013c0f1493f80da3fc2388c1d91ff11c360ef8b068e1716647ca47098b323a9a382c4d51da91c0e74a8e908dff01a458146fd8b3e3eba37ac07f1d651b9e022815e8dc3166478d46db86a23b2a36ac5a71db50166025805880ab012c02a40578096015a02dc04b00b513fe2cd84fe89fb166c27e44fb8b3613ea27cc59b09f110de2ce843688671674219416d809e05b2039c06900e50626036818881eb01ac07a431b80a20c6a18cc05106310dfe037837e862f014418b431d80a20c720bac04f02e905be027816e81a3013406840cd809a0332067c04d019d0df6037837c831701b40c545bb8b3216ea122c59f048910e62ce8438886b167421a424b8b3e092a124c59f0491091e2cf82468b7b16642de46cf8dea1b9a361c6f50d9d1a8e37a86a28d0b1bd434246bb8dea1b0a343c7050e051866382861883d71bf40f546738dfa1a1a338c6730ce1198633986608cab19cc32a463d8ce618f2310c6730c41183e339860e8d731aec35c46ad8d761ab2352c6bb0d491a6e35d869a8c3f1aec30f46d38dc21b6a368c6e10da11b1637086c48b9f1c442e746cb8e221b52348c7110d95199e33386908d631ac436946238d62188a00ac6ff002919d637f86748b571c342d547078e1616aa381c7030b551bae38485aa8dd31c1c2d545318dd614c2371c6e90a61173e3718530802b173c00a46ed8a220a1c0ce46df809e2d32346c09901970134065467d8b3a3fba332c5991f71198e2b88f34895f1554257425d8b4e09722e4c5a10b91163e2a9858e87c3155c1f044478b4a111a283c5a30a0d11262d284488897169422544458b4a111225ac555096912c62aa84b08967155425943e78aae0f9a1f1c55707c50f7e2ab83de87cb155c1f245918aa616422c9c5530b25098e2d3826284bf169c12f425b8b4e096a226c5a50899059e1bb81668c8f01fc7d046418ae23bf231cc2d3064518be01e8eba8c5701fc574462980fe2b92313c07f15bd189603f8ada8c2701fc56c461180fe2b5a302c07f1599180e03f8ac88bf301fc56345f780fe2b122fac07f158117ce03f8ab88ba701fc55a45cb80fe2af229ac07f15a50dee03f8aea86f3122c01142818dc218e213fc269039507a60ec808f053607a20f1c1df04863d3414086270dda198a0b3c081023602042d085a702ce0a5c5f3827f03c616942d188ac83c709fc2cb808102ce078a13fc08102ce3c5c231827f006e01842d68b3906ba0e4a13fc08102ce3c5c5af8167010209fc78b85a10b4e048c14b826d179e07b41bc853517290de62d285a116b6061448f831f88ba243a13fc08103c7048c78b8b8a82cf059c0408f4f022a078a0b3c46304222ebc0b341738dfa18420b3c081055604540b381ef1e9e16bc7cf81d082cf01fc5638ac903b605ca040c08108c60c7c0b3419b802a174c315408182ce04440b3807f06f2059c03f837b033609fc7f381710b5e0af40b3831f00de046403f8acd1f362aec560804d1f6a2ae404b80d7023a2ba41d280810bee1bb430180cb019a084422b862886f70c7c56d427f82ce04642a4853d046216bc0cd82bd0469066e0b3811102ce0dec0b3831f033601fc56d806f1fce16842d186470a32172c13f44ad8b46169c0ce419b82ce04440cd446380fe2b420cdc16703360dee03f8379863e2b4a0cdc16703360c7e2d285a71f91066e08c807f158e2b6c55d81df042605ce037804f00fe168c2d38adf17260e7404085f70dda189c0b98175026a04ec0ce8ac882e716842d185ca82cf05cc0b3807f06f22b4a0b3c46300fe059c1bc8ada82cf059c0cd837b06f2191c18f807f15b212b4164864700fe2b6456f851915d60ce402881dd1fce3dd42d085a30be607bc7eb819f158a04e47f886310dda19f42e583188be701fc15b8ad086f7059c7f3807f0b5a2b241bd807f1fce0174564446388c6059a2e8c13d02c50dee01b803d0731066e0b384630b42066c2d28466863f0e8c591427f80fe2b245c98adf15b22bac0ee839d00a20b2419c8f8c8337066c6058b331701066e0cd86051849066e0b38fe71eea191c2e8819b0a3207bc0cf8fe7063e09fc1bd80810be617d437e86ff0d1a184c31785f9185a2f5c21882431fe2003c07a45f98bf230cc60e8339075917e67f3843116a22d6a0cdcfe7063e1744323827f06f6066a18fc1dd169e0c7c5ec45d187462cd21bdcfe706f630b45cc8bd686f73f9c0488b7717322e4213fc051161d066e7f38f750b4a169c28c81ed033630b45eb843116dd066e04085f90dbe19942fb86ed0cfa17d437f862f0c263f9c2d285a7033610c45a8886083373f9c5ec8c3304860dec2e884b709a2307419c831882cf059c0b9c07f06f22af20b3c16702e6300c13f8117181610c403f8ad31f3e066c5ee8ba10b5e16945e881cb034220da13fc17302ce09fa2ffc03b00c109fe5c0807f15a616842d185170a361904312419b8b46169c7cf805d003200dc7f5819a83c73e0c7d241738b5e059c2d181730b4e06640ce813f03a6078c09a8b150a9214f42d081130a2e08c425b8af7022e044c03f8ac71d662ba455d804f0bfe05bc04c821304fd078e0b385a302e6169c0ce81350032168428b893f03c601fc5638ac11f36013c14d8bf8927f006403f8acd03c7) (ReplayFast.packedGroup 6 0xd547404d1f9a3e34dc0808cd2a113040466d50878666327a842c47d0a12127a841c481095d42062db82b1047d41fe23d849ca0fb077c597507b866a39d283ccf25041d36466c880dd1ba9369619a8e4a99eb41e46d2810319e941e608280ff19cd41de297852307e12bee1c88afaa0eb156c2dd507384e63caa164c2c906f93f763788c3f9e4a082261ccfdd0b0930de61b8c41186a040461f4c37986e30e40818c5a986f041407f8c369f0b41b46484b4d8bae3f02009c6951f0900160098005169940560f9850b202941c62b78590a0df00b402b82e70cea177a160c26903da0b02836c33b068e3922835c57304661642834c0b707a12bae0f98aeaa0cf3fcc1044dc984da08c26c5cd8b190203746e45065992e037c628506381ae3142830d06101ba038c68850619a6203646c04f5d82ea3d740684c5598aa035c624505f8b4a3c2282ec0dd1bb9416e64c8d9901b2359282ccbd50d65415e2b98590a0ab09d4370829d20a719c438d50519e4a082a689c0dd01c6344a827c28704ca0af2826cfbf1f81412e24084d28d4b15a43528f128cff1a7c35945e389da058a2e6c36b00c9001e2f1867f06760c5c003805682df17340b75049833a065c823c1fd208b099c12e5043858a0cc418b4ad195a21a3a01bc03700c1410600d80211d3a0f8a81fc14902f140f616d8550a077006405d50399772161281bc6970cd940d637586d309f13c6e1328f1aa06702cc05c8808a0631bc4360849c8d4f10d4085c6a7021540be2d382650b6d40b62ae857e9e6f108479b502b85c240a623e849ca04f14842918fc6a04b15dc14585c8a047156c2bf4edd9dba2be2810c3850731405e2409016a03f1afc36584f8860311fc27c42ef85de0c04011501d84ea0a7a80dc0af0419406620c8b809f9302d47e4501789ca3b9a80ac56b08fe3aba809c4f30b21403e1038550a01b3d54239500b984a3b6a371c6e320131a6c1e444fb88fa13ea803c2f91dcd400e6988d1b020233327ffc0b71ff7082c7fcc6550df6160a7fac49f1fe71b143284ff183e602cc1054fef83e6082a5f6cbed0b553f9e7618fb69fcb15542db4fe38de23c947db4fe188223f5e1d983ca9f930ec41ff83ca9f8f0f2c7e1c20b1f7f195434e4fbb8da619727dcc6eb0d8a12725a7c3a3169d2ebe5d784fa9f6b167c3434fb383ea3c2a7d8c45908693ebe08280ff19d12f365e686e899f3040c67c4fab828a05ea7d4d0091eae032a7d2c51f0a560fc20d7cf250d0e06bc1074fa19f3a09127cac14b029a15427c6ce9708063e2622b8f878cae3e1635a84729f0301b40ea8fc696170b2c5854f7f856e07ba7bac1df1f1d380e045808d1c0539de73b846908de379a73bce7708da37927b7c5630b793dae72683471cbd1c3e38786ee9ecf11f42514f639f963a7a5a1cb43062d3d7e66c80e1197d1aa635484349eb708d42c94f59808a02fa7aac6b90e0d3d3604b8099198104ee0d1813b1fd93cd60248022831315e42a8413983aa04e40d081889e6713ec136818304b53c86779866c9e370a0c0fe825a9dfb11ec24f4edb87620fe41e54ed78d221afa061c3b101853b562398ed38d721c62061c3f90cca0f2c34b8714817b030c00b80bc9d971abc3108bb29d770bdc1f34eb78a963b9a75ac3b91e6d3ace1dc83de9d4f0b4c1924e9189da163a619c6bb0db130be2768b9c985b07cc32a8208984b1a6c3834c2188b211ca60fc44f07720f825b6c50916d930761dc83e4849309cc1244c158b4616da608c4ef1dcd303e20c8582981b1174201847298171bac36984fc8c6b1b2c31a4c0788f2300e18184b29803196c7798fc097ff14bc1054bf9832209825f7c3fd1e652fb6310810c97cf11441c2844497c7187c3834be18d6a11c25eec2fd1dcd2f66243802297af156c2c186ef17ab3a8c2dd4bd388b210da5e8c06b00de2f3e5b083b30d562f3634b83ca979714bc1254bc98ab6160a5e2c13108ed2f06243848500452efe1dc84449777099c2db4bb99fa60a7a5d9c0b902192ec61fe8b80975f1b4c3754ba784da0a7a5d0c24b173f3e7430b4b9d890612ba5cac59f00d601b45ca4b998b3e2e5638081f51f3a092a5c9cfcb0afd2e460c8825a971707d41254b8788423bea5b6c06f00da2db25c2c64d0db12e067e5858296fb2dbc30d4b7980d601a45bbc12f02152dd633e86ab16df19342c14b6d88fa13f25b0c3b308712d7e02786811f163d447c7800b02dd2d5e00b815e96a716d41c94b5188a2112a58cc2cb16312d3e1648341169b0c645be805896872df402b4b39807a3ad259bc5510286008c24281648067021c0198072966b0fac0684379891a0de2264c01f013e028419584c9099a1542599c2d705aa1542591cadb04892c5615a85b6961f00fc76b4b0d86c20182585c35b06492c1e00e80ba96070ac42db4b0189063b9a57ec47b09452bee0e385b695f3120c2834af783ea0912579c45307c12bae1048f250cd60a72574c4c306552b962a985b695bf0fbc0684adb8cc214c256cc2cb06552b5e22985b695a7050c0b246df80b23d5436f4ad19f460162566c5cf0c952b2625c82c506312b1e33885aa958b3b1425146a58d4a1b8a2f0c5e100b12b062d58abd8ce20a7a168c2d1059e1542346c0551eae1a3255dc7070d7211c2318c6311f4e1b7a117c0dd0d19089e1138543045d)) (q (ReplayFast.packedGroup 6 0x7d457b855d138711fc56d49b78b3626dc4e1911d14dd448618984ba94ef26ec52f8a770b3e07d457b85690cb629ec367847b14e2447e27684aea23300bc8898451088e14e488c89c51fd9445e23f84fea06f11742394fbb8d460fc24edc5a508a20e042db81b90382445a4e2d11308a2111c2a585410a720ebc2d283771d9e060c28985b70b9206f41368fbb096612bc16f84d509da27141fc83c90d321a4c34d86d31f3a1be427f8af70a3e11fc2bf89da938b271405c83ce938b1a6434986d31f3a13fc57b847f13893eee872911f206e270e4e18a8715ee11fc7dd511f8b3628144ce8a19223b07d457b847f0ad22b6a772c2e11dc9446e279851aa23300bc8898451088e288651085391fdb11442d285b703720704228838122313e861fc80b9025e3fb476d4d75818a0fca510c54b0a8214e41d784511d9e16940c185b70b9206f41368513144212cc25784ed05be228c05c8bef079e277c34981f51f412c8e1898d749443288481b8a89138e02e42cf81f5048a196c3308ef30d2e16ac106849b079d28864d08a09143628842cf81f50ad211ec59151199622445e1cd8b0516120c2a88ac2f90965444e22884470a7216945dd4bef8abe2fba53dc9fd14f6297c788855f08062dbc3365037825e02e414f90371db53ca61fe8f28a11b423474f51118d3a443e32a8feea21b2acc4c8840f1e5307cc05c8f291d3d442e097910997723a7a883c307220b0574259510389de0be41b851018c9a1bca87fc52d041543f6779820aa1f71b3c36c50f99de63fba87bc6870de21bca87ac0b904153cfe25c8f3e9817166c60547ed82561fb2879cef5041d43c66b08d3108da3592877c3d11f7e083a876c0b921d23c1c1e850e9825e042284cc0b921d12e6605c812f04ea34ca017c0f9161200ba5b9c0b9025e34c2545c40f07f22a2c4e48b9915252c2600c819c805f2e3c8768451073603e408c80f10b4a067c08d802f0aaa0be42db8269037206f40888b7321322c442e4853f0aee12bc21184d5046e018459590c9101e1f6c3f38b090f9d42665888d2f8ade17225b9c111023604645b98b10971f02740604b89881a103c1fc8a4296ff10341fc87f896e717242b7819d0846007406080b91a5e1c0c8744b118a36138428b402f823643b4228839b01f204641c085a5033e0c2c0178269037204445888b05166317242b785590aee067400e851b01820d941b48237165643a48648fcf2066203c2cd90ee965742644078b2588062012588c11902360e041858111160a17242b78577033a007428d80c106ca0da411b8b11017234bc874840f0fe52c4620890c8961309bc55a4b058a362bd62748516805f16dc0cf811b0232067400e8145018204445828af5005e04145c48b8f16fe2cc45b98087074201342f4c1df0bd12c165958b2508da2c4257acb05161211b457a50ef8a122e02876c45100ea43b27ddcfbb09fd2e662848b98a1db07040dd85a50232046c2db90eb8a6617242a9851b0a2e131427485fb084604445a290cda19a11a42378b8ea1cb166c28490e4a1d334ec6bb846d1af9439e5ff83caa1cb11f46054d2f817204bc69c8d3d1a1e34bc69983a1009a07640498f489743268405c81f5174204325f6c0b917d9438e5148a27180b16642ad8b8097873f2c2c24b45968a2f0c5c48c0517ca2bc456e4e7382220af26bcc3f71af211a42378e77078e34f26bccd791ce611ac6f150cd971a11b46184d79878e35e42358d389eab04bc7aa4ab58b3e2ad2818c4d72061001e04680069eeb013c7ba502b8a9a4332039c03100e5321e1a08c86a04314248154f6788a2408249fc1dd127d1c46047871086fb0e741be4b698a123d9a5acc2750dc11bfe04186fe8dab099436a40c980d601bc5b4806d01922d62777c5a50b4e03f400f85a30712046c04045038a063bba870c2cd07c9437e223854f1da14376035806d1715436e77a820aa1b30fe41e450d78a86096a86ac1550365434e2ec8ea0a1a307f411450cf803a005c0b150cd84ba098c1338eeea19704f40be507d8af208b46d5c54d09a533e606e907c800b022c002431b8a9e08b20f4c2c5063505be0d081e8800b00140b74ceb99d633e46d550c9a0c2325a863c5690abe15945585099a0c2314483080df18d5422e19d90ac8e0b422c38246dba11632dc36d8cba946302e4518508ba132422a061c0b90185431609b81df02d9430e1dc84469e7f156c79f85ba86fb0b1c1be50c189860c9a85fc145032d185601a834509320b9a068c1910395026604c845d08b2034430a80f4a17b010c03b50bb80d602647b050b980360c8a818c55d08f640c42c050b788a60f9285ac3b307913fb634a86b508ed0aae155851a9eab3d5423b4f8182be12ca319cfed0c663e02675c10501fe33aa859c6b90cdd42c62a0854f046142be1f780cca15b42b41a3834d1d0142b673583531cdd42ae2288396a1533b9c853c54b07c9421e18190a683b7075c0ed4c878672421a0edc1db190d2bc61098af080e706a403950a789023b9a852c13702d9428e32a820ea143157c2c1509f9e52160284ec33b1cbd426e1a88e54a1330cfc19d83411d15425e38786f2a12b15bc2c74187830e180a849c1670c493e967d284ba9ff33fe47e050919bb20cec6eb508f8a46082a846c6f11e4a3fba845d08b06a20d4c742508b9cfa) (ReplayFast.packedGroup 6 0x34320dbcae5037207040ce911b07360064185407d8b4a3b340f68539088e0464584811b21d501e603580690f261e147658b60801b01e48898ed9005e003403e407980fa0e2c88984c1022243c45c7825900f215542d3837707120b6416d811909663b9c2a881b709da13bc403407d80f2444c1c482db059a443203cc25722263b640178783001b01e4006800100fa01ac034838f0716339c6748ce5065e0eb4347867705ca02f405c8cc08f07095c8898ed904ce00bc03c800d00fa01ec0358b1107120b344db851b1776145c2628b6316ca2dac25b8b55065e2d7c18c4257a226095c00f83888bf743943c142578bf60e3c8979113022243c412b8259031a169c017806b004644c40db8ee905b60b641c5838f06ee2a6a898c18d04ce3c340e945fba22643c4088825704ce169c1c482cd02320e6c0dd85faa25f444c2604f079e0e3b6a889c0f9222544b637886571d2d44ae7e0820b03e624ea894c4db1165449e3368582a24b114c2ab8bbb8b4e2eea793cf270b09448e2b2845f0bb5438601180bb21c1447620c9119883a1ff2886c4b3220306fc1cd50f588ba2a02878c01b07112dbe2ad8b6ea1db09a4572409d813a02ea871c6610e3616f286dc4530aae2eea866c12f04ea4422864c45305ee02ec1f250b381e62e2a84cc0b916e5423e85982a297c3195c5f05089815e082a82ac1e105453ff67fe8582a093159c13a85bc8133007c00d80be805f00bc04c8f049f67167c7d94eff9dfe2bda7f6c38905b60b347734f8d89da06740a6813f095d3c160ce8021071135e68808714959b07cc5668fee9adf3c3c2de4d5b85f2405a69ec1190455346e2c18bcf8de23c9434a90e6973314bc1e54b7f87ee3f1a5becfbf07952dce74b8f051db511de35c847696573f742c24b05881e2df48744a7b8bae3fba53ac59921ed29ce34386e90de23bcc847858094b304bc0874a1d984a0f3a4fcc58d18d527be779820e8e0b116422e8a588db710445bf466da0f21bc22f1c7050db509563388f10813300bc26085a703060ddc1c4801f00360b6416d82cd01822c142f181e1037606dc2598b110b6219b404c826d04aa0a4c14781150aa208dc2ac89ef143a43945958a7493df29cc44b910d0cd30a742f4c6691d4616f204cc389003e006c06082cd031a3b640c18377033e4114824854302f208dc2e480990266287487285e914e902660c6904902f20e2416682411db2067c53989ef0226026453d49ef8bd2225a336c389059a0b6c0db84b30376078416c85a71a3619b412a8b728cdb0e2400f801b01820b340c68ed903060ddc822904903e2356c33689ef21ca27e453aca6514ea35bc4b449ef831a05e40c18377033e04cc4f785e9817204bc6998d291a6a330c69e8d391a6e34ac01a8087074201442f449ef9af243945078a1f179e02e422c90891a7919b64f7866d14fa25b46b78a688cdb2e6409382a30cda3bcc87a4d6f88b241525ccc8c31732214a6adc4f300ba0dc268dc56f1a352c461c482cd03760e6a2f1cb05005e0e2416d82d90bc615545888d1b0a8617148224d1b8b4e346a2f1c18d005e0e2400d81630bc5346e2a882550b9126de2d382930dd9178e1bb802f09820e2400f801b01822c142d38267031a178c0e9838f136d28764fc8d79017243944a6908d143929ce4fe8a271452286c509840f017211648718d4f093635ba4dbc26703a601c40c685a703063fb40938115208a412437681f11a3627e453d89b721ca29947c68a7294f729f44b6827514f5346e05c90db021d026643c910d017235946888d1b1ab609d404c4fed830642640928293051e3fb284cc18d04ce169c0c1811f20921bb47f6c237165627e444b90e514ca29d409784591bb92cae05c90f08bc72b941c781d30bc6146a582c02f07120b3416d82d90982169c1bb80f104b2095c0888b05037606dc7748a9b8966060c1cd85b10aa23fb454d89f921ca2994539812f1f1a296a54dcfed003e006c06085590306146454d8b2a9fdb007c00d80c1112e156443c8519153735e405c812f21da43a46948d3f09322a6a774c38905b60b642a98d2f16e715442b8851693f327f487289f8965735e45e74b05805e0e2400f81110232096400d80c1059a0b6c16c84c1031a099c2d38377160a074c78685551dce13b42778551100f01845888577046e108c7f68b731656432440788051dd2201a7b5cf6b192d2f3e05c90e5179e283a7f6c42b0e06432484c87e69e1b2d141c449ef943628a44fe8a1313de02e422c82e11add3ba60978f8c968b006c0b14b05805e0e24088811904ae099c2d3838f16092a6e30d86170c9a3c0c5b08a9b1af2160a582c01b0bf71bb428d85b7160a145c2a985fb098a2d1421190cc8ddb172429985b68983063413385a703da0e2400d82d905b60b347748f0d03a60e6c2d8851b1fda095437685510982145a7f6c1ed031a41142a185c91622058a786c5a7071e3b34142853b20893ba612b8e7295b73ba42c241bd97163c347db402f88a200bc22383af0a7215042a59113223206f253bc451088e0ebc29c85410a96444c0dec4510b4a0ddc0de8fec93871c3c2c149b7a1ca296a0dececd0306144c2db85c9037a09b453b90e5136e12bc2768adb1386217457b865913f719ac78849c38b36265c4ff89fb03ea2bdc2af89c295b7166c4d98a6114ba)))) (q (q (q (ReplayFast.packedGroup 6 0x2aa47f78d2f1e4a09b44fd424d88a21e1428985a711d234bc572824d049e111c1d7898713f9286687d84f893fb166c01788ed143240544a649878f0a144c05c802f1816166c6738921119e192c23f896d83e615ac2e748e9805e166c05c8b11124a3b844c3430188fe44820dac30108a22cdc2aa902f001a1bb4465838106ee06d4276896d140227f44748599203d25b61c08ac7025e13b45ec81510a360784151866b1e4a30947ee896c958f0ddc74d8ac70b320e04276901f97b2054428585ab0dd6195436982090a5a13e2563ca7d0b362b1a74dc381025e13b45ec81510a360784151866b1e4a30947ee88c8958f142c09784ed1453146c0f084fd958e0a8a0dac451166e15548178301001a1bb446581b513fe28044fe88e913ca156c2cc850b203106d62288b370602003437688cb06ee13f444c800d08a21bb44658e9b0ab606d451a812f0832160c37c86b908e6117452f41b588a21bb41c0850b203e2f640a885990a3607842d586710c7a19541518a2903692f6625a84af060e2f62791c26d1e45407e2ad859909aa3f3274dc90b11ea156c09784190b061be435c847308ba240227eca7d121a29fc51c859b0a1604bc20c85ab0dd61ba480c86710caa1b4c326851f054613f40d08e9aa017142c2ad9018966f0c04228800d06ee20cc44988971447142c5114b1789aa146a514c105041d288e0aa847d203e2c5a510c02f112525467f9820e91d71bc436b84f8919711442d38b36860300342288a210aaa40bc2d386ed166e2c4405c88cb14520ddc4758a2308a2155481783770b3202e47ee895103e60c045048a07a2223b6a180c5990a1616ac38386eb0caa1a6c369820d1db60c040a889db140d25464a889490a16402a511c599144e27c4285840d0b561c1c37586550d361b4c1e583010a5e288c5cf820c91d702e400684510aaa40bc4758bd58aca117476d8bd50d2528a651488f30b36142c383869b16fb3b6c50648cb8b4e00342288b110dda288459b88cb20a92dae1d88b7d1fdd232e05c85a7001a11443768b3706ee04bc15088cb214613b45b583f7081a163c2a18573181625825b5c451017204bc1508b6b00263f744bb50a3971204bc5b580131525232e09780b92146232c20683f911ed232e09780b900263f7446550a391fe10340098914a0ab428c82a840d07f2291282ac12f01722dac55984ed025e02e482a8a9496d7166c28585ab0e0e188434d810916d60f2a851c92f122e13b409780b920ab3b6c81ec69d0a3619c482a4fdd89da15cc212858e966f0be42778ee70a9a2cda7c6c39b0baa0dd259bc55505f213bc1cd8ee7096a152c29f8041166d2dde0aa807d80fa3a7a58bc47d0a122da424f82df09aa0e6c28d807103c213e431a81b4944300345108b1691df169c4958b7711dd2c5e05c88b5107a05542868161041e19542d580bd162d3c3605c820f21de194c16f861f073601c40874b8f9f863f22510c00d06ee2c440178f0d0b3602e42288377171e142c37486eb1de61a5c3698fef130e0c045108982971f249c4678b8f1f0304bc1504f0d86ee00bc7864b6596ca20ba786cf0d10ea03e45aa4f0d83fa0ddc41c8c0b8b36142c2d586210dd23bcc05c820f041614b46058183034a06845d98eb101e209b41314ee9841e082c2978523079e12642c04ee19fde142c7614ecb8aa640ba699c4131d3d346e26e902099d315ac26b8fcc99cf3fbc467443f84ca10fa403c55d100d30b60aa8c2583e608225ffc2d920792e8685185aa973f05444ed4b8f8b4e23b44928b7784ca2b925b5c3af01e2111a5b2c155041d2cc6010801b16612d8e61685aa96bf078428d4b5584ca07f4141825c96630b6c1668f809623103c584c0b914ed2c1607c8446953709d45604a8b881e29da53dc4d7205929de8138d1a854309d453d42618c4219c4097826704c2096c078826d16ee0a8403881e1039d288632083f721cd276e24084e1095d27160978ffc8ddb0f0407d8446887f169c14386ed0b9210fc36ac5430da926de03881d2900f135c2c0479f8ca6195434d85ab0a4e0f3a3cdc0b9221d1e1614887838aee17223bacbff079d004e22e80131db51b7661283d08d1f0ec45e644c188ba40320e0c36d007a0dca006c267001a070434784c1071e0e2c0e7838905b61464773468f801a070413384c1071e0744347811b07123b845a2468f84b6080c7864677a1ae17222fdc5090d0d13fe4b3827514d91306133800d0982046c27f44c184ce130412d44ff9da2130629d8bba84ab09542d5425784c2046c12d41c1801a114413380f921bd06e62cd847d0a123b1424f407d83e63f72017c59b08fa142481a400d805e0034782402f80fa11442d2802f001a0ddc2aa81b91f1a3b340e082570ede1d8412cd0dd173e2de212bc06b00d22ecc05c86171f3a43743b6875f0ed6156c58241c180d601a40c185130e8e11fc27f86dd0c42198486e8bb30ec106e603580690f0a1da45d981b7973e437203ec02f001a114403e81b70372111c29c89da83730ddc0c18b09171e044408d81c10bf643943cd877503721d9a0e0c06b00d21e7c3c28ba10ed206e609780b904e634ca0dbc451001a06dc2238a77138a28820dbc00d0b4a0e0422881b7030600bc035806900fa0464584811102361bb42e481b9038215dc28d839b06160d945988a8b0476) (ReplayFast.packedGroup 6 0x7cc2b386ce92571434284892a8c67075431943c796d20f1c10751718a1a1424484516f8d3e1bba8b6c57109ce16421e7cfbf079d45ae8a1864aa2d315941da845f0d52193a8b3c4252129459611a9070a2c705544204ed59daa193a8b0c4210b1d3e1e2028f871d2d457e20880b717331ba478586971731457605b8ba0a2b70b7c2515059a0b211ca18fc459063d3c3e7878c248c6f116422e88128367055431b81b29233166c48c4f219e42082a8accf250c15455e5ff8388a2ab136477e4ba788aa2e9c69751539f3e0dc27e1c0b71f85454601f80bea29f07cc7f0514d9dce01240af514ba27e28b420287f69d4b160c75285bc96eb157c5ba5149814e03528a3c71304992f865f08432a28b0ddc16f8392a2873c0c21a51418262403289fc4010836201289ec4250b2909362b2824c9fc302dc7e18fe08433086412d513b803a00841e14b8f816e2e3a89cc6870e2616ea89bc5990b362aca89ac0b71fc144ce0f98f0aa26312042584bb18abe2ec2897c4550b9144b605b88008313155424081889feb166c7fa4fb187663ec2888c89509b621fa887c5610aba25aa886c41d102143fe875825a97132e243fc880f080a298287ec0b71ac543d62ad85610aba26327ddcfbb0d6d43c6875825c8ff3107420184190ff143ae101820500451b5636a9098a1bf0a1c15d50d78b3a166c55050a3850e3bda281c5030aa1426614385c89e6711fc7998f6ea1130fdc1f35009875e14bc80450678abe101c5c0505583e2082281ac0f104b940c62a083d30b1d40861d783dea03f117c83a50158646134a804d08907c927be0a1815e8c6f27bc31b4ff58b3216745514ff383fa0a4412e4f8d8cd60a8a770c12f19ce043a238c45d08e1004e1fc80129d8b17541b84eab88ba3cba754c1a9041d1aae35186aa9d37156c2b08990925324a428e85291ff5088e11182629a9f1bcc6a3ceab0de214b461f4d378a46419a336c66d0b0934ce095810899cf186c3108ef30b5614a41054c0b9fe63bf2563c50d206124462868ac6801b00344888b6a97df0ed42194b7388b243d25b5c4530712008400f801b05b2438259bc1331bdd2c1609587f495d709d433242a1816604a41504ac782aa2d8a54cc57909121542544c155107d29be2ab8453205d297626e886c9467055441b4a238aba157c5484a21869e0d2419e8e6a9433153412d46c38d8612ea504cea90afd261e0578fee92532e04374852321f9248624084e11dcd244600683b9089e2c12376c5090dd92326490847f0aba232448848e99fea083a0dac0af07ee0f8200ac049008a0f92006c00d002a225a006c1b5001a1ac400a8377144107de285868682cb07f413140c18806297203cc3b514c100560da898711d207dc3c28513036a3b641bb83890042007c00d82c3059a003403c816501822824456859d076602e400a892894132a6484c8a8893fb143434346c785c2408480486c6931f0ec45424987801a1ac2417c155105d24b6896857e92333b148144913816e0f2a171c5630b7507de0da800d0d6223a41bb81b500f2003405c89190712008400f801b02ca03041c482cd0586166405c8ed906ee22d448980158a1a05543748d4b1a92351c6a78ef30d2e0e8402882e3041a14bc0fc81f7079600541f4867b2085244e05c891b16e6244a48ccaa3155624b42ce81550a1a2e82475c4f30b2923a600681b50d6200340da80b906ee00bc2cd837711d2142c37487011de61b2c87f84f891d324645b98910919705540dc46ed8a1623b2358cb31071114ae1f78cda887f3f0c1e8424f8d621a02126c45d0b7506d6006838108a21bb40da843f049a14ac465889710de144c3c288490b363a9c127850b11d223ac2768d2f17b2146c136815103c22baa475ca3314f2158480c48e98a160ddc23f856b09f21b6477986c3184a05445ec84d5097621fc189888e849f169c2aa85b70a26241c48088f508fe15ac18988c9121613b46978bd90a36093c08a8f591faa33d40978d3691930c4c26d840711d114ae0da824d001a225c22887850a26169c1bb859b0a5634bc572824f088e0ebc46481f3130e142c5118a6f08fe23aa4c3c59b120a241c284847d11d715ac50c48c986ee232451189688a570ddc475852a91df03e414984470a821722475c50b144629bc2cd847f206914ae482890b120e142423e88eb100d09360da84510dda003412688cb0a561e144c380b91622263c52a8a9307f62daa474c8e90b0514ae22887850a260ddc4c388ef0a1602e42cd85ab0dd21bac32a86970da63fbc27c852b08fe0f2c4ba83fd1315261e05c85a70aaa16dc2768d2f212a093c1fb84470a9612bc773815105be43ba477c0b911de3fbc32986550d361bec4c383b117de0f2c1fd88fe930f245469988f691df02e446988c7082629da474c6f70da212ea126c1b5001a0ddc21f824d017211443c285a711d2261c2be8d2f15ca093c22383af13fa23bc5048155159927f6697826d0172144c4fe8ac702aa2cdc7f78aeb0f3e0784170911b11112cde4bb8acd9516083a563c0b911a2281c4894a8b8ca61a6c76d49fd8b521434494c92911a227ee23d856b1599261e05c851308a2261c286815516222abc4c78fef0ca2194c32a879f0d8a1a6c2d582df05c23bf42938a5509aa0f2c1fb8f8c930f2a2c49548e981721e145888a1b130a)) (q (ReplayFast.packedGroup 6 0x92a91cc1172049484e22992128dab045c08886d485b30b642208388a46f464c0115235815e3f041fb8f26a4672d4408e84449a6f055469b523198fe0cfc70a522f87b21092916c45306060f7a680c11d1a01061e2d781cb030d353e2ad850d1a9d48ae2ab85a5089e16da8d1c45920e9346e8df82cd0101282668d84131411414e02383de9df33b8c1d88ef8848b09e40fd82449b43064408e825e99c7414c6d08ce2a0a704146714ce1820a03fc6704e3f9c7e12e4711501d8a82468a6d6ca25133e09e44a74083810601626d1c28d0b9134d622983e699e7414c80e4ce599ca040c07f8cf299cb33940828da29a3334646634d2599b234940808d3a9a3b34740808d349a3334640808d2a99c733c407f8ce29b43040c6d04d279a7e33740808d268c4704140818dac8bdf188c2f75065a0ca03a406e8d96843b05fc0bd821d029148a68c980baa44f13140bd45cb9dde172a912c1fb048d4666010801f2331488e01d8ee702c548860a28178a43f0b4c195521d825e04ac3f44b05825e2c12828c38516a1351e05b90509a6f351c28f8d369a8f351c2c0521b88ae11ca2ecc5d92141486603e84971ec5485e1ce83aca42b05dc0af4b6f88062dba909c5a315c94846229839a8e2f1b4438b51e988fa1b1436991e9093d3dde1348f76a41f42541fb920d8d0e40343358ba6a2ef0ff48bb8bc8800b075c002409580960252324c14902f9079e04981e7075a199c3245043873e0fb482151ffa3fe19aa861c44f2185482e71682131c8948267928ff095172a2c7e0512f84da44ba903c45508e5481682991b8a0bb399c72b84b91c5936666cc905d1931480e35c91daa4030bdc21551ff8cb247d28fec451088d47ee079867ca3f302e47f751f783e647ca8fac1f5048d47ce20e8ffaa3e30bf460851ef81b2035c63b51ed8b3e07d42e751eb811a024407651e989f605440c181caa3cf07b428d51778de21a547714b9184ce2e42853d0a70965405e17e9016a05313440bd419b826e066c8624e018a12380227dc50909f53dee22991769e0b16847f24ec78a0a3c12759c5092051034613380d080e702140394d098b3234226ffc5991bfd2d0e2278eb28bfb01347bd4007868e00b402b400381ba001c19d8ec70bfa00440018b429f1b00ec78e4ea99d5206b62d481ad035e3e32754c6870dd219ac7798ea905453f0e7e481f51f85479605c8fc0a3c73cb48f0cef51f812ee65dc8580a3bf16842db51dd83ea3fee0598ffaa1bf099486f4f219e4246e28edc12f08e547666b18c9701b2365a387c70f2045475e22c86e0a3ab3a9c1c951d3952a115c55151d183ea09cc2eb51cf890a0bd477351cd8a9a14fc11551cb899e15428e4c26f0bad461e0bd8226a18f121c0ad84ae9327264c515506383a212cc24384830339418686391869577117455d4d6f84e635bc7db49e593ca0ff420989e68ba7418463590631889118630284610ba538d60fa85f69c0b0c4c54b4dff8b3e166c4f04d098b3a167c4ea4d0586062482291c5230c9d3406091825c834b340471a8d09034a3812680cd01034206a46824d019a02068c6ff45f784e6091a0c3c6050102061c2fb51c789b622fa8d6c483095e46b48e2c0491dcd3d4e207911088c33d4c23081a30c0545362a68141229906f60c281bc96af00745ab4c57859a008a625cc571a76312c06e8d14a387025c0664d8583da074a62bd1c118ae038c6c251c181ae036463a41878b4606640c351bf967a02028dec22d023e08a28ddc45908ba2a122ebc5d704110b762a7854d05b9264e4f1826f132546e6139829ea36f120c283813f032946d61c0839283c7084c0f1509188b2252a4c7d09118d501e603c898f14d5465e2bc891f0aa1254e8cb8952a36709cc49951ab88ba2722596d1ab165a21128d8c89b216a22c28d7c33906a632420cac1950a0d46b62418507200212ba48fc1ff2359245e48f8457122d46b61008022a35709d413c8858a34f103c20e87f69d4b156c7524953934609e44a945bb8b7a469c2dd51a988aa35e28d3d04904e6116449c51a59f6e26fa8d1c54f045124de1398275126d468620989a8a2971b6c8a5519f9042467622b881aa337117422c889ca333081c16840bf808e02fa4cbc99704f2251a8cbc27504e625028cac9b308be26d28c5c5732315464e04f80a10aa146460538230a31f02dc009518b840208a28c4cfe30de53c3e787904897c311645f04a238b021bcc51151878aba2a426bccd7920e923a60aa88e8882f462c1fe8417102d0ffe8c49187082a0ffc521441fa31e23dc20f87c6a31f101c20587c2a31b46341fe84170f8d4636480840b0f89462e52f840b101927964f2840713e94626530880f081228da8c3c80107f620628c2c373038201726a7c1551a9d381e11f822685bb0b748754e0188fa13e2578cc791b1237f47008e0715e237028c1c3b1113929f62cc859b14f90a7613a829ca3030ecc1d88a02a2ff08d42c8517d82aa20ca8a1d1430e0145ee275858e8d53159422f83b50d5216ea03cc3b300f145e6201841d102934de69b849ea2ef0bdc1c943c78a12166c0aa86e91de61aec1e34dc9818a3722810c2df204145d617883e4a2e714bc21a515b8a1a456a4e1c55b13852dbe3328b6f0e29456e0aa86e916eb1aec779820f041202bc296915b07c91b3e2018b748acf) (ReplayFast.packedGroup 6 0x331c0278f4700d6330408c811b0289051e7ca819c826b004466381210246045c65f8135199d05165978cce826b33e466140cfa43e3352044ccc3004a30d202ac115023e046c661822f197d0046008821b1999004665f801102f605e40679029096e13141088cd3011230d406e8cc3199a044408b811519823d3466d8ccf00aa2b7a044ccdd00ba019401d803d065a334493082c519ae0e7c12740118032017461a8011198602249454011802232fa044c13d198a00ac0a28cc900da051c6618111022a33041318ccf04860774044851919ba335c1a9808d07420252044ccc9198a332c0e681a11059015630086091f261a0c02a8135027a05146628cc9127e067c0d08f7f199501560bd9029096e13146698cdd074e0d040c54011986a022406e80cf027a05146628cc9005601542ee85e51ee23de40b68ccf002205bc5d5416d823605b4066cf4d0199033e0bd84c519ba40a46698179042212dc0f4831d186a0d041b18cdb074e137c65f83ef03163b2406743638242048c08b8cbf0022330a18eccdd00ba18bc01d913124c21ed20f4d02919a605ec2628cdd19b20cf40bc8211096e0c741b18cdb0242045c65f8cc300220fb45ae805d0c1200f434181e919a10d8e8148cd307d21ec218eccd9023e048c65f8cdb07d61ec2168ccd91ebe03a40898cc28437086c168418b87de0c72008cc350112333c0258aef15da00441088f43198a00ac0bf81792442015425b84cf09a204d466485dd1f46052466981dd0cf618b45a783a719aa336c16c811d09ee062c6604011986a02241b18cc500561a3402a8cc10bba177c08e8f710cea336c8cf80cb07de0fac0088cd319b22c64668861519ad0d8e61a808906fe334c1a0836300b6336c2ee811d1ee208be1178cc086ff13447a0436381120fbc1d3800319ad05b61b184d102d90d8e010832b02db05b466942d182f2007406a40a78442154416880a71d3a0f0a18bc39d058e0dfa012c317004a334a18bcbfb001500960128cdd062e4a4466c4317804a33740328cd706c20c5c669400b998e009466e8cd7062e002c669402586c6334c012851919950c660898226804b009418c436386c60192005c115199e044c0ef8117022232fc66d82131e9a2cd43038f51214a002a5d5cbab19952cd659a8cd91e6b0d8402fd0b900bd002e7cf8cc48013013410980091f1e3df47d3800f02e90026004800b1eb92eae28c8cdc8d0307640f5467b80da07747c7452b85a23cd20b6c1230a55009633d8cc703ae01442e68b3919b233441628f9f00ba3314012813719ae0e7c049904321761a046608f5102da084c08d8cce8cf713145d5817a8633044c65f424f849e0c6218bd29119b218bc6688f9f198a045c66d82c5251a0e7c0898cbf07de0c5c33d86750c294a4626a830d07ee4a3c1b68064a51f00f402e528d86760cdc1978c3519b218bc66844df84363332127c24f09bd4a2e08b8cda965f32fc7af8b2e980330048fa5289a512328419d8e70a5130cbc19a8cb2a497166c92550038832469a671cce3200536b66d689dd04de26324ecc989143e09bc4ec5287a50e253413c899ca50f09d4139893aa50b36b413a82731279264e6ed8c6b01c236024a9c95313253a7e74f89889a1f038407380e91a1d095e133825693ff02e44ff528381722042940c0b301721f12925c59d0b3e27426c8cd91191d062e121818a95a302345689216a33f03740674c179e9e0e6a5fdd02909a22fd6010832a96bb0fb406740a38aa607b411f80a295ff305c61340a395fe028c2ab81ed22a24a048cf8bfb1677154c2ab842695ff154c2ab81ed047e2bfc05e928095ff2bfc082810316f604445ae45f18aa608fc5fa40a38146155c05e40a3803a14cc29d85530a7207b411f92810be2028c0568b3b023608ac5f881792496084c5da40a38aa607b411f92810146044c5ae80ff16f517c62f881ed0aa608fc94080d901c62cec0898b7aa503154c11f8b1aa4ff02e43d7519fa4fe467a2f8c01703da17c293fc5530aae0fe420188988be3017456743ad8be20eb2567c553047e2b3a93ec011062d49ee8a68160a4f304ac09787aaa4ef05ec11851b384ea46ca93ac96f137e09bc5004a0d939625ec1378a0ca4e720bc43a522f876a0fc2760d22f0b1e1504760926d823a4142917d22f0a223bac233508f8262423c239522f823a1444233922f24d949c619d832f194549be1a28e7ca4db0e142259031084949ae0978f2c9dd302e4774526987620ff41e54d2581723c2a675cceb1a49499e0598928a4cb07d47f04cf399e62d62790c1f51e4142b626a83412159498e09480b31a5113f62cf812f09f933be0818cee9a3f3c946124cf599ea347a6d5c5431b554986662849919a13aee2108ebaa4bf3f5428d525d8042007c103525b88562d0a853c4530606429a92cc3bf2465282626e8a08a4af099c0dd925582363b42929c02301f643c2882c30922094946243815b180517a613985e92371493e0fc80b10415493622a8be6a497155c3e7c0b90f9d305e19d8c16a4931b0461f852d09412f96046808b17c9491e1cf83aca48b15847cc8c24a48714b41044d378a1a34da920c1911e35467e059919ea47f11ec7dc4007811a001a896d12d146d24662848918977315845dc519f8aae201605c88048c6f18dc8cf523d8af208c291dc1f5030a))) (q (q (ReplayFast.packedGroup 6 0x26fa407c0b919ce33322fbc0b30172203a291c2730a4617da87cc26f2449435609791b89b0f34fc8f78d86a1a704bc806480d82523c82404c8090a12203285dc03700ce0e6a769c8630a12219a669ccd317912d667698b588fb702e405987daa0c302e483050b9a1f2186a852c49b0cd907760ef81dd1c3d428e11f8ca8a10703fc8dc50659f7e08324e1c273138541860978f2093b34a1c4ec504d876a117c1f8504384f2199281dc55f076a115c2bf916f07e125ee2b0855b12f52a968dd8aa49ebb04c47ae413b83ae04ea814c33924e136861c092588acf099c6d041878b4e061a1d1c5990acd0b261d182c88c0f14dc30350058b4643b27f1c45322e911867b484609d77114c75d427f83da09fa041c02701053e4e2be8f92977f113c5df4a9b8b322a6a7e2c2691fd13eb628690d4836714340d940db81b647027d2c45123693e4e2ad90609b0b09a46c24f8b84ca428a7c3c40d227d23be23288ee953307fc54c4f8589ba44a2526c2cb05aa0f9251dca3b08ba29327bfc26521e13c760228f1c9efb110c1c44f798a0a3b7a18dc541063506860d09289067e0cdc1988c9e834306847bc834b0686329a7bcce6b06a232720d0c1a11cd93dd67c28e548c0f14fc2a685450c0d1fc6095812f0fe13d7e20e8adb1e5d3d768dc8fd31f893d5e80281d29ea33cdc2a08b869e9b117473e4ed39da6476a7a3c4ed20d53d0e0bd8f41090e12ba796cfad21413cae2b8904b1e86420a1b9c37515b20dca6bac3af1aea086a764c4211d6939f60978cf299f304c4208847299bb05dc0a74cdb81e6450a66cc26d0f05335e137922501fe442266ac0b521a649a2669cfd32371334623d84d9097506860d08e7c83d309a40f44ccf81720f42666c0b90211332e05c8a00839b074c0e682670339332617c8c10998f114c1ef4cc5856604ca661c3dd10151826063860899830f7405e4cbf87b602f2654c05b045931466e68d8d01ba321261ac1330ba52eae07992249327264c2e44b5d8ac23f320fdc59f03f61b92385c5990d0e1c2c602866b08d60a7a5a3c6eb0b561b1432a8b46969f14340aa86c11e4a2d1e921849e967f032c2a59050966b3f8c5e44b3388322f22597c40321412c961398664961b295c2018a4486f30de42834aef863a123c778903a8a6311ec2b4853095db0ee456fc38524652b4617c84b4959315a434f86911f49264e08b82ba92933cac49fc713048f196432b9173048d202e023809906151cde59983228e1b02e4059880a8d1b0e6c228838907291a0e2ba85c88cf709bc13c89f28a4b1ba4292849c8c5b09a4915461597c63cb2304c0b301d645647f7460796660c9a2fec93712911796283838d03a112c65e084b08a03064413381d089bf114c57244d198ee11b465e44cf860a42da246c12920710fb60e681d30b6a099c763839687d70e6c1cb83e9859a0e221bfd0bf24790d8e2af889c863b007c00d80ba8573107415c40c1881e0302168c4571f0d0ae6202841114c1093e6ca8d6101b23252117c22f101e0fe440c40e7a3b2093c68880e718a1093e07080db188908be2078b24843715042a7822a83d307b415c41a1a5120d1c654418b8ae634f20bad065132505be0fa850902aa48ec0c290d5020608320b6c1f31ff505ae05c904d07a1051617b8d34826b061412240cf8322141a066c023091a064c065c3850a0d02562a6853f0451024601c8b0c81132e246b1407b81963d5c39b405f805a0d1c568405b829205ea02ac48309650096280800e802310c459f400fa3fa0e22005c5c30aa1002626591ca8007411485f82628003002461a8001065a000c02f8cd28013000466b800319a60d441a3816d19b1000666b802500020e8466d8009026a30d2004ccd700020e7466a800319a6002466c83610c71002666b80010742336c08b846f1985000666b800b1986086c66b80250002015461a800b198600240c58cbe80130044663804f19ae009400481df1f1e3e9c0018cd3042605d40078f350bfa037c66c400999ae00940018cd30022331c037806b00f6335466082d30232046c08e8cbf199e336c00483eb06460d8466c40558016330c66b8025026a07a2005ccd7004a00040088cc70016044408a8c351982333c03581df168d009604680910111000625b800319a6335c0008c35004a330c02a836108de336202ac0030652334a000c4b70006334c66b8011198e013c02a80011d4e335403785c080ab004466381df02d6333c0b7805b00a9000625b800319a6025466c82d1019e33445858cdd019a00040a240cf805a051204ac00319a60d64668802d012a01bc067400399ae000c65f81131986062e09081e88007335c1cf8011198e013c0c58cd90342330c048800307de336c091811d199e33047a681df042601ac7c785fd1f16037461a8065065a0dac1b38cdd15923342001ccd70342330c001821b999e048c0f4c46d19b5000e66b81a119860e7c0488003186a062c66c8011198e077c00484b90b9a33720d0ccd7073e0044663800b0222045c08a8c351982336c667808d07de1c320c5ccd7073e004466383ed0316330c0058111022a30d46608ccf011a1c320c5c46f19ad016e7ab805a82df045408f8cc301ba32fa0b6cb1919a103360088cc7026a336c1aa805b0bba3e8c7b88f75199e047c08d8cbf07d603320a2c2d10022) (ReplayFast.packedGroup 6 0x9bc8d9896480e305bc03889e714ab08cc145902520d6146408b82be94830a1c2889099022e04747bb8f8a93cf211c3bec7ad0c122202038c16f0ade1df403888c78522201e3c2851107f307f4090811d000608c207dc119046101c60b7856f00e2231c2ab877d089e2eec7ad8a4107ee03ec1fc850d23961eb44408405100d231e4f3816f0ade3d6c1fb8511148223f44634a4192ba1ff43048a3c93cf1df4892807087f30fe44a248c7a396220c440927908ae4032403c12f24191df6038816f0efa1f962328d2f0236430a3bec85b10da220c8b987ac87f3279c30487e482df201c0388a6f0efa293c4d790df11fe14341fc851114aa11f40b7929f093d1df6403877d04ca3cb23beca41118e437c3be48c79482201c8e588c7204a144c22a87070d0e1ae437891c11e5e29ec3ff4631851618c481248c790b629048e590df118e144c67491cb122223ea463d1cb23c2231a86fc5a100e2201c7fdc269246d29064d68a3d0abe07d43fe8a411ff5436e2d090da9e5b30f40384a3f880649624f6c26b0b6d201e3d68133100e293c4f8812913e2472c8e0842b1bb608e42bb8a3f1461201e4f68071100e04ac20e90de900f04a44f6813300e247042158ddb04721e1428884551e5a30f4403826711f93cb67968a3ca1bf279c92c89e9089e23ba61ec5a1246d27b68e589ed149e26bc05981f51e1628fe2848a3e93db30f44ca80b3083a3fe42ae89ec987b04a409991c1085630f2774ca411dd226b251fc51114a9042e085843893db144c4f64807a3961a1c3788ea1100e144c51f5089830a13ea304c12b080a18227d0c2df015e4222774ca4f147a1ff42af91dc97c7114c2ab855122ae0f4c1c94a53898a46f2520d119149d28c63438f188ef7497439b43f982aa23fa038c071252e0a1c1fc8d2f0a221dec4fdc11d1f151dee1438d2f0c63045c7bb43f9a52e01c428986d521be0a1c11d857703fa3c6c8128fab244101c643f886d229618c42a992970ef601c42288bbb07f21df628888fc80e3144403885091482292405c812f14a63b6a038c0b900e11dee3bd877d147a28c47d0812f1db61a7434a86710d6a0a8c14f91db0126076422d85c087f30fe44404071825e472c3748be31de603c47f780708c634a5c94d86311622290a318cb8907623ba48968edb13f61a5422a86309dd33ba428485112531294e78a921a93f7472c289878514a627ec4b14ee9a3961a1c37486f11de61a5c774529f8a2640a2347c50d0d1d01c68e587070c3e043c038869b201a1b745e68fd708aa0b7c1d78785072a256c1c28381001d496622b8f2c8d1f055492c43f9a3960fe43474b4d825202cc5a6468f81721a3a94bc87f252e216a298c6550a614a7628784f4a5372c4452748fd8a1a142447e52999612295294bc8811f861eb294ac37716a5494e26b888684a31554929854104a1494e1c284830a0e064c8288a191dd6094c18382f324a5472e2cc9295111928660918be691ef064450c80ce91cf11445dd425189063c2477580cb060e064c128928881f7239c3e1812911ed033682880fb019928b64ac91f9145947068e591c0a52b166c2888888a527100c4d446318d6a476a03dc08b00f504ee318813aa5230b14172528d883a05b62b0816ca41708ec15f516f8166427a8b0c28b046130762278c1ca21304a488450a988063cb235fc1f322dd17661fe85d90d7d365e9058d96a1170f7405f507b8ae2164a35fc3fd1dc505be35f86c91f3a18f432a816ea053222c45b84d9117938de71b8cb720f63a0271bd08b205232b26dbc121023e34ba50ec30308a642a23cfc79f041614a42978a1c9ae313c48b04bdd8a7e2f7209ec487027a12ba619cc331c0133de67b8103020234e267bc00101fe33da683cde91b6e03fc6b84085810a342c0498d06810b02140438e3686bb0d7479e526f866649ba943ce791d0a0cbc745403b807617fa8b4ce831d120ce4747497b81e645a22e8c55f12f50ae674e83e4845f0ae4117403b8ba24a1c09e803b1e81174627785d0a5170ed44fb52898b4a1544911c3c1077e008a01dc03b02c612049115287827a00ec17c81628ba300ec2e8528387ae3af27accf59017e12ca938c04102c549ae2058c38a4d316642cf89e2a4c3099c0c881cea4b302e45d041eb80d607aa002c33b000948ee22c8457148948de2ab8ad687e7099412d412588ae0ed433e921b07e603c409380c5024948860908230a3ff00345df4b638b322d8a8fec039246d47860aa8fe691ef23dc3e18609118d476608b85c885d70bac7d251cb8ff21014400513190aa103c42450e989de44c486382ee97c72f8c87451c18ff2206420d8a4292570e5c85e8392924b24ac492850b155146d60e1851aa33f48b42a58c028d4b10041da84570d4945d67928f18a2e702cc8b94fbf9f7e3f5a2dfc12f01e616fa1f5c5b507d545ce8f0926a8b7f09bc2df90f8a2df158484f4f91821e17ae0ec80730bd63e424d8d1b3136133ee2e486b908aa476a676c40f1fad188e3118cfb01fe33b278cc6b50cd604c48b78f18938711644e1516fa25e11ca8b5d1ff053d30f611f8dda8fb302cc3ec494988b2252206fc0df18793f4e14f8fd30de544c68988ee6a2b302cc9415143999a083a52eca5d10e944fe1b1909ea2632f040ae84b4a25303cc8b58fc0929303cc4a44ccd8172)) (q (ReplayFast.packedGroup 6 0xee2be800907c624844ed8049090215e42aa84d506060bcc2118b89202a247c0bb803b2512008c31484672326062405380ab02663af46fc8d7d01fe36ea230c57d1712291c5848a3887c724844ed8049090215e426a82f3202a05dc8f3815e87af3bc48c9421b892e175a004c21b00120a442bb8806801300241eb437f8b321a1c38990748437086c004837f07c608a428884610f6a135443a88b3026215745af8ffc88c3135c45d850909aa146c0f0846087c70f8c3da88631eba21d2230c4d710ca13f443b43e389ae21943db8f5d10ed0dfe8bc84d7083a1eda18ccfab1e82072a10dc009043607f41328d01204a0f5a15dc319057508a611488b8843713548f3800907ae14441bf814f04360f8c3da43e98b3e24fa1f1d0250b42155c26a82f70a36114c1cd923916063d142ea81210ba5086e26b821b10ca22ec3db883b030a3a845c284fa87af0f5c11488d904350f5e45c88d9113d0dfe00480c181820dfc1e6c89f0f6a3354449437f89ae086c44a83cd0f6d0bc657792288453135c45f421b89ae2282060c0c109ae45e20a7cf8524a63e1444240ed949e216a004c009017a053a004c0ed029e135428d828923ce114c00480479e8a0e6a004c4530aae15e402383d705e2346c48f8b03001208a20a7c0ed09aa143c8f3822101da135428791e70436144c0a78a3d135a2f5c22a8a3d1bfe2c3422889ad179219342be842d1b420c8c1bf8ee911fa1ba20a7c0ed09aa0a248f381610a1e086c2be814e8643142441e414f8af21354213918506422fec86f82fb123e053c11880d300450dfe26a84dd22d20c6e22e889e843715e410d8c1d1a6a42dc2a3854b0a9e143c5f1414f8912053a110c1fd0506088210dc0ed09aa479c287821b07d2114c495421b8436307c17fc57d085508865aa8f1b02320dfa0a7c1770332053a10fc57901a608aa10dc21b051203b210dc1450436155c2bc821f183a3dec85b85470a9e143c8ab421f8aae15e417682ff07a6247c68d85508437152c17b90b68383155c2d283b90aa10496849846081db03b40918e070a2615f466980ed02421154749823f0af2089c8e6822b04362fec2a4901d07ee160c5eb86f9240621f2076c57d19a6381c2898e93047e155c26a80ed04da088418d8177043e0f8c74e812503810f8e26a851b001207bc2318f4f1f3e3faa18dc2210afa03b411f84d5023e41f2110c57919a6381c2be80ed04da144c749823f09aa0c845fd811f045a0c6c48f83e3024b0fdc2c18ea50df621f45828abc81db334c70385570af213546d5817709962fec07685a507722efc22785510402438417f8c1706e103b62bc8cd31c0e15f4287823f1b562aac5fd81770a263a4c26a81251d3a086c17f81c1018a0dc41fb80530b06434437786f90d3e18346ba90a10c6e2c1407641258af2334c703857d1b56143c11f8aab17f6132c2898e93044208ac2a4901d07ee160c86886f10dde1be432b869f0d72428409288b0a03b155c26a836d03820bb48cb42218aae088400485ad1a36118c7c183e49b5715f46698e070a1e08fc2bc84d50452089c80e8dab02320c8489343e385fe0f8c1ba5127801e3dea88cc03907c944262ab8e9d232d0f8e01c83e2a14311745eb4e95881e100c4474e0799a615f426a8e07084e4282703ce950afa048c0908e06a1bf0dd47a7868ca1a3229c4388ea504e6217a74ac57d084e334c74a84d521432fec8c24e958afa109c11f822f1cbe39942368e951bb53af675e8c4b0c6d41967a783709d27156c7494aab83fa2aaa829c1231e5b04841134e95822a0c62749c55f114d34f608e844a99a715f411f842b0ff2290a5bbcd9501ba3252586ca3d148e13745b94af783fa4344555cd3d000529ee0e59271039d293e26e8862948704cc93c8dda947b28f444640a3814607ba51ec4dd117127ce82983e0935b469c4d5c4dd1353104c449499586ee3dea1e6c3b1016e157c85086f10d2a0f3424c912692c7157c5c0849522ed25262078892928b16642cd8aaa927f166c4eb48ff876202e483283ca91b311742018bd690032bac51e467b850a43fa061c071239617a452b8a4f12c626bc33d80c30f9a292c31686e111fe143438047cd84f2475c22c80f3127d030e2f48963135e01c452b8279146e030c521467b8bd227c40388a5712c60a8440045e98bd2211c3e689450cf60fdc94988d9110609e44a4498788b207cc2b091d714f6425c3898497187d23663708c1f0c96261a33dcbc90de21bbc32c88d904f2489437080f315ee19ea46ccbc90df21ae43778ea30de2472c4d689fd11b218b44d591d7184209b40938f76928b2e243e68847128a09e47524945908e1f345e486f11e4a47e44d3480388a609a460a47cd80e222322f4c07102de27cc3e68803128a26a474a812f0bd125165e489950de21bbc37d86590dc219c491280f321aa27a2401c071161a200a3e6c07112ca24cc4a28e9319a604a43e649f3971227ca2f4c5610bd12656866899493e72ddc038816f1d4a200e4f9910910052dde0388965126625140978cd295ef09e45e486f10cb22cd45bb8af702a22dbc47c4ce98a1247a25b7c18304fd291e22c8a3a93532dbc4d446e184f23a8c7ce86e108aa291c9124a7b88b2176a523c0f1218526c607987011f3a1bf233dc0f3148d05be0b7894502de19ec4ca416f9362) (q (ReplayFast.packedGroup 6 0xf8e0f983e28183157c2b0897280770304265803b09aa114c17b8f7b0736487c83243c785fa12d2060c4cb018200ec26a83c70b6a146c0e382f707350f1e00480c109aa479c2898959052e132c1e3857d046e2fcc91b49598182099c2d3923709950bb605d802305da0ae24abc4d701d92516090811f0b91249e2b0855d13052416207910c8997132c004857d047a3a542138a4291fb226c4538cd50f79132e26580c091df003422440eda50a36b2060c4d5007603b445a80c091db33d425c8d1919c233bc6cf40c189aa00ec06088d195a20be4664851b1faa121434648cf88a223ba053c55d014d030607680c0916b114c17b8f7b0736487c762486589ae21da400c40f12d51bb6207896e8cf719ec467850911a119ee285850d13090f1e00483c710fa21ac1378856878f0024596432184ca19ea09ad171120a142c53840ed8076356c0768135064220e209ac50b0a1a22d2076c0ed026a158401d84d50a2611845c083f710023a5209ac009105503b601d84d50a26118437683f7100203b448881f320663c2a076c0ed078e04d2400c2f71ef63ad455546ed801230145c0856110ad0f1e00483c7109d11862cc8a4e826b002442440ed8012214a053c55f0ac225d201dc1350076029c94680ec826b04d401d814f09b6002426a8a39143a0fdc057908d10a104d601d813487c702e421f437f851a145a14ec1f31a4904d6588911081db0024423403b807613548438009007603b414e81350afa47042b091cb1702160c3778ea306fe01c4528880113d50dfe24b807c853b01c42be85e912ba25844b2850906fe115422c91ff12b504d607680090afa17a4537803a81db135409a80ed0a260a72184d0ad190e32741a28ca6857746bc64a83411ca90a7626e82bb14ba0c2451e40ed899613540768135a10e00ea076c0ed0a2613740048135053a23b4493830984ea1064885429d8832002426e8135128a0a742b0807d03562e0214ec00909ba04d42b08945053a271450f429d8ac2160c37d8671053a286c3769018826b2514467898520162622076c419007629bc0768513147900ee01d89db02a204d418483e310fd0c260048308826b00ec09a89db02a2144c004846108260ff44f289591e1e2912230c03b13b6054449082df0a26002423086dd80fa215a230c55b17922194378852f187d0fce03e896e861301f442441358076276c0a88009026a132c1848a3511ea0fcc612895687e7142c8e58ec2861300ec4ed8921009213541f9840f061104d6265813487c7101c4474135807611841f185130012226c4248897106621742ad827921c604d21f1c4cb00760f8c230c9db1242012426a83f3a002453414283f287c7104c184c0090076144c49082df13b6054403e8dff10a620ac28580b90db900ee28989ad147a00ec18484cb07c60aea184c4dd10fe28f400485d10b061bc479284dd0012472c4b18a2c80770c2401d888487c7433452e403b861200242e8803b0f690c2626e88fd239621fc5d8888085770024427403b89ba26ac01d889303e63ffa076c0090afa17a426e80ed007622d441c8279030a3bfc5e4403b8012211c26e884e80130c2401d800905760bf426a8513096a473c195915285770c2400484d5157a0f8c0ae91cf123e0aea1f1cabd001213548a682bb8076002428980a7061213548e785ff0aee15f421587f908c208fc09982bb07c51186289857705164094090846097b30c0c25a4abd861200241818abc961b0bcc77348078902412c16590148613201c01d80090a2615dc2d08555061212a402482f3123e154414a85770b9211941e1801d02f64642184c51109aa3b9c2428308900f002426a8ad10afa108c004803b17b2144c26a8f53222212bc4038b0d0136029c11f90fc961b15f401d80090a26121c0bd854d0a9615545864bd989aa144c257848702f615345c2c577051648848124b0d8aee16848b090a28613135428d8fd50d190bd617a830895df0c0c7734abd89aa12d2126cea304992aae76c836c85df008417740958a7e15342a2854b0aaa32a408f8094949f166c46142ef803e006c1774a47884e0dca152c2a50b6d0c262408309221124fe2418cc885df13541778bc11dcd0256243817b0129219679883c8807700ec00484d505f22c046ad85168c1b440c020921f072905de0bb88808577089404d80bb008a0aea230c4d508c23b9c024891f1e8608c2230c54d127d0aee26a84b5095e0c245e042ab8a9a183201dc7f905fe15f401d823f1485089664b8d6301c6376a0afc5ff00ce12d2053c7ad09b61eda01dc03b014e135400482ff14721fe443282250556057c79e80670c5228e42aa851b0bc62c0c228846117ad057e51c87f9096a3b9c24382bb02be044c7bb42bb817a0464020811319d5089626a800900760bfc51c8865148e1fe41798307123e046405e8f43237a15041128121057639942da84471ac6118426d870c948f3b9c243817b0512025251cc3031d6e48b2432c03b014e1fe417f80090aaa135443282ab017a28e403386290a360adc5818c4b08a218dc5eb4a399dce153429f893f890e49da432c4cb09aa21941798307123e0f8c29f84af02be04f4144822690cb12d4773914d0a7e0f8a155c4d50555201e26a84b505e62f62306d14d095d132e26a91e687c73d0c116417788ba476a053d1c71119) (ReplayFast.packedGroup 6 0x60c07880f3167e28ca6cfc12f1fa5344e1708d129b2716744584d8783d20b0608a82c099b3115466c4d718de21bec79286590ce2242266acbc30a3a3e84539477597223c8c06845258172083c24d87748a3f02cc93544778df2106423b451d8a4a147c28e8fb8991729d48ac8a7394e61474294909e97630c0c5d843158ad20c525e7c20119a912262448bce832b155c0ca448b8916322a4e2c9c51ae1087e100821e9363167c4d84a538af2294a128c5a304a11a962ce86a4800b0e7c0024d7591aa47dc3e546778222430a207c40f1785159e0c885670ced347614386d51eed244626b891110a1346e41c84d710752ffe3d28ff11055257692e8bfe87fb25741fe91a081f707f407d825c99bb167c2cd89ba98530ed48f64a6d937e42cc5364b29817a166c7e78b289833464c7ac4bcf83fe33724c9c28b0aee264a571c0b9204e2f3c2bf43cf81720f3c8fc45ef9e4e47e22f2d1cb15c6306419d8c288153099c0c885e48017168c1c280cb031e008c9118b5117ce02a4005415982b217bc37f4d19852e391472b80ed8bfa05bc18980ec9a2f0d9421142199f560862689c413216933be26a8b9d007533962028eaa99ab15dc66a4ce186120dc40384c7f98fe320c2368c6499b711448ef47d78fae2d4a66ac29501a608c2669c41d0f7610144524975830a25d23e4cbc30f923f32547c18306ee2be24c5c3b3230515b62b689790ad2262a2b6c56b0ada2a3a20ec41d08061ec2468c4ef11a12da61c28edc94f31354580803a94af381452b49b783c226da51bca6114f20c4c51b4aaf8aee08ac09085c88003339468e80008947128c5b4847b155d31566898c54998f046c08e85c886d30da41ef4a878abe15745434cbb88f612f2658c7d70725200687c8cb11d311f262ae856110011f163e48fd70f8932c60c180f1167d313617b9210965b065c5964bf38e363dba596d25504b513fe27f89f68bb3265c2fe85d912a528365968bf3189906562298c1481ef3a9c1938021032902b607b80ac933331ac6588dd4926f11ec25d8ed7093d103e5ae840e832b122c0ca45fd941a17f413c8937133132ce2cc9138944332ec5108cb31cea0cdc7374cbba50e49bc73883391cd932ce1a183311d01265e93a899704e609d449a400f801e11324abc9d912ae254a3f9c12f0fe532c619a8dd68fdf04bc3f74ca18b3a167c4e94c9b935a008a54ec4571539322e1c18506954b46ec5528457152d0b2e1658354990f3cf42f14c81913621ac3de9265116131ee19a8e1485970b2c1854c59886232c2619cdf7067637c2596cd8701c6037468b435598662cb41aa8349069e327a61fc3a70742329a619cb2d18660d2c1a18cb69867328c1a88e74980b007c1854bfb991638ec19d8e38812b120404a4b2d965a2fec1a2834719752fee659834d1d152fce8f78c589727121c2594a5d94ba2e4a5f1c45d11192e065c08c8497bb03646c94bb19d3a331a5d7c4530731038671680e11b192e4e72b909d192d2e06713833b1c552cb673c8e7106a63282586cc811c3a0cec70b4aed9c120cec7054abd814e2e4a165c2cb0bc52aae63e8c7f065e31ea51dd23b147529c66199084804f00a4013800086130c2471b4a518c4e1844197861293f327e45288353068a323a528cc9b068e394215dc2bb14a1293e7ba8a4f1b4a325240cc41b0802206252eca5d192a0cdc6484a5d867e426a528cc9b1cc60cec72d4a4fa0da0cbc64749f99cc632541a68e4a936731dc4fc8c74934f429c18184530736010415c925100ed25de36086d71d6645147004961983e480460e49099c6a420c7e0440f881e25a2326c0b9121114962c086f10c9a1b04292495d934e101c4d948458ac216043788f251fde02bc52792448faf487c1b747d1a30225822e7c59b08fa127481085ce83ef166c0fb440b8b3617ea11cc84504721f443eb840b12ed1f4611c8a51108a100c40b42398472257442284030fa1257620e8844901314247e6423994a215f411c8561108a00ec09985810de23c944ae900314ba47e42cd803b025e377c5ae84ef101129768fc87e692bb114c4ae4a518ac200ec0f9916e92bb15842c086f11e4a166c1fb8fef015e0f9c3fc895d05fa45e2516c15b096521164228853108a1ee401d85610afe482437849f585e63e92422c9f5108a1e9a50dc50b1785211650d8845007615f411e81330252376c5168dde943727d401d8a1b0a12213a50dc59b1785211642289f5943600ec2b0857f0de23c944fa8ff123f21eba527c151214d291605c80b30fcd27d67928c2513ea3fba521c57d147b10ac8cf4a3589de2b42516c4ef0855286e01d8a1b0ac215fc3788f251fe21ed250dc5090b363d8a18ac47f062a12ea4fac151015e429a4f2c31313c90b5619382d507bd0fe614783f88bd315f42f4414f829e40a24f5c56520992796201903a804b152c01243c789de0f1a47bc26711ed27162788bdc859f0b3c94149ad88a236824d5c485161926161dd8fe29307167c66d49758b362eba0c5c233031518562cf86148337013c0cd496b8b3a4862340c4e31e550b6e2288aec811f023c340402585b600924b2c59f1fcd258e3f885090fdb04bc3f6495d8a1225723eac0b30fa9258694589f492bb2f0c7e6855f0ac210743e8495b984203fc7d84959876a117c66d4683850e1a0a265c0af1839)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15340674b6f8c723cf41c9448b89060644883848b21d6095a57ec15515f91dee3bd832296bb1bbc75191a28987130c1944b45880a1eb257bc4ed00e12b7e1979246874f3dc47b283ef074e49f48574143a276050a54ecb7315392b1e06a801700b9037e08a81171a5d036e6258d0f01be036c0728c4e81bf343c06f8c40957737841a08c6e956b04548224a6d802e30123ffcd3918e603646c147fd986e29b419d8cf48f871ffc3fe8ac70f852ac648d8326955f012c0288c9086d70c9c72b422383fa0464111428b85163cb4812436986d60da2371c5410dc50b3e1ea82cf06dd2a8e0048708953f141428b4a9580c22ce488c448989d2134a0c6c18d09112a462108f1e94db33dc6d48cf71f5e348a1ccc5b503920e6252bc01902ba0c1c03a80551f8928b62438a2c949b152c8828e9c947f169422890ec9433308478a8fd6942f100476a400b8aaa120c883800a9403117418049d5817a35fc7428e3322b23cfc386460d89de15546ad82f9146a33244d58b570a96151429f8bc11f1a18324dfc50b196526e62288ade8e2f15e449084e113b6201c02492148603159417187170601236e2fb80bd11b526963038f3d1dcd265e0bd913b00b5264e1798307123d26461338ff2930f143c0a7426183222e44130826d0e3619924c0cef5021d25ae05c890a92b705548ae49578b32167c472495584d2264a4a3cf412379250e0aa883c89831664260493182aa1e92002cd43188635246a580051a81246e18e8a4c920b07fc55748dba04a2a946be418b83fa0a0c0c58b5491ab0c744c24677822e19da3bac2e10ee921962cf859b0fc11b8e2a791bc87f70fec37146c787620fec36348018b322aea3bac3130ad23b8c34c86d119a11c2e0fe8b908dc70ec42b486e28ddb10342b1831308ba3be2372c45d1e25196e7078e1106762aaa2f4c1fd05222e422ecc40121a5174607989ae8b7f114c1c945bb94ae2ac2280c0ff0cf905260ff857702922e1227fc57705222bda26ec5ff06f50b2e21682ca882f00845a242fb9a6e236a10dc5d50fad07ee1348966819707ec11c851103f608e428782fb0196135c0fd823910ca105c428821b153e25ac2018a90843707cc13a821a882f11441c288f712550bee0fd82390a1e07ec06584dd092217a411c851105f6135c2be895710ca105c27f85010b7e2a7a280c1f3043704bc10d870a89ff27744c389ce882f135c1c28f7b082e167c400865b0cc23bcc2d584971f6d105e58889b885f7032c0fd84d70472143c42840cd930a0ee426780cc81a3099c0c880d10a02122c03a90eb24ae43fa065c91b11aa0bec06581fb0472155c22982671829032e0fd80cb05f608e468484ff082e16ec09785d10ac249140f98bb90b02124c13786f10dca275432c83b5143117460978981128628fc07985fd22d516ee50b8955134a03cc36785fd156913fe2ad86f30dde3a8c2dd86f30dde3a8c0fd84ff2346266c8218a0289ff1bcc37886572122252c498909723f617f217dc0cb03f6235411c82fb0322143c24590f50b021bec33884ff0dda1afc9228ccb02a214043ba807521d513fe0fd90f50b021bbc75186f11e4a17446cf8b11234613fa2e8d1a313210bee06581fb0ba2160437886590d2a0bec48286ed14022b8c35f8cd7137d0bee0fd85d10b021bec33882fb1e222c444cb42fb8de61bc479281fb13222c444cb8987128d032e0fd8239070a256c0fd857d0472143c87a85810de21a5432c88d511ee2a5417d8eeb05be176453680cb212e152c9264a9583f608e446a857d0a1e23dc4d68b8908460c9c11b8d1894db08e450086ed0d7e20046664a019402332c5be4a198bfa2eac4e5499193ee47e44a548d591aa246e0fd89118a2208e246ac8d5122234dc6ba491191aa16043788f251a9e2ffa46ac55b0ac22352122c57d09e907ee0fd84d523ce07ec01d851103f600ec24882450a1e08a2122c1fb0b320912401c3850643114449542458076124428789111a3507ee122845303f614242cd8cd4848b07ec284859b16ba07ec284859b0afa44c45e141fb848a246c1908453100629bc2ab8ecf13223a6c4f08dff0b0249143788b5d092607ec54a862d076a2a8a401c3210aae200c48d441788a6335416d8d088643246c20b851103da0c841348967048a1bb42b08a188ddb1bb4571896e943309142c086f11e4a286457191f90dd9286632c8f25234a29b40a88b6e92cf11441c2905f0a7248ca2b3c2870acd0c860c89261091601d4190491b923634dc41e491b8a22091446a91632489235669b88d4882f3f3c42985611fde195437d84170afd0916122857d0e1209b413cc23b03d1091612286f30de23c9450c8bbf0922259c6a78a750a1219ec48d8279130d286612286f30de23c9450c8bbf94de29d4248867b23f245c250cc6f30de23c94377859912ce1a1c248867b23f21b848b849678de61bc42cc8d4f0bf62382065c0cb17ce063c91142fb80ea0bec7b348f7870a033c47b854b14310a161428b9092b70ee49368bbe8dfb256c67642458dfa09a46d285a3246e07b437986f10cb23c944b3924502a209fc0688183048a47e442e49678de61bbc75191a31622259a6d2d05f0a722f9a37ec6f30de2166434386f30de21964792850d105649147f786fd017229bc4194da18476361a5f3d1a917cd1bf641682450dfa) (ReplayFast.packedGroup 6 0x32140148033011a0d1c003906f0bba177c248867301ea01c41be923b1c5d03867ed80e08123024479a80e1820a37340898e27020a37346c680e107de17d2070c0271c52389c08386010d120b240708e2f086236c408282c282e7171c28b41079b1a020c6a9803323850416082846d1c5504160708e2e811f1c44047863e81eb19d4344837d05ce10bc248807108cd025e69e8466804f38ac0138dcd012e11b47174097804e37340418d53023a1512043c5050331009e0138e25012200cc7158087190a012c04680070bba05cc04b81051c4e0b4c31c835f1c62044c6c68117022204547178db11f52388c1d081eb03ba09dc28280f5085e0e22082c033004e38940438c85000e179c333808d004e2b7c71240978106354c04b8624810f068c2fc40278122020c6a98033071a340c0838e271c56021c0828dcd0c5e32145c080270bba044c6c683a70be9081600b820517f201da161c1111b99068e04186471aa5041e1ac8638820317fc25740e18106354c08b811d0a8a3732041c083017902ee87981068107020c048ce2d012238aa050d21f1ef5024623784690bea3732041ce2b078a0f741ea8e25012216bc0418033176a2edc01680070bbe19d494882e505d2389c16182c706be38a4718921f093237f426484cd1e39024671583dd1c4a020c1e280331f2e321401680070bbe19d494882e51c4e0b1c31c8e2881070cbc1a38e2701223212039caa501962a72019c0331c55017605e80bb01420f7a019c0331e9e04046e681131b1a04540998033190a03646a981e91e8900ce039805d1b1a00cc7128c8501c203646608d5280e700cc9478e2480bb04040898dcc8073026c845403380660cb41a38065190900ce681803900ba04046e68603010e01cc0cf83ad006501ce0808dcd03de0ad45da8c85176e04440898db101c2040c6a98cbf0b6d017601c8c851c42340c02e85ed0d161bfc039819f034637f470f813f1ef2065c71484f7062d01760418c848073340c02e80391aa604046e68647820604446d8462582263632302c60b01dd180e1d085f5822e38ba080c101190a17d46c680d71f06354a2fac1190bea36c407f8d528bf33d3c68145f5820216be7c18c848203014c0938c510b5e340c08c81008b5f014c09380e31aa62c3c628454581fe36c229ad2171c51020e7d18082820304046d842439e762d5c1e141bb9ab61c5a0b8c5710b1d049605c80b30fed020605987ae809f04ac3f740118a8a441c00889ab095e3b9c17c925f00c216942d18389010204947b68462802316b40b8801109564402008c5a70b4605c47e88eef019216bc2d2854509660be41798b390b9600440e98ec7212500462d385a31fa217e4027838d0376020431286270c0a0e7404981d72182048c30980110c5505c62d781710a32072a0b8c5ad095616942d18171003e19e20b8c545220e2f044c384ab1faa05c42a28b21048618ac313846d0be9090e664803682e30b0c08a808105a6045c08a808106ee05c402e86470b96180c30285350c5629443138f7304862ae45ad4987895616b41cd4981a3ca192c7818f9d16c22a3c5c54933825e19c431082a3136e296247dc4511fc9236e0598ff1025626023ecce970d5627aa3e1c0b721dd174681980cb0bed165e4a980cb13b114f64198b8f0f490d56643835489a72bdc84a44ad898a3d021d2c4c303410a0e00c8b06830f061c5dc41db83b60a0c639833718e90a0e19d833f1be5076e6f58c7106a237b20c3c18706820ce463941879bd60d4c6384185885e119a044c42d011100f678d850516aa03e428781851e9e017401e8394830b0a0c1328b5502220af428c811d023205bc920818b0b46061491b82df15b202f41178427148e236c06d85e30f8506161328f1b032605ec0b785110316168c91b822f084e291c46d8355130e0ca451d89d482df49045aa828304ca05bc8d685191ce50126024839482df141478d4167951222da061c42b23e2109a03fc01b0042169c2d185a100fe018406181790bf2013c0b380810c4a424c14b819d00de181414c81db030e3cec0cf8123022a18ac7cd83a51e95059e2d285a30036007c0108ed918ae2942061c01b00c2118c2d3885b0036018401080c309aa05e42fc85a50a8a14f42d085a30b4e174478b84ad2126059c29a86031db2191c0b7824309a612e40f68597030a23ea2e8cb1701871f6400d80610b4e1744061837b09ce3ce22e8c5a50b4e24cc52585d1192524ce276815f06f51f6600d8c930b4e168c01d8ccb12661f6435f4ccb81e616944414c9380c2172a319cc0315de054426a9188825b04b431940a9890602a402a4c7d8262463a637c0b708223c64489cf250d2a244a62ed2051649149634a8f250a4a1a1a625c1ed1809310e059812b23c530ce2b784ed22fd244e105852f122503ee0fe821901f53016276851a89af09cc26b870894f709b4385428584ca06440f68a7b04060a125ffc0091a9d2f9e2288ae4961b2c349188351066e31f2484c6710caa19844844bc182ba056c0114bbf846a15cc11f4b1d8b32456458e4027804e015a5dccc3318ed2eae875826281a709ac93d8262815b034c0564b9190f621a413988c4808701240218fe896e7324c64c843118b92a7654e8b7315192e16195837096fb00ec87b4abb95760ccc1a68c70925b100c49640cf97f2)) (q (ReplayFast.packedGroup 6 0x6f2052c0a5042d09062ae82408adb029c2b645cf8a12173a2fac59d12b1086610a8218844300f411045ed81720ecc0799129225e30022f0c1a903563b82269c0b31a6509de13b888117c6134c43691cb0bc22d1486945e182ee1df442385ed0bc2221427684b506063f722f0c77d108e134c436812f04ee22344408c5d10b607f428685091062098444444d384ee22340bb87ad110202cc67285e10d6a211c792818b1f82216a13bc17704ee134c0bb823313cd134e3d6886d025e01c40bb85ed09a613b41fb84b5207a0b7c8348bd910fd17b60a885f50bda279c0bb82330f5a21b40598129041e194c79286b90cd60a7c1368d2f08aa476c1fb84d28beb05dc13b85ed911a054444087ad0166339483c86b48bc318243d6427780e213b483841778bda222c2fa85f908a605dc6828303110e15742c086f10dde3c9480485e110b6009c4418277110105de0bb8403110105de2fa8071111a1bcc37c86b902ee21b22fcc88b162221fa2f6c88b0bda17d6004803b108e032c287888514f233bc18181511ea601f22f6c88b0bda22340388513110e1574588858110fe1bc43778a6f08a60c0c79285f48bdb222c2ad86f30de21bbc79285ed110a2c4443f8a6f08a60c0c2fac85b201217822f6c88b0de61bbc751855b239634dc41882690bda202444445ed92ce468c44145e19f6e47b40a88c068bbf04bc62e45dd80121bca2d7c4ab0a8b0e446c2453589de479a281c1ed223513fe1198954837b06f456844f98a7e3322272cbcf21d1138e5768c78899b155476744c98ae62e1a04ac23f012912666b0858d1aed06f627682f91ab606f2234cdf11bd20cd463b442f83ea2502084c42107aa0fdc217812b08d22a1430480b312fe15dc3188ce7142a042478c80f11f6a26444e9446988420f54217812b07ee16743748ef30e0e187c34386b5016618540848ff108d203c41338ff3243625e2234d21b139110be2d08469085e09ac91b442f88420f54234812b085e247450a80b319ce296428890d71d5110be21083d502560fdc2ce86e9201a3bcc22a84570f0a10ba234ca6f08420f541fb8ca10d0e1c0435a86cb0a2622f4234851115262a8422b8f2e885f10bc4bc446988fe265427c442f9fe20f5621087bb05fb0bf400483d501961ed217ec2fd085e1ed217ec4ef078e405c17e81bc885f032c21083f7085e3dec46a844310ca0e244b080af18721f842848bc28887009c1c4442f87ee161437c86b9085e110c1fb8f7b070a14443fa863723b5110e21783f70b0a1be435c86f10cae16642dc8f7b05b60ddc31b870f04da110c38584691d2e476c3f5446993fa1f1a221c4430fba1fa44e1881288871bbc75186f10cae3a5c3ef8b250fd510be1fb85850de20c5c288842f062e168c1fb85850de248dc1348931169e2cd43df442f8cae1f8c40d859f23f627f441081fb0f950fee24191f087ab0bf453c43a785fa0e9a1d6c4651b450e9e2728b0082e3138c0b8437d9ece0ee460e809d20a10c8611f84fe862f00f406542e7921216aa172c7850472146482742d981721e7a16bc5410a9e251a10bc21701a90496092870d06262012164c0d718a50a3e57187f684c747142574251804e09aa120c5630ad22a5a109c485096505960798980829b238c497827311e1034e2b189be810722f445283131115009e1648451004e0584128824108a2169401382c902c23f940418b5309562d0428d408388aa11442d28027059205847f28555205e094479d8f7d05b2034c27680831dbe0532069cedf0246034a0a6c28f02c9009e013825108a20b240a6821304830034495421388860c82041c23910aa230441f887b0b36142c041414d88a2009c0a688ef0426276c2288555205e08e44778241117a28d460184b305be2154460888b1132166c23f81f307f62292120d11f0427048c815414d88a20b240a6892a84073f7411f414d804e053418389f50b4a15544ed82c9001a3df416c851703fa0a442bb85031755053601389f508a216947f28b53096600347be828f2055052e4158155109d04ee8b188b8804f11440a582e505ae169400683811efa053481782d90592090446781230242045c0f7816504c608e42a1854d040640fc28d851709ce08dc0b380270baa2bc2013c0270276338c17391fd15e104ee6e98dcf1b023744678821302750ba649887b485cf04bc93942e581f22cfa0a6c5b30a763b420a5c2d7070a052c221800c82970b2416b8385032e05340a5800d05b20b942d285c70b8609742d9855085cb0b2416b83850702003416c8455032e052c00c90bf0306169428b81231a0204847bf85b3247a3e5411c85590ae2249489b86eb19661b4c55984fb15590b5e22882c912550b4e0978a2a8593444c13384510b4a16dc133853b1a010b1e1178d6285871eec83887bc84ef157c1818a79125a0ddc77641eb825e40e42c2826d19f61be204ec03f0139077658c8680837b3e7c608915305ae2e1209cc4ed2129022e0458139005617820dacb5f0cd1068e29f917e820f08cc082c573202503d61398aa281c304640909149088d024641f88c110d2059c0de408383e6349489990d3036a226202bc8bd12a600ce71f8e468053254c6e94007806602446428007065a020c6a980291c56023402b85e70cce009c29a40079c56009c71480e11c4a0b1c0418d530122) (ReplayFast.packedGroup 6 0x1b14365866310a213c477e82df09aa3e0c1ba46cb8b263c7c05780d10d363ef414186e7233e052c10786510d8a20ac427850d04ee3e5c8aa8d8b10a20acc2b8858f09aa42140ca88528d370b6c2c980d1080a02d405e8f1f0c1221247e48fc3171e04ac34e884303e234ec3108265055a40d426945cf82c234546a6856b818e052a16dc0d105b6223c05b8f1f10963fbc329869b0c3e02f40f9841102563f8426983cb1a76227407883af08a2045c22342db85b63d4444042db8d96227c78f884b0c8222842b580d101663fbc32886c50c9607cc26c845314de173c42f88a305b6310c44e46cb89da28e2361c3271e7a4102348c0671f2e0f9a2c9c59509e61a442c9827701a2106c6b18f971ed51a4683d859509e62ce413b8f3d14b9164e2c980af0a822bcc040c0b901011a3e05987ce8d17246c1914681857609da33ac11523b1184e03f91be8beb054451a45ed883201c21ddc3bd07762f048cf45d984ce3fcc08e87848b7f0c0c02389a6863f00ec2df9023063e1bc22dfcff50076245c50d91d2863f117422c831f03ee2a0a2cfc12b025e1f022b3c12f0fcd147617087c28a0316ac56286552485135e2008800876726ac20b43a38ae245ea180c50124350b0e0048580853b235418184430b7d017602e83e6852314245be428584d2004491b40b5816a0202068c0d10f7604e43da80cb001234dc3d282850f52169c13392370f5e3a54571428581a21eec09c87b501960024142859f03ea0a4428e8bc31e160b7c1fb80af1a6a49fa148c7ab02721ed428487b90a1e14443db84d70f79034606882850f5604e43da87bd0b320a743d282e90a1a1a3c5b187af0f4e0a443d8429d850a49e43de85990f56154c09c87b5053a14243dc82c30f5e49fc2928f811e4219ac3d387a905c729ec14f429d8b320a143d58255153609b413987a70f52411c5dd80f108a6203c3d740d1850a04e43da927901a21ea42cf81f50c260a143d58ac11a4a3c2c13687af015e34bc75d845504ee17643d840d1850a49e414e80d10b3a1a2a068c2850f5604e43da920f0d0e1bac26a866b168e0a8c0a882e903c203441338ce90f710a7609c86130f690a1609c87b506021eec14287bd0b4215bc17187a504d213fc51f92370f4e1ecc3d7829d0bda14243d485670f710a762ce829c85c70c043dd82850f7a15bc17187a9033e0a1e14382652132144408e8ef685c704e43da81550a1a2592142c59906021eec09c87b5050a1e94174850d0b5619541718c2d0f4d0b8e0c582e2850b166418087bb02721ed41348a3f0f660a143dc850908fa1ba41d187a703161ea42fa87b0874726c41d187a90766169c91b87ae850b0c043dd8a3f0f6609a409c92130f5e49fc1d984590cea1e9c3e682850f5119d60c591290f510c0609c87b50196002418087bd0b321bcc53a8d4f0de214243d285250f7209a40ca87ae860304e43da80cb0a221ee428485a10012232c53987a51ff649fa171c9650f5104e63d881390f7a0c0422e86750ae20b8c3db46758602057c74841398602057c09c430199a61eec180867502a21eec18086910de23c9434046758cea467a348c5830b0a158400487a68d17009c3d94681841e02bc1818d350ceb0bf421543018f762c443d742e389da057c84a858f0f7a14fc1718ee70e260b7c34a8a390f5e0ec486c42c39ea20b0c26183010a221ef2180cf5104ee1ec433a87b50602143c3db831308a616e422e8e5908ce0ee41c28096858719d43da83011ea209dc28787b709b21ec4189857d1d820b0c194845d1d0d19d6276860389062bba180c4531ea2143c55887b1060209dc3db83130b46155c24886750ca2192c36286810a1a1e9487686028d03136423d84910ad2114c2ab915520fe0ba416f8bbb06fa1ea461487b28ceb083c7e082e917761ea231fc95109e1180e3d5813324f2180c3de845d1bde119c0138c5d0f51180e5c186030c27142428887b88c0711ec2b48701241e1a4426a84ba8603114c7a8827721762ac4057863f0c060a6409992790601180e05987ab0f6e1ed4119831309b2180c30990ed0f4a0ba42868c0b185918fe2768a1c86033d4413b840108a62ac414c823501661edc18982911bda2e0c3de815f0b1a144490787b50a121ee2148c56508ba132413b8401053249e482c40fb8522224c44d845d06020fdc07d84250f5e13cc5af908e860311742cc85731e3e190477d858f10de225413b84d51f0e1ebc1898301228219d444b850d03fa098441942918ae61a0478f86411df609dc20682910c7e1a2c63e87b48d17117477282e10d2a1bb435a8cf90f6d1a0607d842509e61a04344c131207a3f22340c7bd0f6a166429291468ceb11ec2b2885d164a1b0c38a429184ee21bc43a877510ed03ee2b98425020e404c43788750f563f2434a91470f5621bc7e4869d0caa3f0c42c80b70ae621f4148851301f6099c5b24673837a3f720eec1dd1241057e0de815f084918fe2f5887c87c721441f1889482bf10842768d05134a057c13b863f060604cc93c8469957611a231fc1bd0c7d191e58182ba8c4b13b4312463f89da1094312cbd9143a479c30acb571fb1180e05987a68bd704bc05c8edb0d3a19c4310865505460a7c52c85eb041d18067df8fee815b0f0405645f98abe24b2278c50d15f90bbe2af8a08842f0bbc20b41bd89e2))) (q (q (ReplayFast.packedGroup 6 0x16043788f251f6e09244da427d9622224212cc56f0b9224140bd8f2c849302e410783631f31077605b8912836f14141ca41b38a1e487a0d8c427058d065e05c8a8b1db625043cd869c831722bc22b88a482df39a425c8e5882932254428898b079d05162b988c6827333245c4410d847e042e05e813304ae09f2064c3d5028901a61568132801b003403486f101920b0c2af874281931b0c39d40698c322de4034406f883a07aa034c069001a01bc0648069001a09dc39d8561181d0326006806b0192032c3a240c980d20034037c5dd0e96003400480690a261074816874680d7332424188d080d31cfc03786f104ca169c30c806b00d248dc34d40bb9662110a043c16f03da146c27086310a2d01be39e86f10cb24372036c41d0b090036006810d0e7d003600680c90e7100365bc861b1de6003439d8ff10e39003600681510e9215cc064810d00da01bc2768c2f223e12d42c78133090e33040cb813924f202cc696406f801a05543a2400d80d601a4085800d0a1e052409480b301750036064816100d601bc034806d031633f467f8cdf010e141408e800c831703240b087490ae601ac037818b036236bc04e811124c61c720d8c0c90baa06c20c5c749019204345c38efb1e8a04cc1fb818b24c61ca20d8c06900da0e3475384f10e4e221405981b28217042c3a481e11809042e034806d036218ec30f8b788193032412c810d00d2042c3b98b790c2e3e7486e87650bb21d7446d872c82170434035806902161dc422b83b50d4e04ac392410b81921d24035806f16f204bc30b861f1e0619bc5d384368193043412c806b00de01a406487970ef204bc08583b50f1d032612c874900d601bc036828116f2187430b86d31e062f4c064879321ca445c3c88747037a19046828fdd03b9032612c806b00de04341408b790c2e3c0c5e9861f0cde06dc097824901921e0405c8f8105c61d72140c24904b20434035806f00d21dcc5e986af0c422ecc3b780c98e92032426f425984b20434035806908720a043af826724561dbc5d980b921710a063a48281087209642a9806b00de2de4097861b0c42187c77986bd0cde3fbc8fc829f015e09b4697845523b60fdc60f8761177610f421d81171b4d0a0621c82bf00d20a0221cc2bf087209643b68267021a1de45bc922b0c361e2434b80b91db61e3a21cc7490ade09642a9810d0872113c5dd87630ebe2de430c80d1080a3c6221cc259021a10e43af876116f202e430d86971db61d8a21cc7490aa604341338bbb08721d5c3ac8b790172186c34b8edb0eb510e67f9843d0f09096612c810d00d610e215fc2bf0493099c265806b00da2de430b86211f3a1af4124876319ca1c8a265c10d00d61d7c21cd0dd0cbe187c2698724857f1d240648be6836f01ac0368f9d036e1dcc3cb82490ec906de7ce8f0300d601bc0368bd308722f2c3b640c99dde03220a4c73102921cba0c5c18b0c363bcc34b80b921cd062e035806917650526034806d16da18d47d6410d821a0524399812b021a05243ca806f05a21e320a4c06b0292062c0db87290e5619f4357866121ba29bc39141b780de01ac0db843708aa3a5c5e980690f1e409415f41b780d61abc31084d28317031c1fb80b917a105263c5872d00d605240db876482931cb40c586090eb90436086814908a23b2a15fc8db0eb505260a48a3f10050a2e28c82be829301bc034806d02921da487287671e8e1d5446d8722829305245ca428191b61cd20a4c06b147e437432f861f09a61c7c2858730821b05243d1859900d601a41408751051616ac5f686210c7a1e1c08684ff09950a2e3a887a30a1614343ce87990c1a3bac3c6850f0efe0b7c18187470dda1e1a140c2810c5a1e1a140c06b00d22ecc30b8f9d21ba009c3b5414980d601a40a4828b0ed6437432e865f0502187c5d9810d0f0e02bc60e84ff0aae113c767875089ff01a40368fad06061e62145c2650f1a01ac034922b0f0e02e47838bb2829315bc035806f09fe067c36186cb029202f4145818b21323b2c347843d08763482145c06d0eaa1f6c119828b1d5a35520a4c5530b4a0ee4227902f0eaa41ac119828b0292489a365c4ff0d8601ac034806d21ba197432f82810c3e3eb4269872f1e8e1c82361c06911b61c7234dcbb30e8113fe2d2806b09fe113c8768ecb0e3e1d340dbc1b709a513fe03580690d36043427f861a8d3702cc05c872889ff1a5c77980c707ee3fbc105852f07961d6427f874e8cb704c461040cf8d9e3a5c0788377019d191606580091a6d173e6ab8d8f01b232222c9cc550ffd00a614b802889e3196c555834718f50b6e52580d1188626ba13ec5f71a61095e09587f283cb05ec7a08b9282e3032c8bc414b9a6a0bdc033414196362c7c2db413f828204fc12b412782560ba2063c2db01a2101434d814b04d2031c91b85470c523cdc7cb40c78d363c7c278869b029609a406882db024e031c373412781a202cc093812b1a75049e2c98f1f0d3603440598c1f109a052c0cf8299024e0ab415b91e31ad235640ec827d202219140f2414b8d36034416d8f1f029613c436580b30b9e05c44e2885104ee1b0c59146cb9e3e0b6c34d814b09e2034406386ca8dcf2d2c91b46cb81663452278d14915e5052e06882db0c123c7c34d82830dce467c057882b109e052c286820f0ca2) (ReplayFast.packedGroup 6 0x8fc09c842d0112376c11280b90acd036e0888ab48063138406d80310a2e04dc1cb83850a320fb209bc5b50a32074a06dc4ef09c2036c2598607026d0566215922c826f036c277803709da18ea06dc4ef006e13b4270808708563cf431e405f9c82390c71e805f191900c606d865f09de067c24884ed010e036c11b83c9233e2e24270817f1a1a00c42d785b516720e6a018ce0d000e04dc0188159192d197e27683c909de021c11b84e1006e19761948a5d04ed0f2627783c881b713bc276842b09de036c2da90bb09de138419484ed010e18f613b823f14b918d6232878281b713bc8cf857709c20ca400885551e1214442d781470396074457d80da8b5f2ce401b9062874b117445241cd8a320732142c06d0de23c947db9142810f155413480110b6e18d48f384ef010e295c142828900c216bc0f48ebf074a09da31dc42b01b518d631a91e684fb09f4457463589da3682310c06d0de23c9400488b1139e2cd47ef91e502a202bc8538a668c3b15dc00481ea8c2f05444508617129e24f47db864b0caa3a8c37d8b25165e18744c6461782a2228430b899f1f6e192c32a8ea30df6410c5978a250c3b30cc45e4617914205446128f250cd6185c1378f108c2f0544612864b1d46185c45e84ed15d645944ee4617984a195437d8b2e8bbb18c402245d58b3a1ba229ac23522790b1e0aa82c687fb14247da42ab89da41c41478c4b04690a3e30682770a2601141d78511065a26948b38b8908460cb411d8e671cae00ec041413d905a05ac4194045808a0ebc33940458a6a011206dc1a104ed011609e84d50aee183438b8329075e2e242d08555052a1e0c23281170242265c11890b10a9a147c15584ab008a06841fe80db051d0aae2a68993096504f62bb813d0556170614a92210f050d561aa827687f30fe43c2413d827a144c0bd4535875e183421144dd90ba0d8c44b43fd8342222a164c593141a061c1a983390592311a1ddc5750ade22f42bb82372196001c2e1818b831605ba1d7c303075d0cfe19f8276875f0eec5a1806b075e0f26276842a875f15541dd8c1d07722bbc25a853f008b01141d743bb8a221ac477643af8b4227ba0ddc901120e23d44f28902831b0ff42d38555090215e40fe8551075e06ec0c68a4c875f356c38b83bb07fa169c2aa84810af207f42a883af1ab601b43788695001215f4883818d2512138449085d908460b7c23384dd07923a3c3828534831b056c0c645359612298a26ec4670b4e023c26e88b108ae45646be44dd88ba01b43778ea320e90eee6ad857d1712356c1fb83fd0b4e1554240857903fa15441dd871687fb2e7c0dd89db02b6120488384dd1ab601b43788f251f6e0ff42aa85790d2a00242be8209041e14bc0f892890a2613844908ccd0846119c16f8e8f0792465226ecd5b0e2e01b43788f250902300c0a885550af2056c52684dd0b5a41542a844dd8902300c0ad81511ab601b43788f250012293429a84e109b914d624085550af20bd42a8854f03e2406c1f2451f8bfe019c25944ff80da1bc4004868714ea364a036c00900d913e643488630c8a20b2047c55518310036006808e833700340cd44f1801a3d82265c00d0b8110f60068f8e887700347a44439801a3d2a21bc5d30f7510362aa8ad6841b02e47df820c879f2a5c47f8a7e87331aac8fd42c78a1a2d1a000c5b9028a00043d98409113900062dc8145065a144c0008a33058e0ca42488161079e0e6470b43cf800212442dc83cf02c228cc0a2832d0a260b1c194858d073238220a5cf9702950f3e0008a330b72051416384d90a2612440b0832d0652386c1ccc31311390b1e28988aa8003000406f828d1eed000628880010b72037c2898145065a16842a982c71e7a2bec28d806705c6263c2c681da858f0b1c22988d50cf10b1e00085130ade16842488553058e0f5c8a842c78b720ab406f8513028a224417e85b9028a0b8420682c685fb136445542c79a0e0b1c171c12f10e50b1e6ea858d1bc900062dc82ad01be051416382e305fa0004170889085fb0b8c04c868c85c72dac5d742c78b720ab406f8513028a0cb42d084911e7a0fac91b8a6d017e019c3fe42ad82360474697419d8b1a293a0a3c147227606720bbc4150a3905164588511116205dc1568071028a13cc4574145916205dc1568071115e15bc5c381451482227444887b31f8621820a2c56f170e0b8c0a28509141e20746378a64828b15bc5c382e30a26166c1638a1114061fac4fb87d108fe3f247e18693133625b40a2894a858f04bc90742ad8b420ab416391cb149627a4276851114923fb417e87fb0262483c28588f9246e2f64181839885fb15bc5178c6f01a10b1e27c82c7037a285417e80d086c7142c4ba42fd89de144c63788b514d50b8e5098a6918de207a163c4ef0a260b1c8b288ae858f13bc863817b09c90ab613b85350c1905de156857d02ed0ab6156806b00e20b1c06586310c8a20da163c2bf0b422c44532923705ee3134537851304d2175454089cd0fae147c17e42ad858e0ab403882bf05c63dec1b183cf13990d8e7bd82bf06c60f3c4cd43639ef60afc1b183cf8a2210741c48c39015e26121b1c0cb0aee270420181ea85c721840fa82bf112202e489f42c78afa144419082388587032c45442bf8a2200ea156c06b04ed0a065888a688493)) (q (ReplayFast.packedGroup 6 0x409431886f108aa1a1c5888f5f026a0f5408540718186144c01d80710b72018c19681450196249c0928f7b06ee17e444f4125819615f40b885d10afe1bc4792912a8217018c2d09237189a0bdc10d40719a3a01c4341851513f501c60618d1d0a2210747c5803b04ca16e4031832d028a16742d0811d204a48dc0928abc80c7042c2be815b003601c446a80630595056e038810b0a2615f4192815b00ce10ac510415b80e2042c28983250afa10ac2f1413980ca0aea085c5130489039e2d0895d0711030e23285110186114476785331b45030e228810b004e409406580c307d200ec8618447083a039c092c03b0cf617bc09a410b8a26409401380cb018603c420e8927007615fc3788659021619ec9228ae30d7e07cc0b68135015e032444281250a16069c12589d6824b2324491410b807610741f48abc81cf0ee420740e18a16225a061c0c30afa109c06180e102a215542be85a108a23b3c784822f205e2da401d8b290cda00ec9408a1b1f9d038607383070b42155478484511d9e03842a08045021601dc15485c9088242aa085c5a10aaa3c24070854102160a340ad410b854e042a070c0e7018615f417c842d060e02f4228822f0b4215547848fdb027215d42bb80e102ba0ac415a806102ea06c40928e5682bb15f42aa80c30b423c24228822f01ce0be421681390b8a15dc183902f017a3b3c0ad82b300ee05740d29281036105764dc819882b715f49054139818615f407382f9085a15542d08f09017a08bc08582a902362d441c68cea821711942e440e7818615f411784b30a7e109c14685c90242039c2ee8ff681cf12cc2408487017a15f48e6817d1b2e1a3c0d840c3889e13341d740ab8b4a1554055400b90aa030c462800b115e039c1d78511001d039e44c83ff0bee1802005c8550186231400588990bd62292005c3af0022003c8e7800a81870e9473e40ab84a23c2202bc1bd0156189402b40ab80ae02a621280c6813f0344164827680af13b402b857302be163a02bc4ed00ae068c773405789da0be41818534801f000c0438239001e0544054400f810e000c11b82390112004486389db095e22f40be854b0a7e121400380570b920cac08d800f0315015e14b832b00ad022604480ab0aaa417c23340898a26004400190c702f602ac7828089010e119406d8fed0472030c073809f09520e5204fc011218e05ec2d080870aaa3b9c56c83bb0aa22934035809e81cf00440e2851a8187431c25a83911fd102ae00880ab13b6145c28d81c708ca0faa055c0112369027e15580aa811300442a684af236a0224289801102e6431c2a6817b0006098c257808702423e7c085809f123e3cb48e78202813f153411c8235040e0aac3dd809f0186039a085c011218e144c0bd808709ca45948748239046e027c08b84368113119c2a488fa8053095c014400380ba00440438139095e3b9c0ad80030112201c2b885790472054442a887b1e1e2312055c23708462e2482e88bc80070044863817b0022431c0bc8011095e3b9c2d390c7010e15540fe8579031a062417a852b0156000c7b6916d0215056e09c8cc882b30c2413b41398902022628b805d80ba153429f8089015b0a4c2e4408984ce340202ec031010e176411c829300223b9c25780870a2601742e48ad907750176133801104c612bc08e83b321e100c62aa88e68023022402e8031095600440df81b680230174008855515f214642db838f039d022601884ab0b6a07241cd405d80ba00c425584e1011202b40f2806d0de23c940a8905501b715dc2e040ad89da021c018805d0956056c0ae84ef01b626b492d8c9b123e02b411f80bd036102b605780ac81b702242708f9309da00c40a8805d00da036c3778ea309de135409c82852346092209cc15b026f29340ac40db80ba022403686f11e4a0044018815109de13b40438267004e17640fe841d0bfe036c09b840d084504de2338137041e02bc11f82250c6d04de11f8e648113017400884ef09da021c0448267004e17640fe840d1712108c2338aa501b6095c6fc4089810e13b401884e1117a017425584a702b605740a884ef09aa155409b89af13be268c23f812f03a6278c2bb88a501120c4c09c81f12512274c90d845715921aca09cc9af0d4a04e44e941d39402272209bc4e109da22f402e8087006212ac253815b02ba054427784d503ea3edc3258f03026e27c451381d31402282a0e9c555114a1c0c8fd8139142907362b18d6e827326b492d891f079e15dc944413789da00c40a88fb71e4a19ac32986b903ea017425584a702b605742778555025e46e42eb826d026e26b448f928924b602242bb83ce826f022423984550f062a92044c3f717622e2202ec4ed010e00c40a8808900ba08e4054c25710aa07cc43d91c910d10176044805d010e138430b803080bb13bc018815d011202a4276815109aa15742c086f10ff212ac922813708a610ac02e41379e4a3edc5718934815300c42558eeb011213b40a884ef115e04dc05481f3085d04de04384e109da00c411b825709563bac04484a709de114c099851f05b647544cc40a987fe083444c408984ce13b404380110aaa122c11c8ad7021900c601880a9011228b409b85d90cbe073209bc4e1006202a428b4089860602f4018830705e643ac59c8303094a13b404384ef01b6) (ReplayFast.packedGroup 6 0x32c23b806c80b3016405a88af008e22c40048d79028203fc05a88af008e22c42cc805900da1bc422e8687010e14245404141801a05cc07f826900b202d4457806d0de23c9402388b102e22d9c0a08c1508a61c120b9c17100b22d5407880b5115e01b43788619008e22c422e84d3102505c602c80b5115e00240238d79116103fe02c80b5115e011c00480ff083a0c7c7af80d081ff016401e8171106e016405a88af00da1be435c86f10cb2011c458800917fe273454084ff03ea3f7c8c48403206e03fc0d3824a82e3016401e80b50906183413e82770606114c05a88af083201640c6806d0dde1a7c3788f25008e22c4319862120121b944e0414188ba47944e040e183ba1ad205ac0b5018e038402c40b580b208cc0638a9122da29540688467116202cc8cd82771aca0f6c1ee8f971562393c64c83351cb1016602c82c30169016602c80b5816a22ba02cc0471162021c0a0803b0de601643784141808e22c405a848304fa29bc181863314f2211449c410f96020e2c8d640b5913a02d44588001021e015c40e410f91620004304805712f902d605a80cd8166034205ac0d1018e0fdc051c45d0aca1664095860919ca3b5435a826d0c323c94699810f04163f0407881af03e224e482288cc8127054424d89330b55016641b81f7115901362be804b80961444190404b806a032c42740358422032c01a8a0504723ca44378403165e423437886ef0df202bc32b86b90602283c066899d0dc2144450f4035806a084448840358422032c01a804d096e01643788f25009501662b082290b01013601a821104720134287821101960afc553404d842208e428882110ac2032c2c086f11e4a00d4025cff1104900d613a870909aa09d42b081b4801b00342d88178805b0d0c13b400d806a048c05a802d0146154c2d982bd0be22b3c11f804b17ee2f6c5f88b7b073a0032016c03500b2119402c8093005a14dc299804d091200d40a0838502e5050601a80a3009a1154299853b0b66154c08b82bd024208c411b817080b300d42338377006a028c28d84d500b2155429d85b30aa6155c03785110b8e0e2412e84171d8e072c45b88c102ce29c202cc11d006901360168093065a00d422a80a30b66146c26a84e9095a3eac0e5804d15862ea45cd8ba51c062e5c025839f03aa132a026c5550aa6155c0b3806f009900b6016809300b20d7c5708add016a11bc55f40b5822e00d202cc0a30a3501366bc813a805b024c051851b06b60d7c2748be5065a15542a9855715d2487c20b802d00b2179c333822f01260cb46139217184500d605180b517ca012c02681410b62155429985530a722cec5f48c2718622d2408f83a1023230242e4844703b22a9401a8a9c816b05042a98557084e2b82049c1410146146c2a98557098602d413b85530aae10a457f404d8282028c28d84d5009a154c0ba404d8146146c2aa817d082e2ba40b0819f095a01346158ae717d6306c5e381d706760e7c0f3404d809a0fbc0518c1317be2ef404983a103ae10ea0bec14102fa0314051851b09aa16c42aa8553031213d4196818b033222f42b4847b033a144446089770d9a32ec25d831507de30ac5f58bad03ae05540f3419d8aa603140c488bd0146146c2aa84f50b6216cc462819d18622eb41b2816707262a7c0e5419d8b3215a42ab855311320ec4051851b09aa0fbc22f8b71115e07d401388688333028c28d84d5018a06240c5855700de3e4c2bf86f70da2066444a889b08f62f5c1f784ba8333028c28d84d50aae01bc06281891f2615fc37886951f9203420c5c5550aa6155c45b889311662a1c037857f11721bc437b8bd70da20fbc25d80d10a5a351a0c4c0a30a3613542aa85530aae143c28984e9098a09dc0c488b715c6224a0c4c5530aae062444c86c711810626299853b0aae032c118826d1d4a226c17788c282fb154c0a080a30a3613540bac557114a2b8c447409381462f940498aca8283154c2ab822e806b191421d402d805a2b5401a8ac2816b10a4570402d805a00ac5d140a3816a050405140b582ea155c05e85b101a202d455b81799e9e4a3c1cd417581a2155c05e8553084e08bc5c680e3164d0506299853b056e0abc089822b028105c62aa853b0b66154c5f88bfd1a02165a0a0c5b10aaa16cc2a98557017a17440a0415f8a1a256a009c0b9002504de928813682bb122c007412592122fca070c107084901be07080470a2200ec053806f10dd0386070841d00122b8a085c0470471029e053857701c3011c48840c388f611fc55440a7814e15bc44c88a50bee281a053c56f0aee2152031c19d0611011e03180870a221074061815d2496018c01d810b008e049488a84b305be011428980a70afe2f0c3788695199e03840dd412580c6030c288810b008e0574240803b08f2183458884dd0375011e22990a70606011a085c06316ae042c7ec89a682170574031810b0aaa030c0af8125094e0a3a0afc5dd00c50576288810b13f642620adc59d0d0d050e2b0855d221e257c2098ae2826b3f2c036412596ae16840a18243201d042e288854300c6042c132828f0daa3404172410b8ab200ec20e857f0de2195c03183af0aee15d429f80c324961f246648b110376223c2858a6923f626ea038cadb08e5018e28885130076030c2dc8063065a05142ce807100da)))) (q (q (q (ReplayFast.packedGroup 6 0x3458a403f801a16da014c00d0aa100167a8806b000a0284065803f0052011c04e80350fa900a600280a101960304014917900020bdc22980730b06022c37840a18f7600a40008f7b06ee229409582d0813b032c01a80c1127625cc2018ff8813700348ef403f805200fc233800501362a94537823d04ae04cc6ee409b801a114c01f8029000a032c817823907f600d454e8973129a04bc854408b8cae0e4c1bb843317de14bc8f9881480e32cbc78080ce807f235428880fa805300fc289803f00e20bdc60e8005189a13a401386771e8a479c014403f807e01c617b837c807f3134038800505ee3074277800d007e169404e90c30116170c178408b801a16942bd82f0805308e411e802880e30ee417b8c1d08a631347a78371243e02742254005801a0bdc2298005189a23540808f4f00e232c4050837109aa0f5421083f700ea0e4c008808b1d3a0ae41768163015e026c07e823f0266118c6548d910aee043c05d9186821f119c6cc8aa5153a429493340fd801a18b48178ec704fd022e0028c4d1e9e0bdc229807119620f54210807507260cb400e8283219230742a38ffb11aa3d3c229823f02660b5c3718fab071213dc06481c70256022a064c00d182901c603882f708a60e4c46a850f071101c60068005189a01d422985a507723b241758a9900463fec11f80bb043d001617b800502da3072002c00516d63dea002c2f708a631341c98f4f000a06cc1b84005801a04f422982f702da0f941de83e707ee31347a7810f02ba032401e8393070604042d18001065a13541af8143096e0e9c28a84c514a605842339081054a42c407e811300e2049c63f80e30009050e006845305ee05b41f3835f09aa04f41f283bd07ee31347a7810f02ba032401e8001065a0fec2888519182a058407e846700ee00640bd86e3056604ac038c14302ce04ec22c8070821f0bdc229839307063aec79b8421021d057609e82f708a631347a7815d02da0f94064823f0dc6088c61a410f821e0b3a0b6cf451899057622985a30281050e6de8dc51b8e372c6328dc31b3a36fc0ea82c5011a2ae20a0c00d13d9022e6e78dc118d6022c6e8413d85ee114c2828392821f2ba41ba41018a9e247c01f90b681770ee405d40fb88863dea077c0190036123a076c9f904ed01f6077857d04ee03ec03e800f007601bc20c8ae314fa225c50d883281571144000407d84ee03bc07d841900de15f424180ab010e00440ae8ee70a1e08dc14b807d1e7a391c0768e5a815703bc05584e10202015407d815104ee106426a81430afe1bc4792813d1622043a09ec0ef01f60404775800104ee106405584e109aa050c5ae857e821f01bc09e410184ee03bc07d84190156138426a81430afe1bbc75186f10d2a0b7c0878100827b30944b7410f81de02ac2708f3d09560b7c26a857d01f609dc20c8027070a42ac68b8519006e2c342f28bfb027a06ac5e1410180de00048d191b08157143c00680ef1602120c2d180fb04ee106479e80ab0a3604040878646815701bc87a8b9d02a22c0416f80ab0b06000437886ef0d2a3a8c03790b523460fca07dc0ef01f6114c2df40fb81de15f400780110c0503be06580ef0472144407d4015801a005456940fb81de00d44b9803511b22622077c27701f6032c4d4804702821bc4792903314ee03ba0adc15b00010516006902e81f7032c0a28001223a011c06581410dde3a8c8d180fa828b032c023911d02821bc479281451f824234013893a828b0ee422780af05fe0f820a0cbc91d3d03ee4c4816d104903be7f7896880fb13545ce815104ee144403e84db10f6231412b91d110d101f626a8b9d02a222f4004807d10a102ee091811b088d028e5278276812b106c13b409385c209da02cc00d1775000606880b300b20b8c00088b10b32025405d8141014609dc20d809305fa143c45685090b563d54307835301dd024e04a805905c602ec00088b101663c840a080a304ee218420d8599058e20dc133814502a2024c49989190d3a22b41e880fa828b06e428e88ad01f7065444840a3812a028c0008573170e03ea0a0c0571151000604a8057000222a2051c0bb012a015c05185b9000215bc0a2881d12fa106c8ba8ff0814722c40a087d312e202cc20280a28283016417188b101760a8431b8cf281f7015c07d889c81770164439409580b221cc4578141012a02ec0b88059009a22c4161806d0df619c437c86b9025e3c44136870b181a2a04322890e82e30b0c03686f90d7204bc4e084030a2240dc45840bb812a1444458827d07f609dc20c8b330df21ae40979037113902560a08171012a000c05d829d0502016411c806d0de22c440fb8eed1205025602c823900da1bc44e88b1103ee26d446f830300220254773417180b208e403686f1028205c492589d10bf627320b8c059009a3fd402c823900da1bc434388b1007605c4284812f083a2d9c038417180b208e403686f90d7204bc6068a80828307d40a081511f6e194c79286b90cd605c409790d50bae22c40a2826d04de25fc3c18455103211ca0b8cfb71e4a19ac32a86fb0c963a8c02c806d047214444588b35237211ac8394141915e050407f89db19de01bc5118d7111610506161806d1ae2050420c8144828301b437d86710df21ae46b891db1e22336445840ff99de467c91a90a6816b) (ReplayFast.packedGroup 6 0xdfc7bb8517022e029c6d141fb89d2479a0fbc00500dd07ae26b827683cf09cc5a680d082db04bc0b641e58e26193a004c009116d030e00480c2821b0024086400b8012002a0cbc009032d076600491aa83ab002421b41d38012095a084c00902110536004814c839300244b540838012020a048c0090121071e00482d2838b002445e41678012059a0e0c009172106fe00485ba837b002451b4079801201e20ddc009094506de0048aa4836b002449241b3801249a20d8c0090bed06be00489fe835b002489b41ab80121dda0d3c0090f4106960048a60834700244bc419d801227220ccc0091345063600488c4831700244854189801223c20bec009125d05760048a2a828f00244f1413980122a5a09bc00914fd04d600488e2821700244de40ff8012234a066c00910d1032e0048914816b0024452409b801220fa03ec00910f501c6004885480df002444c406d89b209da026c57707f1012e00488c0808f0bcc109403b8772000201ac005026d00c614a86348013011c01a8009009600d4004803b0062118446188410a1607dc7e686f10ac201b442b404b808a042a004c511009600c413b8419008e120c03e806f001201b460186f702a2063445386d1165622fc7c9852d2241012e49f8046806b011c04d893f013600d447b800100e200c445385e900f900c60238035009a00c4023804d006a000c00084591af22f5c26a84190095026e01a8003008d0136023804d0de61bbc7518035004e468c000404d8012026a025c483200e09da023c035009a15f405a88b9008e012a05ac0cb1792013405a88750df21ae401a80cb009a009c000865b0f69032e0269178816b00d40268a6f12921be435c86f10cae1a5401a804d004e29bc00086fd112500d602680b5079a013405a886303ea00d445c855b23e61ed201ac0b5009a011c43a8035109e00142f6861c816b107406580b500fa01b43788f25019a03fc43580470c3a216207fc0cb016a01f403686f11e4a03fc0a8820f015e0c0c60e8b5d000103fe05a80cb148503367db815101fd02d620e80b500de156c0408ff880df01bc47e40cb883a001403780b5019600246778151166a1b72065c5850de23c942fa8fb6816b2c4442e409b8c1a01f2039cc1d00010136065806d0de21bbc34a8ea302ba09dc039804d00de009c0008d132346226a026c073224a0132039c09b00e604e4065806d0de23c944e38fc10166205a04dc0cb00da102c3784073819601b4378869502ba09dc77280b508a2169409c8f250df600240268491013604d453a829100e603340578fc11da501ce4dd890900e621ba066c139013604d4148815d04ee101c05a80cb00da1bc47928009009a307416f9249019a3f04068862d028e268204dc0cb00da1bc434a815d04ee3b9420380b502721b0400485a91bfe33744948577015e026a09ac15d04ee101c05a8139019601b4378800902fa1a1c284813513c226842bb81ea82fb032c03686f107fa032c0ae8277080e02d409c813510f2187409c88c2826b11442d28073009902d609c815d04ee032c03686f11e4a1bbc000924b026a3edc0be80b50926419a0bec135019601b43788f251f8202cc09c83fd102d04d609c924b10ce142409a80ca8273062c0be857d031608fc0ae849111aa06240ca82770a3204e20cac50f064d062e0ae804d092215f40f68189a53a146a0aec00500de032c03686ef1d4601340ae817d062e07ec00091a3190105f603780cb009a05f45229159154609b4139870b0fb505f605e857d047e06c20aec00500de01340ae8af523cd0576002857d00de032c004823f191604cc05e84910a12258c7e78d30809b19140ae804d019601b43788f2502fa250c7db907911c229bc326417d809a032c03686f11e4a0c5c41680cd1f81057602680cb00da1bc43608009008e1244842813b0c8a0134065806d0de214243778ea30dae057413281fd1e66088441d415d819601b437885091f6a20b20adc445000103d68618000816b157c614409b877230744c284cf05be247c0ae849c809b032c03686f11e4a056c7db80f5000a09dc026826b08a6026c41780cb00da106437d86710df21ae43228909025e3c448ed8753054602d413883a1075610ea0adc0f5009a09ac61e80cb00da191402688d7025e1be435c88e5181a237207ac0cb0c8a0134037895701ea032c03685250de10136248804d004e056c0be8001000a107c065806d03161f2c0c487c6831701b437880b320f2051c438818911e5051e03686fb0ce21bc430c8009028d06263778ea3203d056e01380cb00da1bc4286815a82fb032c03686f10012009c5a78001019601b437d86710de21a547928619001246349408fd70f8a21bc1078147891a04a40a382a281eb21bc004806f121a03d417d417984ee0c9c5104175865a16348b283290b1a015c2d0851b0562019401f83d919c105ce50b827682db05b47548ee082e33e248fd416d835a296430d861f1de619bc10785e10545057623c81c0828f0a6c7c84143897e131c01440ef83420dbc13b40178032005c00d80ef040e0f0c01440e782aa18fa006c00d01cd04f60068cda821f00340a34101801a0f5a07ec00d0ef5016e006805a81f700344cb40cf801a1cda060c00d043902ee006919881430034324409d801a464a045c00d160501ce0068ecc80d7)) (q (ReplayFast.packedGroup 6 0x5e6188827682ef0cbc13b4175867209da0b1c3ab04ed05361d4827682930cdc13b413f866a09da09ec33b04ed049e1a3827682370d4c13b410f868209da086c34b04ed04261a7827682030cf413b40fb868a09da07cc33304ed037e1a6827681b7105413b40c9866209da061c34904ed02b61a88276814f102413b4091862609da047c40104ed00062248000811b112c0004089889a000203bc385000101d607c800080e30e1c000406387020002026c3bf000101161e080008087113c00040318b4a000200cc019008500be05e8b1c802f0da454a4011886a1abc35686610e32148a006c003026a05f40a6818912121c6c33280ca801704bc0c4400380060044149800a8007000c00684d5005e14442e48d2f002e029a017c031005e004400680450ade16347ad4045805e004411b40318a22000c00684d50062029c2b78017875e005a018c11d0022002c00685a12056251408b804d008a00c4277808f0a3e0752022c00d0006144c022404d801a000c28983af00620116279832902023ae2018c003001a135400b402f8022002c28880031f1609942d09237014e04f2008c5110006011400684d5002213cc00bc04b002e0022008c00300220034289804509ea163414a82588023144c1948003008a003413b84f5018e04cc03281610022076a013c0bd02661fb48198d3a8023049c58640038a22000c2bb856f0092002a001c00d002200bc00582670b4248dc01380590a26146400181cb07da060c1c88075071e046c16e81f1065213cc03b402f8062018c006801100e200242848513038a166c26a802f05be48fa017c00d0022013426a80710012018c0dc81510a32144c2d084f5000a043c0179295039501c603180d1001a13cc13b8513002218c4194841b0266166c93c805d00e20c4c438889f0a1228c2038c41b1166166c2848a3110ed018e318800d0a26012c2798277065204cc3f880630096106c45d805d0626228a031c04b104e205c189840100bb375c2c68dec801f11a413b400d8a36144402e800b001a01140448070801b1444031800100ba002c2bb80ad001a0234835858f07ee003c44980d11fc231bc0fa899c801f1674007883d01a221e42868a30801f14242ce80d1012207d40078fe1106502465188858811b003428880908057059c064400d83c2144402e800b0c62030c02e800b0aee02b428880630b42043c0068f4f1f3e0fac0e8400d80ba002c2bb829500c602b42d0851301f6036c0ff82ad128a163c212832d0a22043c31880df0b720434006851100ba144c0e18163082e010c5c2400d842249e40688081001a34b469585931a52023401586de815b1444056805d001615dc318867503c2144c06184c904ee0ca40329279030d030e004804b0a1201f427e80cc815b02b4048c05d00c6000427c80f3012102b602e800b20d607ba043c3dd013d01e629e883480e30a543c1406380ba00c4005405d80c60164149805d089e1194043405d80c61764149851100ba099c8f3851300f2029c08d80ad046a07c408e859104be012c0c1807080f3436c031c511027e029c2b783af036a018c03c8109085501e609f80a70a22170c8ff406380c6144c03c40638a36030c09f85c500c6144405383af0ade06d4004804b0a86144c596825b0042060c27d86d90d76052416f8167037505261b6817880c704fc2a185110a260d7403185b517ea2cb209fc51b050e07ba09ec11d2131046e68080ac818709940f740a988860e5a03cc37306a901de0258071800216740e28009018615b403c90fb09f5018e2a083df014d005e0b381b8801b319c6278c6918b6078c636400b801a002c2b780710b42144c02b80a90a22005c27982770652018403185a100ed0036005856f001a1642080c27700ae16342e680bb149d02a600580df00161444289856f170e0ca413b80570b4200342c88eb91b6e173406885d30202422c0958998801b08d4005856f0a26031c0068b8704ee02a40ba85908153002c14680a88177058413b8cc31672174c17484e28153031c2c6856f23b20a2a03bc0bb06150036005800d09e602a2006c00b018e15bc2c8851100e2003408d8cc70a2605fc2d0851b23ce19d40458945084a04f41c8807700362e1209ec39505be2c6405e80d1029223b4506411b9e9e18bc1ca410d8a2213cc2b780570a261684080908b01322e12038c00b0ade0eb4038826b027901c60058071001611442d090ed0fca08d42128eb880e313cc8f3916480c7018c0d0400f82aa3edc32886d32111002e005806f032e02d2005c513001e010411b81d3038a114c0028b6f04ee01c405a8313019a01f40058dd704de053c27a81151c8d003e288804b0a26071423f80cd06c6026a005c511001e0a3c277800b00f9021e05385c88093449404340038006433c20b813f0886008c03a8048810f0434020c07f008209dc043800904d203442168b8900ca18a401f81b1017a01bc0bb82e102a215146b6407f8c5a010403f863108ce06dc134923700ca18aa03fc62d0002010413481ed04f2048c229803f023601fc7b48b3d006e1bd2020c1fb009601040c8850f04d207b40e78f7703d2044408b811301a20c6411d8505216211340008c430199073e1608289047503264b280cc808307ec0258269019207b404381cf039601041c790cf06f107ee00281fb09ee) (ReplayFast.packedGroup 6 0x1403e80090a1a1ba477989fd0d42055416385010412030c83b401181961434163812f21a6042423a400d800601240068011007a04e4139819c807b00ac00180490022004c00581a1000a01f41da803d028e071c0478170807b15940478fbb032d0046009800300160684002807d005621c40ae870303320ed42b2839907e1003601580030092002c006887102ba25ec0cc400d80060124009800b0342001401e800d0022067201ec02b028e071c079916a801b159409781728017002c009800d224a114c0da80771255002e015801300060034892803b000a114c004800b027205f403f81c7011e456c5ba81ad0d6e481c020400b80260034892803b000a114c0048599001600f48ad80ca807b023c260400b8012004c229803b00560034892859922b6002a006c0030366004c01d802b08a6002401e815d028e071c006825522d614240788213009500360018013007a04e4002808f0056071c0a381a702ba00340cf81b3001209c4037804b0a12403427e8f5508b6058c21d406f8006011c009403d8056000c0d98013000a114c03e8009007a07640cc819d025e023c0cb8b590aca403435a86b70d7a142479286850d4619c4025924f07ea0fc483b82a30a1e40241058209029e0b7c059807b032100f601580030366004c0028009007a09cc13d81ab10e201bc023804a80df15940fa847d0a1207ac4b28fb31d5e058c0a6815302ae02c41db84f0807b00ac00181b30012004c037856510e2011c01e825480df004c03780f123ea198438d85ab0c9e142422a80410095003600181b30026114c0048013007600ac8ad800c8137175435189ea80ff000c0be8155001101f6001807d002600142cc81ad0a1e06fa03ec07f00fa004c0028009058e032c04881c50a1e06d40b38b4680ff01f40098005020205d400480030136063405a850d100101f6001802b009201fc0e08003031a135405a85650056146c0f0866900f901fe0248013000a0144073807f033a02440bc80cd038901fe00180e701fe01240d98009021603dc484807f0b55042e0158013000a0714048812510e103fe001818c81ef00ac03e40e78056000c02481c0819b000c0248147033a067c00480cd00fe448a066c003002600ac0cc81b300120334020804500960ddc28481b921ca3ac45608153025903360018147033a159400484550bb601fe28480e680df004c01d845301ea023422a80770bb600f6284804a8057000c01e801300fe01bc6828a6f00121434015406f802601fc01e817d019601bc80b89db0e2e05448a38d1f01fd01be009807f007a29bc09a806f0a1e06d2037c01300fe059c4b2404788a600ec03b8097008301dc022403d808200f430a8046807b00f400983c71479011e009803d008e429a026c091245d011e009803d008e12ac277842b1a69011e01e8a1d0025011601d815a807b004c1e2803d03ee053a01ec03d002601fc106403d807a004c03f8005038a002423d8167093e1b2432a816109ea07141948e1b012230940d1403d802601fc0b08167038a002423d8047007a011427a814f01ee386c0688091019602cc28688e8808f004c03f81b502ce07140018241001201140a78083126d0116002801380de02d41d88003031a1664009822f03622f32011c1f90335004607980108027000c01180130419008e02480cd0082004c0048509009616a428781c5008a04e40118136808b01140f38870808b004c00485a900de008e0fa83b10a624792009c0230026000c02680470006004c011804d008a356c51a81c502a22b3410181af039a07a2026c19d034a04e48308870808b000c0228047821604dc2ef886e808b000c05c8edb15161a540a381990d6a065a011c0130046012c2858041026a032c0c581c91515004e00180230096142c00980410316032c0be81c917a9004e00180230096142c024818b019605f40058012804724fc2118b89000601140b28047032a008c0b5850f171207140de8091009a02e401e86010345008e24180770a0e064c05585a3007e094c1038307004505ae0d081851d0505960378045127e2e242418183033a05940b5807705be46dc259418383622a2c066404d8b52032c43880b902d9011602480cd00de01140b280aa808b120c88391e502ca192c03b8f9d0a0e060c0c78b8b01e2008e026808d008a008a114c0f108aa03d206ccc791b1203646a2422582c2093c1748e0a844704f45ee8d5e817702ec08c8ce284430cfc6f5421f936631cc0a48c70843b070c5b9813d1cb236cc2188e528437086c647813d1c91086e0bb81271921084e03b808c841b0024286809a840f02ac03b8392840702e409b41fb989235ec0878d728207342c6da81031ac107be6578431196907960568c908023116400882470a4207920f4c0b90215039e287804a80e302dc07340479e76011a026c04d00e202320e1c1c31cb9078e1958ad9003e006c25841d383a6359a0edcc45027e357a0eac1770652357a0e9c1d31aba3cf46af81751ac1074e07d8d6083a3382463c813d1c15073e65e8c5918c5072e0e58deb1bee043c63941cb839604f40ba8c76839731c408d8df081af365406b8dd8838739842188db4837730dc0878cf482b7010c0ad41b78076010c1f041a188b2115c09c419788ba023c8ed4001815601dc000419186ae09da0c3c30f04ed))) (q (q (ReplayFast.packedGroup 6 0x22059c573001102c62b88008814f108400440a5803221d2050c01910dd027e00c8878813b13ac004409b803221da047c58d001101e6004808500f215cc5c380bc8117198c00440858006021400c8133160a34e2042c0190012023c045808500a600941d88bbf1df60fdc1e586950d6a11c2024c4970091023e045808500a600640048871111e03445df8efb07ee03845e2408b80123aec042c009010a35ec24c808b011e35cc19f8b391891023e0458f3d001202142738d7a8117002402980851af612642c68d6b021a03246248d73006e19047538394810b021426a8d7303f6040407c8d770c5e35aa042cfdb1ad6037c0328c488107006411a407f803221c203cc019046a014a03bc009040200742b9817b045a047c8c540718006015a029c0d1003201c40298077192a03a40718b771cbe358401c80a3024218e408c81c301ea02641914053801201dc64a810500a501de0398dd900ee397c0728f831ac101de004806500e6108403b80d7017a358203bcf4f1f0604640814073803204ca029c01900a601c60998dd880a7014c0718b771f7a3582034c8eb0011015e00480571172034400c800910fa01a444d80b700e202ac5828133017a44d42088d311a76163481e407180320024034889b016e21f405e8129026610446988d3b162616348af8d3f092e3c32034c005003221f409888a7014e114c05980690ca6083c7e0916300b221aa035c4531e7a0b52034c61f0d72134c8ed921b045100be0338f9700e500964478025005e00644378f4d109100be001802512de223c3048810804b002400c886f0006226c2cc80571126223c04080d10252203442e81fd005e10142608261004900be449806922fa2e82014c00900ae224a012c509112d0066004802900ae03441198019005e224c012884e805f0064040806b005e01da012d14f01560092017c0d100320204038815f005d01de004801900ae000c44d917d00d216645d0406b801200a403580c6804b002406380290b1a0092038c0090a52149c5bf80c6805f00240148233003201e40f9882a80530064040802f003202f403780d1005201c403b800700fe479c6b380830972357c195801f042e03546a281e30ad63442041c60910a101fe00484f300e30024014802f003202f403780c707ee01940e98c4500e2357c0ed809107c500a60048019017a01bc835807f00ca31146b08071005101fe083800880ef01bc0bf4071961635740938d60805f0064447806f114200240688019000600bc03880770a0620d203bc00902be015c44f40718012034400c8081017a01bc02b8d871ac220d444f81d500e101a6419850d1125017e3118d2680ab073c02a817500bd01566558ca50862317a014cc45027a357a012c0250116146a012c0190b4e00c405e80250b9617cc07987da804b00242d680c7004a0d9c60b402580ca006405e8019010217ca00cc009018e00640358009018e00642c5823300aa0f641e9842100d2046409080a5023e184c0148025125501a600480c708420064119807700d20acc30984de80ef002402a80c708420064033858d07ba2c6404f406b8b1a479a00cc055003242f400480c700aa0f64134807715c9006600c806a80ef002402a80c70842019c23140198012031c02a83d9200a09a402b81ed1eae051400c406fa2da0022035c06f00120154063842100ce45b479e868100120154063842100ce45b479e8aaf00ae058423183d907ba0f4c14c8587017602840898117000e0894035808501a2036482d82230b9e30fc61d81d7035210e2037c009018e108402a806720d6139c585806f00ae058417481d080df002483584e700aa2c2c0638a550842019c1ee80570176045c0b08111022601bc07a40558012031c21080650012015427380c70b1a108419480a280ab0024063842100ca0024063842100aa162c076406f81b2416c22c813a80ab002406384210b2201bc15985b520d6099403b805480df0024063842100de48da03bcfbd22920f9202ac06f01fa015403b807b1ce901de03b807d81be03e4653405580aa046c07d81751939015602a8ca302ee32b203dce81027e32da03bcc9f1b36378c06e80d080df0dec30880fb0c4d017e0f78c6080ab049c09e8e6e809b099c2cf404b816e07743024049892a43ba020c09d017d00ce00484b709e600cc90f835906c2017a01ec82908ba228201ac459233900ae273800880271904004401189e60022006ce7f1d120cfc65a400b80ae00260058009006a004a005c0090056002c0098005031221c40018d05001a05740e2845f030a024406980110095002e005800d8012004c1818207008600c4015829d0281002e005800900260014229802b000634140c281a1038e2dbc0df8b3680170024009800b000a16e4006850b009634140c281a10106004600480130056001430184c3047e3962006c0130196159422f8009000a34140e28197011e1adc351804c8017002c004801306061674001829d034201540a88ba1015e1a1c69a86b507ee476a005c00b001a000c09c81a1076a260a006c003028d002e005819d0aca117c659400b8b3a0b9a004c07d000600240158013000a002c006801110e2057438181890a1a026a008c00d0026000c00581a10b3a001403e8009002200f40be808f032e19fc4f5403d8026000c00581a10b3a) (ReplayFast.packedGroup 6 0x4c0018027025e01cc0188d3f207a005c667882501be003200bc0b91a7e40f450c8ccf0156037c85d8c4080270fdc06d8013104500560008015004a024c00b83f7006201cc0008007004a1c3405e804f0f3e012469f40178002001c012870d017a01cc02786db1a750056000802500260fdc287802b00e6024c00a80b900920b6200ac0b905b2004600080bd01b234fa002c0a5000e026c000802b0a1e02c405d83f70142027c28480b90009003e0018a8c800f005c00384b7002a01c400580a50032213c05980d1002202dc007812904ce07f401e81dd0c1619ac0758dc9053d006600580a520921c4c79291f8802f0004003800b002e20e200ac0010052001e003800880230fdc06180da800f034405b801b005a000c02b8053002a030c1fb80050092000406880b7009a004406183f70006015c2b1847b03ba00143668713097612f42de830d00a20e7c00c82df0936001c8a98f831aa100660ef826d02d2077430580b721de10fc86281f11f4e08c421e80c523d5005605b856308f601b404980db20d21a6434986c50da23a8c25084bb097a055c0c3843f004616f2007c0a5101a218a006c129009500260008024800b2e6429385291f8d000600480050a1e000422988d501510026004801d0002114c02c90bd216d0026002808b1f2e002400280b101760f7400f892100e6022c1ed868b001e035c000801902aa03a42d3801d04ce005418e80030a1e110c0658097008a117c006401f8012001405880bb07b6007a002c00500ca001419480730012072c0108003030a002c002800901d2013c06b8457012201b47434021803a010c010808d0006000402380630885008603a8000803f00042d3803e803b007400485410176029c063854f0002169c0678006803b00242a080bb014e0192004c033019200240188098801301cc004803101a60072006ce13190604fc70c40098062052a000c003000a01cc000803100120614006802101a6007a010c45708b200d403f91731395007e6fa8dfb01f6379a006c00107b2019c0398009001a00c43458185039603a40658457003e03c4354400d830a00c41fb83770c72003403381cb01d2032c22b83b50fb22f84010813d09a1003631c8031000e00dc9084009800200c400480450c7203d408c802f00e6021c00340098076010c04b802f000200c403980430076002400383dd023a0e3402f40098c72025a000c001012a0342000c01b00e6114c34886290002061402b8459001a32e47448fdb024e39da000c4530d2202cc05d803b036e0f7c4f980af1fb60104004846d00ba048c04b8121059a247c118800100710156098841101c211ca029c211003500060358000807b0864000403981820002019c0b5000100c60478000805b02cc00d400786e2001a010c175021e32d200fc055010a3a340878e7e803b002407e401b8106000200bc0d1002e020405e807302562c4c0b6401781a2000403980bd010202840cf812b082234ec047801700fe2b340a88ad10199005e0508411084a34ea003c00101de023c0ac4001800601bc00080b301ca0004032802d084a02cc00b8007004207fc19391bd01460f4c02d400780a601940bd801b000e0ca410d401b8002006c016842500ca01dc08c812101ea0ca40518c570439006e016842500ca006c19383050145001e01680070922330c000806500f201ea00bc0010a8e16b4231801701cd001e00580010166039402b802d084a00040598007030a00c401d805b20a5001e459831b06523964048889e800300b401c806902263ef4053806f00060004003803d0e1a04ac6984007800201a4089812100de013c6ee4001800600b401c80690232048408f80d5003e01f400e806f030200cc1958011000e05bc28b800102263ef40538061019634c2000c45f000101f6016803900d201bc06a801d0302044c08f8fbd0232000c450803301c6145c1028ce280bf06ec02f403980de0ca4034802d158e014c08c81212292086c01c811300fa0e34671408580aa04f408d8e7b1d0e10c46dc407d843a0222034c02d00d2029c032806f005a01a4053807d063a0f7419380a280fb01cc03dc5d301a101a605e80730102034c6984061a2b21a3c13a80dc805b01a403d8061017e014c59c8149005a02fc2618e4880f7004c32e4061802602fc034805300f6019c0308e4d003605dc1b5407b80fa01ec58581e51cad01f603e802d015a323a03ece4d024e325a03dc149027a325a03cc115044d002626a80f7015a04f4004400d801a017602e8cab029232e202ec0ad027a3a0a020c04100ba004a035c215028501760298079009a02147cb808f07ba01741ed868a80bb01ec07c404180f2021403e80411f2e01740774041810a014c03c80ed00fa02ec7cb8627008201ac91b8cc501a603f663982211be501f604280790652014c7cb808f00f6190c07c407b80fa01ea07ccc9f1cea043c7354041901612940204099802601aa02ec06b01320c9a026c0bd0109006600c804c8013017400440f7843e0022013c019004d013e00c804e81e70e8c00440ed80322efa074c0192439039e82b800881cb404c00440e3803217f206ec0191489036600c896281af00643f640d3803249e2066c01924e5032e00c8b0481932e1c00440c7a0620022061cefb001102fe2ca80088177163c00440b58b12)) (q (ReplayFast.packedGroup 2 0x6005800d000e027400180050002004c4128689001d000600380d10016000400c889e80030034005800501e60fdc00b8000800f001c03880d11142002400cc00b08ba0154002401782621174239824d0d650036005800c8003000452d40158002297a009c0011125003600080bd002a009405c8007000a) (q (ReplayFast.packedGroup 1 0xc00280710b320004003809d0a1e03cc1fb8131002e00542848a288007003400580710b320004003809d0a1e03cc1fb807301a2457c05b80490021) (ReplayFast.packedGroup 0 0x68800d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29463 : (runProg 6 (evenMask 217) (s29463,get4 s29463 0) p29463).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1.H4 := by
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
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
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
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 43] [60] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 27] [60] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6323 := (m.poolC false [15, 34] [60] 0 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h20 h26 h28 h30 h48 h64 h76 h78 h79 h84 h90 h102 h104 h107 h119 h120 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u38 := (R u102 Z1924 102)
  have u112 := (R u48 Z2454 48)
  have u55 := (R u119 Z2825 119)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u46 := (R u62 (R u48 (R u14 Z2364 14) 48) 62)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have good : Claims4 f s29463 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4847 u76 76),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 Z1277 121),Z5616,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u48 Z2247 48),Z6576,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3424,(R Z7512 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R (R Z5129 u20 20) u84 84) u107 107),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R Z1579 u15 15),(R Z5790 u107 107),(R Z1579 u15 15),(R Z1579 u15 15)⟩,⟨(R u121 Z2535 121),Z6802,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3649,(R Z7825 u104 104),Z3649,Z3649⟩⟩,⟨⟨(R u14 Z654 14),(R Z5268 u107 107),(R u14 Z654 14),(R u14 Z654 14)⟩,⟨Z1754,Z6068,Z1754,Z1754⟩,⟨(R u119 Z2757 119),Z6955,(R u119 Z2757 119),(R u119 Z2757 119)⟩,Z3873⟩,⟨⟨(R (R Z969 u67 67) u87 87),Z5487,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u102 Z1902 102),Z6316,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7192 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,Z4559⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4882 u76 76),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1381,Z5643,Z1381,Z1381⟩,⟨Z2282,(R Z6656 u104 104),Z2282,Z2282⟩,⟨Z3458,(R Z7578 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z422 65),(R (R (R Z5160 u20 20) u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5833,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R Z2584 u58 58),Z6859,(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3718⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z5298,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨Z1794,Z6136,Z1794,Z1794⟩,⟨(R u57 Z2940 57),Z7062,(R u57 Z2940 57),(R u57 Z2940 57)⟩,(R Z3991 u76 76)⟩,⟨⟨Z1077,Z5517,Z1077,Z1077⟩,⟨(R u7 Z1986 7),Z6368,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 (R u121 Z3151 121) 126),(R Z7297 u28 28),(R u126 (R u121 Z3151 121) 126),(R u126 (R u121 Z3151 121) 126)⟩,Z4729⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5072 u20 20) u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1447,(R Z5676 u107 107),Z1447,Z1447⟩,⟨Z2332,Z6733,Z2332,Z2332⟩,⟨Z3546,(R Z7735 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R (R Z5188 u20 20) u84 84),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R Z1658 u128 128),Z5972,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u119 Z2644 119),Z6885,(R u119 Z2644 119),(R u119 Z2644 119)⟩,Z3776⟩,⟨⟨(R u65 Z845 65),Z5429,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1828,Z6208,Z1828,Z1828⟩,⟨(R u121 Z2956 121),Z7082,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4151 u20 20) u84 84)⟩,⟨⟨Z1110,(R Z5551 u107 107),Z1110,Z1110⟩,⟨(R u121 Z2128 121),Z6428,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3235 u55 55) u64 64),(R Z7401 u28 28),(R (R Z3235 u55 55) u64 64),(R (R Z3235 u55 55) u64 64)⟩,(R Z4771 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),(R (R Z5107 u20 20) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1498,(R Z5759 u107 107),Z1498,Z1498⟩,⟨Z2415,(R Z6774 u104 104),Z2415,Z2415⟩,⟨Z3596,(R (R Z7760 u28 28) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z555,Z5231,Z555,Z555⟩,⟨Z1726,Z6014,Z1726,Z1726⟩,⟨(R u120 Z2693 120),Z6919,(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3830⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5450,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1853,Z6260,Z1853,Z1853⟩,⟨(R u57 Z3022 57),(R (R Z7132 u28 28) u104 104),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4383⟩,⟨⟨Z1182,Z5583,Z1182,Z1182⟩,⟨Z2185,Z6508,Z2185,Z2185⟩,⟨Z3353,Z7461,Z3353,Z3353⟩,(R Z4822 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4862 u76 76),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5621 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2251,Z6586,Z2251,Z2251⟩,⟨Z3430,(R Z7524 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5134 u20 20) u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u79 Z1585 79),(R Z5803 u107 107),(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R u121 Z2548 121),(R Z6829 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3663,(R Z7843 u104 104),Z3663,Z3663⟩⟩,⟨⟨(R (R (R u14 Z675 14) u30 30) u46 46),Z5273,(R (R (R u14 Z675 14) u30 30) u46 46),(R (R (R u14 Z675 14) u30 30) u46 46)⟩,⟨Z1758,Z6090,Z1758,Z1758⟩,⟨(R u62 Z2777 62),Z6988,(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3877⟩,⟨⟨Z1046,Z5498,Z1046,Z1046⟩,⟨(R (R Z1923 u69 69) u103 103),(R Z6330 u104 104),(R (R Z1923 u69 69) u103 103),(R (R Z1923 u69 69) u103 103)⟩,⟨Z3106,(R Z7205 u28 28),Z3106,Z3106⟩,Z4587⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4897 u76 76),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1389,Z5649,Z1389,Z1389⟩,⟨(R (R Z2292 u76 76) u107 107),(R Z6675 u104 104),(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,⟨Z3503,(R Z7591 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z5166 u20 20) u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1635,Z5858,Z1635,Z1635⟩,⟨Z2596,Z6865,Z2596,Z2596⟩,Z3735⟩,⟨⟨(R u14 Z770 14),Z5303,(R u14 Z770 14),(R u14 Z770 14)⟩,⟨(R (R (R Z1816 u67 67) u103 103) u107 107),Z6155,(R (R (R Z1816 u67 67) u103 103) u107 107),(R (R (R Z1816 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2944 57),Z7068,(R u57 Z2944 57),(R u57 Z2944 57)⟩,(R Z4011 u76 76)⟩,⟨⟨Z1088,(R Z5523 u107 107),Z1088,Z1088⟩,⟨(R u48 Z2035 48),(R Z6382 u104 104),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u62 Z3181 62),(R Z7302 u104 104),(R u62 Z3181 62),(R u62 Z3181 62)⟩,(R (R (R Z4754 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5092 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1471 u30 30),Z5683,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2345,(R Z6743 u104 104),Z2345,Z2345⟩,⟨Z3551,(R Z7741 u28 28),Z3551,Z3551⟩⟩,⟨⟨Z509,Z5212,Z509,Z509⟩,⟨(R u1 Z1672 1),Z5984,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u119 Z2651 119),Z6889,(R u119 Z2651 119),(R u119 Z2651 119)⟩,Z3783⟩,⟨⟨(R u65 Z853 65),(R Z5434 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1832,Z6218,Z1832,Z1832⟩,⟨(R u121 Z2960 121),Z7088,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4183 u20 20) u84 84)⟩,⟨⟨Z1119,(R Z5557 u107 107),Z1119,Z1119⟩,⟨(R (R Z2157 u46 46) u58 58),Z6440,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R Z3260 u128 128),Z7407,(R Z3260 u128 128),(R Z3260 u128 128)⟩,(R Z4776 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5113 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u126 Z1541 126),Z5764,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u48 Z2459 48),Z6781,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3614,(R Z7766 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z564,Z5237,Z564,Z564⟩,⟨(R Z1738 u38 38),Z6020,(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R u120 Z2698 120),(R Z6927 u104 104),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3840⟩,⟨⟨Z917,Z5467,Z917,Z917⟩,⟨Z1860,Z6272,Z1860,Z1860⟩,⟨(R u57 Z3032 57),Z7141,(R u57 Z3032 57),(R u57 Z3032 57)⟩,Z4407⟩,⟨⟨(R Z1206 u56 56),Z5590,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2194,Z6518,Z2194,Z2194⟩,⟨Z3372,Z7466,Z3372,Z3372⟩,(R (R Z4829 u76 76) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4867 u76 76),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1341,Z5627,Z1341,Z1341⟩,⟨(R u48 Z2255 48),Z6620,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3441,(R Z7541 u104 104),Z3441,Z3441⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5149 u20 20) u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1592,(R Z5810 u107 107),Z1592,Z1592⟩,⟨Z2560,(R Z6841 u28 28),Z2560,Z2560⟩,Z3696⟩,⟨⟨(R u79 (R u71 Z733 71) 79),(R Z5279 u107 107),(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨Z1770,Z6110,Z1770,Z1770⟩,⟨(R u120 (R u119 Z2853 119) 120),(R Z7043 u28 28),(R u120 (R u119 Z2853 119) 120),(R u120 (R u119 Z2853 119) 120)⟩,Z3881⟩,⟨⟨Z1058,Z5505,Z1058,Z1058⟩,⟨(R u102 Z1968 102),Z6340,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R Z3119 u128 128),(R Z7249 u28 28),(R Z3119 u128 128),(R Z3119 u128 128)⟩,Z4627⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5061 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1393,Z5666,Z1393,Z1393⟩,⟨Z2310,Z6690,Z2310,Z2310⟩,⟨Z3521,(R Z7595 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u26 (R u14 Z446 14) 26),(R (R Z5171 u20 20) u84 84),(R u26 (R u14 Z446 14) 26),(R u26 (R u14 Z446 14) 26)⟩,⟨Z1643,Z5868,Z1643,Z1643⟩,⟨Z2610,Z6872,Z2610,Z2610⟩,Z3756⟩,⟨⟨(R u48 Z777 48),Z5418,(R u48 Z777 48),(R u48 Z777 48)⟩,⟨Z1820,Z6174,Z1820,Z1820⟩,⟨(R (R u57 Z2948 57) u58 58),(R Z7072 u28 28),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩,(R Z4035 u76 76)⟩,⟨⟨(R Z1097 u30 30),Z5531,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u57 Z2086 57),Z6404,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3205 126),(R Z7322 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩,(R (R (R (R Z4759 u20 20) u76 76) u84 84) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5097 u20 20) u84 84),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1478,Z5697,Z1478,Z1478⟩,⟨(R u126 (R u102 Z2382 102) 126),(R Z6754 u28 28),(R u126 (R u102 Z2382 102) 126),(R u126 (R u102 Z2382 102) 126)⟩,⟨Z3568,(R Z7746 u28 28),Z3568,Z3568⟩⟩,⟨⟨(R Z519 u15 15),Z5218,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R u65 Z1695 65),(R Z5992 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u119 Z2658 119),Z6893,(R u119 Z2658 119),(R u119 Z2658 119)⟩,Z3789⟩,⟨⟨Z864,Z5439,Z864,Z864⟩,⟨Z1836,Z6236,Z1836,Z1836⟩,⟨(R u121 Z2964 121),Z7093,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4247⟩,⟨⟨(R Z1127 u118 118),Z5562,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6460,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3322,(R Z7434 u28 28),Z3322,Z3322⟩,(R (R Z4804 u76 76) u107 107)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5118 u20 20) u84 84) u107 107),Z247,Z247⟩,⟨Z1555,Z5775,Z1555,Z1555⟩,⟨(R (R u48 (R Z2475 u46 46) 48) u64 64),Z6786,(R (R u48 (R Z2475 u46 46) 48) u64 64),(R (R u48 (R Z2475 u46 46) 48) u64 64)⟩,⟨Z3619,(R Z7808 u104 104),Z3619,Z3619⟩⟩,⟨⟨Z599,Z5245,Z599,Z599⟩,⟨(R u102 Z1743 102),Z6036,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2706,(R Z6936 u28 28),Z2706,Z2706⟩,Z3859⟩,⟨⟨(R Z941 u20 20),(R Z5473 u107 107),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R Z1867 u104 104),Z6288,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u121 Z3046 121),Z7150,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R Z4435 u107 107)⟩,⟨⟨Z1235,Z5596,Z1235,Z1235⟩,⟨Z2210,(R Z6534 u28 28),Z2210,Z2210⟩,⟨Z3380,Z7472,Z3380,Z3380⟩,(R Z4834 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4874 u76 76) u107 107),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1372,Z5638,Z1372,Z1372⟩,⟨(R u48 Z2259 48),Z6639,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3452,Z7549,Z3452,Z3452⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z5155 u20 20) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1606,Z5824,Z1606,Z1606⟩,⟨Z2576,(R Z6845 u28 28),Z2576,Z2576⟩,Z3712⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z5286,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1788,Z6120,Z1788,Z1788⟩,⟨(R u120 (R u119 Z2911 119) 120),Z7055,(R u120 (R u119 Z2911 119) 120),(R u120 (R u119 Z2911 119) 120)⟩,Z3885⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z5512 u107 107),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,⟨(R (R u102 Z1975 102) u118 118),Z6356,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u62 (R u57 Z3125 57) 62),(R Z7254 u28 28),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩,Z4687⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5067 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5671,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R Z2320 u46 46),Z6716,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3531,Z7714,Z3531,Z3531⟩⟩,⟨⟨(R u26 (R u14 Z459 14) 26),(R (R Z5182 u20 20) u84 84),(R u26 (R u14 Z459 14) 26),(R u26 (R u14 Z459 14) 26)⟩,⟨(R Z1654 u128 128),Z5960,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2623,Z6878,Z2623,Z2623⟩,Z3762⟩,⟨⟨(R u1 Z817 1),Z5423,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1824,Z6192,Z1824,Z1824⟩,⟨(R u121 Z2952 121),(R Z7077 u104 104),(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R (R Z4123 u20 20) u84 84)⟩,⟨⟨Z1104,Z5546,Z1104,Z1104⟩,⟨(R u121 Z2115 121),Z6416,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3211,Z7381,Z3211,Z3211⟩,(R (R (R Z4764 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5102 u20 20) u84 84),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1490,(R Z5753 u107 107),Z1490,Z1490⟩,⟨(R u48 Z2404 48),Z6762,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3591,(R Z7751 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z548,Z5223,Z548,Z548⟩,⟨(R u65 Z1703 65),Z6004,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2669,Z6897,Z2669,Z2669⟩,Z3805⟩,⟨⟨(R Z887 u20 20),(R Z5445 u107 107),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1846,Z6248,Z1846,Z1846⟩,⟨Z3018,Z7124,Z3018,Z3018⟩,Z4331⟩,⟨⟨(R u7 Z1137 7),Z5576,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2173,Z6484,Z2173,Z2173⟩,⟨Z3337,(R (R Z7448 u28 28) u104 104),Z3337,Z3337⟩,(R Z4814 u76 76)⟩⟩,⟨⟨⟨(R u7 Z302 7),(R (R Z5123 u20 20) u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1566,Z5781,Z1566,Z1566⟩,⟨Z2507,(R Z6796 u28 28),Z2507,Z2507⟩,⟨Z3642,Z7813,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z641 79),Z5250,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨(R u102 Z1750 102),Z6052,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R Z2740 u55 55),Z6942,(R Z2740 u55 55),(R Z2740 u55 55)⟩,Z3863⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z5479 u107 107),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1885,Z6308,Z1885,Z1885⟩,⟨(R u121 Z3059 121),(R Z7164 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩,Z4467⟩,⟨⟨(R u57 (R u26 Z1245 26) 57),Z5611,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R u48 Z2243 48),(R (R Z6552 u28 28) u104 104),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3386,Z7483,Z3386,Z3386⟩,(R (R Z4840 u76 76) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4848 u76 76),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 Z1279 121),(R Z5617 u107 107),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u48 Z2248 48),Z6580,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3425,(R Z7517 u104 104),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5130 u20 20) u84 84),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1580,(R Z5792 u107 107),Z1580,Z1580⟩,⟨(R u121 Z2538 121),Z6803,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3651,Z7827,Z3651,Z3651⟩⟩,⟨⟨(R u14 Z657 14),Z5269,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R u102 Z1755 102),Z6076,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u119 Z2758 119),(R Z6961 u28 28),(R u119 Z2758 119),(R u119 Z2758 119)⟩,Z3874⟩,⟨⟨Z1023,Z5494,Z1023,Z1023⟩,⟨(R u102 Z1903 102),Z6323,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7197 u104 104),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,Z4567⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4889 u76 76),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1384,Z5645,Z1384,Z1384⟩,⟨(R (R Z2289 u107 107) u112 112),Z6658,(R (R Z2289 u107 107) u112 112),(R (R Z2289 u107 107) u112 112)⟩,⟨Z3495,(R Z7588 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z424 65),(R (R (R Z5161 u20 20) u84 84) u107 107),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5834,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2585 u58 58),Z6861,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3719⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z5299,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨(R (R (R Z1813 u67 67) u103 103) u107 107),Z6144,(R (R (R Z1813 u67 67) u103 103) u107 107),(R (R (R Z1813 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2941 57),(R Z7063 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z3995 u76 76)⟩,⟨⟨Z1079,Z5519,Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z6370,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 (R u121 Z3155 121) 126),Z7299,(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩,Z4731⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5088 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1461,(R Z5678 u107 107),Z1461,Z1461⟩,⟨Z2336,Z6734,Z2336,Z2336⟩,⟨Z3547,(R (R Z7736 u28 28) u104 104),Z3547,Z3547⟩⟩,⟨⟨(R (R (R Z492 u76 76) u78 78) u90 90),(R (R Z5189 u20 20) u84 84),(R (R (R Z492 u76 76) u78 78) u90 90),(R (R (R Z492 u76 76) u78 78) u90 90)⟩,⟨Z1659,Z5974,Z1659,Z1659⟩,⟨(R u119 Z2645 119),Z6886,(R u119 Z2645 119),(R u119 Z2645 119)⟩,Z3778⟩,⟨⟨(R u65 Z847 65),Z5430,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1829,Z6212,Z1829,Z1829⟩,⟨(R u121 Z2957 121),Z7084,(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R (R (R Z4155 u20 20) u84 84) u107 107)⟩,⟨⟨Z1113,(R Z5553 u107 107),Z1113,Z1113⟩,⟨(R Z2131 u107 107),(R Z6430 u104 104),(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨(R u119 Z3254 119),Z7403,(R u119 Z3254 119),(R u119 Z3254 119)⟩,(R Z4772 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R (R Z5109 u20 20) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84),(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨Z1499,(R Z5760 u107 107),Z1499,Z1499⟩,⟨Z2418,Z6777,Z2418,Z2418⟩,⟨Z3609,(R (R Z7761 u28 28) u104 104),Z3609,Z3609⟩⟩,⟨⟨Z557,Z5233,Z557,Z557⟩,⟨Z1732,Z6015,Z1732,Z1732⟩,⟨Z2694,(R Z6922 u28 28),Z2694,Z2694⟩,Z3833⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5452,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1854,Z6262,Z1854,Z1854⟩,⟨(R u57 Z3029 57),(R Z7133 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4387 u107 107)⟩,⟨⟨(R Z1203 u20 20),Z5586,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2186,Z6512,Z2186,Z2186⟩,⟨Z3355,(R Z7463 u104 104),Z3355,Z3355⟩,(R Z4825 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4863 u76 76),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R Z5623 u107 107),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2252,Z6592,Z2252,Z2252⟩,⟨Z3433,(R (R Z7526 u28 28) u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z5136 u20 20) u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1586,(R Z5805 u107 107),Z1586,Z1586⟩,⟨(R u121 Z2550 121),Z6835,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3665,(R Z7844 u104 104),Z3665,Z3665⟩⟩,⟨⟨(R (R (R u14 Z676 14) u30 30) u46 46),Z5275,(R (R (R u14 Z676 14) u30 30) u46 46),(R (R (R u14 Z676 14) u30 30) u46 46)⟩,⟨Z1762,Z6092,Z1762,Z1762⟩,⟨(R u62 Z2781 62),(R (R Z6996 u28 28) u104 104),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3878⟩,⟨⟨Z1049,Z5501,Z1049,Z1049⟩,⟨(R u102 Z1955 102),(R Z6332 u104 104),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z3107,Z7211,Z3107,Z3107⟩,(R Z4591 u107 107)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5058 u20 20) u84 84),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1390,Z5652,Z1390,Z1390⟩,⟨(R (R (R Z2293 u76 76) u107 107) u112 112),(R Z6678 u104 104),(R (R (R Z2293 u76 76) u107 107) u112 112),(R (R (R Z2293 u76 76) u107 107) u112 112)⟩,⟨Z3505,(R (R Z7592 u28 28) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5167 u20 20) u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1637,Z5859,Z1637,Z1637⟩,⟨Z2602,Z6866,Z2602,Z2602⟩,Z3737⟩,⟨⟨(R u48 (R u14 Z771 14) 48),Z5308,(R u48 (R u14 Z771 14) 48),(R u48 (R u14 Z771 14) 48)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u107 107),Z6158,(R (R (R Z1817 u67 67) u103 103) u107 107),(R (R (R Z1817 u67 67) u103 103) u107 107)⟩,⟨(R u57 Z2945 57),Z7069,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4015 u76 76) u107 107)⟩,⟨⟨Z1089,Z5524,Z1089,Z1089⟩,⟨(R u48 Z2048 48),(R Z6384 u104 104),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),Z7303,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u58 58) 62) u64 64)⟩,(R (R (R Z4755 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5093 u20 20) u84 84) u107 107),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1472 u30 30),Z5685,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨Z2346,Z6744,Z2346,Z2346⟩,⟨Z3563,(R (R Z7743 u28 28) u104 104),Z3563,Z3563⟩⟩,⟨⟨(R Z514 u15 15),(R Z5213 u107 107),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u65 Z1689 65),Z5986,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u119 Z2652 119),Z6890,(R u119 Z2652 119),(R u119 Z2652 119)⟩,Z3784⟩,⟨⟨(R u65 Z854 65),Z5435,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1833,Z6220,Z1833,Z1833⟩,⟨(R u121 Z2961 121),(R Z7090 u104 104),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R (R Z4187 u20 20) u84 84)⟩,⟨⟨(R Z1124 u118 118),(R Z5558 u107 107),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6444,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3317,Z7408,Z3317,Z3317⟩,(R Z4783 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5114 u20 20) u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R Z1547 u78 78) u90 90),Z5766,(R (R Z1547 u78 78) u90 90),(R (R Z1547 u78 78) u90 90)⟩,⟨(R u48 Z2461 48),(R Z6783 u28 28),(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3615,(R Z7798 u104 104),Z3615,Z3615⟩⟩,⟨⟨(R Z569 u28 28),(R Z5238 u107 107),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u102 Z1739 102),Z6024,(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2700,Z6928,Z2700,Z2700⟩,Z3841⟩,⟨⟨Z935,Z5468,Z935,Z935⟩,⟨Z1864,(R Z6274 u104 104),Z1864,Z1864⟩,⟨(R u57 Z3033 57),(R Z7147 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4415⟩,⟨⟨(R (R Z1207 u20 20) u56 56),Z5592,(R (R Z1207 u20 20) u56 56),(R (R Z1207 u20 20) u56 56)⟩,⟨Z2196,Z6522,Z2196,Z2196⟩,⟨Z3373,(R Z7469 u104 104),Z3373,Z3373⟩,(R Z4830 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4868 u76 76) u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1358,Z5628,Z1358,Z1358⟩,⟨Z2256,(R Z6634 u104 104),Z2256,Z2256⟩,⟨Z3443,Z7543,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5151 u20 20) u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u79 Z1595 79),(R Z5812 u107 107),(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2567,(R Z6842 u28 28),Z2567,Z2567⟩,Z3707⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z5281 u107 107),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨Z1773,Z6111,Z1773,Z1773⟩,⟨(R u120 (R u119 Z2856 119) 120),(R Z7048 u104 104),(R u120 (R u119 Z2856 119) 120),(R u120 (R u119 Z2856 119) 120)⟩,Z3882⟩,⟨⟨Z1067,Z5508,Z1067,Z1067⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6344,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R Z3120 u128 128),(R Z7250 u28 28),(R Z3120 u128 128),(R Z3120 u128 128)⟩,Z4635⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5063 u20 20) u84 84),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1427,Z5667,Z1427,Z1427⟩,⟨(R Z2316 u46 46),Z6704,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3524,Z7628,Z3524,Z3524⟩⟩,⟨⟨(R u26 (R u14 Z452 14) 26),(R (R Z5178 u20 20) u84 84),(R u26 (R u14 Z452 14) 26),(R u26 (R u14 Z452 14) 26)⟩,⟨Z1644,Z5871,Z1644,Z1644⟩,⟨(R Z2611 u118 118),(R Z6874 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3758⟩,⟨⟨(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),Z5419,(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112),(R (R (R (R Z810 u72 72) u76 76) u78 78) u112 112)⟩,⟨Z1821,Z6176,Z1821,Z1821⟩,⟨(R u121 Z2949 121),Z7073,(R u121 Z2949 121),(R u121 Z2949 121)⟩,(R Z4043 u76 76)⟩,⟨⟨(R Z1101 u30 30),(R Z5542 u107 107),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2089 57),Z6408,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3206 126),(R Z7355 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩,(R (R (R Z4760 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z141,(R (R Z5098 u20 20) u84 84),Z141,Z141⟩,⟨Z1481,Z5700,Z1481,Z1481⟩,⟨(R u126 (R u102 Z2391 102) 126),Z6757,(R u126 (R u102 Z2391 102) 126),(R u126 (R u102 Z2391 102) 126)⟩,⟨Z3569,(R Z7748 u28 28),Z3569,Z3569⟩⟩,⟨⟨(R u79 Z531 79),Z5220,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u65 Z1698 65),Z5996,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2663,Z6894,Z2663,Z2663⟩,Z3799⟩,⟨⟨(R u26 Z873 26),Z5441,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1837,Z6240,Z1837,Z1837⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7097 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,Z4249⟩,⟨⟨(R Z1128 u118 118),Z5564,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2164,Z6468,Z2164,Z2164⟩,⟨Z3325,(R Z7444 u28 28),Z3325,Z3325⟩,(R Z4805 u76 76)⟩⟩,⟨⟨⟨(R Z270 u38 38),(R (R Z5119 u20 20) u84 84),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1557,Z5777,Z1557,Z1557⟩,⟨(R (R u48 (R Z2477 u46 46) 48) u64 64),(R Z6788 u104 104),(R (R u48 (R Z2477 u46 46) 48) u64 64),(R (R u48 (R Z2477 u46 46) 48) u64 64)⟩,⟨Z3620,(R Z7809 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u14 Z609 14),Z5246,(R u14 Z609 14),(R u14 Z609 14)⟩,⟨(R u102 Z1744 102),Z6040,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u120 Z2709 120),Z6938,(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3860⟩,⟨⟨(R Z942 u20 20),(R Z5475 u107 107),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R Z1869 u104 104),Z6298,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u121 Z3048 121),(R Z7153 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩,Z4439⟩,⟨⟨(R u57 (R u26 Z1239 26) 57),Z5597,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2212,(R Z6536 u28 28),Z2212,Z2212⟩,⟨Z3382,(R Z7479 u104 104),Z3382,Z3382⟩,(R Z4836 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4875 u76 76) u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1375,Z5639,Z1375,Z1375⟩,⟨(R u48 Z2260 48),Z6642,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3454,Z7550,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z5156 u20 20) u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1614,Z5826,Z1614,Z1614⟩,⟨Z2579,(R Z6846 u28 28),Z2579,Z2579⟩,Z3713⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z5288,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨Z1789,(R Z6130 u28 28),Z1789,Z1789⟩,⟨(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z7058 u28 28),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,Z3886⟩,⟨⟨(R Z1074 u69 69),Z5513,(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6358,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u62 (R u57 Z3129 57) 62),(R Z7267 u104 104),(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩,Z4691⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5068 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5672 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2323,(R Z6721 u28 28),Z2323,Z2323⟩,⟨Z3533,(R Z7723 u104 104),Z3533,Z3533⟩⟩,⟨⟨(R (R (R Z487 u76 76) u78 78) u90 90),(R (R Z5183 u20 20) u84 84),(R (R (R Z487 u76 76) u78 78) u90 90),(R (R (R Z487 u76 76) u78 78) u90 90)⟩,⟨(R Z1655 u128 128),Z5964,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R Z2634 u55 55),Z6879,(R Z2634 u55 55),(R Z2634 u55 55)⟩,Z3763⟩,⟨⟨(R u1 Z823 1),Z5425,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1825,(R Z6194 u28 28),Z1825,Z1825⟩,⟨(R u121 Z2953 121),Z7078,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R (R Z4131 u20 20) u84 84)⟩,⟨⟨Z1105,Z5547,Z1105,Z1105⟩,⟨(R u121 Z2117 121),Z6420,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R Z3232 u55 55) u64 64),Z7392,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩,(R (R (R Z4766 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z5103 u20 20) u84 84),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1495,(R Z5755 u107 107),Z1495,Z1495⟩,⟨(R u48 Z2406 48),Z6764,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3593,(R Z7752 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z550,Z5225,Z550,Z550⟩,⟨(R u65 Z1704 65),Z6008,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2674,Z6898,Z2674,Z2674⟩,Z3806⟩,⟨⟨Z897,Z5446,Z897,Z897⟩,⟨Z1847,Z6252,Z1847,Z1847⟩,⟨(R u57 Z3019 57),(R Z7128 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R Z4335 u107 107)⟩,⟨⟨(R u7 Z1141 7),Z5579,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2175,(R Z6494 u28 28),Z2175,Z2175⟩,⟨Z3341,(R Z7449 u28 28),Z3341,Z3341⟩,(R Z4816 u76 76)⟩⟩,⟨⟨⟨(R u7 Z309 7),(R (R Z5125 u20 20) u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1568,Z5784,Z1568,Z1568⟩,⟨(R u57 Z2509 57),Z6798,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3644,Z7821,Z3644,Z3644⟩⟩,⟨⟨Z644,Z5253,Z644,Z644⟩,⟨(R u102 Z1751 102),Z6056,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R Z2741 u55 55),Z6944,(R Z2741 u55 55),(R Z2741 u55 55)⟩,Z3864⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z5480 u107 107),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1888,(R Z6310 u28 28),Z1888,Z1888⟩,⟨(R Z3069 u107 107),(R Z7165 u104 104),(R Z3069 u107 107),(R Z3069 u107 107)⟩,Z4489⟩,⟨⟨(R u57 Z1248 57),Z5612,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2244,(R Z6554 u28 28),Z2244,Z2244⟩,⟨Z3388,Z7486,Z3388,Z3388⟩,(R Z4841 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4859 u76 76) u107 107),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u121 Z1280 121),(R Z5619 u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u48 Z2249 48),(R Z6582 u104 104),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3427,Z7518,Z3427,Z3427⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z5132 u20 20) u84 84),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u79 Z1582 79),(R Z5794 u107 107),(R u79 Z1582 79),(R u79 Z1582 79)⟩,⟨(R u121 Z2541 121),(R Z6808 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3654,Z7828,Z3654,Z3654⟩⟩,⟨⟨(R u14 Z663 14),Z5271,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u102 Z1756 102),(R Z6082 u104 104),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u119 Z2761 119),Z6978,(R u119 Z2761 119),(R u119 Z2761 119)⟩,Z3875⟩,⟨⟨Z1032,Z5495,Z1032,Z1032⟩,⟨(R u102 Z1905 102),Z6324,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7198,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,Z4575⟩⟩,⟨⟨⟨Z35,(R Z4893 u76 76),Z35,Z35⟩,⟨Z1386,Z5646,Z1386,Z1386⟩,⟨(R (R (R Z2290 u76 76) u107 107) u112 112),Z6664,(R (R (R Z2290 u76 76) u107 107) u112 112),(R (R (R Z2290 u76 76) u107 107) u112 112)⟩,⟨Z3498,(R Z7589 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R u65 Z427 65),(R (R (R Z5163 u20 20) u84 84) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1633,Z5837,Z1633,Z1633⟩,⟨Z2589,Z6863,Z2589,Z2589⟩,Z3722⟩,⟨⟨(R u79 Z754 79),Z5301,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1814 u67 67) u103 103),(R Z6150 u104 104),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2942 57),Z7064,(R u57 Z2942 57),(R u57 Z2942 57)⟩,(R Z3999 u76 76)⟩,⟨⟨Z1082,Z5520,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z6374,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z7300,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R (R Z4751 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5089 u20 20) u84 84),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1469 u30 30),(R Z5679 u107 107),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2342,(R Z6738 u28 28),Z2342,Z2342⟩,⟨Z3548,(R Z7737 u28 28),Z3548,Z3548⟩⟩,⟨⟨Z493,(R (R Z5192 u20 20) u84 84),Z493,Z493⟩,⟨(R u1 Z1663 1),Z5976,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u119 Z2646 119),Z6887,(R u119 Z2646 119),(R u119 Z2646 119)⟩,Z3780⟩,⟨⟨(R u65 Z849 65),Z5431,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1830,(R Z6214 u104 104),Z1830,Z1830⟩,⟨(R u121 Z2958 121),(R Z7085 u28 28),(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R (R Z4167 u20 20) u84 84)⟩,⟨⟨Z1114,(R Z5554 u107 107),Z1114,Z1114⟩,⟨Z2136,(R Z6432 u104 104),Z2136,Z2136⟩,⟨(R u119 Z3255 119),Z7404,(R u119 Z3255 119),(R u119 Z3255 119)⟩,(R Z4774 u76 76)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R Z5110 u20 20) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z192 u67 67) u72 72) u76 76) u84 84)⟩,⟨(R u126 Z1530 126),Z5762,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u79 Z2443 79),Z6779,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3610,(R Z7763 u28 28),Z3610,Z3610⟩⟩,⟨⟨Z559,Z5234,Z559,Z559⟩,⟨(R Z1734 u38 38),Z6016,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2695,Z6924,Z2695,Z2695⟩,Z3835⟩,⟨⟨(R Z915 u90 90),Z5453,(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1858,Z6266,Z1858,Z1858⟩,⟨(R u57 Z3030 57),(R Z7134 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩,Z4391⟩,⟨⟨(R (R Z1204 u20 20) u56 56),Z5588,(R (R Z1204 u20 20) u56 56),(R (R Z1204 u20 20) u56 56)⟩,⟨Z2187,(R Z6514 u104 104),Z2187,Z2187⟩,⟨Z3357,Z7464,Z3357,Z3357⟩,(R Z4826 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4864 u76 76),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R Z5624 u107 107),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨(R u48 Z2253 48),Z6596,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3437,(R Z7527 u28 28),Z3437,Z3437⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5137 u20 20) u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u79 Z1589 79),(R Z5806 u107 107),(R u79 Z1589 79),(R u79 Z1589 79)⟩,⟨(R u121 Z2551 121),(R Z6839 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3689,(R Z7846 u104 104),Z3689,Z3689⟩⟩,⟨⟨(R (R (R u14 Z677 14) u30 30) u46 46),Z5276,(R (R (R u14 Z677 14) u30 30) u46 46),(R (R (R u14 Z677 14) u30 30) u46 46)⟩,⟨Z1765,Z6104,Z1765,Z1765⟩,⟨(R u62 Z2790 62),(R Z6997 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3879⟩,⟨⟨Z1054,Z5502,Z1054,Z1054⟩,⟨(R u102 Z1957 102),Z6334,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z3117,(R Z7217 u28 28),Z3117,Z3117⟩,(R Z4615 u107 107)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5059 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1391,(R Z5663 u107 107),Z1391,Z1391⟩,⟨(R (R Z2294 u76 76) u112 112),(R Z6680 u104 104),(R (R Z2294 u76 76) u112 112),(R (R Z2294 u76 76) u112 112)⟩,⟨Z3517,(R Z7593 u28 28),Z3517,Z3517⟩⟩,⟨⟨Z436,(R (R Z5168 u20 20) u84 84),Z436,Z436⟩,⟨Z1638,Z5862,Z1638,Z1638⟩,⟨(R Z2607 u118 118),Z6867,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3739⟩,⟨⟨(R u14 Z772 14),Z5309,(R u14 Z772 14),(R u14 Z772 14)⟩,⟨Z1818,Z6160,Z1818,Z1818⟩,⟨(R u57 Z2946 57),Z7070,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4019 u76 76)⟩,⟨⟨Z1092,Z5526,Z1092,Z1092⟩,⟨(R (R Z2053 u38 38) u56 56),Z6390,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,⟨(R u126 Z3198 126),Z7305,(R u126 Z3198 126),(R u126 Z3198 126)⟩,(R (R (R Z4756 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5094 u20 20) u84 84),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1474,Z5686,Z1474,Z1474⟩,⟨Z2347,Z6746,Z2347,Z2347⟩,⟨Z3564,(R Z7744 u28 28),Z3564,Z3564⟩⟩,⟨⟨(R Z515 u15 15),Z5214,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u65 Z1692 65),Z5988,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u119 Z2656 119),(R Z6891 u28 28),(R u119 Z2656 119),(R u119 Z2656 119)⟩,Z3786⟩,⟨⟨(R u65 Z856 65),Z5437,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1834,Z6224,Z1834,Z1834⟩,⟨(R u121 Z2962 121),Z7091,(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4199⟩,⟨⟨(R Z1125 u118 118),Z5560,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R Z2160 u58 58),Z6452,(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3318,(R Z7413 u28 28),Z3318,Z3318⟩,(R Z4801 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5115 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1553,Z5767,Z1553,Z1553⟩,⟨(R u48 Z2463 48),Z6784,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3616,Z7799,Z3616,Z3616⟩⟩,⟨⟨(R Z571 u28 28),Z5241,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1740,Z6030,Z1740,Z1740⟩,⟨(R u120 Z2703 120),Z6930,(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3854⟩,⟨⟨(R Z938 u20 20),Z5469,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R Z1865 u104 104),(R Z6276 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u57 Z3034 57),Z7148,(R u57 Z3034 57),(R u57 Z3034 57)⟩,Z4419⟩,⟨⟨(R u120 Z1223 120),Z5593,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2198,Z6524,Z2198,Z2198⟩,⟨Z3375,Z7470,Z3375,Z3375⟩,(R Z4832 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4870 u76 76) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1369,Z5630,Z1369,Z1369⟩,⟨Z2257,(R Z6636 u104 104),Z2257,Z2257⟩,⟨Z3445,(R Z7547 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z387,(R (R Z5152 u20 20) u84 84),Z387,Z387⟩,⟨(R u79 Z1598 79),(R Z5813 u107 107),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2572,(R (R Z6843 u28 28) u104 104),Z2572,Z2572⟩,Z3708⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5283 u107 107),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨Z1782,Z6112,Z1782,Z1782⟩,⟨(R u119 Z2862 119),Z7049,(R u119 Z2862 119),(R u119 Z2862 119)⟩,Z3883⟩,⟨⟨(R (R Z1070 u69 69) u87 87),Z5509,(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6352,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R Z3123 u128 128),(R (R Z7252 u28 28) u104 104),(R Z3123 u128 128),(R Z3123 u128 128)⟩,Z4643⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5064 u20 20) u84 84) u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5668,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2318 u46 46),Z6713,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3527,Z7639,Z3527,Z3527⟩⟩,⟨⟨(R u14 Z453 14),(R (R Z5179 u20 20) u84 84),(R u14 Z453 14),(R u14 Z453 14)⟩,⟨Z1646,Z5956,Z1646,Z1646⟩,⟨(R Z2612 u118 118),(R Z6875 u104 104),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3759⟩,⟨⟨Z811,Z5421,Z811,Z811⟩,⟨Z1822,Z6184,Z1822,Z1822⟩,⟨(R u121 Z2950 121),Z7074,(R u121 Z2950 121),(R u121 Z2950 121)⟩,(R Z4047 u76 76)⟩,⟨⟨(R Z1102 u30 30),Z5543,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2095 57),(R Z6410 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),(R (R Z7357 u28 28) u104 104),(R u126 Z3209 126),(R u126 Z3209 126)⟩,(R (R (R Z4762 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5100 u20 20) u84 84),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1484,Z5703,Z1484,Z1484⟩,⟨Z2401,(R Z6759 u104 104),Z2401,Z2401⟩,⟨Z3570,(R (R Z7749 u28 28) u104 104),Z3570,Z3570⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),Z5221,(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1700 65),Z5998,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2666,Z6895,Z2666,Z2666⟩,Z3801⟩,⟨⟨(R u26 Z882 26),Z5442,(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1838,Z6242,Z1838,Z1838⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7108 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,Z4315⟩,⟨⟨(R u7 Z1132 7),Z5565,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2166,Z6472,Z2166,Z2166⟩,⟨Z3326,(R Z7445 u28 28),Z3326,Z3326⟩,(R Z4807 u76 76)⟩⟩,⟨⟨⟨(R u102 Z292 102),(R (R Z5121 u20 20) u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨Z1560,Z5778,Z1560,Z1560⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),Z6789,(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3633,(R Z7810 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R Z625 u15 15),Z5248,(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1746,Z6042,Z1746,Z1746⟩,⟨(R Z2716 u84 84),Z6939,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3861⟩,⟨⟨Z943,(R Z5476 u107 107),Z943,Z943⟩,⟨(R Z1870 u104 104),Z6300,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u121 Z3055 121),Z7154,(R u121 Z3055 121),(R u121 Z3055 121)⟩,Z4447⟩,⟨⟨(R u57 (R u26 Z1242 26) 57),(R Z5608 u107 107),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨Z2214,(R Z6546 u28 28),Z2214,Z2214⟩,⟨Z3384,(R Z7480 u104 104),Z3384,Z3384⟩,(R Z4837 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4877 u76 76),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1376,Z5641,Z1376,Z1376⟩,⟨(R u48 Z2261 48),Z6644,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3455,(R Z7557 u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5157 u20 20) u84 84) u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5827,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2581 u58 58),Z6856,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3715⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z5290,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨Z1790,(R Z6131 u28 28),Z1790,Z1790⟩,⟨(R u57 Z2938 57),Z7060,(R u57 Z2938 57),(R u57 Z2938 57)⟩,(R (R (R Z3979 u20 20) u76 76) u84 84)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z5515,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,⟨(R u7 Z1981 7),Z6360,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7293,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩,Z4715⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5069 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5674 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2325,Z6731,Z2325,Z2325⟩,⟨Z3534,(R Z7733 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z489 u76 76) u78 78) u90 90),(R (R Z5185 u20 20) u84 84),(R (R (R Z489 u76 76) u78 78) u90 90),(R (R (R Z489 u76 76) u78 78) u90 90)⟩,⟨(R Z1656 u128 128),Z5968,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R Z2635 u55 55),Z6881,(R Z2635 u55 55),(R Z2635 u55 55)⟩,Z3764⟩,⟨⟨(R u65 Z840 65),Z5426,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1826,(R Z6196 u28 28),Z1826,Z1826⟩,⟨(R u121 Z2954 121),Z7079,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R Z4135 u20 20) u84 84)⟩,⟨⟨Z1107,Z5549,Z1107,Z1107⟩,⟨(R u121 Z2119 121),Z6422,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3233 u55 55) u64 64),Z7399,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩,(R (R (R Z4767 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R Z5105 u20 20) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84),(R (R (R (R Z188 u67 67) u72 72) u76 76) u84 84)⟩,⟨Z1496,(R Z5756 u107 107),Z1496,Z1496⟩,⟨(R u48 Z2407 48),(R Z6769 u28 28),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3594,(R (R Z7754 u28 28) u104 104),Z3594,Z3594⟩⟩,⟨⟨Z551,(R Z5226 u107 107),Z551,Z551⟩,⟨Z1706,(R Z6010 u104 104),Z1706,Z1706⟩,⟨Z2680,Z6899,Z2680,Z2680⟩,Z3809⟩,⟨⟨Z909,Z5448,Z909,Z909⟩,⟨Z1848,(R Z6254 u28 28),Z1848,Z1848⟩,⟨(R u57 Z3020 57),(R Z7129 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4339⟩,⟨⟨(R u7 Z1143 7),Z5580,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2177,Z6500,Z2177,Z2177⟩,⟨Z3351,(R Z7450 u28 28),Z3351,Z3351⟩,(R (R Z4817 u76 76) u107 107)⟩⟩,⟨⟨⟨(R u7 Z310 7),(R (R Z5126 u20 20) u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R Z1574 u15 15),Z5785,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R u57 Z2512 57),Z6799,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3645,(R Z7823 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R (R Z650 u69 69) u78 78),Z5254,(R (R Z650 u69 69) u78 78),(R (R Z650 u69 69) u78 78)⟩,⟨Z1752,Z6060,Z1752,Z1752⟩,⟨Z2744,Z6947,Z2744,Z2744⟩,Z3866⟩,⟨⟨(R (R Z967 u67 67) u84 84),Z5482,(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1893 u38 38),(R Z6312 u28 28),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z3071,Z7167,Z3071,Z3071⟩,Z4491⟩,⟨⟨(R u121 Z1274 121),Z5613,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2245,(R Z6558 u28 28),Z2245,Z2245⟩,⟨Z3390,(R Z7491 u28 28),Z3390,Z3390⟩,(R Z4843 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4860 u76 76),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z1282 u90 90),(R Z5620 u107 107),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2250,(R Z6584 u104 104),Z2250,Z2250⟩,⟨Z3428,(R Z7522 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5133 u20 20) u84 84),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1583,(R Z5802 u107 107),Z1583,Z1583⟩,⟨(R u121 Z2542 121),Z6818,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3661,Z7830,Z3661,Z3661⟩⟩,⟨⟨(R (R u14 Z673 14) u30 30),Z5272,(R (R u14 Z673 14) u30 30),(R (R u14 Z673 14) u30 30)⟩,⟨(R u102 Z1757 102),(R Z6084 u104 104),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R Z2770 u118 118),(R Z6982 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3876⟩,⟨⟨Z1044,Z5497,Z1044,Z1044⟩,⟨Z1914,Z6328,Z1914,Z1914⟩,⟨Z3105,Z7200,Z3105,Z3105⟩,Z4583⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4894 u76 76),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1388,Z5648,Z1388,Z1388⟩,⟨(R (R (R Z2291 u76 76) u107 107) u112 112),(R Z6674 u104 104),(R (R (R Z2291 u76 76) u107 107) u112 112),(R (R (R Z2291 u76 76) u107 107) u112 112)⟩,⟨Z3501,(R Z7590 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5164 u20 20) u84 84) u107 107),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1634,Z5856,Z1634,Z1634⟩,⟨Z2590,(R Z6864 u104 104),Z2590,Z2590⟩,Z3733⟩,⟨⟨Z758,Z5302,Z758,Z758⟩,⟨(R (R Z1815 u67 67) u107 107),Z6154,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u57 Z2943 57),Z7066,(R u57 Z2943 57),(R u57 Z2943 57)⟩,(R Z4003 u76 76)⟩,⟨⟨Z1083,Z5522,Z1083,Z1083⟩,⟨(R u7 Z1995 7),Z6376,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7301,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,(R (R (R Z4753 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5090 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1470 u30 30),Z5681,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2344,Z6741,Z2344,Z2344⟩,⟨Z3550,(R Z7739 u28 28),Z3550,Z3550⟩⟩,⟨⟨Z503,Z5210,Z503,Z503⟩,⟨(R u1 Z1666 1),Z5980,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2648,Z6888,Z2648,Z2648⟩,Z3782⟩,⟨⟨(R u65 Z851 65),Z5433,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1831,(R Z6216 u104 104),Z1831,Z1831⟩,⟨(R u121 Z2959 121),Z7087,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4171 u20 20) u84 84)⟩,⟨⟨Z1116,(R Z5555 u107 107),Z1116,Z1116⟩,⟨Z2151,Z6438,Z2151,Z2151⟩,⟨(R u119 Z3257 119),(R Z7406 u104 104),(R u119 Z3257 119),(R u119 Z3257 119)⟩,(R (R Z4775 u76 76) u107 107)⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z5111 u20 20) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨(R u126 Z1535 126),Z5763,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R (R Z2448 u103 103) u107 107) u112 112),Z6780,(R (R (R Z2448 u103 103) u107 107) u112 112),(R (R (R Z2448 u103 103) u107 107) u112 112)⟩,⟨Z3613,(R Z7764 u28 28),Z3613,Z3613⟩⟩,⟨⟨Z561,Z5235,Z561,Z561⟩,⟨(R Z1735 u38 38),Z6018,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u120 Z2697 120),Z6925,(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3837⟩,⟨⟨(R (R Z916 u84 84) u90 90),Z5465,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1859,Z6268,Z1859,Z1859⟩,⟨(R u57 Z3031 57),(R Z7135 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩,Z4399⟩,⟨⟨(R (R Z1205 u20 20) u56 56),(R Z5589 u107 107),(R (R Z1205 u20 20) u56 56),(R (R Z1205 u20 20) u56 56)⟩,⟨Z2188,(R Z6516 u104 104),Z2188,Z2188⟩,⟨Z3359,Z7465,Z3359,Z3359⟩,(R Z4828 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4866 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5626,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨(R u48 Z2254 48),(R Z6612 u104 104),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3439,Z7539,Z3439,Z3439⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5148 u20 20) u84 84) u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u79 Z1591 79),(R Z5809 u107 107),(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨Z2556,(R Z6840 u28 28),Z2556,Z2556⟩,⟨Z3691,Z7849,Z3691,Z3691⟩⟩,⟨⟨(R (R (R u14 Z678 14) u30 30) u46 46),(R Z5277 u107 107),(R (R (R u14 Z678 14) u30 30) u46 46),(R (R (R u14 Z678 14) u30 30) u46 46)⟩,⟨Z1768,Z6108,Z1768,Z1768⟩,⟨(R u120 (R u119 Z2852 119) 120),Z7038,(R u120 (R u119 Z2852 119) 120),(R u120 (R u119 Z2852 119) 120)⟩,Z3880⟩,⟨⟨Z1056,Z5504,Z1056,Z1056⟩,⟨(R u102 Z1959 102),Z6338,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R Z3118 u128 128),(R Z7238 u28 28),(R Z3118 u128 128),(R Z3118 u128 128)⟩,(R Z4619 u107 107)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5060 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1392,Z5664,Z1392,Z1392⟩,⟨Z2295,(R Z6684 u104 104),Z2295,Z2295⟩,⟨Z3519,(R Z7594 u28 28),Z3519,Z3519⟩⟩,⟨⟨Z440,(R (R Z5170 u20 20) u84 84),Z440,Z440⟩,⟨Z1640,Z5864,Z1640,Z1640⟩,⟨(R Z2608 u118 118),(R Z6869 u104 104),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3741⟩,⟨⟨(R u48 (R u14 Z774 14) 48),Z5312,(R u48 (R u14 Z774 14) 48),(R u48 (R u14 Z774 14) 48)⟩,⟨Z1819,Z6172,Z1819,Z1819⟩,⟨(R u57 Z2947 57),Z7071,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4027 u76 76)⟩,⟨⟨Z1095,Z5530,Z1095,Z1095⟩,⟨Z2083,Z6392,Z2083,Z2083⟩,⟨(R u126 Z3199 126),Z7314,(R u126 Z3199 126),(R u126 Z3199 126)⟩,(R (R (R Z4758 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5096 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1476,Z5696,Z1476,Z1476⟩,⟨(R u126 Z2380 126),Z6749,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3566,(R Z7745 u28 28),Z3566,Z3566⟩⟩,⟨⟨(R Z518 u15 15),Z5216,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u65 Z1694 65),(R Z5990 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u119 Z2657 119),Z6892,(R u119 Z2657 119),(R u119 Z2657 119)⟩,Z3787⟩,⟨⟨Z859,Z5438,Z859,Z859⟩,⟨Z1835,Z6228,Z1835,Z1835⟩,⟨(R u121 Z2963 121),Z7092,(R u121 Z2963 121),(R u121 Z2963 121)⟩,Z4215⟩,⟨⟨(R Z1126 u118 118),Z5561,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6456 u28 28),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3319,(R Z7424 u28 28),Z3319,Z3319⟩,(R Z4803 u76 76)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5117 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1554,Z5774,Z1554,Z1554⟩,⟨(R u48 Z2472 48),Z6785,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3618,Z7801,Z3618,Z3618⟩⟩,⟨⟨(R Z572 u28 28),Z5243,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1741,Z6032,Z1741,Z1741⟩,⟨(R u120 Z2704 120),Z6933,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3858⟩,⟨⟨(R Z940 u20 20),Z5472,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z1866 u104 104),Z6284,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u121 Z3045 121),Z7149,(R u121 Z3045 121),(R u121 Z3045 121)⟩,Z4431⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u87 87),Z5594,(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨Z2207,Z6528,Z2207,Z2207⟩,⟨Z3378,Z7471,Z3378,Z3378⟩,(R Z4833 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4872 u76 76) u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1370,Z5631,Z1370,Z1370⟩,⟨Z2258,Z6638,Z2258,Z2258⟩,⟨Z3451,Z7548,Z3451,Z3451⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5153 u20 20) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1601 u87 87),(R Z5816 u107 107),(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2573,(R Z6844 u28 28),Z2573,Z2573⟩,Z3710⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R Z5284 u107 107),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1787,Z6115,Z1787,Z1787⟩,⟨(R u119 (R (R Z2877 u87 87) u103 103) 119),Z7051,(R u119 (R (R Z2877 u87 87) u103 103) 119),(R u119 (R (R Z2877 u87 87) u103 103) 119)⟩,Z3884⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z5511,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6354,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨Z3124,(R Z7253 u28 28),Z3124,Z3124⟩,Z4647⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5065 u20 20) u84 84),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5670,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨(R Z2319 u46 46),Z6715,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3530,(R (R Z7692 u28 28) u104 104),Z3530,Z3530⟩⟩,⟨⟨(R u26 Z456 26),(R (R Z5181 u20 20) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1649,Z5958,Z1649,Z1649⟩,⟨Z2613,(R Z6876 u104 104),Z2613,Z2613⟩,Z3760⟩,⟨⟨(R u1 Z814 1),(R Z5422 u107 107),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1823,Z6188,Z1823,Z1823⟩,⟨(R u121 Z2951 121),Z7075,(R u121 Z2951 121),(R u121 Z2951 121)⟩,(R (R Z4121 u20 20) u84 84)⟩,⟨⟨Z1103,Z5545,Z1103,Z1103⟩,⟨(R u57 Z2097 57),(R Z6412 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R (R u126 (R Z3210 u118 118) 126) u128 128),Z7375,(R (R u126 (R Z3210 u118 118) 126) u128 128),(R (R u126 (R Z3210 u118 118) 126) u128 128)⟩,(R (R (R Z4763 u20 20) u76 76) u84 84)⟩⟩,⟨⟨⟨Z163,(R (R Z5101 u20 20) u84 84),Z163,Z163⟩,⟨Z1487,Z5707,Z1487,Z1487⟩,⟨(R u48 Z2402 48),Z6760,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3589,(R Z7750 u28 28),Z3589,Z3589⟩⟩,⟨⟨Z547,Z5222,Z547,Z547⟩,⟨(R u65 Z1701 65),Z6000,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2668,(R Z6896 u104 104),Z2668,Z2668⟩,Z3803⟩,⟨⟨(R u26 Z884 26),Z5444,(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1842,Z6244,Z1842,Z1842⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z7118 u28 28),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,Z4319⟩,⟨⟨(R u7 Z1135 7),Z5573,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2171,(R Z6476 u104 104),Z2171,Z2171⟩,⟨Z3333,(R Z7446 u28 28),Z3333,Z3333⟩,(R Z4809 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z294 u69 69) u72 72) u78 78),(R (R Z5122 u20 20) u84 84),(R (R (R Z294 u69 69) u72 72) u78 78),(R (R (R Z294 u69 69) u72 72) u78 78)⟩,⟨Z1564,Z5779,Z1564,Z1564⟩,⟨(R (R u48 (R Z2480 u46 46) 48) u64 64),Z6791,(R (R u48 (R Z2480 u46 46) 48) u64 64),(R (R u48 (R Z2480 u46 46) 48) u64 64)⟩,⟨Z3635,Z7812,Z3635,Z3635⟩⟩,⟨⟨(R u79 Z638 79),(R Z5249 u107 107),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨(R u102 Z1749 102),Z6044,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2719,(R Z6941 u104 104),Z2719,Z2719⟩,Z3862⟩,⟨⟨Z958,(R Z5477 u107 107),Z958,Z958⟩,⟨Z1871,Z6304,Z1871,Z1871⟩,⟨(R u121 Z3057 121),(R Z7163 u104 104),(R u121 Z3057 121),(R u121 Z3057 121)⟩,Z4461⟩,⟨⟨(R u57 (R u26 Z1244 26) 57),Z5609,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨Z2242,(R (R Z6550 u28 28) u104 104),Z2242,Z2242⟩,⟨Z3385,(R Z7481 u104 104),Z3385,Z3385⟩,(R Z4839 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4879 u76 76),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1378,Z5642,Z1378,Z1378⟩,⟨Z2262,Z6648,Z2262,Z2262⟩,⟨Z3456,(R Z7568 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z5159 u20 20) u84 84) u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5831,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2582 u58 58),(R Z6858 u104 104),(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3716⟩,⟨⟨(R u79 (R u71 Z748 71) 79),Z5291,(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨Z1791,(R Z6132 u28 28),Z1791,Z1791⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z3983 u76 76)⟩,⟨⟨Z1076,Z5516,Z1076,Z1076⟩,⟨(R u7 Z1984 7),(R Z6364 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7294,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩,Z4719⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5071 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R Z5675 u107 107),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2330,Z6732,Z2330,Z2330⟩,⟨Z3545,(R Z7734 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R (R Z5186 u20 20) u84 84),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1657 u128 128),Z5970,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2643,Z6884,Z2643,Z2643⟩,Z3775⟩,⟨⟨(R u65 Z843 65),Z5427,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1827,Z6200,Z1827,Z1827⟩,⟨(R u121 Z2955 121),Z7080,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R Z4139 u20 20) u84 84)⟩,⟨⟨Z1108,Z5550,Z1108,Z1108⟩,⟨(R u121 Z2126 121),Z6424,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3234 u64 64),Z7400,(R Z3234 u64 64),(R Z3234 u64 64)⟩,(R Z4770 u76 76)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z5106 u20 20) u84 84) u107 107),(R (R (R Z189 u67 67) u72 72) u76 76),(R (R (R Z189 u67 67) u72 72) u76 76)⟩,⟨Z1497,(R Z5757 u107 107),Z1497,Z1497⟩,⟨Z2413,Z6772,Z2413,Z2413⟩,⟨Z3595,(R (R Z7759 u28 28) u104 104),Z3595,Z3595⟩⟩,⟨⟨Z553,Z5227,Z553,Z553⟩,⟨Z1712,(R Z6012 u104 104),Z1712,Z1712⟩,⟨(R (R Z2689 u20 20) u56 56),Z6918,(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z3823⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5449,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1852,(R Z6256 u28 28),Z1852,Z1852⟩,⟨(R u57 Z3021 57),(R Z7130 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4371⟩,⟨⟨(R u7 Z1146 7),Z5582,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2183,Z6506,Z2183,Z2183⟩,⟨Z3352,(R Z7451 u28 28),Z3352,Z3352⟩,(R Z4818 u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5128 u20 20) u84 84),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1578 u15 15),Z5788,(R Z1578 u15 15),(R Z1578 u15 15)⟩,⟨(R u57 Z2518 57),(R Z6801 u104 104),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3647,(R Z7824 u104 104),Z3647,Z3647⟩⟩,⟨⟨(R u14 Z653 14),Z5256,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1753,(R Z6062 u28 28),Z1753,Z1753⟩,⟨(R Z2745 u55 55),Z6953,(R Z2745 u55 55),(R Z2745 u55 55)⟩,Z3868⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),Z5486,(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z1894 u38 38),Z6314,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z3092 u58 58) u64 64),Z7168,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,Z4507⟩,⟨⟨(R u121 Z1276 121),Z5615,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2246,(R Z6560 u28 28),Z2246,Z2246⟩,⟨Z3422,Z7508,Z3422,Z3422⟩,(R Z4844 u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29463 ok29463)
