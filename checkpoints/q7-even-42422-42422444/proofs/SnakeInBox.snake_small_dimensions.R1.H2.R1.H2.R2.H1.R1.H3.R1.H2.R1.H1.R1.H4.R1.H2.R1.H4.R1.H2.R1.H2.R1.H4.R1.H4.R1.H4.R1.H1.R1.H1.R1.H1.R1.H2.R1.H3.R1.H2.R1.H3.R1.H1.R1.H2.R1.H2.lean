import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1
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
private def s23769 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 119858981978166) (lf 57349) (lf 57349)) (node (lf 1333088032240467976) (lf 7231871349203642138632) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 1728659) (lf 3162411)) (node (node (lf 684626317392527492) (lf 1008926169741606952) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1387172460461588500) (lf 882806691430170636) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 69825498701915) (lf 3440993)) (node (node (lf 1204243) (lf 918834387595395126) (lf 1204243) (lf 1204243)) (node (lf 1441187619047604256) (lf 108863999754262) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 139654017433774) (lf 12214255627)) (node (node (lf 12819112095) (lf 101166210834470) (lf 12819112095) (lf 12819112095)) (node (lf 99739700883462732043010058) (lf 909828290939273254) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 17249067201) (lf 9060679782))) (node (node (node (lf 1597573) (lf 15033172040) (lf 1597573) (lf 1597573)) (node (lf 11068532859376786243596) (lf 909828288926007304) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 1728711) (lf 3359031)) (node (node (lf 9887797105876965343236) (lf 7822338316140471222316) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1107989974287311014) (lf 7305631310497920057364) (lf 1107989974287311014) (lf 1107989974287311014)) (lf 9371954918371161129118) (lf 3391859)) (node (node (lf 46732801122309) (lf 119854821228616) (lf 46732801122309) (lf 46732801122309)) (node (lf 9445602263833815416992) (lf 7305658335394219212826) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 1859795) (lf 983051)) (node (node (lf 123708011454609) (lf 6051198663690790535176) (lf 123708011454609) (lf 123708011454609)) (node (lf 44535388872717) (lf 7453367408067613327408) (lf 44535388872717) (lf 44535388872717)) (lf 3383707) (lf 83566373699608))) (node (node (node (lf 1409392645) (lf 14228062292) (lf 1409392645) (lf 1409392645)) (node (lf 16040468655) (lf 8191264170624869285896) (lf 16040468655) (lf 16040468655)) (lf 104576584825608357357961290) (lf 3227975)) (node (node (lf 1187975) (lf 94566053920812) (lf 1187975) (lf 1187975)) (node (lf 104466222563482) (lf 891813891221798932) (lf 104466222563482) (lf 104466222563482)) (lf 7181492323) (lf 3473789)) (node (node (lf 1253401) (lf 1144026463994691660) (lf 1253401) (lf 1253401)) (node (lf 8338874188302428700867) (lf 101165807829024) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 2023607) (lf 94567060521004)) (node (node (lf 11476983971) (lf 101164196741128) (lf 11476983971) (lf 11476983971)) (node (lf 6376005711) (lf 7305793463174249873470) (lf 6376005711) (lf 6376005711)) (lf 3260687) (lf 15033172008))) (node (node (node (lf 73735) (lf 954857684640038952) (lf 73735) (lf 73735)) (node (lf 106114751766673) (lf 7453151215494289850380) (lf 106114751766673) (lf 106114751766673)) (lf 999919527894007962) (lf 3293521)) (node (node (lf 2214731789) (lf 116556286296116) (lf 2214731789) (lf 2214731789)) (node (lf 17114341567) (lf 101165807435798) (lf 17114341567) (lf 17114341567)) (lf 61030076604459) (lf 123154362793995)) (node (node (lf 10404368998033136959498) (lf 1008926171352268890) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 56629748359235) (lf 891813892295540772) (lf 56629748359235) (lf 56629748359235)) (lf 69826438225983) (lf 918839886160166976)) (node (node (lf 30239321546787) (lf 8781343808202534502408) (lf 30239321546787) (lf 30239321546787)) (lf 53331750363153) (lf 3277083) (lf 139649520484396)))) (node (node (node (node (lf 548869) (lf 12214796342) (lf 548869) (lf 548869)) (node (lf 1342096881098178570) (lf 8191102041038283653128) (lf 1342096881098178570) (lf 1342096881098178570)) (lf 51132995624981) (lf 3326251)) (node (node (lf 83572548509830) (lf 918828887084269612) (lf 83572548509830) (lf 83572548509830)) (node (lf 65424633159703) (lf 7305793435686459179020) (lf 65424633159703) (lf 65424633159703)) (lf 140202833862875) (lf 3457383)) (node (node (lf 1812127763) (lf 954863183406465078) (lf 1812127763) (lf 1812127763)) (node (lf 106115691389089) (lf 104458973855766) (lf 106115691389089) (lf 106115691389089)) (lf 17181819056) (lf 13691314252)) (node (node (lf 14966841503) (lf 5903588682303826657288) (lf 14966841503) (lf 14966841503)) (node (lf 120410282221763) (lf 7305793449980110340134) (lf 120410282221763) (lf 120410282221763)) (lf 3187075) (lf 10200875032))) (node (node (node (lf 1204363) (lf 17046683720) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 7231979435594699227144) (lf 103915728511141) (lf 103915728511141)) (lf 14967005383) (lf 3244351)) (node (node (lf 112711552868493) (lf 954857685848326188) (lf 112711552868493) (lf 112711552868493)) (node (lf 12886417590) (lf 6493992585651732906004) (lf 12886417590) (lf 12886417590)) (lf 53332555735073) (lf 3408249)) (node (node (lf 83572884127876) (lf 8043735291414593568844) (lf 83572884127876) (lf 83572884127876)) (node (lf 5033746499) (lf 7305649331493499338784) (lf 5033746499) (lf 5033746499)) (lf 991349) (lf 100059182333963)) (node (node (lf 1008911880453079184) (lf 7010429355525432049672) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 121509793849541) (lf 999895880608383024) (lf 121509793849541) (lf 121509793849541)) (lf 3260681) (lf 918817894920978456))) (node (node (node (lf 4630683653) (lf 14630715482) (lf 4630683653) (lf 4630683653)) (node (lf 12819226791) (lf 8781650052977196253192) (lf 12819226791) (lf 12819226791)) (lf 122610379350219) (lf 3457353)) (node (node (lf 1302667) (lf 7114129460) (lf 1302667) (lf 1302667)) (node (lf 1581245) (lf 7305793440084505690132) (lf 1581245) (lf 1581245)) (lf 1859749) (lf 3383707)) (node (node (lf 18143619751945) (lf 8265123246295321624660) (lf 18143619751945) (lf 18143619751945)) (node (lf 46734412161093) (lf 891800692518862880) (lf 46734412161093) (lf 46734412161093)) (lf 25233924212) (lf 119852807651339)) (node (node (lf 15235113123) (lf 909801896485765128) (lf 15235113123) (lf 15235113123)) (node (lf 7449731147) (lf 8191264203610218119236) (lf 7449731147) (lf 7449731147)) (lf 3195157) (lf 17046683688))) (node (node (node (lf 1122439) (lf 119852807651368) (lf 1122439) (lf 1122439)) (node (lf 864788446912544912) (lf 76971182833676) (lf 864788446912544912) (lf 864788446912544912)) (lf 6241869901) (lf 3473749)) (node (node (lf 3288473609) (lf 119853881704500) (lf 3288473609) (lf 3288473609)) (node (lf 12819292335) (lf 999887084514967574) (lf 12819292335) (lf 12819292335)) (lf 109412288176132714901618730) (lf 83565568262155)) (node (node (lf 1302559) (lf 119854821359706) (lf 1302559) (lf 1302559)) (node (lf 12027736546106405347334) (lf 7305766427282834440228) (lf 12027736546106405347334) (lf 12027736546106405347334)) (lf 14093884496544365527102) (lf 9060565064)) (node (node (lf 10847144904496058220550) (lf 828750301493461000) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 12396644407632502259728) (lf 3326241) (lf 13690830900)))) (node (node (node (node (lf 286739) (lf 123158187999296) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 828759097586614280) (lf 11611234467) (lf 11611234467)) (lf 12544308438262509764628) (lf 3244337)) (node (node (lf 352267) (lf 94564845518892) (lf 352267) (lf 352267)) (node (lf 105015777091763) (lf 101165002047508) (lf 105015777091763) (lf 105015777091763)) (lf 140202833862863) (lf 3457387)) (node (node (lf 12013707411) (lf 1144014369366786102) (lf 12013707411) (lf 12013707411)) (node (lf 106115557171361) (lf 108857020432406) (lf 106115557171361) (lf 106115557171361)) (lf 974899) (lf 14227767307)) (node (node (lf 53330676293649) (lf 828739306377019400) (lf 53330676293649) (lf 53330676293649)) (node (lf 981896882577490058) (lf 909818389563260966) (lf 981896882577490058) (lf 981896882577490058)) (lf 3260675) (lf 105563317338136))) (node (node (node (lf 1597587) (lf 13691043916) (lf 1597587) (lf 1597587)) (node (lf 846773498580123812) (lf 7453367386077380771848) (lf 846773498580123812) (lf 846773498580123812)) (lf 1745049) (lf 3408193)) (node (node (lf 7527046280383705464964) (lf 8265123224305089069100) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12886417560) (lf 828753600833699860) (lf 12886417560) (lf 12886417560)) (lf 1585320401323032608) (lf 3506553)) (node (node (lf 116558232961156) (lf 954875279242330188) (lf 116558232961156) (lf 116558232961156)) (node (lf 13624713411) (lf 7453232291282698944544) (lf 13624713411) (lf 13624713411)) (lf 8523817079) (lf 116557292929064)) (node (node (lf 2617548835) (lf 666607517010395144) (lf 2617548835) (lf 2617548835)) (node (lf 120960038027460) (lf 107764488208452) (lf 120960038027460) (lf 120960038027460)) (lf 3195149) (lf 11543085096))) (node (node (node (lf 13221568645) (lf 139653010145376) (lf 13221568645) (lf 13221568645)) (node (lf 35737416605737) (lf 6051198665889813790732) (lf 35737416605737) (lf 35737416605737)) (lf 122610245066955) (lf 3244363)) (node (node (lf 1433735) (lf 1008918473160097844) (lf 1433735) (lf 1433735)) (node (lf 69823350956087) (lf 891794095449096212) (lf 69823350956087) (lf 69823350956087)) (lf 56631493189671) (lf 3506559)) (node (node (lf 12416393365) (lf 1008922871609426004) (lf 12416393365) (lf 12416393365)) (node (lf 13758931139) (lf 828753601907441700) (lf 13758931139) (lf 13758931139)) (lf 1007725) (lf 9060679732)) (node (node (lf 29140078370853) (lf 5903651732698609958920) (lf 29140078370853) (lf 29140078370853)) (node (lf 13893198023) (lf 909835981749305414) (lf 13893198023) (lf 13893198023)) (lf 3227927) (lf 11543314476))) (node (node (node (lf 40133852209157) (lf 100062403674152) (lf 40133852209157) (lf 40133852209157)) (node (lf 3557187603) (lf 720652911562194956) (lf 3557187603) (lf 3557187603)) (lf 15101305051) (lf 3391835)) (node (node (lf 5436219409) (lf 123153356161076) (lf 5436219409) (lf 5436219409)) (node (lf 17114325151) (lf 101166210138134) (lf 17114325151) (lf 17114325151)) (lf 1957999) (lf 83571944243224)) (node (node (lf 6375612447) (lf 123153356243040) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 8191246171619522560036) (lf 44535120453701) (lf 44535120453701)) (lf 140203773386943) (lf 116557293076564)) (node (node (lf 100066766635142) (lf 7453205256490795139080) (lf 100066766635142) (lf 100066766635142)) (lf 6107586627) (lf 3162407) (lf 835636)))) (node (node (node (node (lf 1106053) (lf 139650862661696) (lf 1106053) (lf 1106053)) (node (lf 26941055131661) (lf 8191147077034557440008) (lf 26941055131661) (lf 26941055131661)) (lf 14832803989) (lf 3424565)) (node (node (lf 1400971) (lf 8043600165833586163756) (lf 1400971) (lf 1400971)) (node (lf 855785096552530086) (lf 999880487445118996) (lf 855785096552530086) (lf 855785096552530086)) (lf 14967070879) (lf 3309935)) (node (node (lf 945853788618653843) (lf 112158239719496) (lf 945853788618653843) (lf 945853788618653843)) (node (lf 141300197630113) (lf 122052099571734) (lf 141300197630113) (lf 141300197630113)) (lf 111830139851395718072385586) (lf 835595)) (node (node (lf 123705863954585) (lf 8781280757807751200776) (lf 123705863954585) (lf 123705863954585)) (node (lf 44535388921869) (lf 909820588586516522) (lf 44535388921869) (lf 44535388921869)) (lf 3416479) (lf 10201382936))) (node (node (node (lf 872488965) (lf 119860995244116) (lf 872488965) (lf 872488965)) (node (lf 846773498580074636) (lf 7453376393276635529224) (lf 846773498580074636) (lf 846773498580074636)) (lf 1794139) (lf 3195205)) (node (node (lf 253969) (lf 9371927868729675431980) (lf 253969) (lf 253969)) (node (lf 12819259547) (lf 7453250299084138692628) (lf 12819259547) (lf 12819259547)) (lf 15101304993) (lf 3375485)) (node (node (lf 84022336846697872777953286) (lf 981896877006602316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 14161600707) (lf 792721500716531744) (lf 14161600707) (lf 14161600707)) (lf 8523800631) (lf 7113867275)) (node (node (lf 11208532131) (lf 720650709317632008) (lf 11208532131) (lf 11208532131)) (node (lf 120960037978252) (lf 1071965575314260038) (lf 120960037978252) (lf 120960037978252)) (lf 3326221) (lf 589864))) (node (node (node (lf 11074183301) (lf 983146) (lf 11074183301) (lf 11074183301)) (node (lf 1369129474381414416) (lf 828743704692031500) (lf 1369129474381414416) (lf 1369129474381414416)) (lf 999920078253867210) (lf 3457357)) (node (node (lf 1695919) (lf 1144026463994478644) (lf 1695919) (lf 1695919)) (node (lf 1432213954964668446) (lf 999880487445594132) (lf 1432213954964668446) (lf 1432213954964668446)) (lf 13208400242012121219142) (lf 100064618266635)) (node (node (lf 828750302635262088) (lf 1144030862041202772) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 13758931077) (lf 828759099465662500) (lf 13758931077) (lf 13758931077)) (lf 2105533) (lf 1008906381149601846)) (node (node (lf 11611185315) (lf 7231817306008113594376) (lf 11611185315) (lf 11611185315)) (lf 16040714439) (lf 3490073) (lf 123156845821996))) (node (node (node (lf 79791760533807327459983364) (lf 981896874993221672) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1466531) (lf 7305658327697637818380) (lf 1466531) (lf 1466531)) (lf 15101305037) (lf 3277151)) (node (node (lf 10805715081) (lf 139646433312820) (lf 10805715081) (lf 10805715081)) (node (lf 1581121) (lf 93463857414166) (lf 1581121) (lf 1581121)) (lf 1648378493627318350) (lf 327691)) (node (node (lf 4228112407) (lf 666607519896076296) (lf 4228112407) (lf 4228112407)) (node (lf 1477224663142137864) (lf 792724799251415078) (lf 1477224663142137864) (lf 1477224663142137864)) (lf 1153061708313116862) (lf 123154362843232)) (node (node (lf 22542605918217) (lf 828752500516749320) (lf 22542605918217) (lf 22542605918217)) (lf 14295916739) (lf 3309863) (lf 105565330604086))))) (node (node (node (node (node (lf 90117) (lf 123157516910646) (lf 90117) (lf 90117)) (node (lf 1333091880732508168) (lf 7305658325498614562824) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 14698569923) (lf 3195179)) (node (node (lf 684626317392527492) (lf 119853881704488) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1499191) (lf 891813890684928012) (lf 1499191) (lf 1499191)) (lf 69825498701903) (lf 3490145)) (node (node (lf 1543675923) (lf 9371864823832450269238) (lf 1543675923) (lf 1543675923)) (node (lf 175926222913568) (lf 12348686358) (lf 175926222913568) (lf 175926222913568)) (lf 2105583) (lf 12214951990)) (node (node (lf 14966595743) (lf 107759991914564) (lf 14966595743) (lf 14966595743)) (node (lf 99740291179273090748661770) (lf 101166210482214) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 2105569) (lf 9329115238))) (node (node (node (lf 1204359) (lf 835656) (lf 1204359) (lf 1204359)) (node (lf 97318390292645) (lf 101164197216264) (lf 97318390292645) (lf 97318390292645)) (lf 1827015) (lf 3424567)) (node (node (lf 81000834017446539126980612) (lf 918828890037256236) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1107989974220161190) (lf 7453205263087864905748) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1843297) (lf 3424627)) (node (node (lf 10182981044251920580612) (lf 139646433280072) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1597507) (lf 891813891624452122) (lf 1597507) (lf 1597507)) (lf 1859763) (lf 1138808)) (node (node (lf 864779649745617040) (lf 6124985639985762959368) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 100344827939109294114947140) (lf 882802289357127728) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 3178761) (lf 83567715975192))) (node (node (node (lf 2483134469) (lf 139652204838996) (lf 2483134469) (lf 2483134469)) (node (lf 11745452199) (lf 8781559980984648679432) (lf 11745452199) (lf 11745452199)) (lf 104576584825608357357961242) (lf 3260743)) (node (node (lf 1302673) (lf 100063611633716) (lf 1302673) (lf 1302673)) (node (lf 104466222497946) (lf 101165002522644) (lf 104466222497946) (lf 104466222497946)) (lf 1859779) (lf 3506557)) (node (node (lf 18143619768341) (lf 112158239965260) (lf 18143619768341) (lf 18143619768341)) (node (lf 1613893) (lf 7305766425083811184672) (lf 1613893) (lf 1613893)) (lf 206716307161204) (lf 94567329103916)) (node (node (lf 12013854883) (lf 855758700152012808) (lf 12013854883) (lf 12013854883)) (node (lf 7449747535) (lf 882809985938522174) (lf 7449747535) (lf 7449747535)) (lf 3293455) (lf 835624))) (node (node (node (lf 188423) (lf 100059182432296) (lf 188423) (lf 188423)) (node (lf 12953460909) (lf 666609716033650700) (lf 12953460909) (lf 12953460909)) (lf 1810525) (lf 3342673)) (node (node (lf 3288473613) (lf 1144030862041055284) (lf 3288473613) (lf 3288473613)) (node (lf 140200686117047) (lf 891800691847462934) (lf 140200686117047) (lf 140200686117047)) (lf 109412288176133265261609034) (lf 9060532235)) (node (node (lf 14698143899) (lf 9371954915616207143002) (lf 14698143899) (lf 14698143899)) (node (lf 56630151028807) (lf 909828290805055524) (lf 56630151028807) (lf 56630151028807)) (lf 14093884496544902529118) (lf 1008911878707740736)) (node (node (lf 56628540153895) (lf 6051252706886319079432) (lf 56628540153895) (lf 56628540153895)) (lf 101553310987325458780586000) (lf 3178785) (lf 12214255668)))) (node (node (node (node (lf 155659) (lf 139650191573046) (lf 155659) (lf 155659)) (node (lf 10994736873683535806474) (lf 7453250292487068925960) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 12544308438262509879364) (lf 3391789)) (node (node (lf 1138699) (lf 954857684640104492) (lf 1138699) (lf 1138699)) (node (lf 11437512784544503578662) (lf 882782498147827724) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 15101321423) (lf 3359083)) (node (node (lf 3422740499) (lf 9371900852629469298742) (lf 3422740499) (lf 3422740499)) (node (lf 141300197744825) (lf 891820483057057814) (lf 141300197744825) (lf 141300197744825)) (lf 1007735) (lf 13690830859)) (node (node (lf 1318945) (lf 6051162634893771505672) (lf 1318945) (lf 1318945)) (node (lf 8043708269824413548682) (lf 7453367402570055188518) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 3195139) (lf 94568200896536))) (node (node (node (lf 1335435) (lf 116561923440716) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 7305766411889671651336) (lf 97318390243469) (lf 97318390243469)) (lf 16577716423) (lf 3277119)) (node (node (lf 112711552835717) (lf 954857686116761644) (lf 112711552835717) (lf 112711552835717)) (node (lf 105565532897432) (lf 828752501322055700) (lf 105565532897432) (lf 105565532897432)) (lf 1585320401457348688) (lf 3424633)) (node (node (lf 954846693886673028) (lf 8265096220299510841420) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 5570617411) (lf 738678305187987488) (lf 5570617411) (lf 5570617411)) (lf 958549) (lf 4832165899)) (node (node (lf 8265006124671624741008) (lf 7231790284410349322248) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 112713566560397) (lf 891817192172601406) (lf 112713566560397) (lf 112713566560397)) (lf 3293449) (lf 9371900836136794882072))) (node (node (node (lf 9463472261) (lf 15033221216) (lf 9463472261) (lf 9463472261)) (node (lf 16040452263) (lf 666609712141336588) (lf 16040452263) (lf 16040452263)) (lf 122610379350171) (lf 3490121)) (node (node (lf 1433739) (lf 8053653556) (lf 1433739) (lf 1433739)) (node (lf 1548461) (lf 7453367392674450538516) (lf 1548461) (lf 1548461)) (lf 15235326117) (lf 3408255)) (node (node (lf 1261025489527668744) (lf 981901273845153876) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 97926090784102505085681668) (lf 8191246169420499304480) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 1040507) (lf 123154362794036)) (node (node (lf 8338730055520019054755) (lf 74772159578120) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 6375989319) (lf 999906875724660804) (lf 6375989319) (lf 6375989319)) (lf 3227925) (lf 11543150636))) (node (node (node (lf 1368199) (lf 123151745187880) (lf 1368199) (lf 1368199)) (node (lf 1466419) (lf 7453178237092054122508) (lf 1466419) (lf 1466419)) (lf 6510321749) (lf 3490133)) (node (node (lf 5435957257) (lf 119854821228596) (lf 5435957257) (lf 5435957257)) (node (lf 12819292319) (lf 101166075904022) (lf 12819292319) (lf 12819292319)) (lf 7315742797) (lf 918817895927611416)) (node (node (lf 2214846491) (lf 1144034160576118874) (lf 2214846491) (lf 2214846491)) (node (lf 12027736546106338197510) (lf 7305793448880598712356) (lf 12027736546106338197510) (lf 12027736546106338197510)) (lf 141304358756543) (lf 9329115208)) (node (node (lf 10847144912192639614982) (lf 7010483398720960593928) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 1728595) (lf 3178789) (lf 14227767348)))) (node (node (node (node (lf 548883) (lf 12885737536) (lf 548883) (lf 548883)) (node (lf 783720904639398026) (lf 7231916385199915925512) (lf 783720904639398026) (lf 783720904639398026)) (lf 14295916741) (lf 3309873)) (node (node (lf 614411) (lf 94565113954348) (lf 614411) (lf 614411)) (node (lf 101717107957927) (lf 891794094777614356) (lf 101717107957927) (lf 101717107957927)) (lf 140202833862815) (lf 3506539)) (node (node (lf 14161191059) (lf 954868680964603968) (lf 14161191059) (lf 14161191059)) (node (lf 106115557105825) (lf 999907975236206614) (lf 106115557105825) (lf 106115557105825)) (lf 1007699) (lf 14630871130)) (node (node (lf 10625612834976808763408) (lf 7231754255613330292744) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 981897982089117834) (lf 999890383050244134) (lf 981897982089117834) (lf 981897982089117834)) (lf 3318163) (lf 10201137176))) (node (node (node (lf 1597603) (lf 13691076684) (lf 1597603) (lf 1597603)) (node (lf 792728653582860428) (lf 882780299124572168) (lf 792728653582860428) (lf 792728653582860428)) (lf 1843353) (lf 3440961)) (node (node (lf 918828891648401546) (lf 981879283612598316) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819341491) (lf 7305658332095684329492) (lf 12819341491) (lf 12819341491)) (lf 15101321437) (lf 3539321)) (node (node (lf 116558434312324) (lf 9371900864724097204300) (lf 116558434312324) (lf 116558434312324)) (node (lf 14161584323) (lf 747685504442744864) (lf 14161584323) (lf 14161584323)) (lf 8121147495) (lf 123154362794024)) (node (node (lf 2885984291) (lf 8191020976244990836744) (lf 2885984291) (lf 2885984291)) (node (lf 112713499443340) (lf 909835988728627270) (lf 112713499443340) (lf 112713499443340)) (lf 3244301) (lf 426024))) (node (node (node (lf 10000375941) (lf 868454) (lf 10000375941) (lf 10000375941)) (node (lf 26941055115281) (lf 6124985642184786214924) (lf 26941055115281) (lf 26941055115281)) (lf 122610245066907) (lf 3293515)) (node (node (lf 1695879) (lf 112157031759924) (lf 1695879) (lf 1695879)) (node (lf 69823350956063) (lf 8191246162823429537812) (lf 69823350956063) (lf 69823350956063)) (lf 65428391780423) (lf 3539327)) (node (node (lf 10805780617) (lf 1008922872817385556) (lf 10805780617) (lf 10805780617)) (node (lf 14295802051) (lf 7305658340891777351716) (lf 14295802051) (lf 14295802051)) (lf 893021) (lf 9329115188)) (node (node (lf 29139809902597) (lf 6125012661583527231496) (lf 29139809902597) (lf 29139809902597)) (node (lf 14966972619) (lf 8191264204709729747014) (lf 14966972619) (lf 14966972619)) (lf 3277079) (lf 112161729380396))) (node (node (node (lf 40134925950981) (lf 954868679756480552) (lf 40134925950981) (lf 40134925950981)) (node (lf 1499315) (lf 7305649320498383061004) (lf 1499315) (lf 1499315)) (lf 14832853205) (lf 3440987)) (node (node (lf 9731940489) (lf 1144037459110920244) (lf 9731940489) (lf 9731940489)) (node (lf 140200551833775) (lf 891803990382395414) (lf 140200551833775) (lf 140200551833775)) (lf 69826438324327) (lf 83571944390680)) (node (node (lf 2080595991) (lf 1144037459111116896) (lf 2080595991) (lf 2080595991)) (node (lf 40136939708425) (lf 828755801064947750) (lf 40136939708425) (lf 40136939708425)) (lf 1153061708850118878) (lf 116557293224020)) (node (node (lf 100067236438150) (lf 720650712538939400) (lf 100067236438150) (lf 100067236438150)) (lf 6107586579) (lf 3211559) (lf 868404)))) (node (node (node (node (lf 1138821) (lf 13690830920) (lf 1138821) (lf 1138821)) (node (lf 24741897609229) (lf 855785093397463048) (lf 24741897609229) (lf 24741897609229)) (lf 14295802005) (lf 3473717)) (node (node (lf 1663115) (lf 819749698234925100) (lf 1663115) (lf 1663115)) (node (lf 9076653869361651925158) (lf 693635711844433940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 140202699612367) (lf 3342703)) (node (node (lf 1220629) (lf 1144026463994478664) (lf 1220629) (lf 1220629)) (node (lf 9445602264933595545776) (lf 7305631313796454940698) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 2023651) (lf 868359)) (node (node (lf 106113677861009) (lf 666607513118081032) (lf 106113677861009) (lf 106113677861009)) (node (lf 42336231399437) (lf 891813893100847152) (lf 42336231399437) (lf 42336231399437)) (lf 3449251) (lf 10201415704))) (node (node (node (lf 1409359877) (lf 123159530176596) (lf 1409359877) (lf 1409359877)) (node (lf 11879702699) (lf 891787498379329544) (lf 11879702699) (lf 11879702699)) (lf 51133398212635) (lf 3342661)) (node (node (lf 647199) (lf 1008900881376870444) (lf 647199) (lf 647199)) (node (lf 12819194011) (lf 828759098391920660) (lf 12819194011) (lf 12819194011)) (lf 17248821409) (lf 3391869)) (node (node (lf 10256524826167014998022) (lf 1008918473562914892) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15235342531) (lf 882806692772347936) (lf 15235342531) (lf 15235342531)) (lf 7986798647) (lf 9060679720)) (node (node (lf 11476967587) (lf 738665108095549448) (lf 11476967587) (lf 11476967587)) (node (lf 1695823) (lf 111063023091786) (lf 1695823) (lf 1695823)) (lf 3162383) (lf 13690830888))) (node (node (node (lf 13221666949) (lf 17046683754) (lf 13221666949) (lf 13221666949)) (node (lf 1369129474381381648) (lf 7010429357724455305228) (lf 1369129474381381648) (lf 1369129474381381648)) (lf 999920078253867162) (lf 3178833)) (node (node (lf 7600842271574581133446) (lf 981901273039798324) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12953575607) (lf 891797393312530454) (lf 12953575607) (lf 12953575607)) (lf 13208400242012121219110) (lf 112159246352395)) (node (node (lf 1269787) (lf 1144030862041235540) (lf 1269787) (lf 1269787)) (node (lf 14295801989) (lf 7305703376888051138596) (lf 14295801989) (lf 14295801989)) (lf 1810621) (lf 100064618659894)) (node (node (lf 11611185285) (lf 7305604282303086018568) (lf 11611185285) (lf 11611185285)) (lf 16040845519) (lf 3162395) (lf 11543560236))) (node (node (node (lf 79791760605864921497911300) (lf 112158239719464) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1466515) (lf 7453232280287582666764) (lf 1466515) (lf 1466515)) (lf 14832804045) (lf 3318163)) (node (node (lf 11879456905) (lf 139646433427508) (lf 11879456905) (lf 11879456905)) (node (lf 35738356162593) (lf 891809487940616214) (lf 35738356162593) (lf 35738356162593)) (lf 1648386740300070990) (lf 11543085067)) (node (node (lf 6375596055) (lf 81371712847892) (lf 6375596055) (lf 6375596055)) (node (lf 1663051) (lf 855785095410728998) (lf 1663051) (lf 1663051)) (lf 1148553160883421374) (lf 123154362990688)) (node (node (lf 26940786663433) (lf 738665111048454152) (lf 26940786663433) (lf 26940786663433)) (lf 14295916691) (lf 3326247) (lf 12214403126))))) (node (node (node (node (node (lf 155653) (lf 12214648886) (lf 155653) (lf 155653)) (node (lf 1333091880732491784) (lf 7453232278088559411208) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 14698569875) (lf 3244331)) (node (node (lf 79174032212100) (lf 123153356161064) (lf 79174032212100) (lf 79174032212100)) (node (lf 30239992635415) (lf 909828289194442764) (lf 30239992635415) (lf 30239992635415)) (lf 12913153249393756454942) (lf 3514795)) (node (node (lf 1812111379) (lf 8043735279319965663286) (lf 1812111379) (lf 1812111379)) (node (lf 106115691421881) (lf 122058139484182) (lf 106115691421881) (lf 106115691421881)) (lf 1958065) (lf 12885426187)) (node (node (lf 12819095707) (lf 107760394567748) (lf 12819095707) (lf 12819095707)) (node (lf 113813212455107) (lf 999900283486847014) (lf 113813212455107) (lf 113813212455107)) (lf 2105537) (lf 9329115242))) (node (node (node (lf 1335431) (lf 868424) (lf 1335431) (lf 1335431)) (node (lf 103915728511147) (lf 999900281473581064) (lf 103915728511147) (lf 103915728511147)) (lf 2023647) (lf 3522871)) (node (node (lf 95117487743109) (lf 8043735273822407524396) (lf 95117487743109) (lf 95117487743109)) (node (lf 106115288719513) (lf 720657309608706068) (lf 106115288719513) (lf 106115288719513)) (lf 53332690051105) (lf 3252619)) (node (node (lf 117108257235091) (lf 8053932104) (lf 117108257235091) (lf 117108257235091)) (node (lf 4765294659) (lf 882790194729222170) (lf 4765294659) (lf 4765294659)) (lf 1728691) (lf 17046683659)) (node (node (lf 1008894837821472912) (lf 6493920521460625080328) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 100344237589254090412032012) (lf 891809488611885104) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3211529) (lf 7822284261949826400280))) (node (node (node (lf 4630618117) (lf 123159932829786) (lf 4630618117) (lf 4630618117)) (node (lf 12819226795) (lf 999873890375827464) (lf 12819226795) (lf 12819226795)) (lf 104576584825608357357895706) (lf 3293511)) (node (node (lf 1433745) (lf 954868679756480564) (lf 1433745) (lf 1433745)) (node (lf 103366039781530) (lf 999900282278887444) (lf 103366039781530) (lf 103366039781530)) (lf 1859747) (lf 3539325)) (node (node (lf 13745439023113) (lf 1144026463994724428) (lf 13745439023113) (lf 13745439023113)) (node (lf 42336097181763) (lf 7305793446681575456800) (lf 42336097181763) (lf 42336097181763)) (lf 206716307161204) (lf 9060286516)) (node (node (lf 15235080355) (lf 882780298318888968) (lf 15235080355) (lf 15235080355)) (node (lf 5302214727) (lf 891817185193279550) (lf 5302214727) (lf 5302214727)) (lf 3326223) (lf 868392))) (node (node (node (lf 319495) (lf 4832264232) (lf 319495) (lf 319495)) (node (lf 11879686289) (lf 8191020978444014092300) (lf 11879686289) (lf 11879686289)) (lf 6510321755) (lf 3391829)) (node (node (lf 5435957261) (lf 1008926169741606964) (lf 5435957261) (lf 5435957261)) (node (lf 140200686117039) (lf 909815090625380374) (lf 140200686117039) (lf 140200686117039)) (lf 109412288176133265261609002) (lf 10201653272)) (node (node (lf 14698111123) (lf 119854821326938) (lf 14698111123) (lf 14698111123)) (node (lf 12027628456416746422278) (lf 101166076264484) (lf 12027628456416746422278) (lf 12027628456416746422278)) (lf 14093884496544902529086) (lf 105562176946240)) (node (node (lf 56628540137507) (lf 6125039683181291503624) (lf 56628540137507) (lf 56628540137507)) (lf 12396576851988690042896) (lf 3211553) (lf 12885426228)))) (node (node (node (node (lf 286731) (lf 112163071557696) (lf 286731) (lf 286731)) (node (lf 1342130965958639626) (lf 765686708812726280) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 12544308438262509879316) (lf 3178801)) (node (node (lf 106507) (lf 981879282806980652) (lf 106507) (lf 106507)) (node (lf 11437512784544503578646) (lf 891789697402585100) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 17114603743) (lf 3391851)) (node (node (lf 5570224147) (lf 981884782378696758) (lf 5570224147) (lf 5570224147)) (node (lf 106115691323553) (lf 909834881834975254) (lf 106115691323553) (lf 106115691323553)) (lf 974947) (lf 13691347020)) (node (node (lf 53330676293663) (lf 6124949611188743929864) (lf 53330676293663) (lf 53330676293663)) (node (lf 927853687049044106) (lf 882796791798988838) (lf 927853687049044106) (lf 927853687049044106)) (lf 3227907) (lf 10200973336))) (node (node (node (lf 1597579) (lf 119860458373196) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 855758701360300040) (lf 103915728511117) (lf 103915728511117)) (lf 135254830104774) (lf 3309887)) (node (node (lf 774698310208405636) (lf 954857687056285740) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12416630936) (lf 7305649324896429572116) (lf 12416630936) (lf 12416630936)) (lf 1585320401457348640) (lf 3449251)) (node (node (lf 116558434312338) (lf 954875278034370636) (lf 116558434312338) (lf 116558434312338)) (node (lf 6644359235) (lf 828753601639006240) (lf 6644359235) (lf 6644359235)) (lf 958517) (lf 9328721960)) (node (node (lf 1008911880453030032) (lf 7305577260705321746440) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 121509793849485) (lf 891820490707484740) (lf 121509793849485) (lf 121509793849485)) (lf 3326217) (lf 981868289704280088))) (node (node (node (lf 10000343173) (lf 15033253984) (lf 10000343173) (lf 10000343173)) (node (lf 16040583343) (lf 5682263784414951669772) (lf 16040583343) (lf 16040583343)) (lf 121510733439179) (lf 3162443)) (node (node (lf 1695883) (lf 954875276826345524) (lf 1695883) (lf 1695883)) (node (lf 12953559213) (lf 882786896194338836) (lf 12953559213) (lf 12953559213)) (lf 1613989) (lf 3441023)) (node (node (lf 10805780629) (lf 981901275053113428) (lf 10805780629) (lf 10805780629)) (node (lf 11953832472922519257092) (lf 909815091028377632) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1007723) (lf 123154631229492)) (node (node (lf 1351717) (lf 999873890375352328) (lf 1351717) (lf 1351717)) (node (lf 7449731143) (lf 1071964470836330564) (lf 7449731143) (lf 7449731143)) (lf 3162391) (lf 100067101294636))) (node (node (node (lf 1630343) (lf 8053489704) (lf 1630343) (lf 1630343)) (node (lf 3691421747) (lf 828750301761896460) (lf 3691421747) (lf 3691421747)) (lf 6510321741) (lf 3539285)) (node (node (lf 3288604689) (lf 123152148201524) (lf 3288604689) (lf 3288604689)) (node (lf 17114325175) (lf 891802890870751254) (lf 17114325175) (lf 17114325175)) (lf 7315742765) (lf 954846692946640920)) (node (node (lf 2214846487) (lf 1144034160576233562) (lf 2214846487) (lf 2214846487)) (node (lf 13893165251) (lf 7453376408669798318116) (lf 13893165251) (lf 13893165251)) (lf 140204310388959) (lf 112159515148364)) (node (node (lf 819750800901554310) (lf 7231844327605877866504) (lf 819750800901554310) (lf 819750800901554310)) (lf 6107603027) (lf 3195173) (lf 14630469684)))) (node (node (node (node (lf 548899) (lf 12885770304) (lf 548899) (lf 548899)) (node (lf 1417261) (lf 7305703361494888349704) (lf 1417261) (lf 1417261)) (lf 14295916693) (lf 3375413)) (node (node (lf 1155211) (lf 1144008871808237612) (lf 1155211) (lf 1155211)) (node (lf 105015777091751) (lf 909808493555531796) (lf 105015777091751) (lf 105015777091751)) (lf 14967070927) (lf 3244399)) (node (node (lf 12013756563) (lf 981890279936835648) (lf 12013756563) (lf 12013756563)) (node (lf 106115288670369) (lf 111056043720726) (lf 106115288670369) (lf 106115288670369)) (lf 1007667) (lf 15033491552)) (node (node (lf 10625756950164884619280) (lf 630578719991365640) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1679437) (lf 7453367404769078444074) (lf 1679437) (lf 1679437)) (lf 3326211) (lf 112160387203096))) (node (node (node (lf 7158066364012550996100) (lf 13691191372) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 846773498580123788) (lf 8191237149027105013768) (lf 846773498580123788) (lf 846773498580123788)) (lf 15101239449) (lf 3522881)) (node (node (lf 918828891447050372) (lf 981879283881033772) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819341467) (lf 747678907372978196) (lf 12819341467) (lf 12819341467)) (lf 17248821471) (lf 3187075)) (node (node (lf 30238247673875) (lf 8265123241897275113548) (lf 30238247673875) (lf 30238247673875)) (node (lf 15235326147) (lf 828759099197227040) (lf 15235326147) (lf 15235326147)) (lf 8121147447) (lf 9060532264)) (node (node (lf 3422855203) (lf 8781316786604770230280) (lf 3422855203) (lf 3422855203)) (node (lf 120960038027404) (lf 108863999836230) (lf 120960038027404) (lf 120960038027404)) (lf 3260685) (lf 12214255656))) (node (node (node (lf 11074117765) (lf 983142) (lf 11074117765) (lf 11074117765)) (node (lf 11215908654132547092496) (lf 6272559594774731063308) (lf 11215908654132547092496) (lf 11215908654132547092496)) (lf 122610245001371) (lf 3342667)) (node (node (lf 1433759) (lf 112157300195380) (lf 1433759) (lf 1433759)) (node (lf 1432179870104207390) (lf 909808493958610964) (lf 1432179870104207390) (lf 1432179870104207390)) (lf 61029808136231) (lf 83571943604235)) (node (node (lf 12416458905) (lf 9371954912317672259668) (lf 12416458905) (lf 12416458905)) (node (lf 14295867589) (lf 747687703466000420) (lf 14295867589) (lf 14295867589)) (lf 1711434936395595868) (lf 139646432870411)) (node (node (lf 29140078338053) (lf 6493947543058389352456) (lf 29140078338053) (lf 29140078338053)) (node (lf 16040714443) (lf 999907975236288582) (lf 16040714443) (lf 16040714443)) (lf 3293463) (lf 116559775957036))) (node (node (node (lf 40134926082057) (lf 105560230330408) (lf 40134926082057) (lf 40134926082057)) (node (lf 12282388643) (lf 738667310071709708) (lf 12282388643) (lf 12282388643)) (lf 14832853197) (lf 3490139)) (node (node (lf 10805715085) (lf 8053899316) (lf 10805715085) (lf 10805715085)) (node (lf 140200551833759) (lf 91264834125846) (lf 140200551833759) (lf 140200551833759)) (lf 69826438324303) (lf 1143997877296545816)) (node (node (lf 4228112411) (lf 139646433427562) (lf 4228112411) (lf 4228112411)) (node (lf 44535120453641) (lf 828759099599880230) (lf 44535120453641) (lf 44535120453641)) (lf 1153061708850118846) (lf 1008926172358901850)) (node (node (lf 819750800901554310) (lf 8191075019440519381000) (lf 819750800901554310) (lf 819750800901554310)) (lf 1745107) (lf 3227943) (lf 983092)))) (node (node (node (node (lf 1204357) (lf 14227767368) (lf 1204357) (lf 1204357)) (node (lf 26941055082509) (lf 882806691161735176) (lf 26941055082509) (lf 26941055082509)) (lf 990909030104334484) (lf 3506485)) (node (node (lf 1155085) (lf 8043645201829859950636) (lf 1155085) (lf 1155085)) (node (lf 1107989974287311026) (lf 6493974571253223391252) (lf 1107989974287311026) (lf 1107989974287311026)) (lf 17114587343) (lf 3482023)) (node (node (lf 46732801122323) (lf 116556286296136) (lf 46732801122323) (lf 46732801122323)) (node (lf 9445602264933595545760) (lf 8191075029336124031002) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 2023635) (lf 868363)) (node (node (lf 123705863905425) (lf 5682263782215928414216) (lf 123705863905425) (lf 123705863905425)) (node (lf 51132727140421) (lf 101166881570864) (lf 51132727140421) (lf 51132727140421)) (lf 3514795) (lf 10201530392))) (node (node (node (lf 2483101701) (lf 14227914836) (lf 2483101701) (lf 2483101701)) (node (lf 11879702695) (lf 8191246156226359771144) (lf 11879702695) (lf 11879702695)) (lf 52232909840411) (lf 3162439)) (node (node (lf 9961593097067841011718) (lf 1008900882584829996) (lf 9961593097067841011718) (lf 9961593097067841011718)) (node (lf 12013887643) (lf 792714903646765076) (lf 12013887643) (lf 12013887643)) (lf 1153045214564941984) (lf 3416479)) (node (node (lf 10256632915856673923078) (lf 1008918474770874444) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 14161633475) (lf 891813892027105312) (lf 14161633475) (lf 14161633475)) (lf 2089207) (lf 9329115176)) (node (node (lf 12013838499) (lf 747672307484508168) (lf 12013838499) (lf 12013838499)) (node (lf 5436465227) (lf 122058139484240) (lf 5436465227) (lf 5436465227)) (lf 3211535) (lf 14227767336))) (node (node (node (lf 13221798021) (lf 17046683768) (lf 13221798021) (lf 13221798021)) (node (lf 11879702701) (lf 7231790286609372577804) (lf 11879702701) (lf 11879702701)) (lf 999920078253801626) (lf 3211601)) (node (node (lf 1187857) (lf 1008922871206674484) (lf 1187857) (lf 1187857)) (node (lf 12953575599) (lf 84667764260886) (lf 12953575599) (lf 12953575599)) (lf 61030211084363) (lf 116557292929035)) (node (node (lf 1270031589404983306) (lf 1144030862041350228) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 954875284410613892) (lf 792723699739787300) (lf 954875284410613892) (lf 954875284410613892)) (lf 17181671612) (lf 100064887242806)) (node (node (lf 94569074278532) (lf 693629114774667272) (lf 94569074278532) (lf 94569074278532)) (lf 53331750412361) (lf 3195163) (lf 11543593004))) (node (node (node (lf 79791760605869320014209030) (lf 1008922871206674472) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1387172460461703204) (lf 747674509326467084) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1008927827197329612) (lf 3342687)) (node (node (lf 11879587985) (lf 100063611781174) (lf 11879587985) (lf 11879587985)) (node (lf 175926223028272) (lf 96762392346646) (lf 175926223028272) (lf 175926223028272)) (lf 17114718415) (lf 1105972)) (node (node (lf 6375858207) (lf 81372115501076) (lf 6375858207) (lf 6375858207)) (node (lf 58829979623499) (lf 882806693175001126) (lf 58829979623499) (lf 58829979623499)) (lf 2105599) (lf 1144037459715145824)) (node (node (lf 26940786647049) (lf 8191093033839028895752) (lf 26940786647049) (lf 26940786647049)) (lf 1794259) (lf 3457321) (lf 112162400469046))))) (node (node (node (node (node (lf 286725) (lf 12214681654) (lf 286725) (lf 286725)) (node (lf 1400875) (lf 747672310303211528) (lf 1400875) (lf 1400875)) (lf 1744981) (lf 3309867)) (node (node (lf 83572078723204) (lf 819749693805723692) (lf 83572078723204) (lf 83572078723204)) (node (lf 34638307581975) (lf 101164465651724) (lf 34638307581975) (lf 34638307581975)) (lf 15101321435) (lf 3408231)) (node (node (lf 3422724115) (lf 8265096208204882935862) (lf 3422724115) (lf 3422724115)) (node (lf 106115691389105) (lf 891817184522125334) (lf 106115691389105) (lf 106115691389105)) (lf 2105521) (lf 1105992)) (node (node (lf 14966579355) (lf 5460866824533992112136) (lf 14966579355) (lf 14966579355)) (node (lf 120410416455883) (lf 1071957877524906022) (lf 120410416455883) (lf 120410416455883)) (lf 3162371) (lf 139647305891960))) (node (node (node (lf 1597575) (lf 983112) (lf 1597575) (lf 1597575)) (node (lf 95119232770189) (lf 1071957875511640072) (lf 95119232770189) (lf 95119232770189)) (lf 2023623) (lf 3162431)) (node (node (lf 112709673787525) (lf 8265096202707324796972) (lf 112709673787525) (lf 112709673787525)) (node (lf 105565532897432) (lf 6272631656766815633428) (lf 105565532897432) (lf 105565532897432)) (lf 53332689952801) (lf 3375481)) (node (node (lf 117108257235077) (lf 139646433427528) (lf 117108257235077) (lf 117108257235077)) (node (lf 5033730115) (lf 828752502127362080) (lf 5033730115) (lf 5033730115)) (lf 135255098540210) (lf 9060122664)) (node (node (lf 1008911880453079192) (lf 828743704423596040) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 100344827939109294114897932) (lf 909823887121399856) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 3227913) (lf 83570937364504))) (node (node (node (lf 2483200005) (lf 14630600794) (lf 2483200005) (lf 2483200005)) (node (lf 16040452267) (lf 1071931485487497224) (lf 16040452267) (lf 16040452267)) (lf 104576584816600607743361050) (lf 3342663)) (node (node (lf 1695889) (lf 981890277923356724) (lf 1695889) (lf 1695889)) (node (lf 104465551409306) (lf 7305766418486741418004) (lf 104465551409306) (lf 104465551409306)) (lf 1859781) (lf 3359103)) (node (node (lf 18143619768329) (lf 1144026463994839116) (lf 18143619768329) (lf 18143619768329)) (node (lf 46734143692867) (lf 882793493264105504) (lf 46734143692867) (lf 46734143692867)) (lf 206716307161204) (lf 116553870114827)) (node (node (lf 12013887651) (lf 891787497707847688) (lf 12013887651) (lf 12013887651)) (node (lf 6375989323) (lf 8191246189211708604484) (lf 6375989323) (lf 6375989323)) (lf 3178773) (lf 983080))) (node (node (node (lf 581639) (lf 112155286732840) (lf 581639) (lf 581639)) (node (lf 12953460881) (lf 8781316788803793485836) (lf 12953460881) (lf 12953460881)) (lf 6241869909) (lf 3424597)) (node (node (lf 2214731785) (lf 119853613269044) (lf 2214731785) (lf 2214731785)) (node (lf 140200686117023) (lf 87966299193366) (lf 140200686117023) (lf 140200686117023)) (lf 109412288167125515646877738) (lf 83571943735320)) (node (node (lf 981871590588432522) (lf 1144034160576086106) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 98531217785703672605851654) (lf 1071957877390688292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 14093884496544902398014) (lf 1144019867529101376)) (node (node (lf 10846928731713944436742) (lf 6493974564656153624584) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 12396644407632502292496) (lf 3244321) (lf 589876)))) (node (node (node (node (lf 548875) (lf 116561118134336) (lf 548875) (lf 548875)) (node (lf 11745468587) (lf 8191120055436793167880) (lf 11745468587) (lf 11745468587)) (lf 12544308434414017740820) (lf 3211569)) (node (node (lf 221195) (lf 1008900880973856812) (lf 221195) (lf 221195)) (node (lf 11437512780695877238806) (lf 792714901499068436) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 15101321375) (lf 3441003)) (node (node (lf 10403094675) (lf 1008906380142968886) (lf 10403094675) (lf 10403094675)) (node (lf 106115557171377) (lf 107757508788246) (lf 106115557171377) (lf 106115557171377)) (lf 974931) (lf 14228185172)) (node (node (lf 53330676293657) (lf 6493884492663606050824) (lf 53330676293657) (lf 53330676293657)) (node (lf 981897982156300426) (lf 891803991053746214) (lf 981897982156300426) (lf 981897982156300426)) (lf 3252619) (lf 100065759117336))) (node (node (node (lf 1335443) (lf 123158993305676) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 8191210127429340741640) (lf 103915460010125) (lf 103915460010125)) (lf 1843413) (lf 3350935)) (node (node (lf 918813498284261508) (lf 9371900847131911159852) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 105565532897432) (lf 738671708118220820) (lf 105565532897432) (lf 105565532897432)) (lf 1585320401457250336) (lf 3473785)) (node (node (lf 954846693886673028) (lf 954875278302806092) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 13356277955) (lf 7305658338692754096160) (lf 13356277955) (lf 13356277955)) (lf 2023543) (lf 112159246352424)) (node (node (lf 1335331) (lf 7453151213295266594824) (lf 1335331) (lf 1335331)) (node (lf 121509793800333) (lf 909834889216999492) (lf 121509793800333) (lf 121509793800333)) (lf 3178765) (lf 83570937643032))) (node (node (node (lf 11074084997) (lf 15033368672) (lf 11074084997) (lf 11074084997)) (node (lf 1450033) (lf 5903624713299868942348) (lf 1450033) (lf 1450033)) (lf 121510733373595) (lf 3195211)) (node (node (lf 1302663) (lf 981896874993221684) (lf 1302663) (lf 1302663)) (node (lf 1564735) (lf 7453376399873705295892) (lf 1564735) (lf 1564735)) (lf 15168209060) (lf 3473791)) (node (node (lf 10268876937) (lf 9371927890719907987540) (lf 10268876937) (lf 10268876937)) (node (lf 11953868503918762827780) (lf 999887084515360800) (lf 11953868503918762827780) (lf 11953868503918762827780)) (lf 1007707) (lf 9060532276)) (node (node (lf 29139809902627) (lf 1071931485487022088) (lf 29139809902627) (lf 29139809902627)) (node (lf 7449862223) (lf 8781650085962545086532) (lf 7449862223) (lf 7449862223)) (lf 3211543) (lf 105564659515436))) (node (node (node (lf 1122313) (lf 139646432870440) (lf 1122313) (lf 1122313)) (node (lf 3557187619) (lf 7305631306099873546252) (lf 3557187619) (lf 3557187619)) (lf 6241820749) (lf 3359067)) (node (node (lf 5436088337) (lf 123152416636980) (lf 5436088337) (lf 5436088337)) (node (lf 17114325167) (lf 90165322481686) (lf 17114325167) (lf 17114325167)) (lf 7315497005) (lf 1008889888475185176)) (node (node (lf 4228128799) (lf 123153356210272) (lf 4228128799) (lf 4228128799)) (node (lf 113263053914246) (lf 891802891542118436) (lf 113263053914246) (lf 113263053914246)) (lf 140204310388927) (lf 1008922873824018516)) (node (node (lf 95668720124038) (lf 7305631303900850290696) (lf 95668720124038) (lf 95668720124038)) (lf 5704933443) (lf 3227941) (lf 15033172020)))) (node (node (node (node (lf 77978150488493595035746308) (lf 12885884992) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26941055131685) (lf 792708306576998408) (lf 26941055131685) (lf 26941055131685)) (lf 14832804037) (lf 3391797)) (node (node (lf 1269899) (lf 7822239236948668891180) (lf 1269899) (lf 1269899)) (node (lf 135802102669479) (lf 81369229344788) (lf 135802102669479) (lf 135802102669479)) (lf 17114587355) (lf 3285391)) (node (node (lf 14161240211) (lf 954875276826345544) (lf 14161240211) (lf 14161240211)) (node (lf 141300197695665) (lf 999910174259494934) (lf 141300197695665) (lf 141300197695665)) (lf 679987) (lf 1106022)) (node (node (lf 87046201075363972919787536) (lf 8190984947447971807240) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 44535388921925) (lf 891806190077001770) (lf 44535388921925) (lf 44535388921925)) (lf 3350935) (lf 119856968712216))) (node (node (node (lf 1089541) (lf 139651667968076) (lf 1089541) (lf 1089541)) (node (lf 846771849111306380) (lf 8781532959386884407304) (lf 846771849111306380) (lf 846771849111306380)) (lf 15034122392) (lf 3547567)) (node (node (lf 139275) (lf 981879284820557868) (lf 139275) (lf 139275)) (node (lf 12819259563) (lf 6494019607249497178132) (lf 12819259563) (lf 12819259563)) (lf 15101321377) (lf 3219847)) (node (node (lf 30238650343447) (lf 981896875798642764) (lf 30238650343447) (lf 30238650343447)) (node (lf 13624729795) (lf 7305703374689027883040) (lf 13624729795) (lf 13624729795)) (lf 8523800679) (lf 9328967720)) (node (node (lf 2886000675) (lf 693629111150755848) (lf 2886000675) (lf 2886000675)) (node (lf 990904631520952460) (lf 999907981276201030) (lf 990904631520952460) (lf 990904631520952460)) (lf 3293453) (lf 12885426216))) (node (node (node (lf 13221601413) (lf 17046683750) (lf 13221601413) (lf 13221601413)) (node (lf 1369121227708629008) (lf 6493920523659648335884) (lf 1369121227708629008) (lf 1369121227708629008)) (lf 120410684874907) (lf 3391821)) (node (node (lf 1695903) (lf 112158239719476) (lf 1695903) (lf 1695903)) (node (lf 1432213955031851038) (lf 8191264177221939052564) (lf 1432213955031851038) (lf 1432213955031851038)) (lf 65427854647335) (lf 9060024331)) (node (node (lf 12416393353) (lf 116556286443604) (lf 12416393353) (lf 12416393353)) (node (lf 117111747289221) (lf 828755800930730020) (lf 117111747289221) (lf 117111747289221)) (lf 2105565) (lf 981884780365135883)) (node (node (lf 10773096719422698307588) (lf 828747002958528520) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14966972615) (lf 999910174259544138) (lf 14966972615) (lf 14966972615)) (lf 3326231) (lf 119858310889516))) (node (node (node (lf 79790579942186610048679940) (lf 8053653544) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12282388627) (lf 828753600296828940) (lf 12282388627) (lf 12282388627)) (lf 15101305045) (lf 3244383)) (node (node (lf 11879456909) (lf 139646433280052) (lf 11879456909) (lf 11879456909)) (node (lf 9371810785588483047582) (lf 909820588183601174) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 69826438291535) (lf 327687)) (node (node (lf 6375596059) (lf 666607519493423112) (lf 6375596059) (lf 6375596059)) (node (lf 44535120437257) (lf 7305703377987562766374) (lf 44535120437257) (lf 44535120437257)) (lf 1153061708849987774) (lf 119855827959898)) (node (node (lf 26940786663461) (lf 8781370829800298774536) (lf 26940786663461) (lf 26940786663461)) (lf 14698586323) (lf 3260711) (lf 17046683700)))) (node (node (node (node (lf 1335429) (lf 14630469704) (lf 1335429) (lf 1335429)) (node (lf 59926672416805) (lf 891813890416492552) (lf 59926672416805) (lf 59926672416805)) (lf 1827027) (lf 3522869)) (node (node (lf 9887652990688889487364) (lf 864785693569187884) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1107986675685277862) (lf 828750302298767380) (lf 1107986675685277862) (lf 1107986675685277862)) (lf 17114587295) (lf 3359091)) (node (node (lf 46732801155093) (lf 1144030862041055304) (lf 46732801155093) (lf 46732801155093)) (node (lf 9445602264933595480224) (lf 828753601236353050) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 2023603) (lf 1106040)) (node (node (lf 123708011454617) (lf 5903624711100845686792) (lf 123708011454617) (lf 123708011454617)) (node (lf 59928820162629) (lf 7305793455477668479024) (lf 59928820162629) (lf 59928820162629)) (lf 3547567) (lf 139648178307096))) (node (node (node (lf 4630585349) (lf 14227947604) (lf 4630585349) (lf 4630585349)) (node (lf 12819243183) (lf 909801896888844296) (lf 12819243183) (lf 12819243183)) (lf 50033349713947) (lf 3211591)) (node (node (lf 1187979) (lf 94566053888044) (lf 1187979) (lf 1187979)) (node (lf 104466222563498) (lf 882806691967041556) (lf 104466222563498) (lf 104466222563498)) (lf 1859683) (lf 3441021)) (node (node (lf 10256632915856606773254) (lf 112158239932492) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 15235375299) (lf 909828290536620064) (lf 15235375299) (lf 15235375299)) (lf 17114783927) (lf 94567328710700)) (node (node (lf 15235063971) (lf 792708304429301768) (lf 15235063971) (lf 15235063971)) (node (lf 5436465223) (lf 130854232637520) (lf 5436465223) (lf 5436465223)) (lf 3244303) (lf 14630469672))) (node (node (node (lf 1105927) (lf 94561490010152) (lf 1105927) (lf 1105927)) (node (lf 12953460911) (lf 7305577262904345001996) (lf 12953460911) (lf 12953460911)) (lf 990912328639266970) (lf 3244369)) (node (node (lf 1140957193) (lf 116555078336564) (lf 1140957193) (lf 1140957193)) (node (lf 12953575583) (lf 792721498568917014) (lf 12953575583) (lf 12953575583)) (lf 61030211084331) (lf 119855827861515)) (node (node (lf 10404368998033136959498) (lf 1008926170144309338) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1630279) (lf 855785095276511268) (lf 1630279) (lf 1630279)) (lf 2089087) (lf 105562444988480)) (node (node (lf 1368103) (lf 8191047997842755108872) (lf 1368103) (lf 1368103)) (lf 53331750395977) (lf 3244315) (lf 11543707692))) (node (node (node (lf 84122371432581) (lf 1144030862041055272) (lf 84122371432581) (lf 84122371432581)) (node (lf 1387172460461703188) (lf 7453250294686092181516) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1826911) (lf 3408225)) (node (node (lf 792721505079361672) (lf 918834386655871030) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 175926223028256) (lf 107764488110102) (lf 175926223028256) (lf 175926223028256)) (lf 17114718383) (lf 12214255623)) (node (node (lf 10805829787) (lf 101166210785318) (lf 10805829787) (lf 10805829787)) (node (lf 58829979639883) (lf 891813892429758502) (lf 58829979639883) (lf 58829979639883)) (lf 17249067233) (lf 9060565094)) (node (node (lf 1333091880732508196) (lf 828753600028393480) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 1728707) (lf 3522857) (lf 116560447045686))))))
set_option maxRecDepth 524288 in
private def p23769 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18bc31d467b8cf61a622c5c6b70b1518e635b86388bdb1adc2f645558d8a155235fc6c30aa91aee35d85548d3f1b042aa45958d7e155228cc69f0a31005e2ca80168b23164400b458d8b1a005a2c5c58b002d161e2c38016992b039c0308c94988701946214cdf82d6169a66ec0f3009602020f6c06b03d9307e04c8c1e983b026460e438b81360e2a05ac095016902c604a80b0871b026c1c6439181360e420fac06b03e907c603581f083e701ac0f942138132084a1b7c06d06dd02260348088815f025405740ad812a02b2059c0950165045e04b811682cf025c0b34bed809e2fb266dc051010533662bf855c992b325403b4cd7842a07722d3c08f020a057212dc5a70d4a184412d4c6f81d231ba66ac2cd0461334e07682fb04a933460fb8256999f196c1f34ccd830612dc0d246298ba218a2665c4a107fa117a316c67b0c5933262ab855b0635195631786548bb71ad42ed46978206050c09c46798372170612581ef80d607ba05ec0bd0b821a5c33c8484887f091c280408580d2013c042443b887e10ec5f14caf804a007c04245f18be2028a320c0910b1d16fe05e85bf0d4a19046574cb18c7a168a2ddc0bd196216ea2c9c0610126164c6594c3980b630e22dec0bd0c9e16f2663c63f0c9f1adc3274cc5813208ec06d438f81360e3a661c26501b5330618a81a28727026c1c94cbf80d608f406d4cbd82ea023c08482870b1d170e26a85c299770e541f24cb98072028a2e1c0bd0b8632de33d869909f532d611d850899670ef4030832906ea0d9a656ccad017932c635a865b07c932be030837506d132b62df8c7700f504ee0308147027517162e280bc97d3129c5f44cab8b7602f2622cc4503d11a8635e86a10a3132a60a88128994f01840fc803d00ed329663b86108bf3051c07381fb0bf1328e2e080bc989f129c1f445f980c231b433d85f903ce00440038c4e98db01842d585d518d932860308147027918ae34b862a98ab02f462a8196993f08541344c9d8ba2177a62bc017017a315c2c546078cf6181a64dc31f0561191e31786468be317c405e4c9980aa089c0dd81dc992f16f405e4be9817a0fa45f485ba992b31e40c94c9398ee16ca61dc06b1875082604882088bfb17f463fc52918fd17f62fe86ae9923094418145fd8d3a17f40ff4c8f8ba2179a646c26303b9322e331862f0b7116de303867b0b6d32263558632990f1fcc642c79b023e20fa0f6c23d03d915162a28c838aaa1aa435e86ba99031a742fe459d8b3a19aa61dc23d187531fe29885448d971b2c338c6bd0ce11aae35686aa98fb170c05e46658d7a19922ccc5990aa930be07a8c3c8d8f1b243638c2e8b2f03cc2cb46018d6a180263dc04f010d17d635285f498f3179c63bc6a50b4d31be03281fb18dd31d6031813a8b1f018c2c74c6f807601da2d8c6b70b611836306825697c714642aa8be30d3d180e35b860298cf01946374c63817a02842f8c5bb0d6a16ba2cbc09518c5164e32380bd0b2e17122c4c5f10bf216242c985a30c8a319a639c5bf0179319e633807a98e31a943204c6f836e07a2636c077000a04e2635cc6b017931a663480bc8ba31a942e84c6b8ba21a942df4c698b82174c09c458f817a16fc2c785d1027d096605e85c304b2184e2c9861298cf00241b34c6589e6224261ec0951879173635a85cc98c7012c0564c5380c6314a630c063007a039c0a38c5f80ee30fe05e8c3f0b45178634b85e09897312c2f84c5d8d6a17c2040c0690101177635b85dc8c7b1ad431e4c5b817a16fc2c7864106c9057e0af8c59817a177462bc6b70b79315661f85e298a70424628c0bd0b7e163c2e8813a989f04e403b8c4d8b9a312e35a85a28b931adc2e44bfb81362fea624c5930bf1311e365868d8d7a1a32622c5f9017a164c2e14c43836e079a620c2550c1b02f43068c3f8d6a16ea61ec053015930ee0dc81ec9873106c0974c378a62159461acbdf0a851ae6010803303b916862b286c70b42189635c85548b3f167c3124c3383860714293459d8b3a1ac2618c5330a8530be2988bfc985b1aa430bc6bd0c2d166e355859b0c660bf2615c1bf0069159e29c85668c431b243104bfd8a96159a30cc55517fa1862351c6a30a31199e35686668bb316742ec466f8d9219ba614c0fd04d1309e28c86730d5a1a8a612c2c1058609e41094c238d5a1862610c26704be036a60fc1c9048e084a60ec2430425306e23d8355076130662558c178d561ab43404c158a720b441454c13803a00c41ae4c11837a06ec1624c0f85820b14606c099037609141094c0b85c20b02043c069010d2f9e19b8be69813026c1e883370725301e2f886b50c19301616582c48c4f1ad43134c03818e035c0d24c018c86174e34b85d297ff0334069803497fb1ab435f41bf837a06fc2934bfb87a60e4a5fcc155086d2fde1ed80da97eb11e41da408381f201a40a9808297e7053421b4bf188f20ee20d6c0c1019e06a20d3c1ad0186069a5f7c0d503512fb603480fb01092fae034808497d31ad432d4be781360f441c54bd98aaa0bf435d86bd0c61166635f859b0c321aec2cc86a917b12f96234854f06fa13ac22085550cde2f8e36486b897c311e42ae4bdf8d4e2f7636486c6822f045c0b345498a5215222a3c5290a6a151a5edc3f907f600d25ecc5470a2209f22a1c5290a85) (q (ReplayFast.packedGroup 6 0x15226fcc3d5067e0e326fbc69109c5361e1648d868dfb1bf408f870e9beb01ac0f7802b01b537ce164855c9be30fd46f7c5410a4d37b602680869ba315046f5466d8a1e144433642e38a7e0b8c6e84deb87fa11646c0842c9bd3119424084409bcf015c05a4de596e62e042708b8697c714ec2608be29bc700ac0fa4de187be0d245d84ddf859a025404c826304693776136827e9bb719ec63e4dd9813602541da4dd787da10326eac09b012e11cc6ea466d881a09fc30f866c9bab0fdc22f4dd3803600ac0ee4dd18b0215da6aacd5509c9373e04d80971b9b0ff424b84609b9314d46e44dcb865236726e4c28d1b8f150c2cf86b2888712042214dc384fe187c6e14321859a098c1904d7d9afa102a6e2c55b0641370e35985429b83090c0e081ee9b7f313409c41c9847a36e20e3c1c70392149a6dec52703920b126ddc09118f936e60dc81ee8b0f01940d885869b6f0f2419484d506d50da626a83689b6b14dc2b24db381fa060c06d4abf95860ddc55f46c78d8e1a9a6d8c399072e297269bcd3706c936be1ec85729b5b03d45314dab86760dba6d4c039073202822dbc1b7013e16dc10445b58bc216d40504da782e604240ae4da58d061afa6d1c0eb077a31426d0c099048a036a6cfc103021229326cec58b0b4931460318c509b37040c6ccc173066a177c0ae4d9780ba00d2130c261059a36560548234995f32bc0f74d8187a2360254cca9908462a4a6c9c16d1b2331ac09e467f88d619fc2554d8f859e363610382be9b1710bc1ae4d8981ee02c2319cc230c65361e16d8d8584e60afa099c4770ab904b6099801d0259360e12282f69b030cdc1b74d7f80ae0eac198835c9afb19ac35f4d7b84da0b4417e8c1503ee09f26bcc48108ca12b26bbc3f7083935d61aa841c9ae715042164d7184da0b441464d6f8d3e1a442734d6d86aa133a6b5c541053935a633586b10a851a062c2855c8cff19fc34086650d56103428785429acb359413f4d67898a130c01a4d658a22150a6b1c3f708b135861fe845a998709746614d5f859615726a4c4671a91357627f80da9ab7322417f4d59856a15726abc53d0aed3556348869e9aa7155428585429aa3125c2bb4d4f8376084a6a6c5430d561a3a6a5c6730d56150a6a4c3ed088d15ee29e857a9a8f01943228c71189231cc00681e89a8b025407a80da9a8700740ee4d418ab60ec22f2c47508bd064e0c985e5013d34fe02b80ae99630e3c1c9833117e10d9e1b38cb100f534f6020806301c2027c34b8d3b8b9a16ba16ac2fb05a934e601f837306ce34de65880789a6b012c0574d338046059a698c4951a5f0ff422c445388a6045a696c0fb00a22faa695c179050e04e2694c3fd08e2121c22c4bd381ca01141d080a297a32f4c1e083cb17a12f4e5eb83bf17a52a8e0a281471545349e07e81a2962f2c541e08b169a4b03540d1422d845a157219cc33b0672149a18cc31906261572691c4fd0ae534861f68440989706c46538c4b03cd347e1e0864c9a3b0c3c2ae4d1b8a7a15fc24685769a3300e41bb83a100f2345e64980a09a2b16b433183e89a27141c2ae4d11845a02b2687c24104d1343625c855c9a1711ec2ae4d0985ee341e13982c497ef06245fb4d05864a0d92681c195014217962d885e497ef09345fb45cb8b9616ca680c5c9024531e663c819499ff1b2403b4cfd8742028267dc141010d33e62e98590845f08bc2ae4cf7991e064a185c30b0ab933d62b885008d931b242d14cf385060aa2678c32f06b933be32685c50b46191c03d8ced80120d92647cc8f18e9327663a86bd993a05822e3c1230d7a171a675c02503b933a610a80b099cf31dc03d4ce587b2338e197836e854f079c14182a699c30c941b34cb9842a02b2655c309054d318629e8572989f05cc0848c74988b015407a822f015930de2b8824d05ed1b262e6813a8d8b16cc19ac5d118e90cce19a83330a4d1b0e0bb864c8d8315fc29e848d0ae51af62e68c748d77188430a46b788d21a1235ac04d010117de2fb85d3027d0a862a082a285330a6428f82a08be302342f846ad80ca31122c9c3c50b25162603385888d4b05b463046a38782313a34bc16d0d2d04ee0b6813a8bf305b42fc469d811a32e234dc54b186d159e2a5856680f7018403d407780c201da03cc06100f101f6030807c89d3153427444e78a9a139a272c54d09c9138e2a684e2888b153c22244418a9e11020aec08f02b9079e03281e681470234051420b8122082a0b0c08f02c10d9e0338366813f023404f438381260e0a1b2c06706c90dae033836a86d3019c1b441eb80ca07aa0f4c06503d104fe031813e827b018c09e413980c604e21c0c0930701028604680a084ff14b413f42818a5a0a02207c52b081d10462958410881b14ac206427d8a5a09f2106c0910419158e2a58562888f153c22344438a9e110a205c52b081515962a585648ad3152c2b446998d5a1a8a311c6ad0c451a1635e86ba8caf1af432b460b8d7a182a2c6c6a50b1917be35285ee8b971a942e5464d8d6a32aa2c3c6b50b0d18de35a864c8c6b18dc31a461f8c6e187a2ffc6370bfd1a0e34286828ceb1a1433a466b8d0a19aa325c6850c951a4634e86908d131a7434446598d3a1962324c69d0c91146636485188d171b24345462f8c5e1a6a33ec62f0cf9198e31786628c77) (ReplayFast.packedGroup 6 0x5e40b9816d16862c6c5a58425083e0ae429346eb87be1bac21b86dd87ea11ec6ba466f8a62158a32ac1510dc916f61438d928abf057c034806d147a16f41ee83e10abe05040a88155135a27bc034806d138e194e0b68e308b7b01a40368093011e28e44ed84551385157e036815f00d2033c060855f034a27ba2afc06902be01b44e3816d086e0f741f087770efe26b2256c309035512a60aa81a48567054420d843682bf0f841ef83dd06ea0acc2c285030aae15f42af815f095a12a433744ad8872033c060806b00d2017c4ff8a09137a1154502809306520e0432a85c502da27940aa81aa89530ff421c8069095a115425489cf0ca62722256c0d1019e01b40348a49085a13542a082f7160a1d6a254c439095210c4256816d0b7a135438b45bd80d2017c5218093065216f41c044ad80d212b426a8a2702aa27da256c7810ee212b42a444a98872033c0608069086e06ac20d84a913ee27c4329c3291b6e331c1c044a989521b94034818f02861d943b3897912ee26d44d7853109aa0ca432984dd0a8919be1b8837507ba0f7c1f080cf018201a450e8a350cde115421883b103561bac3b0818f13d9057e1f083dd06ea0dc415985570ab216142be85030a0e157c21c80d3019e01a46b08ccb02be27143a089d882bf10e406780c100d2017c36e841b086206ac4cb89b9133626dc082808f02d6057a4cbc0690e8227444ce816d0eff040c0a18e428e83017c047810902e6057a36ec06b00d210dc6bf84cd028208e436e8741137a274c36fc08f0dbd1d060348e3d09aa26644f0808d0dbd1b763bf87710f021d042a6852b08d615242e1c4ed1905157e06980cf00d601a402f8027094228244e68a490abe277c04781730b8a191c1c98db71481157e06980cf094201a40358a0914921354036855f160a170c21685410eb5170e035851d0a4a0a8c3ad455f819e01a40358a091492135406980d1004e0aec17b8a0f050606dc0f585f31c3a0e4c52042b386e20dd41ee83df07c2034c067806900460acc50e8a350cde265c25086dd0abe01a44e2806b1402017c0478173197a28a42b885c3146d265e011801907ee11cc654841c8eef008c00c81288cdf01a41b88375138a10dc5fc814102a227b44d5816d020631d42e7864f0cde10e464e89d908aa28c4384c329070119be03489c502da033c011866f0dbb059c4ec466f811e314a159c37507ba0f7c1f080690e1210dc0a082b30cde28944e086db092e270c36f89d68cdf1c241f083df07ba0dd4159853d086e050426684c700d601a45fc8151132e107c24b852704d6270c3bb866f1346266c4ce86dd02da314a3bbc06b00d227944dc89d10dba1b7e0b98c528cdf09ac266837507ba0f84035806909521b7c4de89bb0dba011c0d88777136e041433749c3819e34ca3bbc06902d605bc4db82b9138519be02f8c970b8a162c32383610cdd1b7e035806900be040c0b68c750ba21b7c639808d012626346bf8a048dbf040c13586dd18a119be3b8878106d6152419486a70cde34843bb46dd8126023c37186dd0dbe352426884d70a56153c1f68c26932f01a402f8573139a27d44d9850502da040c50c8c750dae31aa159c4370282009c00c84cd06ba01b403580690566289450489fd139a2fe40a889f5136605b4023810318ea173c2ee85b1132e15746c88a2f1c92150415185250859265e03483af0142265a6c8c069056a337c4ef42b3804e0064263835d01a6033c20f84250942149c23a855d056610dc0a08e4d00d601a402f89ff13821b6c50d8179050e3642726c27305920aa2725c0d1019e392a256c6b10d0612b2725c30505ed392602f82870db2364a384c3df0e11391e354861704f928660358069141227f40fb8a188e130d543844e458b0a37ca2e5c0a10b96048a36dc069011a024c36d899107562882721cc5108621b52720cd39143d12b623584ac86cf005400383669c7f00fc03c834d0c7216924d5c06d13560dd41bb8ac8935701b403489ad06e226aa570c06915c104d609b813518ad34e61ba8377175930fe08f841096f330fc6534b77864a34e25a9c06d00d601a45018b5303fa2dda5aac06b00d2281c5aa81fd16f1329665282569c7b01b403489c71376273c4df84d503ee1cd2393c727023e1cc2570ca9115c2269c0348e3b82862702570ca9100d227a2548cae1028e05245484ae1953e051457045f78bee07aa71cc9cb028626c271bc023003204ba71ac145160538ce06780c103492c1603489cd050e28ba562ca25160a051456246d385fa18d43694e3182063142717c14702922a5a716c22304d138ae1708e2985920c7a37ec6fd0dc9389e13982a29c4b01b40348b01143e051c59e4b5983f607e45ac4e2383f61b9a710c0691606288c0a38b409c3f01b40348a1f03f62e6a70ec603041b138410640098b52190c1ba8365001201e216ac16f05a916262c481e89c37084c1398e1985960b0270bc1b103d138561f18ce799ce197a709c051010d38461ec836e9a4715f46914e0f87563836198838a9c1703f41868e09896e06a2703c53f0ae9194e1c184f90cf6194a4eec091011e283415d89dc9c0b018c0bd8c7c9c0703d40564e0187fe0cfc2934dff82f204fa64ec1730212050c64e462f81e62faa304c20b0c1218bc27c4ddb9bb613e26fec35b00b2133a6fdc18f1ab6))) (q (ReplayFast.packedGroup 6 0xe40358ab500be07ec1b185bc933701a44d846a5851212b41e5814d00d20dd41aa86a50946129c5fc899e8d4b01a4352899b02f60e5406780c100be275c07780f1133e26940aa8cc08d4b02340498987075626ba256c14d051201b42568ad10d4a128c253876515411a960368069135a2a4c0bd83c101d601ac559805f139e27346398c770bea1a924ecc39507cd1a962668aad03f206c465386a503ce05045508283050e0aac1848ac693af171433183e6939f10e40368069135a2a4c0bd83c101d6017c4e780bc93a70c440d149cf818201b400c808d0126297c56783ab015d2736069806d011a024c52f8e0f159d12b6256814c939301b44dbc5210e97146c216455f81ce157a0a6c06d00d2053420d82b3934e2b041ba8ac2829b01a4144806b00be1d2c1e582b31586288c5818b8302f613340a68b651c422d0401e81f901ce01dc2d185cd0276002c5bc42b38e9601a41ba82b3134d1d2e03682b3158105360a6874a936b14944d9c51f085916762ce840a935303a40fd89a38c9a31442d1800500ed2686142869a933b07e46254977849e07ec5a946c78d8e31fa3bac47906b9183e0eb82570bda183a33fc0c1003202ba1b1c1b1043a17c405183630b6617d40f4440f88ce375a144c40f0cfe0a223b7c42f1c6d1d6e5a28375168d1d2e20d8e36895b106c256467f885e0aca256c1511c6d104620d81510255103e144867f0ef612b43bc85330a861aa430b866508220dcc4bb840f086e1bbc719875a881f10c43b7840f0a2e09fc3a544118512008c00c8ca90cfe1dec3bc85330a861a9c5ee86a90cca12b4144806b00d227fc51284d514460dc450e841b0ede104423385630eea125c3be4999943a0dc4511497983f22d924bbc15112ed1dfe0a88730895b0a2415984ad0cfe10c44bb44b58a82389a256c28900da01a43bf432d8d52185c6ee42898cfe0a240368ad1065a01b403489ad135601ac55984cd095a2ab2196c28900da01a44d68ad101d626ac5698a9300d62acc33f84b7154205b40a384cd155a31e46534289851219fc19684b48e6707ec39944b586e60dd425a8acc92ef1bbc03a8732896b12d42dec4cd155d12d60358ab5095b07e4399432d85120dcc1ba8ad900d6121c54b8ab5159a133425b8aaf13862a9454d80e71c5e0424195c6c9194d0a2633f806913660a2421986e1028201ac4d1899b134e017c4d889ab077e10c45fc841f084a267c263852702da03bc2de8c5313520ae44ce428980d201ac4d1899b134e0a242468487096e12cc25a899f136205b407783bf138615744ce808f021232f42c789a90506392a144c06912f201ac4d1899b12ee269c02f86e10ef626c44d583bf05120cac14289b50a0a2694034806b13461ccc0fb84cd13410cae06780c100d203bc078899f134a0c540d5428980d2266c06780c102f205b44d484ad133d0a1626a8c7318e20dac009832d0656163c14482850eef150c28c86a68cff01a4251813d0cfe1ddc4d849978c8631c42e98c73001631d23bbc4a30eed1dfe3b38a1e8eef1ddc09e867f00d20544511464b8a921bca268c54906f2192c358410d8a0e157418782b08217017c64b8c7d0d5a162c62484d709a2042c08681e70a3204d435385430de51bae06780c1034a2d1a33fc67f0dd61d9e0a887768e770b34340472f8c2e0a0233fc13d00da2b4409e8373159a19fc0358ab506aa133455781f90e761cbc2a4846d183119fe1b98acd00d62ad42668aaf03f219fa3b2c1551c651d860b68a4a8dd704f456186eb029a38ca375c6eb028238941b984370eb7106c57f814716751bae37586e48e632ed438bc37317611bae21882b28cff1cec33f87308567008c00c8130827b01b4035806907c2057c1598a1f16fe2c045db8d390dd62b0420d843717e60504212841f167a131c266816d0a4e2d8465385a30b9a04ec09e8109050e2c8c15c8baa8dd70acc036815f00d2287c69c8bb7160201ac5bf83df07c2033c08d814502061c5c2d185a50b5617342d886131a562eac3ad8a830ec21bac70581588dd7057c034806d0566287c580814502361baa3b0c06d00d62dfc06080191736387c65c82568eb701a40368a1f0076028238bc06900da287c580814500d62dfc2eecca7099a2d822afc08d0072318a159c55f06ee057c03685dd02821c5c71982b31616051c5a247178bba05042af815f019e030438b81a50ca91c5e0a48147153119560368ae3028a2a822eec55f02be0f741ef83e10caa1bac2188717004e00642ee835c8e2f0ddc036806b003200944d58b0b171205540818b450276173c2e985b10b52329c6378b6b173e077410a822b0d3a2a222eec0d1018201b403584cd02aa1c5c5798b2f156600ec081813b0b9e174c2ee85b10b5201dc5a9875b054a09a410a85070d3a29e41d7822c8eb701b40358cdf05522c8418b8df308ea270a38bc155099a131c036871715322b8c5898aed084a107c0fc8ca70a4e168c2ed875b160e0ae466f8ada8eb7017c0b787418dae193238bc15500da017c38b875b042a1d046538b7116522ab4212841f020631bc293813b16b6173c2d8869d0ec229cc5b48d7f0b7a024c5b6476185220c1c154474180be1d042d1475b81a20304036875b0b46329c5948aad18de2d6c13482a5060e39245b4475b80be1d062e68c750016193238bc15500da) (q (ReplayFast.packedGroup 6 0x46c7198ae0827b041c0388069027a288c1b88a1d02be011c26689f882bf06b436d8069027a01c44e081031446041c1df8371143a057c0bd87310b9e01ac4ff805f099a27e40d8858b065228841d5899101ca314219ac431034906b6034813d00e227040818a23020e0efc1b88a1d02be05ec3998a11066a033c060802700320d7420b8319035a1d0621a81a28db704f4034810714460dc450e808d0db626441ca867e8e6701a44e08027003203c46288e430db61b661ca835c82bf0cd409e8069020e288c03589ff144a12dc0af877b0e661d6414c82cf0db11cce3bd8069144a270403589ff050e1b6450d4731866a04f40348107144601c44e0810300d627fc6958a1b0602289425b815f0ef61b66363877d0ae2289c26a8778866b04f40348a2300e2270408189e902da03bc4c9833500d227040b685e7032904f609e80e9020e0dd45ce813d01be041c1ba80c100da00643988a870caa141c688855c8cab009c00c83af13b504f6083837500da01ac09e87311706329c32a413d8b4a04f436c8071020e0dd458181030b9216c401d802700321ccc1ae867f080e1dbc5434733872a0eac0508a868db301c408383751606040c0358b830b4600ec5dd80930652161c32ac4cd16c917760b685db820631d2180c17b18e904f6083837306ea2ec2083c06d0eea19540838d391769041e038806d0caa2c043ba814500d62dfc5da80eb020e168c2ee41078caa1dd4038806d160205140818107176a03ac09e84b7176e05ec1e08301097612e42ed855d056a369c591413d8eea19540368071160205145da80eb00d62dfc02f813d176e05ec1e086d91736267c63787410b451b6632a877500e201b458081450206041c5da80eb027a2edc0bd83c10602033c060830d03510c060368b0100d62dfc02f829917560a1c36c8c68827b1954036810716022ed40358b7f08fe04f43bd873306020b3c14382990eb10c060368b9b03162eac1868763060232242a447338eea01b432a8bb508fe04f4035873316fd25de10e809e8cab041c06780c102aa06940838155019e030425c85b789760d164e9855c820f1dd4038806d020e2cf42db8b37068a19fc036822d075e25da1a2c06d15c6040c0358b2f0236195401d805f004e0064537808d01be27642d9809f014208541ca899b1652329c0d885a50b1617241a28123168a101c1ae49d980da29bc06f806b165e046c32a8c77194e2ca42668977968a0ddc5a445b780e2041c3ba806d15c6040c08d865500d62cbc63785a50bda17242d8803b0246101c5a4806b00da2cbc0fd80e90182009c00c83770eb613341ae8b29072a06c405081d7197229ba083c0710eea00ec036806b01ce05242db8977017605b40b78af316222bec1bb899318de07ec58585a30b4a16b462e85c90cc6276420381230022041c0f38dc90ef610d437949d9804e00644ec835c92ef1dd4038814900da01ac4bb8b8f16222e944f0c10313bd25de3ba80710292039c01d806d00d60ddc4c981950bce31dc03b897713c231bc2668b8893c301b42668b9e933f01b40358e1f16fd264e25189928b6f1dd403881490b6e267c4e645b780da2c440358b8f0292039c01d8019004a1b246538b6f03ba08541158223151a16dc5cb46c982061b224efc6c918dd276e20b835c939f11d41da49cd93261c5234bc0c100320b2c05641e18ba2040c34b81e10b1926c66498c6e935733cc69e49a1820604ea4bbc97700da2d4c0fc8b5a933f10cc372499b803233aa4ccc0d101820c5c134477580da01a40388a1f0eea27bc4cc8a3b094601a403689c702da040c0a18c750ba2179c0778194933301a403689c700e2287c3ba89ef02da040c0a18c750ba2179c51d80ef032a264e253813c92fb02440db858a92f701043bfc0e101411dd60368069138e040c0aa806b00da01a450189c7019e030466681a3147a0c54184817b142a28ac51d80f1050e0f042c784b50db11dbe02081228ecf009c00c84770ee9172e02080e10b9512b6290841c851313b42a2414d886e11ec1fa841c80e30534038806d00d212b4038814d0ece0a2237ac06d00d21bae4f689f306e227ba36ac371140d1a964ca8371132516f65098371142d157e0368069095b266450f441580d22714208c37113950a2603489ab136105361448377029a01b45da876715a10d8e10e80a2851301b4038814d175a1d9c56441e5890a19f42eb414d86ea0dcc038806d159a1dfc144847f06ea0dcc1e5807100da01ac587898513062e340bd876f086e105421685410a7a1bac02f80e7028e1b543798e4913421bd2038c027003201c41ae84310032009c038814d06ba104c144847f00da10b42a082ac80e305340118019082201c2085c06b00d2281c07789e480e31a9403489b1029a0a2425686a502162a5c0bd8479072a0f2c03581e506c6298c1d58ab512fa25ec55e8ad501260ca4038436387960e5423c8a9702f607941b18abc83cb08b418b8a630072037c2de410b8d4a0a2425683cb029a01ac4cd8a97156a25f44bd817b0abe298c1d783ab15aa0ca41168abd012601c60fd80e900be26a4639814100e231c4085836b002207942c7422d81a2030418b82690a0e08b22afc3950072037c1b18abd0abe16f418bc3171a3916f606880c100be09a410a85f08abf0e5402f841717f2157c552436381be) (ReplayFast.packedGroup 6 0x4d63b384bb02aa04d2085c41506e60dd45874017820e01b400b819706e60dd4142810b0eb612dc5e5817b061d042e142813d020e065c1b98375002e01ac5c68071028a042c0b689e1061e2e8c5e584b302190a16083819706ea005c03881450076042c08d84370c960fd4358841d0d060a14257430f894601c40cb8145020e0dcc085810307960c0421785d70dda19f43798485061e15220f0c3711489065e038810b002e0d140a181e1019e03040d286f4802f042c0388343002e0d840a186f309a2042c0388361028605b4081803b032e10dc20385c6832f128c1b080e700e204f4085814302da040c63a85d10bce065c17c82b086c3042c27d85b71c6610bc00b834300e205141bc86490d5e01ac0348a07020e0d8426b85430ee6047c3a845b7827a13ec00b8343021601c406780c10de61bc429985430d5e1ac4324868306f200ec25787670b6d13ee09e80170686042c083807109f61bcc37885330a861abc35886490d060de401d84af0ece19fa2afc46707da102a257c1030dde10dc25784070abe0c0227dc069028a27ca1b0c771023e1d3a1a2c10b0dc90c3e354846707da1b6a12acc350ac5005e0858071004e006400b814313261bbc12a8d8a855701046814255821601c41aa86fc802f041c1ba810b00e204f408d8069061e005c71989890caa08b421b89e701e21b74034806b13ca030400c80b1099a08544f18047036207dc0eb85eb0bde317430881e704aa0a0c17c82aa802f0c3c083810b027a01c43b38017097604d606780c10689005e01380191b160dd40348017008e1b1200bc06906ea26241d589f10652024c03589e50ece08b44f380f1077e040c02f84cd13c606c40fb80170b1604d42f981e6861f0c3c0388107027a042c37e84170082040c046837500d601a471989e5099a04344f189e7036207dc10e81d706c217aa187c0710216078621786fc821701c4081813d020e01ac03480270032055418781e10be216f4085808d0082039427d8767082e0d742668395139a02844f289f113c6161e2d783290b0d13ee2f881e102160274218802700320ed41ae410b820e01c409e830f03c217c42de815500d601a4364810b13ca264c034806b02aa27940b6814109f51b26219810700e204f418781e10be216f41df81550282040c00b816d01de264c3708c508d2b166c2a44017877e040c06980d100d2017c4f8898901260ca432a84cd045a278c4f38047036203c400b8c510c8e05ec0bc8db713ea27ac67a89f68b7b05540a080690d2a023451f89f3078a16f2352cda509611a560aa806913e6265432a8695045a285a34ac069147e0f1404981410b3917c60f08027003217c4218835c8be307841d485f1027a0c5c06880c11a260b2c13445f183c20eac187806b00d217c4046898d131e13344c581f70dad17c60f083ab072a0c3c09e8155020e01c4067806900461a544f989e713120efc07885f102f605cc4fa86a513a117c6020806900be17c410e86c5899a278a34ac1e107560e54187814100e2040c08380690d2a26544c783bf03591a9622a81668d2b05b40a0807102061b144bd45bd82da0384718459d820606b60b681ac8b23077426741e1820e0c3c03481e10b7a04f40aa86f501da05b40a080710206164467b806905f628b44ee806914660124192816d0b3a040c02f86950b6217244be858b141a06c44fd812306921dfc64c86a48d2b173c63a4591820e0c3c03481e10b7a04f40aa86f501da05b40a08071132613ee0ca816d0206323a0c9c0e1032507860838069061e14140f08a4706e228da0f0c107061e01c409e859d02aa1bd40b68069049e0504081805f079a135437187350f02078451980ef18a1078626a83cd02060c9402481e10d2a13ec63f86af190208140d885910ba60c0469586c68b3b01ac03486d514010cae046809314f50c3e083837506e601c401d813d02aa0504035859d0cfe039c187832b171a1b2403b822d099a2d52195c0e706ea278419586c9194e08b45ae432b86e60dd408184cd045a277c5d1430f86e60dd4187832b099a2a2a195c0e70076006401289a10b9e16c466b809e861f040c18780e706ea01ac53e832b14e90c3e07383750076040c3988cff061e2d52398c3750076040c39886c918de2d74187cd13061e266410a89aa8cff0dcc1ba803b020601b4035875b166619fc53884cd0e622caa33fc67f099a2caa33fc06b166600ec02f81b10cfe0eac1168b4d1672024c1948d9d18dd1cc60d881f9011a037c65385a306c331742c3836103d116760388107027a10cc1ba8373007605540a0810300da01ac02f802700320a143ad8b33082e1954266835d14e22cac1d4808d01be329c0d88dcb16990a16083837500e2040c14284170caa04ec013801906ba0e54073803b00d6173c2e985b10b521dfc03b8a7d03f2133453a428588c6041c1ba837300e2033c011828508ea11ec0b38b25193a1c7c387854907da167236dc66508150a16231810706e60dd44c1898500d62e340b680e70182017c00c80af1516023438a871f0a921ac434184ab079626a41428ba30a0a2f322afcd010b9d06b60768c5082bf15f42ae413d80e204f4034810702be27041ba8e3482bf01c409e81450abe04f4038811b15c2050406780c10346057c09e807102362b843b384bb1be5057e09e814100e2)))) (q (q (ReplayFast.packedGroup 6 0x276e165856f01a208bc6048167006209ec1c982bf01b2057c3c8422f859616141318231046a0eb4117473b830a059a068c56f08ea026c1658389070e16dc0b2816313a2357c39d80d10afa276c15f8dd105ed274666189d103b208c24edc2cb08ea16dc0368457136527661368e4693a7160c6af49cd99862734126850893a3330c01a80ab046927366618d9501b5272e283823893931a742a149c38a961a924dbc21101361da4367835717b626da2dec09b006a04a42de49b78ed226ae4d5847b041e08443b282cb0aba15f41ab87818d9e10c43c089b686af11ec1ab89bd81560ee24dbc129136d1e06604803104f61e041c98e191377035c17b49b781361074198803504f604624d5c2110ed21b3c04d89ab17b626da4dcc53d0a4d26de3b489ab0d9e084423d809b06aa10740878035067e133c11383b8936310c409449ab803a00844d0c16701ae0e4a3b4c3f708f61da422d499f8afa355a3b4c3870712026c37289988e6b0b4439a4017802e1da24ccc165042211ec362803501520d5c1dc4995823e09fa367c0270d9d264e28b827c931314e416885648d9f034c1c946998a9a130429987768d2714dc279874f0d261a4416786ce8d270fb42a684c10a6e1d3c34786930d3219d413589891a9110362a186a90c2e199420649919c8e15224c7c5311a99263634285950d52308c6b2498b9c020e4a4c4c15b1c311cbe55f89a68deb1a3c61182808ddf047c3cf46a389821bd22b7c6a3181215bc1ea86ef0aae0ea4284822311c11a7639786a88ce7211c1f68de90ce61aac34e498587da37a24c1c3ed1bd214c46a5497d8a7a348a4bbc4010a4d1bbe37785071abd1bbe1658c090dde0ee411388e1936e133a3c8c78105ed1dfe40b88190efe204a3c0c4011ae51dfe279869a8ee3047c3c8476f88020462377c3ab0ddd15be3518393067e0cc43bc876f0d460e4c198833f067a133c11383b90aae14243b8877d0a3e15bc70c477d8a4e0adc2bb477b81e216ea3b7c6a307260cc419f876f0ef3088c26747758a0a15ea3b9c3031912150a3b7c6a307260af4198833f067a1dbc293853d0ee30ee42ab86da8edf1a8c1c98331067e089c26747678b0612f23b2c2cb0b0a098c3b1839300621d940cb876705c210fa3b3c58504c6386428f85770db51d9615d816702fe0c7a3b1c3d5032d1d6606a81aa8ea3305c2a446a388ea1a8c6b0474f898213cc27447458376133a196c32d0a8d1b3e36785648e6b356c2a346d5818202a436a47338a5214ac470473182fe036a393c263032d1c1e27988ec8dfb1aa463f46ed80c6364a351c6a30dd91bd62a68d6e8de714c427984c11a9a13a2378c0170e891bbe26682388ddb08440b2847507720e2404d83590dcf00d4372c0170e0d1b8e0c7878c8bfb078c2fe46e1821e04c236dc43f0a111b5601a83b900ba099411c46a387120eac05586a28d93091c28446c5841e058c06d46a3844e026c0b28211006a2724267469d98fe2162206c40d0a2e09fa34bc54b0cff14c42a2465599061522325c54b0a9a23e231bc0eb1c29164e076897685570384155400981d60022257c0eb0b250d8e29184ae8087010c1b14369879a0da2317c0e519f918460848d988be7039468c45f181de1a8a085c15302150c862c283208bdf0b442b345ed831230da2f5c0df0d39175e1648c0a8b8f012c3174453830e114a2c4c0af00ae16222dec33108390d9e26a83668b6f116c29282c48b1300840298d770721161e1ed824701b515ae2a5869e89f7147c15f44d7837207d214dc2730535134611e81f2896f00bc1638c3307fa059a257c2c1058e0b2c60f44a9837207c2250c00f06c9105610b8cd286cf0d9c2c443a587b606242b884a086c306dc0f54345892e3582187c05902610956233846f105908b61628223181d07a60798d3483af14c412a41978b0a142209ec2f705920b1209ac1c11839042e07c8088820f146c2908c33047a07ba067c057015901c6028808080bf03ec044402588da0e9200cc4d503d1005e0348017027a041c06780c1004a006402f84a91371017e1ba80cf018212a45734019826a009400b813d020e01c4035819700760dd40a48019072a017c0858af514d2344c3bf89b115f9042e23a89c3072a01ac0858af514d22b741d484cd011a1dfc0828b150b0e2bba02fc01900be1954085405f872a0524073837501a6033c035805f02162bd41d5822d0aba2c5457e8093078a0ca463785a30c6e19341c0816f02e210e45848b190ad6128200cc14901ce0dd401d80c100d6009c00c810b15ea0d7420b84cd1a262bbc57e81f90362329c2d285b10bda25dc0eb8ce914d1065e00b8069004a065a142c16f0d8d04d609e80250eca01a400b810700e204d44dc8197939a272a09ac7650ab6046c035803b06ea042c57a84cd15de2b9c71780e7194e16942d8813515fa08b44cc8a69042a027a09ac9770d2e29a2012c017004a01a4083810b026a13344dd4135802e01a4012813d020e042c3b38071086604344df806b137a07dc373842f0e4d0096083801702161d9c09e80710236034403580270032009401d837515ea04d45738e2f01ce065c21a835d099a0e5457781f90362329c2d285b10bda1dfc0eb8a69042a08b457e821704262be20cbc017020e0dd409e8197021a2bf20cbc017020e0dd40358e2315e9) (q (ReplayFast.packedGroup 6 0xad42bb451984da14ec28c457b93c2377210fc57d0af615cc28e8d5908b50096012821f10861f5441f84ed10820dec29885430d521a344fa466d8a5a152c336421f813a11d4722838711f6087a144c68d0db509fe2a584ed0d3e1c3c34b8854843f009404e84751c8a14ac1bd821f1022205440c87cf08d61534276869f0d221b6c409421f8512009404e837b13da087c2a9846b109e213429885430d521a3436d884a843f11d410f854b0a560dec42c87df09da1a7c34886db10a9087e29885430d6618d435486170a961e4413f84ed1ba2201c168892d043e0bf213fc5310a861acc31a86a70c422f7435486170fba1bec3ec8dd10f9a09b4168827f0e6927b63f0885110ba216c235854d09da27b2144c09d08ea39141c3864b0fee0a2447dc58314621d9a144c7ef08d600943fa852b0a621f2c14487f291ef23cc47d846b11ed28c65188d610866058c0d14a31818a03f4280850891ef192c295889511f213b42ca86ab186223da517c0fd1a4a09a2512cc910f8d286e2958d7c94331a2c36d4a0f823e1e4a13fc989051a09fc17e818f0b3b13d42ce49d993b2151a506c46b0fdd282609a829a940b091c0cb49fd91f613cc47a49fb98ca2252336c53105110276012809d0afa19b44fbc59113ed27866fb861a8cdb0b244f0409d804a0274231866d105611b44fd883a8cdb118c33689fb8b0616446f989f78b6e0e3204ec025013a210c2a587eb0a5a20fc3ea84ed06f61a7c34889f58db620f2468c4f10a1119fe02a80b4813b0094295809d1066216c3ee84ef0a9619fc42c409d804a2344295837b0a9a02744f8c83513df217442a84eb0e2906366188856813b15340c684ed013a27b6295885713bb14cc2a249b3906e1b6c418418d8a9a1f4c0c687e0925b09b413e48d18a560dec32587e90fee1fcc27587150fe122262a688a3128e24fc3bec4ed0e2b1a7c387c6910db5164601980210b2116de06c80c70b6d1b6e26084f309c51b5627684eb11111b16164827305b60b022dbc26913d5164619f83310b21167e1ae84ce804b167c1c38389004a118c4f282cb01361b142db81630daa1c3c4e846d588c611ac165809b13a61c544e846c58b3e0e1c1c4802508c62794165809b04221b5436d870f0d891b6e012846b0b3e026c23182cb13ca0e2410886d5070e1b6c379c58317c11b6e38a86c58d8a3582351c66d105611b441d466d88de11ac41740af80aa02ba2cfc0250b3e20ac23689ed1075167e237846b13da20ba012c02501a220fc420854d0fd620ac41e856f89d61556299879089bf09b44fa418d89d602762988790804b0b2c068809d0b3e00942be84df13c2276c6af81f30552113c162826b0a3e148c691838d0662133c0e68555132220d442a88090f8e063441345558fde1fa46f087e689bf11c40af418d83c60d245be4025804a06344f6884c831b009406889ed0a9a14ac4278851031a20ba206c66d0819115e2a6852b11e223cc468818d89d619fa012c2cb01a202742aa837b031a1fcc42c885b106620543e285310a861aa435386b30c2e188431a80251af6201a012c8590a62150c35986350d52199432b861709460b2c13982bf059e0bf41278024831b0b2c04e80d10aaa167c22b856f031a206440b85310a861a9c5ee84df13660bdc4ee459f818a036412e838d046a008405745558b0a098c4f58231046a015405780c50a021c9a22bc52508ae301226fc8170a620b2c13982bf059e1594226c4f3102506362a6852b031a1fd441a885d0f8e13ac2aa86350c3e167c2268d7b101111361398c0508ae35ca0c6c54d089a06343c885310a6a202c1fe8d72831b13ac41b870b0a62150c35486a70c2e2f7426f87fd04da0b4439a898904fe37240c68191031e13d408e8c5089bf13ac41b85310a861a9c5ee82cb06f609cc15f82cf0aca137c4f7444d8fee14c42a186a717ba1a8c3f1844d13111a8e1658273057e0b3c2b2844d89e61fc204ec0d1013a15f46af844d0d4615f42828c608d4715f44f5838d067e14f43be409d81a20274103883f06f61b6c29686f312621a8c4ab46f38a5a0dec37986a310791bce1bd89330de624b236dc733119a1a8c46f409d93e2216406889f10fe627b4108820f059602746af844f106627dc13186da93ef216c29888150a861aa435986170cae199431a89f7049e0bf416782d11c36201a4fbc37b0049027606889f10fe627b4165837b10b620cc29885430d52185c32b86650a0e0096426882506920f7c012840b013a145c11c89f5839a09f236dc9eb0db527c606889f706f6081c29589f5040e0dec4f849f7840e0dec4f7883493eb1a8c42a49f189d6153429589f10cfe215a4f8c52b0d4527be41b86f3106127b62c184711abd27ae1ea850893cb10140b2845a93c31614170815f0aee113c2ebc51f0bad276e176853f0aed273629686968f2314b42a246a389d61a8a2b7c33707a20e32068c2cb0ade034460489e10ade0b2c068822f13b6155c1d6823703b627940ec86cf013627341c28035099209ec602811713721e424edc56f01a2302416589e113b51e46604879093b715bc16580d11812276c4da82c48f2300c41c980d90f21279660482bf0586149413d89b302cd278e0b38d0889f713ec2bb49e181ae0e4c19e89b3936627724efc27305d60afa4d9c18513660b124eec9b3057d) (ReplayFast.packedGroup 6 0x107435f855302360dec45e82890dea25bc26084e309ce1662144c1d11109009e01283f708e6116c4f2809b06f60a240138389070e1a4435b847306aa0fdc20e811b0aa6116c36886f10df61aa4286c5430a62143237dc6170d1a0a0437d86db0fb607443e146fb8fc207443e446b78dca1bf2348c4730aa60dec3f88c310d521a3436d86910fed139e278821e804f00941fb847308b6058c4f2802706f61adc27389f68d6f11cc1bd8d5f09cf15f427385311a9a139c2a989b30db611b442542898a9a0a2435b86fa8dfb058c165899913a11bee01283f708e60d5420e811b0a52263429485950d5630c43f846b7804a0fdc239828906aa360420e811b0d6e1b4421646f18afa35642bb46d18a3614bc6b68543039a1a7235fc767185e2fc235bc4ed0f9600941fb847308b60e1c1c4816313ca026c16587690de22742144c02508e61adc2a682890da21afc4fb46d18a9a11cc6af86bf8afa27343c8850d8a66215a144c02508e61adc294854d06f614344fb857d0c4a1fdc34582888a1b009423986b706f6357c2be87f10a1a1fda35bc37b09d613b440687d30596357c2be88310cda20dc2a184f30d521a9c3468bdd0e9e36d44c48207059e36143fe469383b2084411b466d8a6214cc4a045fd8b36009e2e1838d0066009c01084350b79170e06387410ecd166e41a846d109d16664b986db12dd15be408846d1019139e428846d106d08be3f7846d0fd1063623983f700ba016420e4025831a009441f422d84a22f62068c4f30db6311c6da4025831a0094604837b01a2139c72284630af208bc1d484790b220e4c06c8763049e166422b8d870b3615bc4a6895d115a254c11689568b370734470456f8a5a15342cd84ed0b2a15bc611892c8b3722bc43088970bfa22a222bc4570425166646d88e31116237446f822d89da08b22bcc38f07220f543938590845f1d94117456f921624244828907045b120427d40d1804a03442be822c8a57170c41c427f8b36150a068c02501a2160c2bc40d1804a0634295827f06f615bc4a6895d12a6255c24080d109f613b4456456f8a5a15bc0c6802506f616642a9866d08ca14344a8466d8aa614c4349894a8b33063401280d10cda14c445388a9114a120461a88ca8adf15340c68025129e255423280d1115e13b44ee895884ff0dec1c8833f06621644267827f039a15bc4a6895d12a624c44ab848109d613ea2b7c52d0a9a15bc63f86a90c2e19c413e85170d7e13ac35b85988d7f24a46f4892a8adf15344a7895512662564232856e8d27353436d4675983231fa339c273058d170e232883a8b6f026c06c80d7070a00d417b827b057d16664948949129e11b44e6457984fe278a295c18d0fd513ee36d8c4711950636012818d0afa139c116c9e3059603441c7839101ae348c4f58031067e0cc428f8167045a133a273c57d004a0b84273857901a20f541c744e78afa0b24170857909f60f5427f89ed07250a2636d87f0831b0094144818c88af13143a2418d804a06341bd8457031a216a22bc67310990636012818d0513160c13f859107260e444f085b684ff160c1658d5f08f20e3c1c880d901ae0f544f58031067e0cc4393877901390636295802506f60a2422b8e4508c60634273827f0fbd139e29584e7130609fc3ec44e78a5609fc3eb418d8a9a14ac3f0885d0b86063222bc59107260dec2db855908ae139c2a9846708d6257c4b0850d931e1b6a273c37b0a9a14ac273850d0b3222f43be896e8b3315342958985090219d436888cb117e13b435f450d8a9a22dc3be896489cf0dec273852b0a1a1664336853111761bf426083ed0a9a14ac338868d0d42352437d874e8b331534458877d12bd14364c1866d0a62227445984c109e6150c35486a70d1a2f7427489890aca081c44c82cf1b09139e29588e509ce14344c28481130619d447a86d1119514362a6888f0efa23b2273c54d111a1df447344578b220e4c2db855911ee21744b1837b08ae16642a6852b0f221afc312850d0a6614d433a868b09ce244451c8d488b3313b43f044578a9a22e44b384ed0aa90a262a6852b004a0dec2cc828908ae1a4c4b0846701a224f42758625143225ba349c52b004a0dec068838f07220f54198869307da261424086750da2232c5f2893e919713cc29b85628d27259449c892109e60d241ef8bcc88af00944658a33119600941bd80d1119e28c41f682cb0a5624ec34984f308ae1a62467ca311269232e165802506f611ac4c180d107220cfc19884cf039a28c463f86a90d1a24dc4c884f30e9e115e34d826b1b1d0a262cc802506f603441c7839107aa0cc414488eb11e2235c4fe88cb09020d245e7428991ca115c4c18c7f119e239c35484eb051116662a6802512c61fdc0688599128e249c4b684eb06920fb450d4599804a258c06880250a9a0e4419e833f0662133c0e6890309d614ac2cc4903932209ac13685270a82240a3bbc26d0eed28e60ad82071a0d28de233846b108928ce2338844946313ac4e648e588ce11ac472496388ce11ac4b149f5823e10324f6c03304251bee10386fa93c716442db839293c311e472249df805e084a387c3930e1e32c247dc273058a277c0b3470f8042380a37dc15b04d60b1204ec16713c60b0a012c09d08ea0094348c57d0d22157234fc46b10051a4629e8345868a))) (q (ReplayFast.packedGroup 6 0x37ba47bcccb08b923d62c8838c91df036447748f1916e343a477c0c704d123a62c883928c5f011431748e7805e350a2cfc33100690e8e4ae83a312e500ce00f80330b3d2396131823891c70f1c5e843a392ea249c4a383a312d9082e270820a81a313ac06847338a5a1cca470c24903dd237e126850091bb0f5c1b748db8a7235c246ac3890761233e50b8ba306e62e92464c9eb071d22162a0870e90ef21dc44283df10f51b3636689f916b22d42460c1d103fd22fe2a0897684eb09d445f48b7818a031c28046998a521a62366c8b70d9922fe13b8034917b01944d448bb831e22e623683df09610e8e27583a2916f07f40fb89fe916b150420082770a4d15a62b48db512ca12044b748b38a820a7a366cb7516b22842311c6230d99044e08881130a4d22c61ff8340915f078c60a48ad910a078c4b748ab88060e321c2cbf519620e145fd48a9961e27141ba8b0a914f031406182f6914b0bb468d48a18a9615344ad42fd85a20bf244fc2e11a350f9e64583e6913b0bbc27f85748d230bbc34882be9133161418f489782820aba365c46b0902110c3658566912703c41f2488f8afa15da446c57d0ae9222e2be8e06911303c430648758a9e0a223bbc5350eed21861368994907736f432a47c38a9e153445a479183c6136a34bc5290d2d1e061e9838e8efb0ffc29346678cce157a3bcc5170b6d1da609a8767852a0afa387c2c51b060b02349c2e10d251a761e9838c8cd306ec34e46598a7a1a2a1d1c3ed06fa0d241ef840b0746196433446d58a9a0a22367c5351ad2157a30fcc190a8515162a284ef09d622aa2a2c92f09da2282297c6d50e1e224a28acd87026a0b6c14c450f8a1e286a288c54d0a5d09f6367861f04fa1454288854488870fb422147658a6a14cc484476384da14d4145474588d6119c4b0474184a20bf239dc6f1057d1c7e232894c8e1f13bc46a46fd85820b0c04c86f08df7025c04c82c28de309e413d80348da7024c6d1469385860b0404c851f0d25175e2eb868a8da3153c2a689688d9f1acc6a9469d8476084a349c58105c230941618691848e15d2345c58105c215da318c3310719189613c84c50a4d170e2e184eb09da228a2e1c8c109de250a2dec6d30ac916de0e8827c8b1309cc6c6457b837e0772297c54b0a9e25aa252c27305da0b021abc27305da0afa19fc1d112590a2629a8790843f1a143188302813b361c16d8a08804b170c28585151b85005e01280170d9e0a241ab8027043e027446a88ef002e23a41c88331067e0e3c0638c09099e129446480850a5e23e204ec357002e087c1c88331067e0e3c0638c09004e00942678085094a02744b48971128624944ba852f87be1204273cbcb17aa0dcc52244a586620cfc26780d70afa348c4f5851f04461bea04ec38f07aa1c9c1c88331067e133c0e6833d0062027411189eb0aae107408d83f98d3a152204ec2cb01ae036404e4357802e1b4410fc025002e166423d857b0afa005c012847b06aa1664367821f05960d5c6af850707f21a4420e82310d1616da1fcc6cf01360fe41088bda843f166410f4017804a10bc012801701a711cc7224017804e1fcc01284a508e6005c2be8d5f13ed005e0138025094a11cc4f284730136034c198835b071a005c01a80c70b12139c165869289cf034c00b833101360d6c01a84c507ee09e4293852f10b2213442d87dd1066152c277846d0f21034e23983f7083a046c2de82cb1abe034c273885881a7026c1c680d3018e16244e581db03b200d2273c33f099e216c0e684e68b7b0fdc239841d0b2227dc1c6855901b2115c4268625057e0b3c42c85bd10b5189629182791bfa2ffa2dec3f708e610744d8853107ee11cc20e811b024e27242de889f03a221d22decdfb0f351296012847313ca0fdc2398355094a1072144c477086a0a241c880330062008419e85bc851316641444027804e18941c7897d0de11bee018859102ce301237ac6f508d2119449e46f592c211b449c46f1804e18941c783d50de21c9c06b839100620364165809d02ce0cc419f833d004200cc01284cf044614242ab87808de3009c31286d18b220e4235fc4811195189601380250b3218942be847b0af51ade486891505a225b2312c027004a18944db83f9059611ec1aa841d0d16357c1ab85990d9e141c11885b783b216dc1c9803113611a464d580248d1709cc47d810f0589195616282c1048a084a312c0250b32009c10f45fd8a5219522e1c5291319166623d8e4487f70f7c25543f98a4a0fec1fc873b180915ee6af89e2851311ec14444fb8a521512144c5831abe0a221fcc52507f20fec4d082c689cf14c44e444e384e637c2144c47b0ece1c3c06b85c2843f11ec4f183550b2215641dc839301b2031c06b8457015a007404e4027804a11cc722802507ee11cc22d816313ca009c10f85fd0fea15341bd852d0512357c2be89f0851314b42a6837b13ee15f44f78888843f009c3fa802507ee11cc22d83870712009c4f2809b0512087c29684730a9a0dec3ef885509da1304312868b0db6138c273885c894b0ee402989b0843f0fdc239845b070e0e244f2809b043e0a2638f86fc843f205c1fb847306aa107408d837b051221542608553094a15f410f89db09e215ec40444a590aa1f7c2a9885d0df613ec31884a514490a26239835507ee) (q (ReplayFast.packedGroup 6 0x2c4a0bac98715ea05d401e8b0514a105d60a384291616039c0b4817500ee002c6df417582ea0184214816901ce317a214c0d515ce261c214817514ce36e45874b1398ea06146cf4ae781860354657442982d203544c381ef1b8207cc52a82830122292c2148a63149e2b9c075817f1b3e24ca57cc0d503dd105620a8af8961f29440fe8af882eb2b8c5278af502fe06045258a4d14b605d45298b0f197905d60a38a4f00c605d4587c0eb14c505d60c08a5b030629942b083cf02fe2934047816901aa328c31581f3050605d2585c28301aa07ca214c0d508520a0c0f94429930e039c06a8b0514a207f452b850514ce2c2c52f81ef1b822954214809114ca0f3c3764b0b879a1bb4584c091160f370452a4b0581aa36e257fc9670122295257ec0eb129d2bee00f81ee95f3141452b4aa5849a38441ec802d01b507ae0bc8063050e17dc639858f0bea00440f545f7801600342fb424581e209241228a5314aa2a4454b8a5118ce301c5524af5879a0f3c579ca5f15df108c5324aed98fa18b414182d484af085c12b4ae9989a32820e2c1c3038a10aa573c3bf0782297c2148a6495c7051c5254ae1842e082256ec3c117d12b6e00d80bf17d52b6603480fb01b52b560488c7286670ccc6cb49f395a203bc03383bd012627cc3b08c729413282452c4ad38a0a299a568c37114ba0144566ca8f010d2b261df806701e2031c1ed83d514ca29840498ac9149e05c46398c7112860dc452e8a8f00e12b2604983bf00ce2aa44a18c7118e62b1e0bd8a4a957f2aa452b80f103fa00f403d85a30c7a2b1c5298a8d157d2b1e5548a5701e207f401e807b157b16ac3098abc957f299c1ea894314c12af652b81fd01e2370412b821714a92ad607c8dad130e2aa40fe803d15592ace1838a58955f06046934083803a020a556c0eb00f52aa61ba8371130e336c52e4aa5842e334254dc29514b12a6652a82bb14992a5e0fb8a5114c62a46546898714e729cc52c4a8f82ae2962546c0f103f62a2e1ba836695130efc5314a7594ea29f652d8a7982f2292a53ac3d30ae315c446f4a7382ae31ea319c7410c6616da2b4c57d125614222b2c5650a6215a2215c4270842149a214c429085630ca512c2cb14491eae37787aa8f171e2c3ea811f0f9529c62be857694df36c45664a6994d22b541cd8a6294d30e841cb8a6092b703ac673895a806707140194a498b6617442ee412f829e04ba523c09112650c9e193839712b6138432e864f070504c602d813092b70e5c4ad4a43828204b251dcc8b07c928e66e081c9046d28de1588d6a946731444988a3180260d92512cc05030a0afa50dc799107a047c3f846ef8dde1fda50bca170f11286623587bc942f1f040c787b6941303ec4b8c15701110ea61d4844912e11c36234870c91ef026c04c809705860b1c2ad852508bd0ede23d8355076d087e294821e819b0334064809b012e23da4fec0950132156411b421b8436086455449f78b6627ce638894293e3026404b8273180927be04c809713db0bb433949e58132025c4f049e38132025c16582c293c30b2416149dd87fa1182256c47b06aa12b46b649d1908211ac42749cd85961bf4108873a8dfb00d40b286fc939713140ec8d6c93930af429349c5892e31824dfc3ab1a7d26de0548238936705e42ed49ab81d624ba4d4c1bb12a1269624e8d228f23210408f87f488a314ec3c8433d867a11441c949a1838e084a4ccc053016922fe45f803485cf0f6c17345778a7a127c2bb4189830e06224cbc47508b126560b9816b02ee2ba24c8c0e901da03c44f9498d81d6039c59c498588e615724c1c52d0fe902c62ad82348097012c0584367879a0d9a4bec0df00f5013e027857a92ef378c06d497591ce04a24b9c1f303de0a5c6194109821205824b8c3d31c19250601c80789223250448889a492df01741a9803492db050c52c463b8122085c62045b98c7616e24b5c84b0f32063c409496990061f040f1884a92cf070412181f4825f01340974015801e00543564965903221440c7879e92c7041c0e484ce92c30cc434e44ab879e0f0c2554957851e255c0318cf888b711c4244845a92bf092c0f9495d81d2329403d47778a5a1dda4adc3bd07c9255e145828f02f231d24aac3d30715226616682631131254602e859e929f0184656494d986607c24a5c17b0bb5252604c824301b5250e1e2832906c904fe0bd813e928305240a38a8e927f03a403d493d85060ab249dc0f1060524e61fe84970859238e291851b053d164e4ff84d5143d0b66020859280130efc004417582ea0b622eec1430bb9227623f88e28a5715f444e40e3946e14aa021c0e3008524de0328b78926b15345f144b784f212da499c06318d124c60318996925f0ddc01f80788277051c00483750ba604ec00980051a6d15fe2bf848d0979165623485948d23304c09541158aea091c34882c3022a059a495c4fd1ab90b9e1208db285cb0b9c17280da925312042b349159b0e0b6c111831e876f025404d83b6917f09d445f40b181e602c2488c149028626fa3acc0c50eb124362628032916709cc459477d8a821df2485c8b70a1124260c0870e920f2a444f48e3b134d241621982b092070d541dc46a589de0f7c23686a48b3f026c2cf418983120b02258c46b0961032e05f80cb04d123ee13a88f987fa) (ReplayFast.packedGroup 6 0x7260e480931b0229820e4caef14c603ac1e18a4b00c6042c527816d0b8a19f452c84a713ae0e540e482f714c107265318db102ae384a0e2c3bf06e2338200cca5f027e294c548801914a104fe547821680d3297c529813f14a201a45338a8d0032261a09fc06701d60eec5488a6707aa0f6c5308a6501260ca44a48ac718b501a612783d514c20f6c5328949012603ac1dd8ac9130e00f455f894f02e2293a01bca59006e295c0348a62806f0244571876101ce0a0c0358061002a093c09f81fd14a22bb40dc83bb039200dc03c81c514ba01740f54037877601ac00a8037007e29740f5c59f19c629841e28a5e8393168c31382d4838b0dcc19b8af2827f295c54d8a5b15c61d84141842905aa18b46368a4a81032964034c283052a0a4c52581c914b5008e0e281ee802b00c457c8a5f0ede293400a83bb07960f145328a6108aa0e4a00aca63002a0204527401583d60054533896d00d229944f9813f14a62be452f8a4b00c6008c014810b05ce2aa44c38a5719de09143228647189216b436f813700f9091657c8a5f15520054533806914ca07ac08589871496018c4f9896d19de250c53a8a6083d70054533813f14a601a4532802300520204527810b05ce261c0fd8a5681030054533896d13e62be452f8a4b020200740b6813b18a233ec4c3401580d2299412289f315f2297c5258101003a00a40b4824d14ae298c00a8a4f02da04ec4c38ad901f60f4c0408a610282024c6284015802a09140348a650046093452b8a63149604fc52989f315f2297c26a81eb14b600a40858db3061a2aa44c383d311de0da40fc8a610c8a294433d8223085613e200aca6315f2297c09f8a5309aa27cc525801502da293c0858366849b2be452f813f14a613544f98a4b152e00540b68a4f0216261c5468a62848b04fc5298af914be292c4f9824d14ce13540f58a5b047e295c1228a62849b04fc5298a4b020209341238a5b14aa05e41438640827f04fc11e8a570852292c1248a5b02f2090c52a809115d104fe01781ee80d30404525858f027e17440348a5302f6018c4f98ad5160d163e0348a53050600bc0f84069949601a4143862914b501a657c8a5f00d2299c26a8a4b02f604044f985f70b1d18a63148a570ede293452581010506296418382bb14aa02444f9817b112e3142034c62914ae292c0bd810102d227cc4b68c510b1e01a40a08287149e296c1868d2692db1dbc5268031161d01a63148a5713e6292c0bd810118a2163c0a3896d05060a1c4c3806914b518a6525817b020200742148b0b130e042c527862919f63142314c09114aa1dbc5268a4b02020aec52d8287027e18a416a4b0b8852292c0bd8af914be1dbc526803103f6005426a8a6716162c3e0498a6107aa05941c94b0b949605ec52c810118a2163c0a0814705060a1c5278cab14b500566a3801506d51dbe014802302b600c400e86f10edd2c1653183c114c92be60188af906dd2bee15d8a5495f32be41418a4b0202007401780d9018e0eec1eb83d103ea29945308a6314a605ec04980eb050e296c52c8c51028202046558987028e293a57cca4b02022be41dd83d707a229945308a6302f6024c075858e95f300c41b746df83f61b7c00381e695d30404017858f050607c256dc1ab149d0d9e5548367130d29ce1e98a6093e703ac531494986ea2b444c3493f9c3204d4163493182e22b72215c4e114a907260bc814703922ba4083c0eb00f20dd452f81070855072601e81c914a122261e18c728dbf07ec49f45bf877e03ac5718b7685ef2f9c21c848482eb03ac032810b149e384c52e817506e229943958adc80d30934034816901f60c1c56d82f709fa036a00cca530362297c00c85fb1892191c1e684d500ca042c527836b001e298c075876118f90cf6563837501d60f340338091194617142e98647067a135452984d10506292c518813e867b02441e6806701d616fa0bac10b149e27cc53083d3013605a40ba8a5701f632fc2828a5309aa299a0bac17514e629440fb8a5914a6055c10bc089010e031457d41758216293c3b08175049e042c52789f314c20efc075806700d2073410b86df14aa0cf453384d50adb3704529433d818a0f4c45b833d0ada071c109863b859608e210bc3d301360efc075806702d2036c10b8a5309aa299c5fb824714b6295417d863a842f05a44a48a550122085c44446df8122085c30643cf92620d920baca7314a105a657c8169130e0f3c52f80d7018605d40a0808100420dba0baca4b14c60f040b489870216293c07583cf14be05d452986df030a296c1438d8114c2024c37646df949a298c1e080eb0dbd05a60b48a63079e297c06b837719c629720b4ca6302d20f0457cca65079e10562118a5e82d3298c0b480eb81d603bc20a4169879e297c531817514a601940b480d706de36041978a61012636c42dd43cf879e292a4b8c3711a090f3e53183cf149e0efc077813b130e030c4b88a58879f298c1df817514a6042c0bf8181130e293452d80eb19790cde1e58a5f079e0f1c5338a61066e3842573cae3149d10a607680e9082b293c085898682eb2be4061801f02ea2a3c0404175882a05d45254415949e06040bf81c303820b1a0bac9870852039c0a3817514ce2be40dc81c114a2295401e80770b4616ac2e6861315ce105452d4ae782d2))))) (q (q (q (ReplayFast.packedGroup 6 0x294a075c28703cd020601180c50032261c0fd81f514a501b601180dd0032261c05d80771b5a2b9a016c00b1496296c00c898703fa00b452982870e5100b657f800b94b600b40058a5280d7008c063806c80172c245258179004603740628019130e018432685a314c6002c0358a5714ba02ec0fe8db914a101ae52581790032261c030802301ba19342d180c7018202fc00a800b14ae03fc52c8293052e01ac528806d956a00da035c1b90665002e0118019130e03f404040058016193449985a3000a24bc03c8a5d06ea00de6718a5e8017008c5318a4b01ba00644c3800b027213342e98a5d0b5224ba016c1df0969008e011803700f6297a011ca6300d600dc52f806d005a008c5298019130e07ec214816901d6295409b8a5d007e0ddc05d894f0b46024c0068c5d14c2079c1e88da1044904de01b8a5f065e00dc52f836f005a008c52984290032261c030806b006e297c1e88a61012607ec306821501b203ac52a8421084e2682075ca6300d600dc52f802d0046294c00c898703f610a40308091036e36ec639860718ee02ec52e832f1b023844530820d14cd02ee01f8377155901ee2118a4b02f62992035cb05006e1052034c137149500de531835f005a008c5298019130e07ec2148169151a01a41ba83bf14ce00dc52a8099048e036c525807b0dae01aa03dc1790176296a01bc02314a600644c3802d151a299c01b8a5b00f6292c05dc01502d205cc0bd8a4d14ca140c15a855d0896059a03dc02314a602441df8019130e0dd401681fb085201ae0308cee806f008c5298091077e00644c38375005a07ec214806114f233ba011c019130e00b421480230496090c52a824914b6298c03d8a5f06ea01ac528824f02d212a401b8a4f14b205540cb8509097606aa03dca630046090c52a824b14ce036401684290032261c6718a5d1b020724530406b807a07f403d85ab0c26095a011ca630046297c016824f0032261c6dc8a51007a07f455e81c4805b295c035802d02ea294a016ca6314ae01ac0368169042e00b41e183bd14ce2984120809b01b500b652b8ad314ae00b40f58a5514c603ac00c898700c202ec0488c730bea0d8410b806b00da05a41058a610136036c11f822594b60a1c525420b94ae00b40f58a5514c603ac00c898700c2082c05dc21703d629540db8a5914ae01ac036802d02d202ec53e823f060e036c28282690136299c10a8a6109c2182210bc1eb14aa00644c38a6301d6295c035802d00c20eec1eb83d107b229945308a67158e082e27080911bb507ae00c898703d629640fc8a5114c603ac52b806b00da01840b48cc5044a13341eb83d1062a0c1c52e8a6514c2293c52d8377012605bc56e41eb94c603ac52b806b00da00b40b48217198a082c1dd83d707a229445328a610126385c62481ea842f298c0758a5700d601b4016816914aa024463385f51892085c39b80db07760f5c0f58a64842f295404880eb0032261c0308241047e299c53e88888417298c52b806b00da00644c38169198a13341e88a5d14c200fc1bb895a80d7085c52f802d0032261c0b48a6301d60dd41df823b14c232cc638865f00d6295404c8cbf14a614141f28a671b62093426681f914a101ae52f802d14c6082c0358a53048a292a035c20b040e085c0b4806b047a361c4bb420b8476298452f8a63042e05a41058a53047a37d2105c02d0032261c659863f0c0606dc257850514ce29f4105823f193d09161df8019130e03ac0308a59060e296c53e828715aa17d41b0423b842e05a404d8cbf14a6298c52f8019130e1414533824d03f2294411d82631336308211dc019130e14145338a63049a07e45288507044a295419e8a650476157411486b9099a0ee434e423b8032261c12681f914a2089452a833d14ca0efc075802d02d20ea452e8b77028212cc2df8ada844b08ec716421794be00b410b855b044a14145338a63048a28e45294245842a0eec00c8987049a07e4528822314aa0cf40db8244849b00644c380eb151502060408a4e844b00b42828a6714c623bc00c898706ea0eec52c8315060e293c52d816f095e29841e98a650be2158465b8660842f297c112821711dd089610a802d077600644c3850514ce298c283855d044a08a452a8a5103660cf4122c60914ca13845394217862e29620e2c375155900b6531802d0a0a299c0e28a5309aa297c6c08a610792024c0368019130e01840b480eb042e08ec662826907ae088c5328a5103f200f45638c5f0282349c573421781d600b42828a67038a294c26a8a5f1b0229841e480930032261c52a81b7039229741978ce311ba23bc53282150416181c0f5ce05149507261e48377064d00b60e28a530a0a097c5338a6309aa297c075816915ea0be400c898700c200b46c083d714c229940498ab314b615840be8ca30c560b5a016c06d01b600b41b741c582d208f46fa81c511de0b2c51c41c589a237046c34175847a008a09fcc3303dd006600c8a67027e297c7088021159904fe5048a5714c603ac0858a4f149605b403183bf027e05047098c7b14ba29441b881c918e631c410b81c514a607dc0ba41c981221cac52a81f70ad904fe0858a4f1496298c07583bf02da04fc5688a32827f292c53183bf0216293c0b680eb001e2b441e740199412295c0e48a5f14c604fc5298a970031) (q (ReplayFast.packedGroup 6 0x101212bc6e504ad112e372844a81c31b9407046938dca2a92348c6e512a115a637285688d171b944e646878dca1bf233dc6e51acd19d6372896e8cc31b9439d46458dca24aa173c6e505cd190637288fa84eb1b9413a462b8dca1bc2314c6e51b65189e3728da08c331b9466146138dca3512306c6e517ed18263728c2081b71b9406d460789e20b3c03b46038d1a1a1a244ce110859116e244845b11561172300c46f103502d605a8de700a6107208cc27b023117ee2a688248bef0c3455745f586e62e322f6c2e1113116fe1b98b488b6b11cc6bb45958a9e16522d5c4ed126902e605c807881d3039c07487728b3f2d8426a8b668b1f160c284458789d617f2060c2c905c21bec06042f58a6614d4438428f8d760a3a172c2f514e1038607082e500ed15de1cc85ea8adb025c39843cf9466003c1e74561811a024c53544db8206136a281c3bd07320f8c64580a2880b1df445f44038a4e00d62028403006913e60b6899502f62c72270c3c307d1136e0bc8a46861f0c3c09884ce89af0ebc69f43d588da1f020dbc151036d0b1e0b382c6871b0f541c6411982ca101408c44bb8132161a25bc08f0d8512d616482be895f151c5ef8988856b005c15a449d88de207224dc84108de20d2241c49508c1086e10d800488971bc438744438666331c4a140cf876a033c1d8442b84ee0462214c66b081d108629b848117f901762ad805c882b06042bb43fb81f202121eec4c108a108ee11d82fe846707bc6e0823d04650f5e377884287a310bc09643c9982604c21d4c7910f390da6291813e86cf203c235881086c30ce41b7434b890e12f219ec49d1b5d07ae29b81ea80d309dc03443378786224a199c3c50e1101f62c2807c864f0efc4b8431d829e1ad218ac0e913190bde06f894085df098c66a42d5807225f215ac4731ac50a9e29e89a4822b0bbc08a427d8a5a09f20e0c1c1096d0a761668914852f11d446a4295859a2392143c2c90d250a16233844283cb07942ed426981ea34fa12dc5290a5a23aa12bc059185509361d581e8849311545fd4245848e353a121ce411769090612481f28477322463f42258a1e13ea10bc49b1a45080e0f18202841b0afc6e082a08417084416241ed8b0611e425e4023859a161401141eb898213cc26d41e782e20a120e4c05b08361a420e1c3c30ef506de20d812c827f0a7414f8249027d06be59681ab95e2051c4ff417d849207d20bac2db04e635aa0b4c53509f5030617080c10d1504ee1df83e4827301141a585b9014104de5a88b5f050e2baa099c46d07f5047e1df813a820f05b40ca40ff823e203a075c3dd090619d2070c2e514e224aa060c581063a0c6c1738574817703d40594081887e237c15f407d859a261203dc10f02fe059a03bc53d111901b602280e10b6a0582035c583026501a66c382db1b820a8a02ec3b9076a0cc41c940378a1617f2016cb0315860514511402384c60c6a00cc619067d00563a2871f12a500462ab83b0801b0f040be864c8017043c0b3400781de347a002c023000a2a2452f800b000e36b2005c019001603fc011400b800a2bd4569400787822bba002c005000e294c54d8023018a07ca003c019130e001c52881b10046037400280150b46002c300801114ae2b8452a8a4b001a0aec49b81731499002e0038a510362002c00a85a318ba079c002802301ba00644c3806100d200343264015800e294400c8987007a002c525802301ba031c03b8147149e36b405d81c5006e2972003c00b1496008c0608019130e00540168147149e36b403585a30176297400385fb1892191c02e8091012629544d48a6080bb00644c380231496051c5278dad01ba3814532842314be0dd467681c4800f002c0118a4b0032261c0168147149e36b403585a30176297402e8007000a29641848141054d001e00c89870176297401180c1017e00540d78007006a07141978a5e80d7001400c8987149600b4005802301ba018462e800d0c9a01a40b98c43153100b6005802301ba004452b806d05f2096c005802301ba00644c3807700d6000c016406d8022295c00580051496008c00c8987001a00b40b9817b02da29345328a4f1b5a01ac2d18c5d00f6297c5468a670bda0a0c6218afa80d7008c525816d149e36b40bd8a6501ba00644c3807d15521052016c01114ae292c00c88bd130d00460058005001a292c01180fd149e05b406e8019130e01844d1400b800a292c01180dd0032261c03081fb03f2295c52880fd14c6293c0a3816d001a19342d1800a801b02440478a988017008c06e8019130e24bc2668a5c800b292c01180dd018e00644c3806114b605e40068a5701fa298c52781470016294c143899d000a2942005c00d14ae002c52d8019130e30ec528803d0046292c07e8a4f028e298c0bc80dd00c207b44b381c314aa2b5463b8106801b002c00c8987001a07f40fd808114a206e4529400d8046037400c898700c2292c52d8179001a31cc2fa85d1005a294c14380eb002237fa016c00b0032261c016803d14a206e401180c503e900b60058a4b14b605e400c898700c2008c06e800d0c9a168c0168a5d018a317c5718a4f09ae01ac528402d8032261c01f806c801b002c52d8a4b0046031406080150122024c001800d14aa29840168a510376254452e808100da168c62e80eb09ae) (ReplayFast.packedGroup 6 0xb2c29e82a705e214ac30c89b701b5074e218814103a60c0a2b0c5c713fd0c0e29a85430d6618d4353862117ba1aa430b87110fd6210c6ee82d105fa08ec4c4859d11b5074e16584310282057c23a85350a861a9c31087110fd620f43de883904da276434c81cf03a6078c1f983028a8f02a41d9427f80d609fc218843306ce15343e7844d89da17f213fc06b086601ac29a854704fe20642a1844d0ac109fe218853504fe150c2b0c6af0d12204c1ee87b684ff15f429e836709e201dc2b982cf08fe15842a685350a8613ec35484dd0ce209fc69088c684ff1a9c310881304fe1d8a2b0c535118a244c439854303c61c24353454785960bfc23a815f0a6a150c3538bdd103211d41fe844d0cde116623f802708b1146626084f308a10bfe035843305fd0fc6275873086070fc44ab42ff8a6a15340358141052e1a8c27d84eb0fd2151c35386210d52185c2a6853504da27646ee80471056047438587bb1062073c260851903c60fbc4ab4297886201aa13fc1e30f6d09e62e38d2d047105363f484690fd903a6165827904220b14512800a80d703a440380e90a6a150c03586a90c2e05343f9892d03a21f720a6c0e90f8901ae074814d059614d42a186b10d061aa430b87f3125a37740e6811b190a12b40358940829b03a440a414b86a20a5a074c0e90f1e09fc074814b0f6a1f343f185490d6618d43578c8104a232440e8820502920fe20a5c0e902961f8c074814d0aa627d43ff414d81d215342fe846313a61a7a0a5c2ff04fe069c15780e90ac20b2c2a486b30c6a0c0c2a686b10bb2052c2fe87b511ca161c1aa84a90a921acc31a8303165a07ec0a68ded13d1052e10a893511aa272c1aa814d03e2046c1658b2d12a2052a13fc0e90ff1080e0e6811b095903fe29a892d04fe07dc3b140e981fe15bc074878d0a6a150c3d986af1902080a303cbfb002d080e3e587e704a201d410187f081d303fc07485350a861aa430b8ddd0c0e0cfc217878a8adf15bc07fc0e901fe183c3d985350a861abc34487f10982114425784f10d821fda307c5350a861abc34486a90c2e3774303842f1436130422884af09e2183c36087aa8c1f218436088428c0f185c217878910c21ef207fc5350a861aa430b87e501fe0bfe165806a81ff37743b880ff0f4903a629a85430d6618d435786890d5203a42b7860f0c0e1b8c64882ff0e6a22441678895098225242284607834e14d42a186b30c6a1aa430b82af125a181c18181f703fa2cb44f481f1003e021a307c529142e10dc3d986170a9a24b46ee81cd023612b43dc87c10f761a943d8456f8a6a150c35486170f6e1f9419f87ce81d3069c29a85430d6618d43588683055e085407481cd18f615bc4ec86e313d210dc25482cb165a254436e860f03f60c0a307c86b0f42219445d88668adf03a40e685350a861aa430b892d0fc903a621b81a70a6a150c3598635055e15bc074860f0dc60b2c18185878b0e2c9a307c1a70a6a150c35986350d52185c157892d0c0e0b2c30746078a6a150c357868912d6130425781e308a22594303888c8c1f0c0c2c3c24f03ee08c44b38b2c81d3069c29a85430d6618d43548617055e285c16587b3164e085429a8ddd0606011c12782310472259c66e8b2d13d206c4074860e8adf1f9429a85430d52185c6ee811b095a15bc2a685871019254e268895f0a11254620c841b0aba2cec2838b41007e2cd41bb81fb12b925262788076928320943cd884d117620ca37dc4ed0df524fe277846f06920892204c4090d3120be50787e68dfb20bc4164561926a1fe2270c4f309c90cf619e8daa83730bac37e40f181e21382019c1b90065047e073811e867b14f419e43a3811e158200ac015074524de2a68d5491ef14a44c146fb88d613ea08ac0d50229001e0b880068d0f23dc34345198a5a1462345c9e30d15198637d8660926b200c0c7878e8dc71b8c3f74933908e11a44194285881e35e466f8284925f156411844af89e612ba115c22b1b1124ae08d85b4922f20f4235884a905f119441747458e8a20f248ac7eb08de1fa247dc83f08de20ca22ec16311f61174292818891f7058c22f4773859a1dcc17748ef8c32088c51242f185e229c2475c7bb09d61f12472c7fd09d6201a34fc69f0ffd0f561ea87ba91ab1ff42368802917f152c455c54d10b522263ff846f0ff91e463c887bc90fb222450c887c912f13041f68776912703d411a488d9b8e1d8a445c4310559089611285138a26102a444c46b0f8121c6235885086171dcc118412b9b820c2a089c1130255208650687ea9023125c2398dea85e70bcc27f888a901f125c697479188de1eea3bec52305410c2e0f7823d04610c16182830a8ef71f44277881a8d3b1a7400b4773815e08d23b7c2751be11d8606380d703511d1623788308e2b13ac1be8714841b09cc106473b87ea10b2174c2e905d6036a39bc2cb046d1cc62ca88388e5714c423284810c3d1ca60dd8d868e3f09dc14f46ef84ea149a300c6ef103d1276300849d122d1c2631087628dfb09cc0c3893f05451bc629e8d508ddf11a440d46e5904211b440d46df818a2fba361c6c30daf1b5c1cc839715011b5e5d783a115091b0e5438bbb07362ec2070c2a701c11aee07b80b289771b9425d456d8dca15b2201c6e5080500d6372803481831b9406044058dca))) (q (ReplayFast.packedGroup 6 0x4ce21982ac80d705a409986a3121a07c4013819300d61b543e2406b8b0a0be403582cd04c60a542e386cd17f20b8418f406b8a8e1f443ec806b0fa5064e0b481330d46009c17c869710a220a43e4883700d7151c035413384da14d40b4813311f61d142048dc2826714d40b480270a861aa435786170d121a5c09984330d8213c46ee8861190a286c1ee8788826714d42a186a90d4e188433288290f92215c41b834903c6151c2b987630fc2067c167889880e7125c32c406b869211b42a486b10d061abc32486a90cae01ac1ef813306f20e9c0b8807300ea064a0b4c1d5004e05a414a82ef04c6171c4b3888b0d9907563da8169004e01f40ea842f07aa23ac15a887510f10ad647582f50a861aac0b4802700fa14a42ca87be83ab10bc1ea8169004e21ac432886310ce152429a83df0d62187c341847f1172062c177807d113221a415d872b0bae21ba0b4c1d50f9a075421785bf0ade17643e985350a861ac4341846d026611fc15a81688b7f07542dac5ef0fa507562fa81d50a8e10bc2df84ef09da23fa0eac7b10f6a009c21785f505ea150c35486050c2e377408d892d03aa1ac434186af0c9216141ea82f90bfa15bc2a7854d0b6a0d0c334866f0c1e21e2337c3df117204cc1bc817102923252334c54f1102183e16489848c0b13bc3dd45f5885e08bc297859d8b3a17f215ac2b50f8516fe2a48c2d0b7d17be27587dc8bb310bc3ec45bf83a20cfc46a827c8b6b16d4441459d8a9a1fca2c3c5290d0a1a5c2a689448ae71e7c3fb8c3f108515be2fd86e50bf915a63f587d5067e1ffa2a3c1d113b1089635182250d2e210a14fc791044a0a7a28ec7bb09de1ec2289c5130d090fbe6e08766816702cc45b83ee89eb154c205854483cb05ec0f244038cf6100a115c7ad06fa1ea208bc65508b2045a02ac05504550fbe35d8508850b233c1f78284896b0ff44dc41f59c5e38e207fc1f502fa03fa257c911153a279c0a28ade84ab07142998744838b14a427d8543024323ec12a86ab024100f601e81c48957086c553448990e2210a0c7c817031e213a233c8b70b1d116e375875b06ee16fa22cc0d504261032208c92512320df4490440d857e0614162437393d20dcc59d40d981b226ea1a0c51d0a360d0213fc52504fd0fe648e869b123d0826104884086e70dcc59e43f1891e122c304438187e20e041b9837717890fc65e18a2906ea2f021f7c37706ea2e7a1f5ca6914de2b2a1dbc4c5099d0e06515837114590bfe17f89fe848722a41218411138d0c0e57e894f01be2a1a17fcb7f06ea2e0a0f0ca3503c228f214bc25f060e084c25a428985120a5a17ec0c501aa069214fc69710fd088e1118668852f281c500837114050a26144837706ea2e22144c5f5171d0a1650983711429090e1bb83731621080e12182030e2e288a13fc523068108ee238845a8413119c42442039a720dc450e420191c20a7a0f3c67b0edd073e3868712824f11b4234884482430fc441540778a7e223a035c7511171009e0138077100d009e013843300d503fe1258574804f009c07f80770d3e01dc03583550242073440184650fc62004092c92b07f104861db84ad1ada0494093867a804f01dc401854d004e17f403b84ed0f99009e03b87e300ee03fc14b82cb0a921a9c5ee86a90cca1ffc20686ff0e02048408e87fb039e102c1a18347100a1a64135826f0b1a177c30286510e06152435886830d521a343388665042a009c4008285101614f411b82a705e223bc4c585470ad1009e1ca8439004e202c075838104121d3a0e7c3eb07da200423a815f100a202c22c88ca81ff01dc46a80770a9a23942fe40e3907e11ac426407781c601dc3f985350a861aa430b80ed8fba0cfc3e2407780ee03b423c89d281db038c03580770fe603b441f884d08d609b429a82011b86047438e85430d6618d435886830d4e18845ee89d9039a050411b885b13120bf446d8735095606b2076c26d0a6a370c10189d880ef079c07182010a6a150c35486170fe60a5c2a88ddd13b2011c0e6826d0d4e188403581410e3a20fc076811d108e1f1442980ff039e078c45783fd059e255c42d8077064614f424b848883cf038c14b88fb1066038c0f3883e8403038c40a41e78a6a150c354866501c61fcc144822503a70d242fd40ed87da1b3c3bb8343097e133a071c2ff04fe01ac0e981e70866038c10084ed01da1f2a100c4310a9a05a4076882081c710c429a854d01c613ec27680270a9a1f6c3e588970fad009e23a802683cf10c4219853502820c0c2a680e309f613b43ea40e388c6038c013c80f092e009a0e9c06b05fe14d413f85430d4e2f7416586f303a6079c10080ed11e61c1c4c4420185961bcc29a85430d5e1a242be82a705e208dc0e689d910d623b43a684c10c32234422841e780d60bfc13f81d30a6a150c3538bdd040203b43fb82d10bde24a423f87ed0363005c1fe899681db14d42a186a90c2e27646ee811d02420fbc4ec826d0a6a150c35986350d4e18845ee86a90c2e0b4417e823b1312305425781e701fe03b427a81b10e321ab21f7c5350a8609b4353862102821c9442b869907de1f240e781e312ad080616585350a861abc640853d02be14ac23a81f3055208dc0e689d90f661fb43f387f103c61b3c5c18377040108de165856f012b026404a82368adf) (q (ReplayFast.packedGroup 6 0xe843188b7c86570234033832a868b0e541d0838d06622df2078cb8701e22dd407e8067165a0234195cb8305560d0a078c08d00ce2e0c1e082ab01ba03c432d864d05b305ec57840bd80062dfc05e8b84807b27fc366803d16a102f65c183c1055603741f480f5165a019c5c183c10556197c32d8c710942001a001cb83170a0f0405e8a7701e603d416c89ff165a2e0c15580dd035e018432f865b18ee001c001807885b30aac5c180dd07d102f65c18b8507820aac06e808d15e2018c0bd80bc80d727fc01c806116ea02345c183c1055603741cc806b07c6086432d8b73096e003458f82bb16f502f632680bd0cb610e41f1839507322f9c5c042ab85b22e0c063834519ca108c1558d8115e22e1407d80f301f21b5c195806316ea29dc596846b000e16ba1a2c2d9018e2e1c1388345170a2e0c1e180dd06ee27fc07d80f301f22dd453b8b2d074211ac25383e6868b108c16ccb8301ba0bfc5bf80fb01e603e403383bf06e22dd453b8b2d16fa023416c85b1068a325a244cb83018e0e541cc863117010b66028846b072a0e645c0833105b20d7420d8ab088d7010c4bd8b511562053c63d42d985b213345a8436799ca2dfa122c24516e50d160b68af0855727fc5c182ff06ee09c66718b7c84430bcc06d421b83b2076c20140e381c6118c72240e381c6009c4e842058ab2125c1a240e381c6245c231820513a2057c2448c7f0d521a342a984c109e61a6c27282cf0b110816410821b122e081435482aa840b245c43e83670d46074412883950aa6182c30b82210b6e0a0413882050d660aae61889d0840b094431a85ff0e823244102814902de172c23582aa86cf0b241b3421b8596086a29ac82f1039143e1078234895714a4287877b19050f3643d88d703a2228a1c5c45512a905860208105011e019c1e68ca3192e17842d88161014210e41ca838a800b00142554375977e289c1ba8bb8851714e414586230acd0a3e13681e3051e0cfa281c5030045147627586da8a2f133c261869c8a27076c345450f8a8631fc29989228a172094275881a8a070ab4154819b113113ee404885503c61f1a27ac1db03b21b9a234c99f092e1e02125c24b12e50da6234836882770dc409d43cb8b9a18f41e58a310601139e01f80791356039c59944e39212386222cc45902ce1952270c5571b890afe6e088e1057d07860f084e684eb0d441ac84c704ea1012243c54104ea04fa0f0c1e106ea0ddc5e3446f948a2e4c5a78ba90bf22c62236c4c503b2133a210c8930615104e29f8353898e0d4a205c273080900ce01981ee8813180c272435b87ee06342bd435386b6104c1a986ee843710243ec4005800a086c10e8ab6872338041c8429b8a7e0a6a204c46b0fa9035606a80d70a010a6e176829a874f00c40b343798a2217f2093c1270df90da62a68714868703bc498422584c61dca106c53d102101b60b5806c81830b844f282c90b0214f415380e105e2030430482ad03360c7a0fbc2a505b6008a090c46f069204820e9c51b0e3e19ea035c0e50a0500de035819f03a600dc2a0843105620bd20e9c06b09c600da090c52902421aa42a1850b0a1d04863328512806f0484165890d006e04ac0cf82b1116601aa01bc12100d6083417684330d4600dc0cf81210866074c035890d041a0b3c0fb8224841b0b2c10642258a921a9c5ee822509d620dc41884f30ac90896426885b10a6108442341f7859604ac03582cb04e627c4459820d11f20b3c17584c30d2a1a740a8824f023208e4118867b014a0aec313849513b9074e40684eb1029048609081d3086d048614f81f70a5215240908224853f121c00b8d2883a710cc0fb86a303a601ac2be8225092e276a112c5fd0a9e153442341f78a8a1dec2a486a90b6a1994276893f1065074e219829f033e1a8c16781f7044a0d0c2fe850b03a50d0e2a486b30c6a15141a488eb101a1d042da4037806e0d0a0e9c5430d5213ec2c381d311410d0e27d869711550a7e14f806b121a133c29182a11b8217044b185090ab20afa14fc433068608962a486a90c2e199414f82250a5e13d428b85b70b690a7e28e829e85eb14841b442b586b60d4c0f34299854a05d2146c135053107de3bd856e833f01ac2a0819f1b0e084416481d585b609cc09582a2833f15046c382db04e604d4151419384e623e20b4c4ef0d2d01ae0b4806b0ffe05a4035890d004e064c0cf829503d21d942a186a70c421abc34480270f7a20fc41e851904c607c436682ad02aa226416782e10ec6078c4ac419f82d201ac3b285430d52185c2b487bc832705a40358915119a1fcc275859c80d705a4035890d03e2009c0c98263052a0bbc0f48207100e1ff43da8805098213ac3668533055a05542a188990d520b8434684e11015064e0c9816900d622240cf87fd06921fea0cfc19f0d52150c2998804833f185c332840b0f6a1de43e641938fc601ae29a81930a861abc344806b02d224340f880270a5e1fcc131829509d607a446988670d9a146415681550bda23620c9c06b02d224542ce406b82d224340f8802700d6064c29a85430d52185c49686a70c4209b42a989f50b0a23ac19f85b5059a098c14a82ef03d21b345fc831f059e0aec3b1828d03f207dc30889d4832714d403585430d52185c0b4890d03e2009c475833f0b6a098c14a85c70d9a) (ReplayFast.packedGroup 6 0x184021406b87562e0c53b80e507822bc4030c08d007e2ac4001810302f6314202dc94b15e100fe003843307a100f617b80df1a2d009631e85cd06ca004c63a4007807a2df4003843717e6053c59689ff007e00f45be8025170500fe01f80e7000601e42d68663170601ac2f88b84808734fc53b403d95e2001c01e8b7f086e2fcc0a78b2d13fe047c5c1403d800e00f458f813102022bc40b9832f0006360446e8b81170a313c21e86bc807b001c02d86e0800f2e0c01e8431000d00f62188b8308362df401284070006000435a89ff007e26ac2d28639069d00960008377063a27fa003c41b16fa046c001839d07420e7c53b8cdd13fe0ddc3d180250f4d000e5c18003000e050466e8af1028227fc0a283d11561000e003814119ba000c5968001028206945788181034e001c4ff81451562008c6174007807a2bc40038b7d13fe0514558841b148500f60038b7d02820004038403981ca28ec0504007828200040038377011227fa003ca7700062cb40a08039000e03242fb89e51a4d001e0018b2d000e0e8407283e50cba16c43174039807227fc5ba8a77007a0e842d9865f0bd6010c19b821504322d441228b86807b2dd44ff83a1011a05046388c7705aa1b3404f8ab100b204a455880610062043c5788b1f02e6070c5c38e11064e2dfa01cc141001b0004044400787860f045c382e71709000e0a08001000627fc57881430d6a2ac2001c06f03550006006800114ee03cc0d7800114ee03cc4ff803d170a00345968b830556001c0018b72800f018404883428007000453b80f313fe018407b8b75007a2e140068b2d02e22e0c25383c10006148c28f852501ba272415b8b1f16f6023c17d8c54800300f45c2800d165a2e0c25383c105560374046803907c6197432d85b101420004003403997060e842448b7c801b00f45c280c70186031430980fd14ee2dd403d8ab101e2177c006806d163e05dc2d3400d81e216cc06180c5018e184c53b80f913fe00e40068b8301ba2f4c2bb80a316fa2e041ca8e0c81e301ec55880c3018a031c3098a7701f227fc1558c7705ee027e0a28af080f7030c06280c70c2629dc07c89ff0072003401e8b850006147c29282ab170602fc088807b163e05dc04f80f1037a095c19181dd099a08545be83a117a616e41a640f181860314063861314ee023407c89ff007203f45c1803d170a0f0415586cd0605027e07e8b7501860314063861314ee03e44ff82ab1706016402d86cd16a22df416a821d19262f4a006c439170600f45c283c101ba03ec53b808d01e22cb407c80fd13fe2dd40308039020e2bc409c8109163e01b4097809f16f600342d7413980c2023462c412f8572000a083c03d05b22e12078cb83007a2e141e080dd0316129c0b88af1090a19dc33e85d10bd217740ca8ab101e206ba07dcb83007a2e1407a8b2d094e03cc4ff82ab01ba031c57881af020e179c2f18c770796139c1388b7e81e3053c6f6406d8006148c28f8525043203c201ecb8300da2df407d803d13fe26ac2d1863d064e011207dc0fb007b00f4022c42316fd00f60368b7d01e629dc0228b8307420c9c31f85b1007903ee0368b7d1706108c5bf80c7018603140d7861314ee0e8409d406d970601b41e183bf06ce2e1a078c9c916e501b60018b8300da108c5bf8af101f604bc4ff80090ba603c2097c0fb16fe0aac06e80f9165a04160b683ce81f705047098141000627fc0a28ab1022230e2078cc4f05722c7a036cb7b017e031c06280f1165a18a40368a7701f227fc01c8061011a000c15580dd08462dfc5788179079e17144a781450c8e1b345588943037a04443488b8081e32dec15580dd02de03c44ff842316fe2bc41e781411c2503c60358b8280db2e0c07980f513fe2cb4035c42301e22dfa01ec0f314ee03740504003800601ac5bf832b14ee00f40b08b7d17060e8407c8b2d01f62dd4155806d170e0cdc32e85b108d501b60338b83077e0e840828b7b0556037403683a509460f9c1f1410581f22cb404682ab170603740b785ba80db2e0c1d08325055610e40368b1f08aa110c5c0406d97060e8407c8b2d05560374036813902020414203812f1561058601e80f9165a0cac53b8b8300d62dfc00180dd018e01441b0839507322e04198838b06ba2c7c20d816b156205841a28b8686c300f407d8b75065629dc5c1806b16fe0efc15580dd06c22d4451d804286c3000c212841f0996149a01ec32b14ee2e0c0358b7f0006031c06280bf06c22cb4314838d007a04ec2668b7c82772e0c06e813b07cf197c6388326807b2dd45a8803d1926010a1c6c39500060cac53b8b8307322e041d0896116f90d864ff80f117050cae5c1806b16fe03cc4ff80f5165a03c608f8af080d7108c001c0c7000601ac5bf80bd884e0d82035c0c3018a031c5c18b85094e2cb43098a77017a2e041c680c3018a031c5c184a7165a184c53b80fd16ea01ac06180c5018e2e0c2538b2d0c2629dc07c89ff07820aac06e8a3b0bd502f65c184a7165a03f45ba80c3018a031c3098a7701f227fc15580bd13ee15da05ec0c500d7085410e821916a2353c5b94003970a000c5bf80bd14ee0cac59680f901fa03c40358b8081e303e44ff803901fa2dd40788b8307820aac06e838d07c618dc32e86cd0b6217ac10a821904890e365c180c7072a)))) (q (q (ReplayFast.packedGroup 6 0x17ec396877b0ebe1cfc11d876b039e094410f406f8b06020c284801307f6133403786b91c22026c2fd843500f5026e0aa820280f701ec41340838026160c2ae8229086628ba03dc49d095501e629b885c80e31304275840909b1004e2198012807313cc260853709d60da42d08937059e1adc1038672802701c40098a2f059600e2038c013062600e62c18d0c802701c403c80130072391203cc58306223432009c0710342022421783d10752004c3e340718b0614240378071114a009a038c06f09fe01c407a80f9056201e426783b717e237e40f786c30d9a21ea03cc06f0b0601c425c855d01ea13f403c800900b901e6672807101f20ac40e48011885e0ea4008407180de160c20a81a280df119c06a81a280d71334028c2b1040500d6238834a80230acc4134009806a01ac2ac80110012007c139865500a211d403783b080db04d41504009806a01bc23a801100da033c035806f0022008400f8585006a156400b82490caa148c004406d814e0ee2004c009099d0046037806b002201ac2c1857d0b0a156401a806c80df01bc23a8d2f00e201ac03789cf00ae15640a586610d0e0ff421281c680e300d4035858308ea01bc06789cf00ae15f40668585114e052c263864080df01ac2c180350afa16142ac835900db005c23a80cd07fa12641c482490c56221441d406b88ea01ac2ae806d099a3502036c47500d6391426481930013009c254806d0552215403781e3001101ae23a8e4500d6009c42a82a900da01bc0f18953000501be013880880db009c3e3406b80d609cc26388f880d7052c23a8dd90aba00d46a084cf076e0ee41c380170492146c0dc806b018a018410989ec80d70ba406d8363196a19ca033c3b5019e018607b890a80a3115400b403588ea0b2c2ae84750596014422e857d0b0603344e780ab006a059403080670c3208c40a584f480cf11d40288d3080c3014423a857d0b0603344e782cb08ba02a41078d3101b500d616585e50a4a082c01a4051859611d42ae83870362026c02884990c31014602883890362115404d84750596018460886e70d2226f2030c2cb047224bc05582110dcd01460d88389070e115404d8475059600bc00e827b0d0e062416286270c3202a411c83b900a2016e23a855c80a316142be844b09961902023c191127612c2022c2ed04e60b1a021c1e3000500fe29084cb083900f62c98a268077226401182ad0336038200cc52d003100e623c8036804b2bac4fc8147164d004e5558abb03fa269a002c3a907d60014451400d8d8621ec0f18900800700fc558800d13fe00040048b8100062e0c2118b8515e2040c0bd86d2801b004c0068b2c800300e4012800917022dfc01d85cf0c9e0ccc21c8001170a10f458f8013165a05fc041816680032dfc0048b8115e2009401d85cf0c9e0ccc21c8013165a00040c1803d0976010c0208045163e059c00e803105921982022c03f1562000c6cd404187b615c201ecb7f00122e0419483c515e2009401e836b0076173c327838309820ccc2ea862d007200fc558810300ce024c000897f13022e1c6f284d309ba13cc0428b51008e162c0da804108762c7a021c013165a060c0008e088083004c596818300020aec5bd81791c120be416b403b80122e045bf8af1004a0ca41e28039007e2ac408180670126000c0008301189e26cc5c28b1f16f602145a8804700760e0c328858d03660aec5b9403b8002025c3068009007500f601f8ab1020600245c08329078a000c000863f0c86193c2e983830602313c4d98b85163e2dec04b860d00770aec6f2403995e22dfc0048b81007e2ac400189ff00760bfc4a186430c8e174c2d680b90bb500965c1839500122e040098b2d07320e5c53b826916f9004e01c8a7700122e0400983c702e2024c0128af10ba6018c65180e70ac1004e5c28423002600e417f85c714ed004e5c2842316fe00245c0803f1562250c0218af08013002401c8a76801301045c1803d165a00245c284a7078203bc1ca8013199d00260228b8300122df41b883bf007a2cb40778003020a2bc2021cc010bb901065c1800916fa000c0f489ff1356004c2d1403d970600245be80030026168c4d589ff001b054c006401380122df431e85cd064e00f45bf40098026002453b403d884600945c240399706039401f8ab1008200f40218b7f00722df466d8009165a2e0457883990bba34ec0504039877e00e2021c0e5007e2ac4020800308462e1457880250206173c2d885c90c5e02840918b7d072a101c0288cf080730e841b88038807b2e0c01f8ab10082000c4ff85f316fa010c01e839900122e02021cb83000627fc2f98b7d01ca0bfc021842317022e146d485b30ba2009601f8ab10006016a009c001137d0026198803f1562000c004804308462e14578817b0bb6173c2e985b10b520bdc4ff805119b6384c59684310db225ea004cb83001227fc01284311c250026072806116fe0efc01f8ab100820cc400180790b4616b431e866306ca004c57880030012174c1df8c4f06022c7c5c28cbb071500966bf8a7700c20cc45bf83bf00a20d741ca803f1562000c66d8b2d15e225ec0b680250b5d0186198803f15620bfc028824d19b6384c218835d14ee2cb41ca897b14922bc2021c423170a01ac5f38439170600fc558800300020f0457881e507c2) (q (ReplayFast.packedGroup 6 0x1a62a08068819b09cc1fa8541027d032e413804506e5021e2ab808709c1028630c823880ef00dc0d382b1008a000c59d8b2713d22cfc53681f9073621ea02ec3a9153d006e13b802f0a82006c51b4045831e1e72014c1b7005200c4200801d090d00ae29f805d127201dc01589ef0afa0114165855d082611f2022c02b13de01dc26682e505e6131c45a82b5121a084c022407780ba00ac1768469018e01dc24b89ef05e6028417284c9116a059c27a84570ce5031e26188b081430bcc06380a1099d0326218847c8143148c29f80a0818f07bc6dc83b6818b14fc13980a185da0a8a02ec2a706de14fc139833880570b944f780a1005603dc2be85090a7e09cc17682a103821702015c2a70afa14fc13989db0012262c02e83b3094a0d5c263802a818714ec14740bf9c221c9a05cc273052e1452056c64501b615d411f8508814f25e451140a3875e057a050c2a705ca088204fc2cd1a1502660e6811b095a00da002c0050d39020e28d82f480f70a4c1f74071915a243a02ac055109d01be26684d70529015642585330fde0154167880312d2223202ac0550046019e0aa889880ab0ab44b480230482000a01ac2cb04ba143a015c4531391006e1588200802735b401b40058012181a000c29f006a00ac01b84c9000a00040098027006e006c028c1d903b609cc4f88404802700042c18013005600d401b800500a20a7400d4051802600d401580050002006c0998320803724cc42d87dd02d220ca000c5830026000400d802a800b00d4015842f0a9a00142a982548037276c0138e2b05c21dd2002c0550a9a0014015889f004d001601a802b006e133400d80050002014428588230aaa1f9a028c2e306be014202ac02b085e00d402a882b107a20e4037884280ab00d401580550cd61ac4286405580aa019c1a48829103e208c037c37d131e1472033c54d0a5220dc336882d0f7620c427983ed1862130434d86a90d5e0b3c350868904d614640f587fd03be0a8202ac0550abe20b202ac4eb0abe048440f402b885e00d442a805510b220d44138841109200ac1a4851d0cce1a3a02ac85d104e10bc0028035054e0e3c21987c700560ea4096879d00ea26ba00dc42f086604b400d40398a6e13cc0384021924a246420880d1124d006e2178733002601540108433084e006c3608005006a0284033872700720ab41838e2680731444483879d006e1e4c0e684cd0e5e00e41eb40678562241c3cd87970f2a1e641b4879e8043163c00dcd81085e001400080350026160c251850519ca01bc70884bd084e008419d83ff0ab610cc293811300f6021c27080990036019c041401b920e006c13980268133241c5108a11134e27a44e080931322194a043c2ad0522326a033c099062a027c051808716622e2c0a38066814712bc0338ba0813f2c3454a8ae50292019a043c17b1546021a04ccb4d174e28fc5c88b1502da07d4043c1fb0dd222f203dc07b162e020c1e08b4d174e28fc5c88bbb127a17e2041ca4117ae2f2456b83770a6901ee1de83c708de24f45de406f8cf224342e0405588660152033c9ab06ee345202ac42f000a00d400980670a820ab459e8a1f1602051c5da87931a7213340e4803700a9019e2178001085a26d401a80050722004c2c184bd0ab604b4033803707522b3c4d68aa11526051c00d4067825a13340338ac1040614d2033c40107fe0ab4158809909ea1ca408b405587522b0201cc0830a62321c3c584ed038900ae42c884906fa20d200dc22b0f5d00360068854800b10cc002400d801a000a002c001006a004c2c18cdd00be02240438c7b1c2637b425e88c9018a007c01b84770c76084c0024011899a09fc27a4001803600041f88e450026160c2ad831f00821422000c001091a006c015801111e2015401c842308660ac41ba8826807310cc02f4011891a119c0088433011100462178035007200dc4138035006e160c284806719ca0f2421982b10021019e21180518866014201cc48d091600d400d802b0b06142446f80b30a22004c266842f0d7201ec1b7845b07020a1403782fb102d00ae246848b091e1864233848b091e186416580350b06036c364830a8037160c0338035091a02640e7801b0a2200ac04b81dd006e1e0c3c3876d0f0a1d4c2968038813302fc04c8225003600ac0ee819f0e45000600084f10b061424246801b005600d42c18033006e32340658067859612cc2ae40338f061e1c2798784800313c403380550916123c30c809f10aa00d43c080330846000426a8bb501462eca019c035047a10bc01940a38d762a0c1cc8834813f027c48240a1847a00ca04fc3f100cd015602a848f0916186202ac035006e2fb402a809f099a1ae446e86c100df00d43c0890500dd027e01a80370d72237404f8781096600d401b84cd17da015418b806e813f12442498608810731fc354861705020534297869680d713cc42c40678b06234201ac01308f215fc23c85830aba004c0f6858308f20b2c033806b00c20f4c0568021006a0e4a035c0130b0607b401a83848027160c00984cd00d611e45f88c450ab901ae25c806a80df1b0c101877b0c021a5c48d406b9c8a160c6af80130b06020c284867907f6133403784fd19b21ae447a8c451c22027c158806b0d86246414d8026813f13fc27e818b033a066404d856d0c8a) (ReplayFast.packedGroup 6 0x146c290846d0256025471383b3015619ec01082cf059610ac15d8231049e008a010c007099e0b2c04a801509860014236812b076602ac60d812d02a2074a003c0150596025400480110002131c1a8835506b209e43158021007203a418786e1057e00a4160802705521c3c06c8855000e0354671859f007a07e43e34039802a0d5400084370002004400a82cb007202541ac83510c5600ec13c84c702b20aa413a821100f6072a01dc2cb0dbe1d842b681a909c60bac160403984ca26da011c0230d2a1dfc40a402380722152010c57d002a0b2c29e82a7012a008405180a9099e148419e804f01590086165809501410056165803b00d2243409580010056004401b805d0042133c29182a1059e00542ae847d11c6054401184c30a42025442a81190cf6029417484951ae63844284824f0073217429b806b0081008601d800105960054263855d04e6015200ac001002200ec2ab857d0a0e156411c892f040e37042e38069002a00dc02e81410506215401c84cf0a42148c4718d7305422fe416782bb05d6145c22f8ccb00420eec142824308b6264404940398076141c2ac823900d224344fe84c700ae102a00ac03710aa360400a84cf00ae33c200ac35f006e148c05e8d31002a20d401c885880ab01a447c847c80770044154805b0076015469685c70c75016e6e0895f09a224bc2844055800200dc00180710f8e000c42a81e311fa24041ef80a6807711b40f88011055200dc019c4fb0005008e000846d004600ec2838265049e133c2908233006e004402a877d059e010401982cb00d21cdc2ae82bb0a2e0ba4241847c80ab00dc03c8854808321742de8816807708e42ac85088047141431d4011818a1c9c2c282cd0aba0044266829500761614030806e8023008c156815700460ab402d858504c600ec0088055048e3704000804100ca0f64280406584c60be410a8289050a026c03289911132090c15d83a509f2078444e808c8047016c01d8011059a008c1908e45056e020445b83d900de080c1fd85c70529016e27880111b8200ec3dc87fb00b6008c00182cf03c6215434d892280b70ab42c282630076004402a80411bbe000402d83a5087e22dc1ec8e45042201bc063843108fa0ecc05582270dce133c200874a80b7019c1564055848e27ac2804011800201042c282cd002203342ae80c90559004601d82630002161404f8261032e0354008869300ed0046020803b04c60b3411a81970b0a15741d680d500aa059c1778ddf0022301202ac263059a08d40cb8001007601042c284f1013e0bbc26685c700aa00c408080bf00ee0b3c46f827b077630140ad8437028201f4101805a80fb0b3c184805b04860a14057845a80b70fe43fd88290d361b2c49040418b0a0b342ae805b0076098c02080b100c20892020c72707fa00ec03e82bb0b0a098c020846113d6237a03ec00100fa01de0118bf9113100ee6ef82e10075013e24f842c80970004006857d0a7a00ac1fe8dcf0de227146e6802709fe061415c80db096a18940b2817d0806132428282a9086e1f1c03f86cc801b15f429e800d08e608144c2400d803a000401580270166170c37a86d1001a1d743a1875300321cf2006c53d07ea0004015894d009e02cc15388f5003a009c02580010862106c006899900ed012e000802b003a0aa401380b30a7a0fd44a6804f054e23d4218879d001a022c3ac8c29005a1b3443b400d8096384c006404f803a0004015802707ea0a9c29e81bf11ce013c35c867506de10c40d382af019502de013800c81670d5423d82a7041a23a41d84073831a079a00ec5810a7a0b2432c828705c201cc08a849f02ce277c00e400f801e315a057c00f0359024e00786ec8123003c651408f801e31ca046c00f04b1022e48381590f3900ee062803a803b059c00e80ce80bb0ac400bc12d034e011402e400f8e3a1c84007868f0d56005a007c00f0e32024c048874f0e49003e390800f05f2009c036c0010055003e00780170e4100d61498768802f30c438c400f8e0a01b4007808d0182002439080370b0a005c03080ae802f16146f98017006a0e8a00bc449002d00d613182c9046a00d43908009006e16146f9808b0576113c15e816302ca144c281821b01b601bc1b68340811b1aa433885851be6118c000800f00aa023c39082c9011a342c01b81cd0165023e04780930e921114240847f0cb21d52059c6710c2e023c049892d0eae264c223408d8d52003c2c28df3000219c430b80df08fa1c0426f85851be61abc34486a90d1a024c04882950e320ebc39384cf09e212fc27480e0801f030439085851be6039c007808d006e088c5028d4e811b16146f980c101ce003c09a8093011a02cc53d87190e02078c37c40b3875e115c12f8a04801f02dc0078093011a024453f85970166282c1ca83af173201845ca8c3d15ee0ddc71f81451571039e2c8800480db0b6c6c38273018a01b2072c2db1b0e0b241118d4f06360a9406840c580021b1416d8d8704e60b24131820f113207dc0bf8c030c26065c14a8679018a020206fc08f0126037a070c4510e71037e3a38d490e91034616e82fd1c51033e33083a70585033613184210641028617882cb054e0282006c2a9001901a61398df1086201a416580cd098a15040ea82b080d309cc6f880cd09860ac40348ddf09e9))) (q (ReplayFast.packedGroup 6 0x1504139800d0592027416d8035054500361398027008200cc02780070056003416782a103be09442968009002613b42b58c81118100362a5852d001208b42768012800710c40068015085e000c2668e13055a005c03b841705fa0c640f9801a8007001c00a800d07ea10c420e85570006003c044805f1215000e0068015085e1b74002843107ea107415680070846109c6c0894d000625a400882ad00e6007466e810b00be138405b401d80ee2b1401680bb09021b5c01e40158862005402c800512e90056218841b0029006e366804e802b10641fa8057000a02d400682ad1bda133c29180730002005405e8d8118061b0c0378024802b00341568ded099e146c02d873a801b003400a801b012e1b1200dc54106a500561fa80690a8200542bd842f001a133c262801b0aae007200dce4500190056217801f001a01a42c2801c801b006c217843100e600840268053034e0114014800d056201ac00a89e8805301140d382b11681006e00d80218dba10bc218806900120114003802100820124023802b09de23dc4e14021809201e4023401b936210c400d401d8532361c05c80d10425005e0d382af083601da00ac07500710046239803a801b11ec481400b802200a2004c009085e002a004c0610012019a005c06500a1001e003801d000a039c29e82170095001e003806d003a090400a40078afa355c29e8007000a00ec005826b001a0004071800500da01c4009873300420fb402085ab0045002e2be857506c6107c2934007807600740368005000215f404b8453030e059c005802f006209ec5fd80430a7a14ac2ba80370a4e084c322800d000e132406e8013002e2d8c5af8aab026e2d5c575814106fe136a021c01d00da0aa201bcc3301fd001e00280710552000c003804f03a2010c01b407987be00e2007c039055a105c1014007801e001a03bc00f0115005e007801680e7003c3ce4045801e0112038c00f10a901be00783cc80d7003c43b4067801e0822030c00f0935015600783a880a3003c2cd404f801e1f1a024c00f1069011e007884e8083003c3ef403d801e251a01bc00f113500ce00788168057003c42e4027801e1fd2011c00f10110086007884080272164007c033004201a4010800f0026018401b40138042375401988e70d7201ca007c0230066008400782731b0e0b2416d81750ed20a8c28d80510025008e008800e804300cc00785490d52185c00080e300aa008c01381d1007a0a0400880211b0e0b6c152828c804f003c00080270056003c00885490d4e2f740008009009e00ea013c5850022039401b4023801e00442a486a90002038c01585290c96008c342400f808200040158055000a009c00780298b6a13b42778832801f00142a985490d6618d435886830d4e2f7435486650c2e002401c803b0abe103c02483470046047402784ed0052205438d885b109a09bc023874101d60b4c007404f8fba1f843ec86bf0fb5009e0028041004e015c01fc7d509da20fa013c02704e6001402085490d52185c01b852f0a8a0734140811b1be2239c28d84c5007e0d6c2ad84588083009c000800500ce00dc0e68dd311ce013c0208127045e0ad409240418a92010435440678056019c004837880cf0004032c05701c5018603083f7006611cc218854106b635b429180830562043418282a30496065a030c0690065015601587c9000a019402a806700c21204232806518fe1cac36381d70d521ac41e186710d0635e4077816f00d60dec220844507e605742f086f7012101ae60d87bc80cf0184298854b0f8a1bec3d8406580c2128c1ea87b102d21eea030c0010f81016e01c842304050156004803a8067000402a802b01c600142a486af0d12016c3f9864b0bfa13b4019405b8a921abc34486a90c2e038c01588bf0bfa016c076880680b713b402d87b080bb11d401d405b8fc21f6c28c87cc806700143f989fb00650156002805b00aa11ec36e8c3d120501560008005004e00dc2c28e4500aa088c6068d4f1c5233240aa80d080ab009c002803701a6239c35c805d13c20b7402a405d8592059c0c380d7081a0dbc4da4055804e001401b80d30af2133447386b91ba6016c042867f13c20b7c02a830d00720174445820280bb0fd4218842704ae0ab448386c30f29015602d8001066a0014006803711ce009c069858500a9016e0138585000a0034133890a80ab015472282c90862021a02ac02702ce04f4714403b8002212401d825b004e1524354800501ce01b428880550d0a211c27687d680af00140738c1a80ab038c60d8126807700ec000884480a306ec47384588077128c424801d00760de40718599024d00ee42384ed00221f5a01cc0010fce209c01d80e300a200e403487fa807300ec07188270a921aa430b87e70dca1f4436e811b00720a02028c9d901320cb201dc827000a14a42fd85490d521a1441284ed0fa100e60e887b8805700ec0158038809f152435480e3008314a4342803d8aa2153413e87f28077229401cc027003b004400e40338fe613b442f87f30fe20f74443402989da16dc3f940238fe613b43e5402181c61e2c2268c86800b008400284c900a1008600880050952005615480270065001e46181e310d9001600a82370022001401382cb000e11b409582a90065001600880150596001c26784c3000a) (q (ReplayFast.packedGroup 2 0x3c164868100ba009c001800d004609b40038011008201540158047028214e4240804f00e2074419f81e30186186c30a828b00c605e46408bdd136607fc2b185d104a613dc0474011800600fc00782c90d020174013800d00463774214861c801f00340118007004e09b4020803300560b44319804e801b) (ReplayFast.packedGroup 1 0x280010006003c0058027000e003401188bf0011000e013800d001e008c00182c90d0201742a780098012010400c804e8007))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23769 : (runProg 6 (evenMask 217) (s23769,get4 s23769 0) p23769).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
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
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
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
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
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
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3943 := (m.poolC true [44] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4049 := (m.poolC true [13, 19] [2] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4175 := (m.poolC true [19, 52] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [60] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 39] [57] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6609 := (m.poolC false [33, 39] [57] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 36, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h14 h23 h28 h30 h64 h75 h78 h84 h90 h93 h104 h107 h108 h114 h116 h117 h120
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u43 := (R u107 Z2189 107)
  have u44 := (R u108 Z2242 108)
  have u50 := (R u114 Z2560 114)
  have u52 := (R u116 Z2666 116)
  have u115 := (R u120 (R u116 (R u114 Z2693 114) 116) 120)
  have u124 := (R u120 (R u116 (R u114 Z2703 114) 116) 120)
  have u100 := (R u120 (R u116 (R u114 Z2704 114) 116) 120)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u114 Z2809 114) 120) 126)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s23769 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4958 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z994 u28 28) u52 52),Z6810,(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,(R u121 (R u107 Z2125 107) 121),Z3517⟩,⟨⟨(R Z188 u84 84),(R Z5165 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z6993 u28 28),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,Z2404,Z3760⟩,⟨⟨Z387,(R Z5462 u124 124),Z387,Z387⟩,⟨(R (R Z1631 u28 28) u64 64),(R (R Z7250 u28 28) u75 75),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,(R (R Z2877 u115 115) u117 117),(R (R Z4063 u14 14) u78 78)⟩,⟨⟨(R u71 Z739 71),(R Z6411 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1893,(R Z7591 u28 28),Z1893,Z1893⟩,(R u126 Z3294 126),(R (R Z4702 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R (R Z4995 u14 14) u78 78) u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1102 u30 30),(R Z6842 u28 28),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u108 (R u107 Z2217 107) 108),Z3572⟩,⟨⟨(R Z269 u14 14),Z5258,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨(R Z1392 u75 75),Z7075,(R Z1392 u75 75),(R Z1392 u75 75)⟩,Z2451,Z3835⟩,⟨⟨Z460,(R (R Z5685 u100 100) u124 124),Z460,Z460⟩,⟨Z1658,Z7325,Z1658,Z1658⟩,(R u121 Z2961 121),(R (R (R Z4115 u14 14) u78 78) u124 124)⟩,⟨⟨Z804,Z6734,Z804,Z804⟩,⟨Z1937,Z7706,Z1937,Z1937⟩,Z3341,(R (R Z4752 u84 84) u90 90)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z5019 u14 14) u78 78) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u71 Z1165 71),Z6871,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2316,Z3645⟩,⟨⟨(R u71 Z319 71),(R (R Z5308 u117 117) u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z7130 u28 28),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u57 Z2518 57),Z3877⟩,⟨⟨Z546,(R Z5746 u115 115),Z546,Z546⟩,⟨Z1706,(R (R Z7448 u28 28) u104 104),Z1706,Z1706⟩,(R u121 (R u107 Z3060 107) 121),(R Z4234 u115 115)⟩,⟨⟨(R u65 Z849 65),(R (R Z6754 u28 28) u75 75),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u7 Z1986 7),Z7769,(R u7 Z1986 7),(R u7 Z1986 7)⟩,Z3386,(R (R (R Z4914 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5063 u84 84),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1222,Z6895,Z1222,Z1222⟩,(R Z2347 u125 125),Z3694⟩,⟨⟨(R u7 Z336 7),(R (R Z5380 u90 90) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1583 93),(R (R Z7192 u28 28) u75 75),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2735,Z3947⟩,⟨⟨(R Z625 u29 29),(R Z5821 u124 124),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1768,(R Z7524 u28 28),Z1768,Z1768⟩,Z3231,Z4426⟩,⟨⟨Z919,Z6778,Z919,Z919⟩,Z2048,Z3446,(R (R Z4936 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4964 u14 14) u78 78) u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R (R Z1044 u23 23) u29 29),Z6815,(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,Z2143,Z3525⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z5197 u90 90),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨Z1361,Z7009,Z1361,Z1361⟩,Z2430,Z3789⟩,⟨⟨(R u1 Z398 1),(R Z5468 u115 115),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1638,(R (R Z7260 u75 75) u104 104),Z1638,Z1638⟩,(R u120 (R (R Z2928 u104 104) u118 118) 120),(R (R Z4078 u14 14) u78 78)⟩,⟨⟨(R u71 Z751 71),Z6716,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1902,Z7605,Z1902,Z1902⟩,Z3318,(R (R (R Z4733 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5001 u14 14) u78 78) u100 100),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,Z6848,Z1113,Z1113⟩,(R u107 Z2226 107),Z3609⟩,⟨⟨Z289,(R Z5272 u115 115),Z289,Z289⟩,⟨(R (R (R Z1442 u84 84) u90 90) u124 124),Z7084,(R (R (R Z1442 u84 84) u90 90) u124 124),(R (R (R Z1442 u84 84) u90 90) u124 124)⟩,Z2469,Z3859⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z5709,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u1 Z1672 1),Z7404,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4131 u84 84)⟩,⟨⟨(R Z808 u78 78),Z6739,(R Z808 u78 78),(R Z808 u78 78)⟩,⟨Z1955,(R Z7724 u104 104),Z1955,Z1955⟩,Z3355,(R Z4857 u124 124)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z5034 u14 14) u78 78) u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1172 71),Z6882,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2323,Z3656⟩,⟨⟨(R u71 Z324 71),(R (R (R Z5359 u90 90) u100 100) u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z7145,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u116 (R u114 Z2590 114) 116),Z3881⟩,⟨⟨Z557,Z5761,Z557,Z557⟩,⟨Z1723,(R Z7469 u104 104),Z1723,Z1723⟩,(R (R (R (R Z3097 u28 28) u44 44) u52 52) u64 64),(R Z4283 u90 90)⟩,⟨⟨(R u65 Z856 65),(R Z6758 u75 75),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u7 Z1993 7),Z7805,(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3413,(R (R (R Z4920 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5080 u84 84) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1229 u84 84),(R (R Z6912 u75 75) u104 104),(R Z1229 u84 84),(R Z1229 u84 84)⟩,(R u62 Z2356 62),Z3712⟩,⟨⟨(R u7 Z340 7),(R (R Z5393 u90 90) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u93 Z1590 93),(R Z7199 u75 75),(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2745,(R Z3979 u84 84)⟩,⟨⟨Z705,(R (R Z5833 u117 117) u124 124),Z705,Z705⟩,⟨(R Z1790 u43 43),Z7532,(R Z1790 u43 43),(R Z1790 u43 43)⟩,(R Z3235 u64 64),(R (R Z4498 u100 100) u117 117)⟩,⟨⟨(R Z940 u23 23),(R Z6783 u28 28),(R Z940 u23 23),(R Z940 u23 23)⟩,(R Z2055 u56 56),Z3475,(R (R (R Z4941 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4984 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1054 93),(R Z6829 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R Z2162 u44 44),Z3547⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5203 u90 90) u115 115),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1368,(R (R Z7043 u28 28) u75 75),Z1368,Z1368⟩,Z2435,Z3806⟩,⟨⟨(R u65 Z421 65),(R Z5502 u115 115),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1644,(R (R Z7273 u75 75) u104 104),Z1644,Z1644⟩,(R u57 Z2941 57),(R (R Z4083 u14 14) u78 78)⟩,⟨⟨Z778,(R Z6721 u28 28),Z778,Z778⟩,⟨(R Z1922 u117 117),(R Z7618 u104 104),(R Z1922 u117 117),(R Z1922 u117 117)⟩,Z3323,(R (R Z4738 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5007 u14 14) u78 78) u115 115),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1124 u118 118),Z6857,(R Z1124 u118 118),(R Z1124 u118 118)⟩,(R u108 (R u107 Z2272 107) 108),Z3615⟩,⟨⟨Z296,Z5285,Z296,Z296⟩,⟨(R (R (R Z1446 u84 84) u90 90) u124 124),(R Z7097 u28 28),(R (R (R Z1446 u84 84) u90 90) u124 124),(R (R (R Z1446 u84 84) u90 90) u124 124)⟩,(R (R Z2480 u44 44) u64 64),Z3863⟩,⟨⟨(R (R Z491 u78 78) u90 90),(R Z5715 u124 124),(R (R Z491 u78 78) u90 90),(R (R Z491 u78 78) u90 90)⟩,⟨(R u65 Z1692 65),Z7417,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u57 Z3019 57),(R Z4150 u84 84)⟩,⟨⟨(R u1 Z814 1),(R Z6743 u104 104),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1971 u104 104) u118 118),(R (R Z7743 u28 28) u104 104),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,Z3373,(R (R (R Z4904 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5041 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1193,Z6887,Z1193,Z1193⟩,Z2332,Z3665⟩,⟨⟨(R u71 Z328 71),(R Z5366 u90 90),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1560,(R Z7153 u104 104),Z1560,Z1560⟩,Z2629,Z3885⟩,⟨⟨(R u108 Z588 108),(R Z5769 u115 115),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u114 Z1744 114),(R Z7491 u28 28),(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u62 Z3181 62),(R (R Z4306 u90 90) u124 124)⟩,⟨⟨Z875,Z6764,Z875,Z875⟩,⟨(R u71 Z2016 71),(R Z7818 u104 104),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3425,(R (R (R Z4925 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨Z156,(R (R Z5097 u84 84) u115 115),Z156,Z156⟩,⟨(R u57 Z1245 57),(R Z6941 u104 104),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u126 Z2377 126),Z3735⟩,⟨⟨(R u7 Z344 7),(R (R Z5401 u90 90) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1595 93),(R (R Z7217 u28 28) u75 75),(R u93 Z1595 93),(R u93 Z1595 93)⟩,Z2825,(R Z4030 u115 115)⟩,⟨⟨(R u7 Z714 7),(R (R Z5848 u117 117) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,Z7549,Z1819,Z1819⟩,Z3257,(R Z4570 u115 115)⟩,⟨⟨(R (R Z967 u84 84) u115 115),Z6787,(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,(R u57 Z2100 57),Z3498,(R (R (R (R Z4947 u14 14) u78 78) u90 90) u115 115)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4990 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1079,Z6836,Z1079,Z1079⟩,(R u108 Z2175 108),Z3566⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z5214,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1388 u75 75),(R Z7050 u75 75),(R Z1388 u75 75),(R Z1388 u75 75)⟩,(R u107 Z2440 107),Z3824⟩,⟨⟨(R Z436 u75 75),(R (R Z5661 u100 100) u124 124),(R Z436 u75 75),(R Z436 u75 75)⟩,⟨Z1652,(R (R Z7284 u75 75) u104 104),Z1652,Z1652⟩,(R u57 Z2948 57),(R (R (R Z4103 u14 14) u78 78) u115 115)⟩,⟨⟨Z791,Z6730,Z791,Z791⟩,⟨Z1928,(R Z7673 u104 104),Z1928,Z1928⟩,Z3331,(R (R (R Z4746 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5013 u14 14) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1128 u118 118),Z6863,(R Z1128 u118 118),(R Z1128 u118 118)⟩,Z2295,Z3633⟩,⟨⟨(R u7 Z304 7),Z5291,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u93 Z1485 93),Z7112,(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u108 Z2493 108),Z3873⟩,⟨⟨Z514,(R Z5730 u124 124),Z514,Z514⟩,⟨(R u65 Z1700 65),(R Z7439 u104 104),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u57 Z3031 57),(R (R Z4175 u84 84) u117 117)⟩,⟨⟨(R u65 Z840 65),(R Z6749 u75 75),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z7753 u28 28),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,Z3380,(R (R (R (R Z4909 u14 14) u78 78) u84 84) u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R (R Z5052 u14 14) u78 78) u117 117) u124 124),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z6891 u28 28),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,(R Z2342 u125 125),Z3675⟩,⟨⟨(R u71 Z332 71),(R Z5372 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1579 u23 23) u29 29),(R Z7164 u104 104),(R (R Z1579 u23 23) u29 29),(R (R Z1579 u23 23) u29 29)⟩,(R Z2634 u52 52),Z3915⟩,⟨⟨(R Z593 u75 75),(R Z5782 u115 115),(R Z593 u75 75),(R Z593 u75 75)⟩,⟨(R u114 Z1757 114),(R Z7512 u28 28),(R u114 Z1757 114),(R u114 Z1757 114)⟩,(R u126 Z3203 126),Z4342⟩,⟨⟨(R u114 Z897 114),Z6771,(R u114 Z897 114),(R u114 Z897 114)⟩,(R u71 Z2022 71),Z3437,(R (R Z4930 u14 14) u78 78)⟩⟩,⟨⟨⟨Z163,(R Z5140 u84 84),Z163,Z163⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6964,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u126 Z2388 126),Z3754⟩,⟨⟨(R u71 Z365 71),(R (R Z5414 u90 90) u117 117),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1606,(R (R Z7233 u75 75) u104 104),Z1606,Z1606⟩,(R (R Z2848 u23 23) u56 56),(R (R (R Z4051 u14 14) u78 78) u84 84)⟩,⟨⟨(R u7 Z722 7),Z5959,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1844 u44 44) u52 52),(R Z7583 u104 104),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,(R Z3261 u125 125),(R Z4654 u115 115)⟩,⟨⟨Z973,(R Z6796 u28 28),Z973,Z973⟩,(R u121 Z2117 121),Z3505,(R (R Z4953 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4959 u14 14) u78 78),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z995 u28 28) u52 52),Z6811,(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,(R u121 Z2126 121),Z3519⟩,⟨⟨(R Z189 u100 100),(R (R Z5168 u84 84) u117 117),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1341,(R Z6994 u28 28),Z1341,Z1341⟩,Z2409,Z3762⟩,⟨⟨(R u1 Z389 1),Z5463,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z7252 u28 28) u75 75) u104 104),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,(R u120 (R u116 Z2909 116) 120),(R (R Z4064 u14 14) u78 78)⟩,⟨⟨(R u71 Z740 71),(R Z6609 u104 104),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1894,(R (R Z7592 u28 28) u104 104),Z1894,Z1894⟩,(R u126 (R u120 Z3304 120) 126),(R (R Z4704 u115 115) u124 124)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R (R Z4997 u14 14) u78 78) u100 100) u115 115),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1103,(R (R Z6843 u28 28) u104 104),Z1103,Z1103⟩,(R u108 (R u107 Z2220 107) 108),Z3575⟩,⟨⟨Z270,(R Z5266 u124 124),Z270,Z270⟩,⟨(R Z1393 u75 75),Z7076,(R Z1393 u75 75),(R Z1393 u75 75)⟩,Z2454,Z3837⟩,⟨⟨(R Z462 u14 14),(R (R Z5701 u100 100) u115 115),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1659,(R Z7355 u28 28),Z1659,Z1659⟩,(R u121 Z2962 121),(R (R (R Z4116 u14 14) u78 78) u124 124)⟩,⟨⟨(R Z805 u78 78),Z6735,(R Z805 u78 78),(R Z805 u78 78)⟩,⟨Z1945,(R Z7707 u104 104),Z1945,Z1945⟩,Z3351,(R (R Z4787 u90 90) u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5020 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1167 71),Z6873,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2318,Z3647⟩,⟨⟨(R u71 Z320 71),(R (R Z5325 u90 90) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z7132 u28 28) u104 104),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u121 (R u114 Z2541 114) 121),Z3878⟩,⟨⟨Z547,(R (R Z5748 u117 117) u124 124),Z547,Z547⟩,⟨Z1712,Z7454,Z1712,Z1712⟩,(R (R (R Z3092 u44 44) u52 52) u64 64),(R Z4248 u124 124)⟩,⟨⟨(R u65 Z851 65),(R Z6755 u75 75),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u7 Z1987 7),(R Z7771 u104 104),(R u7 Z1987 7),(R u7 Z1987 7)⟩,Z3388,(R (R (R (R Z4916 u14 14) u78 78) u84 84) u115 115)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5073 u84 84) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u120 Z1223 120),(R Z6896 u104 104),(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2348,Z3696⟩,⟨⟨(R u7 Z337 7),(R Z5381 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1586,(R Z7195 u75 75),Z1586,Z1586⟩,Z2740,(R Z3955 u115 115)⟩,⟨⟨(R u93 Z641 93),Z5822,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1771,(R Z7525 u28 28),Z1771,Z1771⟩,(R Z3232 u64 64),Z4442⟩,⟨⟨Z926,Z6779,Z926,Z926⟩,Z2052,Z3469,(R (R (R Z4937 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4965 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1046 u23 23),Z6823,(R Z1046 u23 23),(R Z1046 u23 23)⟩,(R Z2157 u44 44),Z3528⟩,⟨⟨Z194,(R Z5198 u90 90),Z194,Z194⟩,⟨(R Z1363 u28 28),(R Z7011 u104 104),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R u107 Z2432 107),Z3801⟩,⟨⟨(R u1 Z401 1),Z5472,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1639,(R Z7265 u75 75),Z1639,Z1639⟩,(R u57 Z2938 57),(R (R Z4079 u14 14) u78 78)⟩,⟨⟨Z758,Z6717,Z758,Z758⟩,⟨Z1919,Z7606,Z1919,Z1919⟩,Z3319,(R (R Z4734 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z5002 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z6849,Z1114,Z1114⟩,(R u107 Z2232 107),Z3610⟩,⟨⟨Z292,(R Z5273 u117 117),Z292,Z292⟩,⟨(R (R Z1443 u90 90) u124 124),(R Z7085 u28 28),(R (R Z1443 u90 90) u124 124),(R (R Z1443 u90 90) u124 124)⟩,(R (R Z2475 u44 44) u64 64),Z3860⟩,⟨⟨(R Z488 u78 78),Z5710,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u1 Z1674 1),(R Z7406 u104 104),(R u1 Z1674 1),(R u1 Z1674 1)⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4143 u84 84) u100 100)⟩,⟨⟨Z809,Z6740,Z809,Z809⟩,⟨Z1957,(R Z7734 u28 28),Z1957,Z1957⟩,Z3357,Z4867⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5037 u14 14) u78 78) u115 115),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1174 71),(R Z6884 u75 75),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2325,Z3658⟩,⟨⟨(R u71 Z325 71),(R (R (R Z5361 u90 90) u100 100) u124 124),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z7146,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,(R u114 Z2596 114),Z3882⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z5763 u115 115),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1734,Z7471,Z1734,Z1734⟩,(R u62 (R u57 Z3125 57) 62),(R Z4286 u90 90)⟩,⟨⟨Z859,(R (R Z6759 u75 75) u104 104),Z859,Z859⟩,⟨(R u7 Z1995 7),(R Z7809 u104 104),(R u7 Z1995 7),(R u7 Z1995 7)⟩,Z3415,(R (R (R Z4921 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z5081 u84 84) u90 90),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1235,Z6926,Z1235,Z1235⟩,(R u62 Z2360 62),Z3713⟩,⟨⟨(R u7 Z341 7),(R (R Z5395 u90 90) u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u93 Z1591 93),(R (R Z7205 u28 28) u75 75),(R u93 Z1591 93),(R u93 Z1591 93)⟩,(R u62 Z2780 62),Z4006⟩,⟨⟨(R u7 Z707 7),(R Z5834 u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1791 u43 43),Z7539,(R Z1791 u43 43),(R Z1791 u43 43)⟩,Z3247,(R (R Z4508 u100 100) u124 124)⟩,⟨⟨(R Z943 u23 23),Z6784,(R Z943 u23 23),(R Z943 u23 23)⟩,Z2083,Z3488,(R (R (R Z4942 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z4986 u14 14) u78 78) u115 115),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1072 u117 117),Z6831,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u108 Z2164 108),Z3550⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5204 u90 90) u117 117),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1369,(R Z7046 u75 75),Z1369,Z1369⟩,Z2437,Z3808⟩,⟨⟨(R u65 Z422 65),(R Z5612 u115 115),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1646,(R Z7275 u75 75),Z1646,Z1646⟩,(R u57 Z2943 57),(R (R Z4092 u14 14) u78 78)⟩,⟨⟨(R Z779 u14 14),Z6723,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1923 u117 117),(R Z7624 u104 104),(R Z1923 u117 117),(R Z1923 u117 117)⟩,Z3326,(R (R (R Z4739 u14 14) u78 78) u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5008 u14 14) u78 78) u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1125 u118 118),(R Z6858 u104 104),(R Z1125 u118 118),(R Z1125 u118 118)⟩,(R u108 (R u107 Z2275 107) 108),Z3616⟩,⟨⟨(R Z297 u78 78),(R Z5287 u115 115),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u93 Z1474 93),Z7100,(R u93 Z1474 93),(R u93 Z1474 93)⟩,(R u108 Z2481 108),Z3864⟩,⟨⟨(R (R Z492 u78 78) u90 90),Z5716,(R (R Z492 u78 78) u90 90),(R (R Z492 u78 78) u90 90)⟩,⟨(R u65 Z1694 65),(R Z7418 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u57 Z3020 57),(R Z4162 u84 84)⟩,⟨⟨(R u1 Z817 1),Z6745,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z7748 u28 28),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,Z3375,(R (R (R (R Z4905 u14 14) u78 78) u84 84) u90 90)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R (R Z5047 u14 14) u78 78) u115 115) u117 117),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1194,Z6888,Z1194,Z1194⟩,Z2334,Z3668⟩,⟨⟨(R u71 Z329 71),(R (R Z5368 u90 90) u115 115),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1563,Z7155,Z1563,Z1563⟩,Z2630,Z3886⟩,⟨⟨(R u108 Z590 108),(R Z5772 u124 124),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R u114 Z1746 114),Z7494,(R u114 Z1746 114),(R u114 Z1746 114)⟩,(R u62 Z3191 62),(R (R Z4308 u90 90) u124 124)⟩,⟨⟨Z878,Z6766,Z878,Z878⟩,⟨(R u71 Z2018 71),Z7820,(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3427,(R (R Z4926 u14 14) u78 78)⟩⟩,⟨⟨⟨Z157,(R Z5117 u84 84),Z157,Z157⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6952,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u126 Z2380 126),Z3737⟩,⟨⟨(R u71 Z361 71),(R Z5402 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1597,(R Z7220 u75 75),Z1597,Z1597⟩,Z2836,(R Z4042 u124 124)⟩,⟨⟨(R u7 Z716 7),(R Z5852 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1822,(R Z7568 u28 28),Z1822,Z1822⟩,(R Z3258 u125 125),(R Z4582 u124 124)⟩,⟨⟨(R (R Z968 u84 84) u115 115),(R Z6788 u104 104),(R (R Z968 u84 84) u115 115),(R (R Z968 u84 84) u115 115)⟩,(R u57 Z2102 57),Z3500,(R (R (R (R Z4948 u14 14) u78 78) u90 90) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4991 u14 14) u78 78) u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1082,(R Z6839 u28 28),Z1082,Z1082⟩,(R u108 Z2177 108),Z3568⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5220 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1389,(R Z7063 u104 104),Z1389,Z1389⟩,Z2441,Z3825⟩,⟨⟨Z440,(R Z5662 u100 100),Z440,Z440⟩,⟨Z1654,Z7300,Z1654,Z1654⟩,(R u121 Z2955 121),(R (R (R Z4105 u14 14) u78 78) u117 117)⟩,⟨⟨Z801,(R Z6731 u75 75),Z801,Z801⟩,⟨Z1931,(R Z7690 u28 28),Z1931,Z1931⟩,Z3333,(R (R (R Z4747 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z5014 u14 14) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z1158 71),(R Z6864 u104 104),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2304,Z3641⟩,⟨⟨(R u7 Z315 7),(R Z5293 u115 115),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u93 Z1487 93),(R Z7118 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u108 Z2499 108),Z3874⟩,⟨⟨(R Z515 u43 43),(R Z5733 u115 115),(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R u65 Z1701 65),(R Z7445 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u57 Z3033 57),(R (R Z4182 u84 84) u124 124)⟩,⟨⟨(R u65 Z843 65),(R Z6750 u75 75),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1977,(R (R Z7754 u28 28) u104 104),Z1977,Z1977⟩,Z3382,(R (R (R Z4910 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5053 u14 14) u78 78) u117 117),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1207 u23 23) u56 56),Z6892,(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,(R Z2344 u125 125),Z3689⟩,⟨⟨(R u71 Z333 71),(R Z5374 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1580 93),(R Z7181 u75 75),(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2635 u52 52),Z3931⟩,⟨⟨Z599,(R Z5785 u117 117),Z599,Z599⟩,⟨(R u114 Z1758 114),Z7515,(R u114 Z1758 114),(R u114 Z1758 114)⟩,(R u126 Z3209 126),(R Z4350 u115 115)⟩,⟨⟨(R u114 Z909 114),Z6772,(R u114 Z909 114),(R u114 Z909 114)⟩,(R u71 Z2023 71),Z3441,(R (R (R Z4932 u14 14) u78 78) u115 115)⟩⟩,⟨⟨⟨Z164,(R (R Z5146 u84 84) u124 124),Z164,Z164⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6965,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u126 Z2391 126),Z3756⟩,⟨⟨(R u71 Z366 71),(R (R Z5417 u90 90) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1614,(R Z7241 u75 75),Z1614,Z1614⟩,(R (R Z2850 u23 23) u56 56),(R (R Z4055 u14 14) u78 78)⟩,⟨⟨(R u7 Z723 7),(R Z6149 u104 104),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1871,(R Z7588 u28 28),Z1871,Z1871⟩,(R Z3263 u125 125),(R Z4666 u124 124)⟩,⟨⟨Z976,(R Z6801 u104 104),Z976,Z976⟩,(R u121 Z2119 121),Z3506,(R (R (R Z4954 u14 14) u78 78) u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4961 u14 14) u78 78) u115 115),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z996 u28 28) u52 52),Z6812,(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,(R u121 Z2128 121),Z3521⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z5176 u84 84) u124 124),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨Z1355,(R Z6995 u28 28),Z1355,Z1355⟩,(R Z2423 u43 43),Z3763⟩,⟨⟨(R u1 Z392 1),Z5465,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1633,(R (R Z7254 u28 28) u75 75),Z1633,Z1633⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4071 u14 14) u78 78)⟩,⟨⟨(R u71 Z745 71),(R Z6611 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1898,(R Z7594 u28 28),Z1898,Z1898⟩,(R u126 (R u120 Z3305 120) 126),(R (R Z4716 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R (R Z4998 u14 14) u78 78) u100 100) u117 117),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1104,(R Z6845 u28 28),Z1104,Z1104⟩,(R u108 (R u107 Z2221 107) 108),Z3579⟩,⟨⟨Z285,Z5269,Z285,Z285⟩,⟨Z1426,(R Z7077 u104 104),Z1426,Z1426⟩,Z2458,Z3854⟩,⟨⟨Z470,(R (R (R Z5703 u100 100) u117 117) u124 124),Z470,Z470⟩,⟨(R u1 Z1663 1),(R Z7372 u104 104),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2963 121),(R (R Z4119 u14 14) u78 78)⟩,⟨⟨(R Z806 u78 78),Z6737,(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1946,(R Z7713 u104 104),Z1946,Z1946⟩,Z3352,Z4828⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5029 u14 14) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1169 71),(R Z6875 u104 104),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2319,Z3649⟩,⟨⟨(R u71 Z321 71),(R Z5342 u90 90),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z7134 u28 28),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R u121 (R u114 Z2542 114) 121),Z3879⟩,⟨⟨Z548,(R Z5749 u117 117),Z548,Z548⟩,⟨Z1713,Z7461,Z1713,Z1713⟩,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R Z4266 u90 90) u100 100)⟩,⟨⟨(R u65 Z853 65),(R Z6756 u75 75),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u7 Z1990 7),(R Z7777 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3390,(R (R (R (R Z4917 u14 14) u78 78) u84 84) u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R (R Z5076 u84 84) u90 90) u100 100),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1224 120),Z6898,(R u120 Z1224 120),(R u120 Z1224 120)⟩,(R u62 Z2351 62),Z3708⟩,⟨⟨(R u7 Z338 7),(R Z5390 u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1588,(R Z7196 u75 75),Z1588,Z1588⟩,Z2741,(R (R Z3974 u14 14) u78 78)⟩,⟨⟨(R u93 Z644 93),(R (R Z5830 u115 115) u124 124),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R Z1787 u43 43),(R (R Z7526 u28 28) u104 104),(R Z1787 u43 43),(R Z1787 u43 43)⟩,(R Z3233 u64 64),(R Z4462 u124 124)⟩,⟨⟨Z932,Z6780,Z932,Z932⟩,(R Z2053 u56 56),Z3470,(R (R (R Z4939 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4980 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1049 u23 23) u29 29),(R Z6824 u104 104),(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,(R Z2159 u44 44),Z3545⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5200 u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1364 u28 28),(R Z7017 u104 104),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R u107 Z2433 107),Z3803⟩,⟨⟨(R u1 Z402 1),(R Z5486 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1640,(R Z7266 u75 75),Z1640,Z1640⟩,(R u57 Z2939 57),(R (R Z4080 u14 14) u78 78)⟩,⟨⟨Z768,Z6718,Z768,Z768⟩,⟨(R Z1920 u117 117),(R Z7607 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,Z3321,(R (R (R Z4735 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z5004 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,(R Z6851 u104 104),Z1116,Z1116⟩,(R u107 (R Z2241 u75 75) 107),Z3611⟩,⟨⟨(R Z294 u78 78),(R Z5275 u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z7088,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,(R (R Z2477 u44 44) u64 64),Z3861⟩,⟨⟨(R (R Z489 u78 78) u90 90),(R Z5712 u115 115),(R (R Z489 u78 78) u90 90),(R (R Z489 u78 78) u90 90)⟩,⟨(R u1 Z1675 1),(R Z7413 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4144 u84 84) u100 100)⟩,⟨⟨(R Z810 u78 78),Z6741,(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1959,(R Z7741 u28 28),Z1959,Z1959⟩,Z3359,(R Z4881 u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z5038 u14 14) u78 78) u117 117),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1175 71),Z6885,(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2326,Z3661⟩,⟨⟨(R u71 Z326 71),(R Z5363 u90 90),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u126 Z1541 126),(R Z7147 u104 104),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u116 (R u114 Z2602 114) 116),Z3883⟩,⟨⟨(R u108 Z585 108),(R Z5766 u124 124),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R Z1735 u50 50),(R Z7474 u104 104),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u62 (R u57 Z3129 57) 62),(R Z4288 u90 90)⟩,⟨⟨Z864,(R Z6761 u75 75),Z864,Z864⟩,⟨(R u7 Z1996 7),(R Z7811 u104 104),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3422,(R (R Z4922 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u57 Z1239 57),(R Z6936 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u62 Z2362 62),Z3715⟩,⟨⟨(R u7 Z342 7),(R (R Z5398 u90 90) u115 115),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u93 Z1592 93),(R Z7208 u75 75),(R u93 Z1592 93),(R u93 Z1592 93)⟩,(R u62 Z2781 62),Z4010⟩,⟨⟨(R u7 Z710 7),(R Z5837 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u107 Z1802 107),Z7546,(R u107 Z1802 107),(R u107 Z1802 107)⟩,Z3254,(R Z4548 u124 124)⟩,⟨⟨(R Z964 u84 84),Z6785,(R Z964 u84 84),(R Z964 u84 84)⟩,(R u57 Z2089 57),Z3489,(R (R (R Z4944 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z4987 u14 14) u78 78) u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1076,Z6832,Z1076,Z1076⟩,(R u108 Z2166 108),Z3563⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5207 u90 90),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1372,(R Z7047 u75 75),Z1372,Z1372⟩,(R u107 Z2438 107),Z3821⟩,⟨⟨(R u65 Z430 65),(R Z5630 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1649,(R (R Z7278 u75 75) u104 104),Z1649,Z1649⟩,(R u57 Z2944 57),(R (R Z4094 u14 14) u78 78)⟩,⟨⟨(R Z780 u14 14),(R Z6726 u104 104),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1924,Z7661,Z1924,Z1924⟩,Z3327,(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5010 u14 14) u78 78) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1126 u118 118),Z6860,(R Z1126 u118 118),(R Z1126 u118 118)⟩,(R u108 Z2281 108),Z3619⟩,⟨⟨(R Z298 u78 78),(R Z5288 u117 117),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u93 Z1476 93),(R Z7102 u104 104),(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R u108 Z2486 108),Z3866⟩,⟨⟨Z496,Z5725,Z496,Z496⟩,⟨(R u65 Z1695 65),(R Z7434 u28 28),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u57 Z3022 57),(R (R Z4170 u84 84) u115 115)⟩,⟨⟨(R u1 Z819 1),Z6747,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R Z7749 u28 28) u104 104),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,Z3376,(R (R (R Z4906 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R (R Z5049 u14 14) u78 78) u115 115) u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1203 u23 23),Z6889,(R Z1203 u23 23),(R Z1203 u23 23)⟩,Z2336,Z3670⟩,⟨⟨(R u71 Z330 71),(R (R Z5369 u90 90) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R Z1574 u23 23) u29 29),(R Z7158 u104 104),(R (R Z1574 u23 23) u29 29),(R (R Z1574 u23 23) u29 29)⟩,Z2632,Z3895⟩,⟨⟨(R u108 Z591 108),Z5773,(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u114 Z1755 114),(R Z7496 u104 104),(R u114 Z1755 114),(R u114 Z1755 114)⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z4311 u90 90)⟩,⟨⟨Z881,Z6768,Z881,Z881⟩,⟨(R u71 Z2019 71),(R Z7824 u104 104),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3428,(R (R Z4927 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R (R Z5123 u84 84) u117 117),Z161,Z161⟩,⟨(R u121 Z1276 121),(R Z6954 u104 104),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u126 Z2382 126),Z3739⟩,⟨⟨(R u71 Z362 71),(R (R (R Z5410 u90 90) u115 115) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1598,(R (R Z7222 u75 75) u104 104),Z1598,Z1598⟩,Z2839,Z4046⟩,⟨⟨(R u7 Z719 7),(R (R Z5871 u117 117) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1825,(R Z7578 u28 28),Z1825,Z1825⟩,(R Z3259 u125 125),Z4622⟩,⟨⟨(R Z969 u115 115),Z6790,(R Z969 u115 115),(R Z969 u115 115)⟩,(R u121 (R u107 Z2112 107) 121),Z3501,(R (R (R (R Z4950 u14 14) u78 78) u90 90) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R Z4992 u14 14) u78 78) u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1088,(R Z6840 u28 28),Z1088,Z1088⟩,(R Z2187 u122 122),Z3569⟩,⟨⟨Z247,Z5239,Z247,Z247⟩,⟨(R Z1390 u75 75),Z7071,(R Z1390 u75 75),(R Z1390 u75 75)⟩,(R u107 Z2444 107),Z3830⟩,⟨⟨Z450,(R (R Z5670 u100 100) u124 124),Z450,Z450⟩,⟨Z1655,Z7304,Z1655,Z1655⟩,(R u121 Z2956 121),(R (R (R Z4107 u14 14) u78 78) u117 117)⟩,⟨⟨Z802,Z6732,Z802,Z802⟩,⟨Z1935,(R (R Z7692 u28 28) u104 104),Z1935,Z1935⟩,Z3337,(R (R (R Z4749 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5016 u14 14) u78 78) u115 115),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z1161 71),Z6866,(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2310,Z3642⟩,⟨⟨(R (R u7 Z317 7) u23 23),(R Z5296 u124 124),(R (R u7 Z317 7) u23 23),(R (R u7 Z317 7) u23 23)⟩,⟨(R u93 Z1490 93),(R Z7123 u104 104),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R Z2504 u104 104),Z3875⟩,⟨⟨(R Z518 u43 43),(R Z5736 u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨(R u65 Z1703 65),(R Z7446 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u121 (R u107 Z3056 107) 121),(R (R Z4184 u84 84) u124 124)⟩,⟨⟨(R u65 Z845 65),(R Z6751 u75 75),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u7 Z1981 7),(R (R Z7760 u28 28) u104 104),(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z3384,(R (R (R Z4911 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5056 u14 14) u78 78) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u120 Z1212 120),Z6893,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R Z2345 u125 125),Z3690⟩,⟨⟨Z334,(R Z5375 u90 90),Z334,Z334⟩,⟨(R u93 Z1581 93),(R (R Z7183 u75 75) u104 104),(R u93 Z1581 93),(R u93 Z1581 93)⟩,Z2722,Z3935⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z5788 u124 124),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨(R Z1760 u100 100),(R Z7517 u104 104),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z4364 u124 124)⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z6774 u104 104),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,Z2035,Z3443,(R (R (R Z4933 u14 14) u78 78) u117 117)⟩⟩,⟨⟨⟨Z166,(R Z5150 u84 84),Z166,Z166⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z6966 u104 104),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,(R Z2396 u78 78),Z3757⟩,⟨⟨(R u71 Z368 71),(R (R Z5452 u100 100) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7243 u75 75) u104 104),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,(R u120 Z2859 120),(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨(R u7 Z725 7),(R Z6151 u104 104),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1879,(R Z7589 u28 28),Z1879,Z1879⟩,(R u126 (R u120 Z3292 120) 126),Z4670⟩,⟨⟨Z982,Z6803,Z982,Z982⟩,(R u121 (R u107 Z2121 107) 121),Z3512,(R (R Z4955 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4962 u14 14) u78 78) u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1023,(R Z6813 u104 104),Z1023,Z1023⟩,Z2136,Z3524⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z5193 u90 90),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨Z1358,(R (R Z6996 u28 28) u104 104),Z1358,Z1358⟩,(R u107 Z2428 107),Z3786⟩,⟨⟨(R u1 Z395 1),Z5466,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1637,(R Z7258 u75 75),Z1637,Z1637⟩,(R u120 (R u116 Z2922 116) 120),(R (R (R Z4074 u14 14) u78 78) u100 100)⟩,⟨⟨(R u71 Z746 71),Z6713,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1899,(R Z7596 u28 28),Z1899,Z1899⟩,Z3317,(R Z4732 u124 124)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R (R Z5000 u14 14) u78 78) u100 100) u124 124),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1108,(R Z6847 u28 28),Z1108,Z1108⟩,(R u108 (R u107 Z2223 107) 108),Z3606⟩,⟨⟨Z286,Z5270,Z286,Z286⟩,⟨(R (R Z1441 u84 84) u90 90),Z7083,(R (R Z1441 u84 84) u90 90),(R (R Z1441 u84 84) u90 90)⟩,Z2463,Z3858⟩,⟨⟨Z481,(R (R Z5707 u100 100) u124 124),Z481,Z481⟩,⟨(R u1 Z1666 1),(R Z7401 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z4126 u84 84) u90 90)⟩,⟨⟨(R Z807 u78 78),(R Z6738 u28 28),(R Z807 u78 78),(R Z807 u78 78)⟩,⟨Z1950,(R Z7718 u104 104),Z1950,Z1950⟩,Z3353,(R (R Z4847 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z5032 u14 14) u78 78) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1171 71),(R Z6877 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2320,Z3651⟩,⟨⟨(R u71 Z322 71),(R Z5344 u90 90),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7138,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R u116 (R u114 Z2589 114) 116),Z3880⟩,⟨⟨Z551,(R Z5752 u124 124),Z551,Z551⟩,⟨Z1714,(R Z7463 u104 104),Z1714,Z1714⟩,(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z4275 u90 90)⟩,⟨⟨(R u65 Z854 65),(R Z6757 u75 75),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u7 Z1992 7),Z7800,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3412,(R (R (R (R Z4919 u14 14) u78 78) u84 84) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z5077 u84 84) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1228 120),Z6900,(R u120 Z1228 120),(R u120 Z1228 120)⟩,(R u62 Z2354 62),Z3710⟩,⟨⟨(R u7 Z339 7),(R (R Z5392 u90 90) u115 115),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1589,(R (R Z7197 u75 75) u104 104),Z1589,Z1589⟩,Z2744,(R Z3978 u84 84)⟩,⟨⟨(R Z647 u78 78),(R Z5831 u115 115),(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1788,(R Z7530 u28 28),Z1788,Z1788⟩,(R Z3234 u64 64),Z4466⟩,⟨⟨(R Z938 u23 23),Z6782,(R Z938 u23 23),(R Z938 u23 23)⟩,(R Z2054 u56 56),Z3471,(R (R (R (R Z4940 u14 14) u78 78) u90 90) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4981 u14 14) u78 78),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u93 Z1051 93),Z6826,(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R Z2160 u44 44),Z3546⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5201 u90 90),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1365 u28 28),(R Z7042 u75 75),(R Z1365 u28 28),(R Z1365 u28 28)⟩,(R u107 Z2434 107),Z3805⟩,⟨⟨(R u65 Z418 65),(R Z5492 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1643,(R (R Z7267 u75 75) u104 104),Z1643,Z1643⟩,(R u57 Z2940 57),(R (R Z4082 u14 14) u78 78)⟩,⟨⟨Z777,Z6720,Z777,Z777⟩,⟨(R Z1921 u117 117),(R Z7613 u104 104),(R Z1921 u117 117),(R Z1921 u117 117)⟩,Z3322,(R (R Z4736 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5005 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,Z6853,Z1119,Z1119⟩,(R u108 (R u107 Z2269 107) 108),Z3613⟩,⟨⟨(R Z295 u78 78),Z5276,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R (R Z1445 u84 84) u124 124),(R Z7090 u104 104),(R (R Z1445 u84 84) u124 124),(R (R Z1445 u84 84) u124 124)⟩,(R (R Z2479 u44 44) u64 64),Z3862⟩,⟨⟨(R Z490 u90 90),(R Z5713 u117 117),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R u65 Z1689 65),Z7416,(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z3018,(R Z4146 u84 84)⟩,⟨⟨Z811,Z6742,Z811,Z811⟩,⟨Z1968,(R Z7742 u28 28),Z1968,Z1968⟩,Z3372,(R (R Z4899 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z5040 u14 14) u78 78) u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1182,Z6886,Z1182,Z1182⟩,Z2330,Z3663⟩,⟨⟨(R u71 Z327 71),(R Z5365 u90 90),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1553,Z7152,Z1553,Z1553⟩,(R (R (R u114 Z2611 114) u118 118) u122 122),Z3884⟩,⟨⟨(R u108 Z587 108),Z5767,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨(R Z1738 u50 50),(R Z7480 u104 104),(R Z1738 u50 50),(R Z1738 u50 50)⟩,(R u62 (R u57 Z3130 57) 62),(R (R Z4294 u90 90) u115 115)⟩,⟨⟨Z866,(R Z6763 u75 75),Z866,Z866⟩,⟨(R u7 Z1997 7),Z7816,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z3424,(R (R Z4924 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z5087 u84 84) u90 90),Z141,Z141⟩,⟨(R u57 Z1244 57),Z6939,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u62 Z2365 62),Z3733⟩,⟨⟨(R u7 Z343 7),(R (R Z5399 u90 90) u117 117),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1594 93),(R (R Z7210 u75 75) u104 104),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R u62 Z2792 62),Z4022⟩,⟨⟨(R u7 Z713 7),(R (R Z5845 u115 115) u124 124),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1814 u100 100) u115 115),(R Z7547 u104 104),(R (R Z1814 u100 100) u115 115),(R (R Z1814 u100 100) u115 115)⟩,Z3255,Z4562⟩,⟨⟨(R (R Z966 u84 84) u115 115),Z6786,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,(R u57 Z2091 57),Z3491,(R (R (R Z4945 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4989 u14 14) u78 78) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R Z6834 u104 104),Z1077,Z1077⟩,(R u108 Z2173 108),Z3564⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5212,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1376,(R (R Z7048 u75 75) u104 104),Z1376,Z1376⟩,(R u107 Z2439 107),Z3823⟩,⟨⟨(R u65 Z431 65),(R Z5653 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1650,(R Z7280 u75 75),Z1650,Z1650⟩,(R u57 Z2947 57),(R (R (R Z4102 u14 14) u78 78) u115 115)⟩,⟨⟨Z783,Z6728,Z783,Z783⟩,⟨Z1925,(R Z7668 u104 104),Z1925,Z1925⟩,Z3328,(R (R Z4743 u14 14) u78 78)⟩⟩,⟨⟨⟨Z35,(R (R Z5011 u14 14) u78 78),Z35,Z35⟩,⟨(R Z1127 u118 118),Z6862,(R Z1127 u118 118),(R Z1127 u118 118)⟩,(R (R u108 (R Z2294 u100 100) 108) u124 124),Z3620⟩,⟨⟨(R u7 Z302 7),(R Z5290 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u93 Z1484 93),Z7107,(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u108 Z2487 108),Z3868⟩,⟨⟨Z499,(R Z5727 u115 115),Z499,Z499⟩,⟨(R u65 Z1698 65),Z7437,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u57 Z3029 57),(R (R Z4172 u84 84) u115 115)⟩,⟨⟨(R u1 Z823 1),(R Z6748 u75 75),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1975 u118 118),(R Z7751 u28 28),(R Z1975 u118 118),(R Z1975 u118 118)⟩,Z3378,(R (R (R Z4908 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5050 u14 14) u78 78) u115 115),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1205 u23 23) u56 56),Z6890,(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,Z2339,Z3672⟩,⟨⟨(R u71 Z331 71),(R (R Z5371 u90 90) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1577 u23 23) u29 29),Z7160,(R (R Z1577 u23 23) u29 29),(R (R Z1577 u23 23) u29 29)⟩,Z2633,(R Z3903 u84 84)⟩,⟨⟨(R u108 Z592 108),(R (R Z5781 u115 115) u124 124),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨Z1756,(R Z7502 u28 28),Z1756,Z1756⟩,(R u126 Z3202 126),Z4339⟩,⟨⟨(R Z887 u50 50),(R Z6769 u28 28),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨(R u71 Z2021 71),(R Z7834 u104 104),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3430,(R (R Z4929 u14 14) u78 78)⟩⟩,⟨⟨⟨Z162,(R (R (R Z5136 u84 84) u100 100) u124 124),Z162,Z162⟩,⟨(R u121 Z1277 121),(R Z6961 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u126 Z2386 126),Z3753⟩,⟨⟨(R u71 Z363 71),(R (R Z5411 u90 90) u115 115),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1604,(R Z7232 u75 75),Z1604,Z1604⟩,Z2842,(R (R (R Z4049 u14 14) u78 78) u84 84)⟩,⟨⟨(R u7 Z720 7),Z5957,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1831,Z7581,Z1831,Z1831⟩,(R Z3260 u125 125),(R Z4630 u115 115)⟩,⟨⟨Z971,Z6792,Z971,Z971⟩,(R u121 Z2115 121),Z3503,(R (R (R Z4951 u14 14) u78 78) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4994 u14 14) u78 78) u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1089,(R Z6841 u28 28),Z1089,Z1089⟩,(R u108 (R u107 Z2216 107) 108),Z3570⟩,⟨⟨(R Z268 u14 14),(R Z5243 u117 117),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1391 u75 75),(R Z7072 u28 28),(R Z1391 u75 75),(R Z1391 u75 75)⟩,(R u107 Z2446 107),Z3833⟩,⟨⟨Z456,(R Z5671 u100 100),Z456,Z456⟩,⟨Z1656,(R Z7322 u28 28),Z1656,Z1656⟩,(R u121 Z2957 121),(R (R (R Z4114 u14 14) u78 78) u124 124)⟩,⟨⟨Z803,Z6733,Z803,Z803⟩,⟨Z1936,Z7705,Z1936,Z1936⟩,Z3339,(R (R Z4750 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R (R Z5017 u14 14) u78 78) u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u71 Z1163 71),(R Z6869 u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2313,Z3644⟩,⟨⟨(R u71 Z318 71),(R (R Z5305 u115 115) u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z7129 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,Z2507,Z3876⟩,⟨⟨(R Z519 u43 43),(R (R Z5745 u115 115) u124 124),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u65 Z1704 65),(R Z7447 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u121 Z3057 121),(R Z4208 u100 100)⟩,⟨⟨(R u65 Z847 65),(R Z6753 u75 75),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u7 Z1984 7),(R (R Z7762 u28 28) u104 104),(R u7 Z1984 7),(R u7 Z1984 7)⟩,Z3385,(R (R (R Z4913 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z88,(R (R Z5057 u84 84) u90 90),Z88,Z88⟩,⟨(R u120 Z1217 120),Z6894,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R Z2346 u125 125),Z3691⟩,⟨⟨(R u7 Z335 7),(R (R Z5377 u90 90) u115 115),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1582 93),(R Z7191 u75 75),(R u93 Z1582 93),(R u93 Z1582 93)⟩,Z2723,Z3943⟩,⟨⟨(R Z621 u14 14),(R Z5818 u115 115),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1765,(R Z7522 u28 28),Z1765,Z1765⟩,Z3211,(R Z4424 u100 100)⟩,⟨⟨Z917,Z6776,Z917,Z917⟩,Z2041,Z3445,(R (R (R Z4935 u14 14) u78 78) u124 124)⟩⟩,⟨⟨⟨Z178,(R Z5156 u84 84),Z178,Z178⟩,⟨(R (R Z1311 u28 28) u30 30),Z6976,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,Z2401,Z3759⟩,⟨⟨(R Z386 u104 104),(R Z5460 u117 117),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7249 u28 28) u75 75),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,(R u120 Z2860 120),(R (R Z4061 u14 14) u78 78)⟩,⟨⟨(R u71 Z733 71),(R Z6409 u28 28),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1885,(R Z7590 u28 28),Z1885,Z1885⟩,(R u126 Z3293 126),(R (R Z4694 u115 115) u117 117)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R Z6808 u28 28),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,(R u121 (R u107 Z2123 107) 121),Z3515,(R (R Z4956 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23769 ok23769)
