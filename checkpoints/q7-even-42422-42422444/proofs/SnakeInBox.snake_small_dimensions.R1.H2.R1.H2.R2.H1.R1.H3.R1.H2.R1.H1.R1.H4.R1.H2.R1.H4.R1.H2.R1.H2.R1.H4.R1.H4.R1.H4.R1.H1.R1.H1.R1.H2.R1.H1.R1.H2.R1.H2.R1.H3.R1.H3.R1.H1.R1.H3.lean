import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s36004 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3514795) (lf 6493974572352735019030) (lf 90117)) (node (lf 3691372583) (lf 125351036928024) (lf 3691372583) (lf 3691372583)) (node (lf 99739700883462732043010058) (lf 1035944469373550650) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 991333) (lf 1130517866417356832) (lf 991333) (lf 991333))) (node (node (lf 24740152582149) (lf 819740897712504843) (lf 8781623044573571514400) (lf 24740152582149)) (node (lf 7449468967) (lf 85769423634460) (lf 7449468967) (lf 7449468967)) (node (lf 101553310987325458780586000) (lf 918844282663174216) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 679987) (lf 1130534362850115672) (lf 679987) (lf 679987))) (node (node (lf 10182728842672787832836) (lf 105557411708939) (lf 8191291221909447508030) (lf 10182728842672787832836)) (node (lf 11584834534455804051482) (lf 1116987273641410604) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 12691900403601361141784) (lf 1035944470044786772) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3252619) (lf 7969786148149640167432) (lf 3252619) (lf 3252619))) (node (node (lf 2080595991) (lf 1026940571136852058) (lf 2080595991) (lf 2080595991)) (node (lf 55531042086981) (lf 864791191529979958) (lf 55531042086981) (lf 55531042086981)) (node (lf 53332690018385) (lf 1130488178260787212) (lf 53332690018385) (lf 53332690018385)) (node (lf 3457325) (lf 7969759128750899150860) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1597573) (lf 3391859) (lf 7969849206241004863510) (lf 1597573)) (node (lf 401445) (lf 109958679560216) (lf 401445) (lf 401445)) (node (lf 42336231399437) (lf 126450951569466) (lf 42336231399437) (lf 42336231399437)) (node (lf 13355938164705535279146) (lf 1130507971215212582) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 139275) (lf 1035913685531148316) (lf 6494019617145101828134) (lf 139275)) (node (lf 12886352044) (lf 900805694495195164) (lf 12886352044) (lf 12886352044)) (node (lf 6107603027) (lf 8486529204579442917448) (lf 6107603027) (lf 6107603027)) (node (lf 991351) (lf 747672307484491784) (lf 991351) (lf 991351))) (node (node (lf 13745439023113) (lf 136348770959418) (lf 13745439023113) (lf 13745439023113)) (node (lf 4228341815) (lf 8265060173910305767468) (lf 4228341815) (lf 4228341815)) (node (lf 50033349713947) (lf 119854284488794) (lf 50033349713947) (lf 50033349713947)) (node (lf 3178765) (lf 7969930263337716285448) (lf 3178765) (lf 3178765))) (node (node (lf 8191210140627843104918) (lf 125353654567012) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 125907571875973) (lf 954863183674900534) (lf 125907571875973) (lf 125907571875973)) (node (lf 141302345375905) (lf 137999044263956) (lf 141302345375905) (lf 141302345375905)) (node (lf 3309887) (lf 693636807732150292) (lf 3309887) (lf 3309887)))) (node (node (node (lf 4630683653) (lf 3539325) (lf 828755800259641370) (lf 4630683653)) (node (lf 33538393350187) (lf 123152819290136) (lf 33538393350187) (lf 33538393350187)) (node (lf 121509793800333) (lf 8043699256020504772672) (lf 121509793800333) (lf 121509793800333)) (node (lf 15906480301) (lf 855780694075883568) (lf 15906480301) (lf 15906480301))) (node (node (lf 1140957193) (lf 981879282806915083) (lf 7969930279830390702118) (lf 1140957193)) (node (lf 1458340) (lf 8265123215508996046876) (lf 1458340) (lf 1458340)) (node (lf 102762974726248130400518164) (lf 9150539935839179931724) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140754200477880) (lf 7010456377123196321800) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 85232590957989897477251082) (lf 1008916274136809483) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 1441187618913386528) (lf 1008900881645305900) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 6510321755) (lf 1117018059967430756) (lf 6510321755) (lf 6510321755)) (node (lf 3326229) (lf 1071933684510261260) (lf 3326229) (lf 3326229))) (node (node (lf 864779649745649808) (lf 774704900767711256) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 1892547) (lf 1035927977370370102) (lf 1892547) (lf 1892547)) (node (lf 1876069) (lf 1130500273559961622) (lf 1876069) (lf 1876069)) (node (lf 3260747) (lf 765699900402040852) (lf 3260747) (lf 3260747)))) (node (node (node (lf 9664798852) (lf 9328607256) (lf 828753601639006240) (lf 9664798852)) (node (lf 130304007577765) (lf 774704904928591900) (lf 130304007577765) (lf 130304007577765)) (node (lf 1712335) (lf 8412724209487914467392) (lf 1712335) (lf 1712335)) (node (lf 16040902862) (lf 909831586185822270) (lf 16040902862) (lf 16040902862))) (node (node (lf 14026940553) (lf 900819990360948790) (lf 936849889374634032) (lf 14026940553)) (node (lf 135802505322647) (lf 1116978477548830748) (lf 135802505322647) (lf 135802505322647)) (node (lf 2023647) (lf 1117004865827848268) (lf 2023647) (lf 2023647)) (node (lf 7986864191) (lf 8781388844198808289288) (lf 7986864191) (lf 7986864191))) (node (node (lf 85837127663781805736280076) (lf 112159515082828) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5570650179) (lf 954863182198292534) (lf 5570650179) (lf 5570650179)) (node (lf 15101304989) (lf 1130488177992351752) (lf 15101304989) (lf 15101304989)) (node (lf 3490077) (lf 6272613637970259607564) (lf 3490077) (lf 3490077))) (node (node (lf 12013854883) (lf 94565113888792) (lf 12013854883) (lf 12013854883)) (node (lf 13490495625) (lf 1008916274136809530) (lf 13490495625) (lf 13490495625)) (node (lf 16577781927) (lf 1130511268944838682) (lf 16577781927) (lf 16577781927)) (node (lf 3277145) (lf 972874282441244692) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 155655) (lf 3506533) (lf 7010501420816051503126) (lf 155655)) (node (lf 127005875298467) (lf 900825483422728216) (lf 127005875298467) (lf 127005875298467)) (node (lf 120410416455883) (lf 1008926169741606970) (lf 120410416455883) (lf 120410416455883)) (node (lf 925769) (lf 1130494776941264932) (lf 925769) (lf 925769))) (node (node (lf 80999653353768227677749252) (lf 864776894657298443) (lf 7010510435711887654948) (lf 80999653353768227677749252)) (node (lf 4362477615) (lf 8043645193033766928412) (lf 4362477615) (lf 4362477615)) (node (lf 101553901350691461164236816) (lf 8486457146985404858440) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 2023635) (lf 5903588682303826657288) (lf 2023635) (lf 2023635))) (node (node (lf 1237015) (lf 119852807700491) (lf 7674755369545411149892) (lf 1237015)) (node (lf 4094124077) (lf 8412580083304722071596) (lf 4094124077) (lf 4094124077)) (node (lf 16711885013) (lf 1117009263874408532) (lf 16711885013) (lf 16711885013)) (node (lf 3318163) (lf 882806691161735176) (lf 3318163) (lf 3318163))) (node (node (lf 6375596055) (lf 119854284357643) (lf 6375596055) (lf 6375596055)) (node (lf 97926681115941660810297348) (lf 8412616117599299239990) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 12986944728738600517712) (lf 1130494775330652172) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3359031) (lf 7969786150348663422988) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1335443) (lf 3424633) (lf 8781623039076013375510) (lf 1335443)) (node (lf 58827026571307) (lf 1117004865827602456) (lf 58827026571307) (lf 58827026571307)) (node (lf 100344827939107644646129676) (lf 136347495776314) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7584194667) (lf 1130525563401519142) (lf 7584194667) (lf 7584194667))) (node (node (lf 385055) (lf 85771236016156) (lf 828759099599880230) (lf 385055)) (node (lf 105564995944592) (lf 8043699236229295472668) (lf 105564995944592) (lf 105564995944592)) (node (lf 14295916691) (lf 1035937872572366920) (lf 14295916691) (lf 14295916691)) (node (lf 7986798647) (lf 5903633718300100444168) (lf 7986798647) (lf 7986798647))) (node (node (lf 48929945346057) (lf 954868679756480523) (lf 48929945346057) (lf 48929945346057)) (node (lf 105565935550622) (lf 8043735273822407524396) (lf 105565935550622) (lf 105565935550622)) (node (lf 12765561280206010400794) (lf 1026943867859796064) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 3293453) (lf 720652908340871180) (lf 3293453) (lf 3293453))) (node (node (lf 53330676293661) (lf 1117018061242564708) (lf 53330676293661) (lf 53330676293661)) (node (lf 125908377182341) (lf 8412697182392592056374) (lf 125908377182341) (lf 125908377182341)) (node (lf 9445746397716005126304) (lf 138000118136852) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 3440961) (lf 765694402843820052) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13221568645) (lf 3441023) (lf 8781415875692177211418) (lf 13221568645)) (node (lf 59926403964941) (lf 1117018059967332376) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707800064226900869260) (lf 8043735284817523802176) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584211051) (lf 936845487368699952) (lf 7584211051) (lf 7584211051))) (node (node (lf 2214731785) (lf 1026915282369413164) (lf 7969786166841337839658) (lf 2214731785)) (node (lf 11437260579116744491030) (lf 981870488190664732) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 120960574963908) (lf 8412724216084984234060) (lf 120960574963908) (lf 120960574963908)) (node (lf 958557) (lf 6125039683181291503624) (lf 958557) (lf 958557))) (node (node (lf 711654513434574986) (lf 109960491778120) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 106115691323553) (lf 1026915280154820652) (lf 106115691323553) (lf 106115691323553)) (node (lf 6510321749) (lf 136347495825514) (lf 6510321749) (lf 6510321749)) (node (lf 3277079) (lf 7453160222693544607756) (lf 3277079) (lf 3277079))) (node (node (lf 1008911880453079184) (lf 981870486713761816) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 48933703852101) (lf 1116992771199991862) (lf 48933703852101) (lf 48933703852101)) (node (lf 125909316706469) (lf 1130517865746268182) (lf 125909316706469) (lf 125909316706469)) (node (lf 3490125) (lf 882793492458504212) (lf 3490125) (lf 3490125)))) (node (node (node (lf 13422952585) (lf 116557561364504) (lf 828759099197227040) (lf 13422952585)) (node (lf 1062946280693907620) (lf 7527091322972686172188) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966972619) (lf 9150593972437638709312) (lf 14966972619) (lf 14966972619)) (node (lf 62129856716849) (lf 1130525565012131902) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1204243) (lf 981884783653765174) (lf 7969903263730184568880) (lf 1204243)) (node (lf 9076653868811560468630) (lf 7822239236948668891180) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777753) (lf 981901274113589332) (lf 1777753) (lf 1777753)) (node (lf 210014640652350) (lf 7010510420318724866056) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 121506572230797) (lf 1008922874092453972) (lf 121506572230797) (lf 121506572230797)) (node (lf 14161584323) (lf 1035927976698921014) (lf 14161584323) (lf 14161584323)) (node (lf 1826911) (lf 1130496974085505032) (lf 1826911) (lf 1826911)) (node (lf 3244321) (lf 7969714092754625363980) (lf 3244321) (lf 3244321))) (node (node (lf 1351717) (lf 864791188308672536) (lf 1351717) (lf 1351717)) (node (lf 119311039013061) (lf 109958679560250) (lf 119311039013061) (lf 119311039013061)) (node (lf 6913040457) (lf 1130525562596212762) (lf 6913040457) (lf 6913040457)) (node (lf 3473755) (lf 909831583300042772) (lf 3473755) (lf 3473755))))) (node (node (node (node (lf 548875) (lf 3506539) (lf 828755799991205910) (lf 548875)) (node (lf 15436529831) (lf 105560230330392) (lf 15436529831) (lf 15436529831)) (node (lf 981897982156300426) (lf 1026943867054456890) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 59930565173323) (lf 1130507971080994852) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 112711552868493) (lf 954848888546885643) (lf 7969759141945038684196) (lf 112711552868493)) (node (lf 7583703085) (lf 864776897476165660) (lf 7583703085) (lf 7583703085)) (node (lf 123709085524113) (lf 8486484168583169130568) (lf 123709085524113) (lf 123709085524113)) (node (lf 2056371) (lf 6493884492663606050824) (lf 2056371) (lf 2056371))) (node (node (lf 10256524826167014998022) (lf 126453166161978) (lf 7969930299621600002122) (lf 10256524826167014998022)) (node (lf 4094009373) (lf 9150449846254446313516) (lf 4094009373) (lf 4094009373)) (node (lf 123709622493385) (lf 1008926170815397978) (lf 123709622493385) (lf 123709622493385)) (node (lf 3514795) (lf 7674701293364533772296) (lf 3514795) (lf 3514795))) (node (node (lf 12819112095) (lf 123152416636939) (lf 12819112095) (lf 12819112095)) (node (lf 125907571876035) (lf 7822338321638029361206) (lf 125907571876035) (lf 125907571876035)) (node (lf 123710025212113) (lf 138001058463756) (lf 123710025212113) (lf 123710025212113)) (node (lf 3391803) (lf 936849886958714892) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1089541) (lf 3187075) (lf 7010483408616565243930) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 116555749425176) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 114912724082829) (lf 8043681241621995257920) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194661) (lf 1130507971483648042) (lf 7584194661) (lf 7584194661))) (node (node (lf 1187979) (lf 819749699509993516) (lf 855785095410728998) (lf 1187979)) (node (lf 1499315) (lf 9150503880653881835548) (lf 1499315) (lf 1499315)) (node (lf 14698569923) (lf 1117002666804592712) (lf 14698569923) (lf 14698569923)) (node (lf 2023655) (lf 828744803935240200) (lf 2023655) (lf 2023655))) (node (node (lf 48930482233353) (lf 1035933474257109003) (lf 48930482233353) (lf 48930482233353)) (node (lf 12819284126) (lf 954857686519414828) (lf 12819284126) (lf 12819284126)) (node (lf 122610245001371) (lf 9150621011627589025888) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244303) (lf 792710503452540940) (lf 3244303) (lf 3244303))) (node (node (lf 87046200935750735069642768) (lf 1117019159478976523) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 8412670170696942895236) (lf 9150566945342316298294) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7181475939) (lf 138002265882644) (lf 7181475939) (lf 7181475939)) (node (lf 3547567) (lf 720660604922314772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 73735) (lf 85771235328007) (lf 972878684917268506) (lf 73735)) (node (lf 90673421184014633310388236) (lf 136347495776280) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 1695823) (lf 954868681635692608) (lf 1695823) (lf 1695823)) (node (lf 7584211023) (lf 1130534360165761072) (lf 7584211023) (lf 7584211023))) (node (node (lf 5436088337) (lf 94567329038380) (lf 972878685991010346) (lf 5436088337)) (node (lf 101717107957927) (lf 1008892085552283676) (lf 101717107957927) (lf 101717107957927)) (node (lf 14564352151) (lf 9150593979034708475980) (lf 14564352151) (lf 14564352151)) (node (lf 2105595) (lf 7010483398720960593928) (lf 2105595) (lf 2105595))) (node (node (lf 981871590588432522) (lf 981896878281670732) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 141300197695649) (lf 1035922479812231212) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241820701) (lf 137999716098084) (lf 6241820701) (lf 6241820701)) (node (lf 3195163) (lf 828747003226963980) (lf 3195163) (lf 3195163))) (node (node (lf 2886000675) (lf 85769020735512) (lf 2886000675) (lf 2886000675)) (node (lf 48933166948361) (lf 981890277923356730) (lf 48933166948361) (lf 48933166948361)) (node (lf 125909249589412) (lf 1130491477735243802) (lf 125909249589412) (lf 125909249589412)) (node (lf 3260753) (lf 855774093314916372) (lf 3260753) (lf 3260753)))) (node (node (node (lf 221195) (lf 125351036649483) (lf 936849888300892192) (lf 221195)) (node (lf 3288719403) (lf 819740901202378780) (lf 3288719403) (lf 3288719403)) (node (lf 16040845519) (lf 1035933474928508992) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 1130534361507938372) (lf 958563) (lf 958563))) (node (node (lf 3422773267) (lf 1035927979182309430) (lf 936853188446388286) (lf 3422773267)) (node (lf 16711688377) (lf 864785690750566444) (lf 16711688377) (lf 16711688377)) (node (lf 66526426865737) (lf 8486511196778003169364) (lf 66526426865737) (lf 66526426865737)) (node (lf 17249018049) (lf 6494019600652427411464) (lf 17249018049) (lf 17249018049))) (node (node (lf 990879889489084556) (lf 116557561544788) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1859779) (lf 7379562420672666271798) (lf 1859779) (lf 1859779)) (node (lf 15101321435) (lf 1130507969201946632) (lf 15101321435) (lf 15101321435)) (node (lf 3309863) (lf 6494001588452941152268) (lf 3309863) (lf 3309863))) (node (node (lf 15369281699) (lf 981884780365135896) (lf 15369281699) (lf 15369281699)) (node (lf 972891882211803272) (lf 1008918473160097850) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 925799) (lf 1130496975696117792) (lf 925799) (lf 925799)) (node (lf 3211615) (lf 936859778536783892) (lf 3211615) (lf 3211615))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408241) (lf 909828289865531414) (lf 77978150488493595035746308)) (node (lf 3288653833) (lf 954873077803057176) (lf 3288653833) (lf 3288653833)) (node (lf 51132727140427) (lf 1117015860944044090) (lf 51132727140427) (lf 51132727140427)) (node (lf 61030076604459) (lf 1130534359360454692) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 7526974222789667537028) (lf 1008892087766876188) (lf 8781442902787499622436) (lf 7526974222789667537028)) (node (lf 62126769446929) (lf 7822320292945868685340) (lf 62126769446929) (lf 62126769446929)) (node (lf 1008921229322190992) (lf 8486511190180933402696) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1126035161941164210) (lf 675614712372822024) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 12282159251) (lf 7516667911) (lf 12282159251) (lf 12282159251)) (node (lf 35738356211759) (lf 900814490990870572) (lf 35738356211759) (lf 35738356211759)) (node (lf 1117015867454554312) (lf 9150612001129799385178) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3211529) (lf 7969876220142187741192) (lf 3211529) (lf 3211529))) (node (node (lf 14966579355) (lf 1117015860944044043) (lf 14966579355) (lf 14966579355)) (node (lf 117111747322053) (lf 918834387058524214) (lf 117111747322053) (lf 117111747322053)) (node (lf 123709890961569) (lf 1130522263121756172) (lf 123709890961569) (lf 123709890961569)) (node (lf 3522875) (lf 8191264172823892541452) (lf 3522875) (lf 3522875)))) (node (node (node (lf 4630585349) (lf 3416479) (lf 6272640667264605274138) (lf 4630585349)) (node (lf 94569476931722) (lf 119853881704472) (lf 94569476931722) (lf 94569476931722)) (node (lf 130306155323589) (lf 900825485704495168) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315693613) (lf 1130525563669954602) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695883) (lf 900814492802809900) (lf 972878685722574886) (lf 1695883)) (node (lf 12282388627) (lf 8486457122796149047324) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 8412670172889455689804) (lf 48933972254741) (lf 48933972254741)) (node (lf 1693419988264583256) (lf 8191029983444245594120) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 50031738724379) (lf 918844284475113544) (lf 50031738724379) (lf 50031738724379)) (node (lf 1441187619047702576) (lf 981879283881033772) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 9224371956933029609626) (lf 1035953266137808996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3178773) (lf 909804095509004300) (lf 3178773) (lf 3178773))) (node (node (lf 123705863954589) (lf 136347495776267) (lf 123705863954589) (lf 123705863954589)) (node (lf 15503794371) (lf 1008906379606097974) (lf 15503794371) (lf 15503794371)) (node (lf 15369789603) (lf 1130491477466808342) (lf 15369789603) (lf 15369789603)) (node (lf 3260741) (lf 855768595756695572) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1677860873) (lf 94567328481304) (lf 7674728324857902694426) (lf 1677860873)) (node (lf 97318390292621) (lf 7379472334386467536924) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989323) (lf 8486484164185122619456) (lf 6375989323) (lf 6375989323)) (node (lf 7449927759) (lf 138002669437008) (lf 7449927759) (lf 7449927759))) (node (node (lf 11879456909) (lf 100059450884107) (lf 8781505956480817807402) (lf 11879456909)) (node (lf 101717107859607) (lf 9150611967044938924060) (lf 101717107859607) (lf 101717107859607)) (node (lf 2023641) (lf 1035940071595622476) (lf 2023641) (lf 2023641)) (node (lf 2105565) (lf 6493992579054663139336) (lf 2105565) (lf 2105565))) (node (node (lf 51129505521691) (lf 1035940071326973963) (lf 51129505521691) (lf 51129505521691)) (node (lf 1153027620231053472) (lf 1116987273641852972) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 14832853197) (lf 138003608412254) (lf 14832853197) (lf 14832853197)) (node (lf 3375389) (lf 7969687071156861091852) (lf 3375389) (lf 3375389))) (node (node (lf 11476967587) (lf 94561892663320) (lf 11476967587) (lf 11476967587)) (node (lf 5436416009) (lf 105560230330426) (lf 5436416009) (lf 5436416009)) (node (lf 7449927719) (lf 1130496975293464602) (lf 7449927719) (lf 7449927719)) (node (lf 3490133) (lf 855775192826560532) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1269899) (lf 136347495104523) (lf 7674701306558673305632) (lf 1269899)) (node (lf 3154468903) (lf 918820090991296540) (lf 3154468903) (lf 3154468903)) (node (lf 53331750395977) (lf 1116998268758130752) (lf 53331750395977) (lf 53331750395977)) (node (lf 974931) (lf 1130534361910591562) (lf 974931) (lf 974931))) (node (node (lf 12013756563) (lf 100064887177270) (lf 972891881070067792) (lf 12013756563)) (node (lf 34638576115739) (lf 981879282807029804) (lf 34638576115739) (lf 34638576115739)) (node (lf 53332287234073) (lf 1026937270387376212) (lf 53332287234073) (lf 53332287234073)) (node (lf 3187075) (lf 7969759126551875895304) (lf 3187075) (lf 3187075))) (node (node (lf 2214846491) (lf 1117009265149542484) (lf 2214846491) (lf 2214846491)) (node (lf 42336097181763) (lf 8265006136212335362102) (lf 42336097181763) (lf 42336097181763)) (node (lf 14967070879) (lf 1130525561388253192) (lf 14967070879) (lf 14967070879)) (node (lf 3260715) (lf 828755799320117260) (lf 3260715) (lf 3260715))) (node (node (lf 15369281669) (lf 105557411708952) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 1117004865827602490) (lf 50032947060803) (lf 50032947060803)) (node (lf 8121098341) (lf 855771897982861344) (lf 8121098341) (lf 8121098341)) (node (lf 3375457) (lf 828747003898052630) (lf 3375457) (lf 3375457)))))) (node (node (node (node (node (lf 155653) (lf 3539297) (lf 828750302432985110) (lf 155653)) (node (lf 6912598055) (lf 7114014744) (lf 6912598055) (lf 6912598055)) (node (lf 99740291179273090748661770) (lf 116555346772026) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 827465) (lf 1130522264463933472) (lf 827465) (lf 827465))) (node (node (lf 24740957921293) (lf 819740903416971292) (lf 6272640672762163413028) (lf 24740957921293)) (node (lf 7449600047) (lf 1116978477548388380) (lf 7449600047) (lf 7449600047)) (node (lf 101553901283135817486237712) (lf 9150503904843137646664) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 13651122103079349665842) (lf 1130534363252768862) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 83418980732527781374738436) (lf 105562444922938) (lf 8191327250706466537534) (lf 83418980732527781374738436)) (node (lf 11584834534455803985946) (lf 7379562415175108132908) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 12691900407449987383320) (lf 9150621005030519259220) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 3260675) (lf 8191147077034557440008) (lf 3260675) (lf 3260675))) (node (node (lf 4228112411) (lf 1035947767908483083) (lf 4228112411) (lf 4228112411)) (node (lf 46734412128261) (lf 9150449851752004452406) (lf 46734412128261) (lf 46734412128261)) (node (lf 53332690018337) (lf 720652914045222924) (lf 53332690018337) (lf 53332690018337)) (node (lf 3506477) (lf 8191120057635816423436) (lf 3506477) (lf 3506477)))) (node (node (node (lf 1204363) (lf 3252619) (lf 7453367393773962166294) (lf 1204363)) (node (lf 303113) (lf 1117002666804314136) (lf 303113) (lf 303113)) (node (lf 44535388872717) (lf 126451354222650) (lf 44535388872717) (lf 44535388872717)) (node (lf 13355929156955920744490) (lf 1130514568285077542) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 385041) (lf 85769020735499) (lf 828755801064947750) (lf 385041)) (node (lf 11879678096) (lf 900805694897848348) (lf 11879678096) (lf 11879678096)) (node (lf 1745107) (lf 1026930673317609544) (lf 1745107) (lf 1745107)) (node (lf 8121147447) (lf 792708304429285384) (lf 8121147447) (lf 8121147447))) (node (node (lf 48929945346069) (lf 900825483422728203) (lf 48929945346069) (lf 48929945346069)) (node (lf 4228341807) (lf 918828889097732140) (lf 4228341807) (lf 4228341807)) (node (lf 12765570287955625001034) (lf 1117012562409242714) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 3195149) (lf 8191291192222633558024) (lf 3195149) (lf 3195149))) (node (node (lf 1318945) (lf 125351842578443) (lf 1318945) (lf 1318945)) (node (lf 125908377247941) (lf 954863184077553718) (lf 125908377247941) (lf 125908377247941)) (node (lf 9445746397716005191888) (lf 137999446966292) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 3350935) (lf 720658405899026452) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630814725) (lf 3359103) (lf 7010528444612839030810) (lf 4630814725)) (node (lf 26941055131661) (lf 1117015860944044056) (lf 26941055131661) (lf 26941055131661)) (node (lf 130305886822541) (lf 8265060184905422045248) (lf 130305886822541) (lf 130305886822541)) (node (lf 130307430383788) (lf 1130507971886301232) (lf 130307430383788) (lf 130307430383788))) (node (node (lf 2214731789) (lf 981879286095626284) (lf 8781623047872106397734) (lf 2214731789)) (node (lf 1507492) (lf 8412697168098940895260) (lf 1507492) (lf 1507492)) (node (lf 990910679573217476) (lf 8265123241897275113548) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 1153058410315055288) (lf 7231817306008113594376) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 85232590957989897410068490) (lf 1035937872303685643) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115691389105) (lf 1008900882047959084) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241869909) (lf 126451354255462) (lf 6241869909) (lf 6241869909)) (node (lf 3162391) (lf 5682272791614206427148) (lf 3162391) (lf 3162391))) (node (node (lf 1008894837821505680) (lf 819740897712504856) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 1892559) (lf 9150620988537844842550) (lf 1892559) (lf 1892559)) (node (lf 6778560549) (lf 138001058545686) (lf 6778560549) (lf 6778560549)) (node (lf 3375437) (lf 792721498568917012) (lf 3375437) (lf 3375437)))) (node (node (node (lf 109960827576452) (lf 105557411430411) (lf 7010510433512864399392) (lf 109960827576452)) (node (lf 130304007577741) (lf 819740897981153308) (lf 130304007577741) (lf 130304007577741)) (node (lf 14966989007) (lf 8486511185782886891584) (lf 14966989007) (lf 14966989007)) (node (lf 7584211053) (lf 1130514569895690302) (lf 7584211053) (lf 7584211053))) (node (node (lf 11879587985) (lf 918834388870463542) (lf 7453340386469849055280) (lf 11879587985)) (node (lf 9076653869361651925158) (lf 819749694074175532) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826967) (lf 1117004865827897420) (lf 1826967) (lf 1826967)) (node (lf 7986733119) (lf 6272640657369000624136) (lf 7986733119) (lf 7986733119))) (node (node (lf 85837127663780156267462668) (lf 1117004865827602443) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 6644392003) (lf 981884780365168694) (lf 6644392003) (lf 6644392003)) (node (lf 14832804045) (lf 1130491476527284232) (lf 14832804045) (lf 14832804045)) (node (lf 3522845) (lf 828750301761896460) (lf 3522845) (lf 3522845))) (node (node (lf 15235080355) (lf 94565516541976) (lf 15235080355) (lf 15235080355)) (node (lf 14564335817) (lf 1026930672914726970) (lf 14564335817) (lf 14564335817)) (node (lf 1108016365720846502) (lf 1130514567479771162) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3359067) (lf 104465953177620) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 548871) (lf 3359083) (lf 6494001593950499291158) (lf 548871)) (node (lf 12215181474) (lf 981890277923356696) (lf 12215181474) (lf 12215181474)) (node (lf 120410282221763) (lf 119853881704506) (lf 120410282221763) (lf 120410282221763)) (node (lf 991305) (lf 1130496975964553252) (lf 991305) (lf 991305))) (node (node (lf 81000833945388945089052676) (lf 864776899690758172) (lf 8781397866791225835556) (lf 81000833945388945089052676)) (node (lf 62126769446959) (lf 8265006121918684200988) (lf 62126769446959) (lf 62126769446959)) (node (lf 123709085573321) (lf 954873079682203720) (lf 123709085573321) (lf 123709085573321)) (node (lf 2023603) (lf 6051162634893771505672) (lf 2023603) (lf 2023603))) (node (node (lf 30238247673875) (lf 119856096297018) (lf 7969903274725300846660) (lf 30238247673875)) (node (lf 4094124061) (lf 8486367059599694495788) (lf 4094124061) (lf 4094124061)) (node (lf 15101272265) (lf 8412724223781565628506) (lf 15101272265) (lf 15101272265)) (node (lf 3350935) (lf 936849886690279432) (lf 3350935) (lf 3350935))) (node (node (lf 6375858207) (lf 1117012562409111563) (lf 6375858207) (lf 6375858207)) (node (lf 97926681115943860034904068) (lf 8486403093894271664182) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 12986944728738600517664) (lf 1130496974353940492) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3424567) (lf 8781442889593360089100) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1597587) (lf 3449251) (lf 6125039693076896153626) (lf 1597587)) (node (lf 58827831877675) (lf 1008922871206674456) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 136347495825466) (lf 114912724082885) (lf 114912724082885)) (node (lf 7315742821) (lf 1130534359494672422) (lf 7315742821) (lf 7315742821))) (node (node (lf 647199) (lf 1116978477548142603) (lf 7010555472807673069606) (lf 647199)) (node (lf 3959873587) (lf 8265060165114212745244) (lf 3959873587) (lf 3959873587)) (node (lf 1794259) (lf 1035937872975020104) (lf 1794259) (lf 1794259)) (node (lf 16712130791) (lf 6051207670890045292552) (lf 16712130791) (lf 16712130791))) (node (node (lf 18143619751945) (lf 981890277923356683) (lf 18143619751945) (lf 18143619751945)) (node (lf 12886466742) (lf 8265096202707324796972) (lf 12886466742) (lf 12886466742)) (node (lf 121510733373595) (lf 9150612004428334268512) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326221) (lf 738667307118788620) (lf 3326221) (lf 3326221))) (node (node (lf 53328528744465) (lf 126450951569419) (lf 53328528744465) (lf 53328528744465)) (node (lf 8412670172896167502018) (lf 8486484158687564480566) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397715736690848) (lf 138000520839188) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 3473729) (lf 792716001010696212) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3473791) (lf 828759098794573850) (lf 11074117765)) (node (lf 26941055082509) (lf 126450951569432) (lf 26941055082509) (lf 26941055082509)) (node (lf 8707854109071898132620) (lf 8265096213702441074752) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129856929871) (lf 1130517867491098672) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 3288473609) (lf 1035922479140667403) (lf 855785095679164458) (lf 3288473609)) (node (lf 11437512784544503578662) (lf 9150566931048665137180) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120960776315076) (lf 8486511192379956658252) (lf 120960776315076) (lf 120960776315076)) (node (lf 893021) (lf 6272613635771236352008) (lf 893021) (lf 893021))) (node (node (lf 8043492070650799079562) (lf 109960491827272) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 141300197744817) (lf 1026915280557473836) (lf 141300197744817) (lf 141300197744817)) (node (lf 6510321741) (lf 137997837049864) (lf 6510321741) (lf 6510321741)) (node (lf 3293463) (lf 7674521151578461880332) (lf 3293463) (lf 3293463))) (node (node (lf 1008911880453062800) (lf 1008892084880637976) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5436416069) (lf 900825483422728250) (lf 5436416069) (lf 5436416069)) (node (lf 130307497435301) (lf 1130522263792844822) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178833) (lf 972865486348091412) (lf 3178833) (lf 3178833)))) (node (node (node (lf 109960827576452) (lf 119856096296984) (lf 7010555469509138186272) (lf 109960827576452)) (node (lf 1062946280693907596) (lf 7822239228152575868956) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040714443) (lf 1026926275673751616) (lf 16040714443) (lf 16040714443)) (node (lf 7583965233) (lf 1071961172771455038) (lf 7583965233) (lf 7583965233))) (node (node (lf 1543675923) (lf 1008906378532012043) (lf 7969930285327948841008) (lf 1543675923)) (node (lf 12953526455) (lf 8043600165833586163756) (lf 12953526455) (lf 12953526455)) (node (lf 53332287332425) (lf 981901274516242516) (lf 53332287332425) (lf 53332287332425)) (node (lf 210014640521278) (lf 7969741112153366380552) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 121506840682637) (lf 1026937272601968724) (lf 121506840682637) (lf 121506840682637)) (node (lf 15235326147) (lf 100062672142390) (lf 15235326147) (lf 15235326147)) (node (lf 6510338139) (lf 1130500272620437512) (lf 6510338139) (lf 6510338139)) (node (lf 3277089) (lf 7010501415318493364236) (lf 3277089) (lf 3277089))) (node (node (lf 6778363941) (lf 900819985864507416) (lf 6778363941) (lf 6778363941)) (node (lf 114912455598217) (lf 1117002666804314170) (lf 114912455598217) (lf 114912455598217)) (node (lf 843877) (lf 1130534358689366042) (lf 843877) (lf 843877)) (node (lf 3490139) (lf 972881979022753812) (lf 3490139) (lf 3490139))))) (node (node (node (node (lf 286739) (lf 3539307) (lf 7453250300183650320406) (lf 286739)) (node (lf 3288653861) (lf 105560632983576) (lf 3288653861) (lf 3288653861)) (node (lf 981897982089117834) (lf 1035951066443415610) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 59930565173291) (lf 1130514568150859812) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 95118293049477) (lf 981870486713761803) (lf 828759099465662500) (lf 95118293049477)) (node (lf 62126769446957) (lf 864776897878818844) (lf 62126769446957) (lf 62126769446957)) (node (lf 1008921229322191048) (lf 981894677043822664) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 1859795) (lf 7231754255613330292744) (lf 1859795) (lf 1859795))) (node (node (lf 10256632912558071889926) (lf 7114014727) (lf 8781623070961850581072) (lf 10256632912558071889926)) (node (lf 1564735) (lf 8265042159511796252716) (lf 1564735) (lf 1564735)) (node (lf 136904298930389) (lf 9150593986731289870426) (lf 136904298930389) (lf 136904298930389)) (node (lf 3547567) (lf 7969849198544423469064) (lf 3547567) (lf 3547567))) (node (node (lf 14966595743) (lf 123154631311456) (lf 14966595743) (lf 14966595743)) (node (lf 117111747289283) (lf 8043699250522946633782) (lf 117111747289283) (lf 117111747289283)) (node (lf 123710025179345) (lf 1130507969470382092) (lf 123710025179345) (lf 123710025179345)) (node (lf 3440955) (lf 7453340366678639755276) (lf 3440955) (lf 3440955)))) (node (node (node (lf 872488965) (lf 3219847) (lf 7231844337501482516506) (lf 872488965)) (node (lf 90068884532267570048622602) (lf 1117009263874179096) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 112713566560397) (lf 8265042170506912530496) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194637) (lf 1130514568553513002) (lf 7584194637) (lf 7584194637))) (node (node (lf 1302673) (lf 94561892663303) (lf 882806693175001126) (lf 1302673)) (node (lf 1466531) (lf 8043735265026314502172) (lf 1466531) (lf 1466531)) (node (lf 14698569875) (lf 1117002666804641864) (lf 14698569875) (lf 14698569875)) (node (lf 16577781943) (lf 7010438362724686807048) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 105560230330379) (lf 1269787) (lf 1269787)) (node (lf 1581121) (lf 9150539918246993887276) (lf 1581121) (lf 1581121)) (node (lf 120410684874907) (lf 123152819372128) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260687) (lf 101164465160204) (lf 3260687) (lf 3260687))) (node (node (lf 87046201075363972919820304) (lf 1117019160754192486) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 8412670172895966150788) (lf 8412724203990356328502) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7181492323) (lf 138003608223764) (lf 7181492323) (lf 7181492323)) (node (lf 3178821) (lf 747682203089190932) (lf 3178821) (lf 3178821)))) (node (node (node (lf 188423) (lf 100064886702087) (lf 999900282681540634) (lf 188423)) (node (lf 90673421238059478307651596) (lf 136347495825432) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 5436465227) (lf 9150539929242110165056) (lf 5436465227) (lf 5436465227)) (node (lf 7449960551) (lf 138001461477438) (lf 7449960551) (lf 7449960551))) (node (node (lf 5436219409) (lf 1116987273641295883) (lf 1071957877793341482) (lf 5436219409)) (node (lf 105015777091751) (lf 1008892085954936860) (lf 105015777091751) (lf 105015777091751)) (node (lf 1827033) (lf 8486529206778466173004) (lf 1827033) (lf 1827033)) (node (lf 2056429) (lf 7969714090555602108424) (lf 2056429) (lf 2056429))) (node (node (lf 1286173) (lf 1008918473160097803) (lf 1286173) (lf 1286173)) (node (lf 141300197630113) (lf 9150620983040286703660) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241755165) (lf 138000118751274) (lf 6241755165) (lf 6241755165)) (node (lf 3244315) (lf 7010456379322219577356) (lf 3244315) (lf 3244315))) (node (node (lf 3422904355) (lf 85769423388696) (lf 3422904355) (lf 3422904355)) (node (lf 4899512329) (lf 1008911876090232890) (lf 4899512329) (lf 4899512329)) (node (lf 1062975421309026468) (lf 1130493676758532122) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3342673) (lf 765703198936973332) (lf 3342673) (lf 3342673)))) (node (node (node (lf 352267) (lf 126450682494987) (lf 972878685319921696) (lf 352267)) (node (lf 3288719399) (lf 819740901605031964) (lf 3288719399) (lf 3288719399)) (node (lf 1712209) (lf 9150620994035402981440) (lf 1712209) (lf 1712209)) (node (lf 958547) (lf 1130517869235929162) (lf 958547) (lf 958547))) (node (node (lf 5570256915) (lf 100062672109579) (lf 972881985465417790) (lf 5570256915)) (node (lf 136352328261814) (lf 900814488306401324) (lf 136352328261814) (lf 136352328261814)) (node (lf 48933972287513) (lf 1008922871877861460) (lf 48933972287513) (lf 48933972287513)) (node (lf 17248821441) (lf 828755799051681800) (lf 17248821441) (lf 17248821441))) (node (node (lf 120956816408716) (lf 116555749425163) (lf 120956816408716) (lf 120956816408716)) (node (lf 14161633475) (lf 7527136373262611120182) (lf 14161633475) (lf 14161633475)) (node (lf 123710025195727) (lf 1130514566271811592) (lf 123710025195727) (lf 123710025195727)) (node (lf 3162411) (lf 828753600296828940) (lf 3162411) (lf 3162411))) (node (node (lf 11611185285) (lf 1035927976698888216) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1035940071326974010) (lf 1663051) (lf 1663051)) (node (lf 8121016393) (lf 792721503199559712) (lf 8121016393) (lf 8121016393)) (node (lf 3277151) (lf 1071975465952673812) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 1138821) (lf 3457393) (lf 936849887629803542) (lf 1138821)) (node (lf 401447) (lf 1008916274136809496) (lf 401447) (lf 401447)) (node (lf 59928820162635) (lf 125351439925306) (lf 59928820162635) (lf 59928820162635)) (node (lf 58830516477995) (lf 1130496976098770982) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 7527046280383705464964) (lf 1026906483658555403) (lf 855785095276511268) (lf 7527046280383705464964)) (node (lf 91882494649641645491191824) (lf 8265042150715703230492) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 1008921229322158224) (lf 1008916274808094792) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 991349) (lf 693629111150739464) (lf 991349) (lf 991349))) (node (node (lf 12282224791) (lf 7516667915) (lf 12282224791) (lf 12282224791)) (node (lf 4362592311) (lf 9150485875051465343020) (lf 4362592311) (lf 4362592311)) (node (lf 1794139) (lf 1035947768177016922) (lf 1794139) (lf 1794139)) (node (lf 3227913) (lf 8191237149027105013768) (lf 3227913) (lf 3227913))) (node (node (lf 12819095703) (lf 1117015862219309152) (lf 12819095703) (lf 12819095703)) (node (lf 125907840344261) (lf 8043735279319965663286) (lf 125907840344261) (lf 125907840344261)) (node (lf 123709890896033) (lf 1130525561656688652) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211583) (lf 8781559983183671934988) (lf 3211583) (lf 3211583)))) (node (node (node (lf 1409392645) (lf 3441021) (lf 828753601236353050) (lf 1409392645)) (node (lf 11476942986) (lf 1026943867054456856) (lf 11476942986) (lf 11476942986)) (node (lf 114912724033677) (lf 900825486107148352) (lf 114912724033677) (lf 114912724033677)) (node (lf 7315497005) (lf 1130534359763107882) (lf 7315497005) (lf 7315497005))) (node (node (lf 1695903) (lf 918828891312324652) (lf 999900283486847014) (lf 1695903)) (node (lf 12416606373) (lf 954848890023739420) (lf 12416606373) (lf 12416606373)) (node (lf 102762974726248130400632900) (lf 8486457149184428113996) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 141303956299961) (lf 5903651732698609958920) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 50031738707987) (lf 954873077803057159) (lf 50031738707987) (lf 50031738707987)) (node (lf 1441187619047702560) (lf 981879284283686956) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 9224362949183415074970) (lf 9150621013826612281444) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3195157) (lf 936825693675880460) (lf 3195157) (lf 3195157))) (node (node (lf 106113677893777) (lf 136348770959466) (lf 106113677893777) (lf 106113677893777)) (node (lf 1695945) (lf 9150593966940080570422) (lf 1695945) (lf 1695945)) (node (lf 15504007363) (lf 1130493676490096662) (lf 15504007363) (lf 15504007363)) (node (lf 3342661) (lf 882790193923571732) (lf 3342661) (lf 3342661)))) (node (node (node (lf 40133852274697) (lf 100059182202891) (lf 6125057710773940551712) (lf 40133852274697)) (node (lf 130304007577771) (lf 7527046286976412385308) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449731147) (lf 981890278997311552) (lf 7449731147) (lf 7449731147)) (node (lf 1958118) (lf 138003608961118) (lf 1958118) (lf 1958118))) (node (node (lf 14026940557) (lf 100064886734902) (lf 7969903260431649685546) (lf 14026940557)) (node (lf 105015642841239) (lf 1035913683719208988) (lf 105015642841239) (lf 105015642841239)) (node (lf 1777815) (lf 1035940071998275660) (lf 1777815) (lf 1777815)) (node (lf 1941725) (lf 828752500516749320) (lf 1941725) (lf 1941725))) (node (node (lf 15944730714125) (lf 112157300195339) (lf 15944730714125) (lf 15944730714125)) (node (lf 1153027619828400288) (lf 864791188308705334) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 14832853149) (lf 1130480481410842632) (lf 14832853149) (lf 14832853149)) (node (lf 3391773) (lf 8191048000041778364428) (lf 3391773) (lf 3391773))) (node (node (lf 12013838499) (lf 864785690750451736) (lf 12013838499) (lf 12013838499)) (node (lf 5973286921) (lf 105560632983610) (lf 5973286921) (lf 5973286921)) (node (lf 16040911075) (lf 1130500273828397082) (lf 16040911075) (lf 16040911075)) (node (lf 3178841) (lf 792726996127137812) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1400971) (lf 136348770959384) (lf 7969849211738563002400) (lf 1400971)) (node (lf 4228243499) (lf 981870486714007580) (lf 4228243499) (lf 4228243499)) (node (lf 62127843418185) (lf 8265060189303468556360) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 1130525566220091472) (lf 974899) (lf 974899))) (node (node (lf 14161240211) (lf 1116992771199516683) (lf 7674728344649111994430) (lf 14161240211)) (node (lf 34638576050203) (lf 1008900880973905964) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769369) (lf 1026937270790029396) (lf 66526963769369) (lf 66526963769369)) (node (lf 3195139) (lf 828759097586614280) (lf 3195139) (lf 3195139))) (node (node (lf 2214846487) (lf 1008926169741606923) (lf 2214846487) (lf 2214846487)) (node (lf 46734412128323) (lf 8412580088802280210486) (lf 46734412128323) (lf 46734412128323)) (node (lf 1008928926708908190) (lf 1130534357481406472) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3309867) (lf 7010528436916257636364) (lf 3309867) (lf 3309867))) (node (node (lf 1026915284114751620) (lf 112155286781976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 58829979623499) (lf 981901273039798330) (lf 58829979623499) (lf 58829979623499)) (node (lf 7584129097) (lf 1130507970812559392) (lf 7584129097) (lf 7584129097)) (node (lf 3408225) (lf 7010456384819777716246) (lf 3408225) (lf 3408225)))))) (node (node (node (node (node (lf 286725) (lf 3424613) (lf 7010483406417541988374) (lf 286725)) (node (lf 6912663591) (lf 7516667928) (lf 6912663591) (lf 6912663591)) (node (lf 99740291233317385855918090) (lf 116555749425210) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 8121098313) (lf 1130525562998865952) (lf 8121098313) (lf 8121098313))) (node (node (lf 24740957888517) (lf 85765799510027) (lf 6494001601647080685604) (lf 24740957888517)) (node (lf 1450033) (lf 7379562406379015110684) (lf 1450033) (lf 1450033)) (node (lf 101553901350691461298487312) (lf 8265096218100487585864) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2056439) (lf 630578715964833800) (lf 2056439) (lf 2056439))) (node (node (lf 10182981044251920580612) (lf 112155286781963) (lf 8781623061066245931070) (lf 10182981044251920580612)) (node (lf 11584825526706189451290) (lf 7822284272944942678060) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 15101272277) (lf 116555749605460) (lf 15101272277) (lf 15101272277)) (node (lf 3285391) (lf 8781442887394336833544) (lf 3285391) (lf 3285391))) (node (node (lf 6375596059) (lf 119853881704459) (lf 6375596059) (lf 6375596059)) (node (lf 97926090784102505085681668) (lf 7822320307239519846454) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 53332689952801) (lf 1130491476795719692) (lf 53332689952801) (lf 53332689952801)) (node (lf 3522861) (lf 8781415867995595816972) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1335435) (lf 3375481) (lf 7674728322658879438870) (lf 1335435)) (node (lf 401417) (lf 1008918473160097816) (lf 401417) (lf 401417)) (node (lf 100344237589254090412032012) (lf 1117019159478976570) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13355938164155175485482) (lf 1130517866820010022) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 647179) (lf 85771235967004) (lf 7010528451209908797478) (lf 647179)) (node (lf 105564995944592) (lf 9150485866255372320796) (lf 105564995944592) (lf 105564995944592)) (node (lf 14698586323) (lf 1026930673720262728) (lf 14698586323) (lf 14698586323)) (node (lf 974951) (lf 855758700151996424) (lf 974951) (lf 974951))) (node (node (lf 18143619768329) (lf 900825487919087680) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228341791) (lf 918828889500385324) (lf 4228341791) (lf 4228341791)) (node (lf 12765570287955625000986) (lf 1117012562409291866) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 3244301) (lf 675616911396077580) (lf 3244301) (lf 3244301))) (node (node (lf 35736342732825) (lf 125353654616164) (lf 35736342732825) (lf 35736342732825)) (node (lf 117111747289221) (lf 9150539923744552026166) (lf 117111747289221) (lf 117111747289221)) (node (lf 8302034753247350751392) (lf 137999715434516) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3375425) (lf 738672804676943892) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9463472261) (lf 3383707) (lf 7453250302382673575962) (lf 9463472261)) (node (lf 59926672416811) (lf 1035953265466703896) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707854109071898132676) (lf 918839884616663104) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 1130511270421233712) (lf 1957999) (lf 1957999))) (node (node (lf 3288473613) (lf 1008900880973791243) (lf 828759099868315690) (lf 3288473613)) (node (lf 1499191) (lf 8486484144393913319452) (lf 1499191) (lf 1499191)) (node (lf 120960776315090) (lf 981896876469731404) (lf 120960776315090) (lf 120960776315090)) (node (lf 136905708208312) (lf 7674539163777948139528) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 120407194837147) (lf 1035937874786959432) (lf 120407194837147) (lf 120407194837147)) (node (lf 106115691389089) (lf 9150593961442522431532) (lf 106115691389089) (lf 106115691389089)) (node (lf 6241869901) (lf 1117019159479009382) (lf 6241869901) (lf 6241869901)) (node (lf 3211543) (lf 6272568601973985820684) (lf 3211543) (lf 3211543))) (node (node (lf 1008911880453079196) (lf 900805692213133336) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126457663258818) (lf 100063075188790) (lf 126457663258818) (lf 126457663258818)) (node (lf 107598678076771388835266596) (lf 1130507970141470742) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3440973) (lf 101165807435796) (lf 3440973) (lf 3440973)))) (node (node (node (lf 109960827576452) (lf 109960491499544) (lf 7969741125347505913888) (lf 109960827576452)) (node (lf 130303739076749) (lf 7084369465202851627036) (lf 130303739076749) (lf 130303739076749)) (node (lf 16040730831) (lf 1008911876761583680) (lf 16040730831) (lf 16040730831)) (node (lf 7584211025) (lf 1130517868430622782) (lf 7584211025) (lf 7584211025))) (node (node (lf 14027071633) (lf 954863185889493046) (lf 7674701315354766327856) (lf 14027071633)) (node (lf 9076653869361651925142) (lf 7084369473998944649260) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 2023575) (lf 8265123246295321624660) (lf 2023575) (lf 2023575)) (node (lf 7449862207) (lf 6494001586253917896712) (lf 7449862207) (lf 7449862207))) (node (node (lf 88521223397517) (lf 1117004867103031372) (lf 88521223397517) (lf 88521223397517)) (node (lf 1614019) (lf 1008906378532044854) (lf 1614019) (lf 1614019)) (node (lf 14832803997) (lf 1130493675550572552) (lf 14832803997) (lf 14832803997)) (node (lf 3178785) (lf 7010483400919983849484) (lf 3178785) (lf 3178785))) (node (node (lf 12013887651) (lf 1116987273641295896) (lf 12013887651) (lf 12013887651)) (node (lf 14027399305) (lf 1035937872303685690) (lf 14027399305) (lf 14027399305)) (node (lf 7584145509) (lf 1130517866014703642) (lf 7584145509) (lf 7584145509)) (node (lf 3391835) (lf 114361557975060) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 155659) (lf 3391851) (lf 828753600967917590) (lf 155659)) (node (lf 15436406946) (lf 1026926274868150296) (lf 15436406946) (lf 15436406946)) (node (lf 8043708269824413548682) (lf 119854284357690) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 61030211084363) (lf 1130500274499485732) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 81000834017446539126980612) (lf 900805696709787676) (lf 6494019616045590200356) (lf 81000834017446539126980612)) (node (lf 4362477613) (lf 8412580074508629049372) (lf 4362477613) (lf 4362477613)) (node (lf 123709085556937) (lf 9150539933640156676168) (lf 123709085556937) (lf 123709085556937)) (node (lf 2056419) (lf 6124949611188743929864) (lf 2056419) (lf 2056419))) (node (node (lf 30238650343447) (lf 125353654517818) (lf 7969930296323065118788) (lf 30238650343447)) (node (lf 4362575917) (lf 864785693569187884) (lf 4362575917) (lf 4362575917)) (node (lf 16711950553) (lf 8486511200076538052698) (lf 16711950553) (lf 16711950553)) (node (lf 3449251) (lf 972878683709308936) (lf 3449251) (lf 3449251))) (node (node (lf 10805829787) (lf 1117012563684425818) (lf 10805829787) (lf 10805829787)) (node (lf 112713432342723) (lf 900819988549009462) (lf 112713432342723) (lf 112713432342723)) (node (lf 12986944728738600452128) (lf 792710508083281932) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3522871) (lf 855785093665898508) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1597603) (lf 3506553) (lf 6272613645666841002010) (lf 1597603)) (node (lf 58827831894059) (lf 1026937269984591896) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510062301387) (lf 7527172407557188288576) (lf 121510062301387) (lf 121510062301387)) (node (lf 7315742797) (lf 1130500274902138922) (lf 7315742797) (lf 7315742797))) (node (node (lf 647215) (lf 1116978478823964700) (lf 7969786164642314584102) (lf 647215)) (node (lf 3959840803) (lf 918820093004709916) (lf 3959840803) (lf 3959840803)) (node (lf 1728707) (lf 9150620998433449492552) (lf 1728707) (lf 1728707)) (node (lf 2040055) (lf 6124994647185017716744) (lf 2040055) (lf 2040055))) (node (node (lf 48930482233365) (lf 1008911876090232843) (lf 48930482233365) (lf 48930482233365)) (node (lf 12886466718) (lf 8412670155297269645356) (lf 12886466718) (lf 12886466718)) (node (lf 122610245066955) (lf 1035951066711900256) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162383) (lf 747674506507747340) (lf 3162383) (lf 3162383))) (node (node (lf 53330676293657) (lf 126451354222603) (lf 53330676293657) (lf 53330676293657)) (node (lf 7822338331541218279556) (lf 981884781439172662) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9445746396616225063072) (lf 16845832212) (lf 9445746396616225063072) (lf 9445746396616225063072)) (node (lf 3506497) (lf 855766396733407252) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3506559) (lf 909828290133966874) (lf 13221601413)) (node (lf 90671650296583557193433100) (lf 126451354222616) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 8707854107422429315212) (lf 8412670166292385923136) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929839) (lf 1130522265537675312) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957257) (lf 94567328989228) (lf 909828291207708714) (lf 5435957257)) (node (lf 11437512784544503578646) (lf 8412724189696705167388) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14967054547) (lf 1008918473831350348) (lf 14967054547) (lf 14967054547)) (node (lf 761917) (lf 6493974564656153624584) (lf 761917) (lf 761917))) (node (node (lf 981871590655615114) (lf 1117002668079775816) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 106115288670369) (lf 9150611975841031946284) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321693) (lf 137998105485324) (lf 6510321693) (lf 6510321693)) (node (lf 3326231) (lf 6125012663782550487052) (lf 3326231) (lf 3326231))) (node (node (lf 1335331) (lf 1026906483658555416) (lf 1335331) (lf 1335331)) (node (lf 44535120437257) (lf 918839882200645690) (lf 44535120437257) (lf 44535120437257)) (node (lf 129757741859012) (lf 1130525562327777302) (lf 129757741859012) (lf 129757741859012)) (node (lf 3211601) (lf 765702099425329172) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1138699) (lf 123151744958471) (lf 7969786161343779700768) (lf 1138699)) (node (lf 1062944631225090188) (lf 8043600157037493141532) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1827023) (lf 9150611986836148224064) (lf 1827023) (lf 1827023)) (node (lf 13577312605488510795824) (lf 1130534361105285182) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 1812111379) (lf 1008906381418037302) (lf 8781623053369664536624) (lf 1812111379)) (node (lf 16711622839) (lf 8264961094718503436332) (lf 16711622839) (lf 16711622839)) (node (lf 66526963769429) (lf 9150566961834990714964) (lf 66526963769429) (lf 66526963769429)) (node (lf 210014103650366) (lf 8191102041038283653128) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 87971467575436) (lf 1035944469373550603) (lf 87971467575436) (lf 87971467575436)) (node (lf 1663171) (lf 100063074795574) (lf 1663171) (lf 1663171)) (node (lf 6376087631) (lf 138001058430984) (lf 6376087631) (lf 6376087631)) (node (lf 3227943) (lf 7969732107153134878732) (lf 3227943) (lf 3227943))) (node (node (lf 11611185315) (lf 918834384642424856) (lf 11611185315) (lf 11611185315)) (node (lf 119310502109321) (lf 954875276826345530) (lf 119310502109321) (lf 119310502109321)) (node (lf 8121098343) (lf 1130493677161185312) (lf 8121098343) (lf 8121098343)) (node (lf 3539291) (lf 909834881834975252) (lf 3539291) (lf 3539291))))) (node (node (node (node (lf 548883) (lf 3285391) (lf 7010555464011580047382) (lf 548883)) (node (lf 2617548809) (lf 1116998268757737496) (lf 2617548809) (lf 2617548809)) (node (lf 1679437) (lf 123152416636986) (lf 1679437) (lf 1679437)) (node (lf 59930564976683) (lf 1130517866685792292) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 112711552966797) (lf 981870490002604060) (lf 7010555471708161441828) (lf 112711552966797)) (node (lf 4362477585) (lf 9150449837458353291292) (lf 4362477585) (lf 4362477585)) (node (lf 8265082710607389065360) (lf 981894677446475848) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1859763) (lf 7453115184498247565320) (lf 1859763) (lf 1859763))) (node (node (lf 10256632915856673923078) (lf 7114014731) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 35738356244535) (lf 8486403088396713525292) (lf 35738356244535) (lf 35738356244535)) (node (lf 136903762026697) (lf 8486529214475047567450) (lf 136903762026697) (lf 136903762026697)) (node (lf 3383707) (lf 7453367386077380771848) (lf 3383707) (lf 3383707))) (node (node (lf 10671579287) (lf 123152819290123) (lf 10671579287) (lf 10671579287)) (node (lf 125907840311491) (lf 8265060179407863906358) (lf 125907840311491) (lf 125907840311491)) (node (lf 141302345490641) (lf 1130514566540247052) (lf 141302345490641) (lf 141302345490641)) (node (lf 3473723) (lf 7969876222341210996748) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1409359877) (lf 3375485) (lf 7969714100451206758426) (lf 1409359877)) (node (lf 90068884532267569981440010) (lf 1008926169741606936) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 121509793849485) (lf 8412616123096857378880) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584194605) (lf 1130517867088445482) (lf 7584194605) (lf 7584194605))) (node (node (lf 1695889) (lf 94561892663307) (lf 909828290939273254) (lf 1695889)) (node (lf 1466515) (lf 8265096193911231774748) (lf 1466515) (lf 1466515)) (node (lf 1744981) (lf 8043735291414593568844) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 7674521149379438624776) (lf 2023607) (lf 2023607))) (node (node (lf 32437539397651) (lf 105560632983563) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356260913) (lf 8265123224305089069100) (lf 35738356260913) (lf 35738356260913)) (node (lf 9224371956933029675210) (lf 1117015860944126048) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3293455) (lf 855760899175251980) (lf 3293455) (lf 3293455))) (node (node (lf 87046201075363972919787536) (lf 7517061131) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8412670172896167501956) (lf 8486511180285328752694) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15504023779) (lf 138004682096660) (lf 15504023779) (lf 15504023779)) (node (lf 3195205) (lf 765696601867108372) (lf 3195205) (lf 3195205)))) (node (node (node (lf 319495) (lf 85771235328024) (lf 7453340374375221149722) (lf 319495)) (node (lf 90673421238059478307602444) (lf 774704901707366428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 6376005711) (lf 8265123235300205346880) (lf 6376005711) (lf 6376005711)) (node (lf 61030076833871) (lf 138002266783818) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 7453340383171314171946) (lf 9731940489)) (node (lf 105015777091735) (lf 9150593952646429409308) (lf 105015777091735) (lf 105015777091735)) (node (lf 16577716441) (lf 1026932872743518284) (lf 16577716441) (lf 16577716441)) (node (lf 2056413) (lf 6125057697579801018376) (lf 2056413) (lf 2056413))) (node (node (lf 18143888236565) (lf 1008918476045942860) (lf 18143888236565) (lf 18143888236565)) (node (lf 1153027620231119024) (lf 94565517049900) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15101305051) (lf 138000521404464) (lf 15101305051) (lf 15101305051)) (node (lf 3277083) (lf 7231817308207136849932) (lf 3277083) (lf 3277083))) (node (node (lf 6644129827) (lf 1116978477548142616) (lf 6644129827) (lf 6644129827)) (node (lf 5973352521) (lf 1026926274868150330) (lf 5973352521) (lf 5973352521)) (node (lf 129757741613220) (lf 1130494776270176282) (lf 129757741613220) (lf 129757741613220)) (node (lf 3391829) (lf 792724797103849492) (lf 3391829) (lf 3391829)))) (node (node (node (lf 614411) (lf 9329000472) (lf 7231979448788838760480) (lf 614411)) (node (lf 4228259887) (lf 9150404801462079504412) (lf 4228259887) (lf 4228259887)) (node (lf 44535523156041) (lf 105560633327680) (lf 44535523156041) (lf 44535523156041)) (node (lf 958515) (lf 1130522267282505802) (lf 958515) (lf 958515))) (node (node (lf 10403111059) (lf 100064887128118) (lf 1071961177267748926) (lf 10403111059)) (node (lf 34638710399003) (lf 918828887084318764) (lf 34638710399003) (lf 34638710399003)) (node (lf 66526426865689) (lf 1008922872280514644) (lf 66526426865689) (lf 66526426865689)) (node (lf 141303889002688) (lf 7010528434717234380808) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 120957017759884) (lf 116557561593940) (lf 120957017759884) (lf 120957017759884)) (node (lf 15235375299) (lf 7822284278442500816950) (lf 15235375299) (lf 15235375299)) (node (lf 15101321375) (lf 1130517864806744072) (lf 15101321375) (lf 15101321375)) (node (lf 3195179) (lf 7453232280287582666764) (lf 3195179) (lf 3195179))) (node (node (lf 15369347237) (lf 100062672109592) (lf 15369347237) (lf 15369347237)) (node (lf 50033081294923) (lf 112157300195386) (lf 50033081294923) (lf 50033081294923)) (node (lf 991335) (lf 1130500274231050272) (lf 991335) (lf 991335)) (node (lf 3318163) (lf 5903651740395191353366) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 972878684648833046) (lf 1204357)) (node (lf 319497) (lf 1035937872303685656) (lf 319497) (lf 319497)) (node (lf 44535388921869) (lf 125351842578490) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164705535475786) (lf 1130500274633703462) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 7527046286980976582794) (lf 1026906486276390940) (lf 7969849213937586257956) (lf 7527046286980976582794)) (node (lf 106114751766673) (lf 8412616103305648078876) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008921229187940496) (lf 1008916275210747976) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 958565) (lf 720650709317615624) (lf 958565) (lf 958565))) (node (node (lf 100066162565266) (lf 9329049658) (lf 100066162565266) (lf 100066162565266)) (node (lf 34638576148527) (lf 7822338316140471222316) (lf 34638576148527) (lf 34638576148527)) (node (lf 51133398212635) (lf 1035947768579670106) (lf 51133398212635) (lf 51133398212635)) (node (lf 3260681) (lf 8781532959386884407304) (lf 3260681) (lf 3260681))) (node (node (lf 14966579351) (lf 1035953265466703883) (lf 14966579351) (lf 14966579351)) (node (lf 125908377215173) (lf 8265096208204882935862) (lf 125908377215173) (lf 125908377215173)) (node (lf 123709622460577) (lf 1130534357749841932) (lf 123709622460577) (lf 123709622460577)) (node (lf 3244351) (lf 7969930265536739541004) (lf 3244351) (lf 3244351)))) (node (node (node (lf 2483134469) (lf 3473789) (lf 7674593216869081333786) (lf 2483134469)) (node (lf 1417261) (lf 1035951066443415576) (lf 1417261) (lf 1417261)) (node (lf 121510062301325) (lf 9150485886046581620800) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906676941) (lf 101166881873968) (lf 15906676941) (lf 15906676941))) (node (node (lf 113260302041226) (lf 954857684640038923) (lf 1071957877524906022) (lf 113260302041226)) (node (lf 12349489316) (lf 954848890426392604) (lf 12349489316) (lf 12349489316)) (node (lf 102762974726248130400632852) (lf 954875278302806092) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303956054201) (lf 6272586614173472079880) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 85231410240267290920763402) (lf 981894679258415176) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11806208975238779502624) (lf 9150566939844758159404) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 9224371956382669815962) (lf 125351842627684) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3227925) (lf 972854491231715340) (lf 3227925) (lf 3227925))) (node (node (lf 123708011454621) (lf 136347495825419) (lf 123708011454621) (lf 123708011454621)) (node (lf 15503843529) (lf 9150611981338590085174) (lf 15503843529) (lf 15503843529)) (node (lf 15504007331) (lf 1130494776001740822) (lf 15504007331) (lf 15504007331)) (node (lf 3162443) (lf 972862187813158932) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4899151881) (lf 100064886702104) (lf 6493992592248802672672) (lf 4899151881)) (node (lf 95119232770189) (lf 7822194192156302082076) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 981890279399964736) (lf 7449862223) (lf 7449862223)) (node (lf 1958094) (lf 138004682702958) (lf 1958094) (lf 1958094))) (node (node (lf 10805715081) (lf 864791188308672523) (lf 7969930282029413957674) (lf 10805715081)) (node (lf 100617327796375) (lf 9150620974244193681436) (lf 100617327796375) (lf 100617327796375)) (node (lf 1827027) (lf 9150621000632472748108) (lf 1827027) (lf 1827027)) (node (lf 140754267504860) (lf 7010501413119470108680) (lf 140754267504860) (lf 140754267504860))) (node (node (lf 18143888187405) (lf 112159515033676) (lf 18143888187405) (lf 18143888187405)) (node (lf 1597507) (lf 900819985864540214) (lf 1597507) (lf 1597507)) (node (lf 15101305045) (lf 137997836255240) (lf 15101305045) (lf 15101305045)) (node (lf 3440925) (lf 8781343810401557757964) (lf 3440925) (lf 3440925))) (node (node (lf 15235063971) (lf 900814488306286616) (lf 15235063971) (lf 15235063971)) (node (lf 14027399365) (lf 1116998268757737530) (lf 14027399365) (lf 14027399365)) (node (lf 15504007335) (lf 138001058578458) (lf 15504007335) (lf 15504007335)) (node (lf 3211609) (lf 101166478606356) (lf 3211609) (lf 3211609)))) (node (node (node (lf 1663115) (lf 774704900767711243) (lf 8191210140623480274976) (lf 1663115)) (node (lf 7449468971) (lf 1008892084880883740) (lf 7449468971) (lf 7449468971)) (node (lf 62128917192781) (lf 8412634141893413404744) (lf 62128917192781) (lf 62128917192781)) (node (lf 811091) (lf 1130534362313244752) (lf 811091) (lf 811091))) (node (node (lf 945853788618670227) (lf 1116992772475125814) (lf 7969876249829001691198) (lf 945853788618670227)) (node (lf 32439015923739) (lf 94565114003500) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426767385) (lf 9150611997831264501844) (lf 66526426767385) (lf 66526426767385)) (node (lf 3219847) (lf 7010555456314998652936) (lf 3219847) (lf 3219847))) (node (node (lf 4228128799) (lf 1008926172627337306) (lf 4228128799) (lf 4228128799)) (node (lf 46734412161093) (lf 8486367065097252634678) (lf 46734412161093) (lf 46734412161093)) (node (lf 1843297) (lf 137998104690700) (lf 1843297) (lf 1843297)) (node (lf 3375405) (lf 7231889365801174908940) (lf 3375405) (lf 3375405))) (node (node (lf 1368103) (lf 119852807700504) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 1008922871206674490) (lf 58829979639883) (lf 58829979639883)) (node (lf 925797) (lf 1130511269347491872) (lf 925797) (lf 925797)) (node (lf 3440993) (lf 7674539171474529533974) (lf 3440993) (lf 3440993)))))) (node (node (node (node (node (lf 548869) (lf 3457381) (lf 7969714098252183502870) (lf 548869)) (node (lf 88859811120685952352403462) (lf 136347495383064) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99740291233317385788735498) (lf 1117009263874179130) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 991345) (lf 1130534359092019232) (lf 991345) (lf 991345))) (node (node (lf 42334217805837) (lf 85771235573788) (lf 828753601907441700) (lf 42334217805837)) (node (lf 3288719405) (lf 7822284264148849655836) (lf 3288719405) (lf 3288719405)) (node (lf 101553901350691461298454544) (lf 8412670170690432434248) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023651) (lf 5682227753418909384712) (lf 2023651) (lf 2023651))) (node (node (lf 10182981046450943836164) (lf 112159514787898) (lf 8781650082664010203198) (lf 10182981046450943836164)) (node (lf 4362575931) (lf 8265006130714777223212) (lf 4362575931) (lf 4362575931)) (node (lf 14564368585) (lf 1117009263874359380) (lf 14564368585) (lf 14564368585)) (node (lf 3293443) (lf 855785093397463048) (lf 3293443) (lf 3293443))) (node (node (lf 4228112407) (lf 119856096428122) (lf 4228112407) (lf 4228112407)) (node (lf 97926681079912863791333380) (lf 8265042165009354391606) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 53332287299617) (lf 1130493675819008012) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309873) (lf 7010555458514021908492) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597579) (lf 3408249) (lf 7674755344256643710998) (lf 1597579)) (node (lf 1400875) (lf 112157702848536) (lf 1400875) (lf 1400875)) (node (lf 100344827939109294114947084) (lf 7517061178) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941613) (lf 1130522264866586662) (lf 1941613) (lf 1941613))) (node (node (lf 385031) (lf 85769423388683) (lf 7453250308979743342630) (lf 385031)) (node (lf 12886352016) (lf 7822338307344378200092) (lf 12886352016) (lf 12886352016)) (node (lf 14295916739) (lf 9150611991234194735176) (lf 14295916739) (lf 14295916739)) (node (lf 974903) (lf 972852292208459784) (lf 974903) (lf 974903))) (node (node (lf 48930482233367) (lf 918839882200645643) (lf 48930482233367) (lf 48930482233367)) (node (lf 96111964126363120197550110) (lf 9150503889449974857772) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 12765570287955624935450) (lf 1026943867457142880) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 3260685) (lf 693631310173995020) (lf 3260685) (lf 3260685))) (node (node (lf 53328528777241) (lf 1117018059967332363) (lf 53328528777241) (lf 53328528777241)) (node (lf 125907840311429) (lf 8265123229802647207990) (lf 125907840311429) (lf 125907840311429)) (node (lf 9445746397716005191840) (lf 137999849668628) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3408193) (lf 747680004065902612) (lf 3408193) (lf 3408193)))) (node (node (node (lf 11074084997) (lf 3408255) (lf 7674611231267590848538) (lf 11074084997)) (node (lf 24741897609229) (lf 125351842578456) (lf 24741897609229) (lf 24741897609229)) (node (lf 8117504253868195217548) (lf 9150503900445091135552) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129856929895) (lf 1130514568956166192) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 5435957261) (lf 1008900883859898412) (lf 7010555475006696325162) (lf 5435957261)) (node (lf 34638307581975) (lf 981870487788011548) (lf 34638307581975) (lf 34638307581975)) (node (lf 118761551708356) (lf 9150566957436944203852) (lf 118761551708356) (lf 118761551708356)) (node (lf 2056411) (lf 6051252706886319079432) (lf 2056411) (lf 2056411))) (node (node (lf 120407060603027) (lf 109958276907019) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197744825) (lf 8486529189186280128556) (lf 141300197744825) (lf 141300197744825)) (node (lf 6241869853) (lf 1117019159479058534) (lf 6241869853) (lf 6241869853)) (node (lf 3227927) (lf 7231799293808627335180) (lf 3227927) (lf 3227927))) (node (node (lf 8265006124671624773776) (lf 954848888546885656) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646665) (lf 1116992771199942710) (lf 1646665) (lf 1646665)) (node (lf 130307497681061) (lf 1130514567211335702) (lf 130307497681061) (lf 130307497681061)) (node (lf 3457357) (lf 855771894291628052) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13422895236) (lf 112159514787864) (lf 8191120068630932701216) (lf 13422895236)) (node (lf 792728653582860428) (lf 7379517370382741323804) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1695947) (lf 1008911877164236864) (lf 1695947) (lf 1695947)) (node (lf 7584210993) (lf 1130522266477199422) (lf 7584210993) (lf 7584210993))) (node (node (lf 14027202705) (lf 981884780365135883) (lf 7969849220534656024624) (lf 14027202705)) (node (lf 9076626847213796245654) (lf 7379517379178834346028) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1108007568621060246) (lf 8412697198885266473044) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 210014640652382) (lf 828753600028393480) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 121506840682651) (lf 981901276328181844) (lf 121506840682651) (lf 121506840682651)) (node (lf 13624713411) (lf 1026920777309962294) (lf 13624713411) (lf 13624713411)) (node (lf 14832738461) (lf 1130494775062216712) (lf 14832738461) (lf 14832738461)) (node (lf 3211553) (lf 7231844329804901122060) (lf 3211553) (lf 3211553))) (node (node (lf 15235113123) (lf 100059450884120) (lf 15235113123) (lf 15235113123)) (node (lf 14564270217) (lf 109958276907066) (lf 14564270217) (lf 14564270217)) (node (lf 8121016421) (lf 1130522264061280282) (lf 8121016421) (lf 8121016421)) (node (lf 3440987) (lf 882809985133166612) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 286731) (lf 3457387) (lf 7010510428015306260502) (lf 286731)) (node (lf 126456052375714) (lf 1035933474257109016) (lf 126456052375714) (lf 126456052375714)) (node (lf 927853687049044106) (lf 1117012562409111610) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 61030211084331) (lf 138001058660388) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 95118293082253) (lf 918820095219302428) (lf 7010528450110397169700) (lf 95118293082253)) (node (lf 3288702993) (lf 8486367050803601473564) (lf 3288702993) (lf 3288702993)) (node (lf 123709085556881) (lf 8412697192288196706376) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056403) (lf 6272523563778688778248) (lf 2056403) (lf 2056403))) (node (node (lf 84022336846697872777953286) (lf 126450682773515) (lf 8191291225207982391364) (lf 84022336846697872777953286)) (node (lf 4362575901) (lf 864785693971841068) (lf 4362575901) (lf 4362575901)) (node (lf 16711885001) (lf 1008926170412744794) (lf 16711885001) (lf 16711885001)) (node (lf 3482023) (lf 7231979435594699227144) (lf 3482023) (lf 3482023))) (node (node (lf 10805829783) (lf 1035951066443415563) (lf 10805829783) (lf 10805829783)) (node (lf 117111478853827) (lf 9150485880549023481910) (lf 117111478853827) (lf 117111478853827)) (node (lf 12986944727638820388896) (lf 1130500272888872972) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3359035) (lf 909828289194442764) (lf 3359035) (lf 3359035)))) (node (node (node (lf 873787397950750852) (lf 3539321) (lf 828750302701420570) (lf 873787397950750852)) (node (lf 90067113590792198824411146) (lf 1035944469373550616) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130306155323595) (lf 7822320312737077985344) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315742765) (lf 138001058709546) (lf 7315742765) (lf 7315742765))) (node (node (lf 81605370723245044590002182) (lf 819749693805658123) (lf 8191147093527231856678) (lf 81605370723245044590002182)) (node (lf 3959840787) (lf 918820093407363100) (lf 3959840787) (lf 3959840787)) (node (lf 1728659) (lf 109958679838792) (lf 1728659) (lf 1728659)) (node (lf 16712130743) (lf 6493929528659879837704) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945329673) (lf 1026926274868150283) (lf 48929945329673) (lf 48929945329673)) (node (lf 105565935550622) (lf 954857686116761644) (lf 105565935550622) (lf 105565935550622)) (node (lf 122610245066907) (lf 1035951067114553440) (lf 122610245066907) (lf 122610245066907)) (node (lf 3211535) (lf 765688905285664780) (lf 3211535) (lf 3211535))) (node (node (lf 87045020344130017658339344) (lf 126453166243942) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 8412634141899923931268) (lf 981884781841825846) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1859683) (lf 138001460477972) (lf 1859683) (lf 1859683)) (node (lf 3522881) (lf 972859988789870612) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13221798021) (lf 3539327) (lf 936849887898239002) (lf 13221798021)) (node (lf 90673421238059478307651620) (lf 1117019159478976536) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898083468) (lf 954868681233039424) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584211047) (lf 1130525564072607792) (lf 7584211047) (lf 7584211047))) (node (node (lf 3288604689) (lf 94565516541963) (lf 936849888971980842) (lf 3288604689)) (node (lf 11437512784544503480342) (lf 8486511165991677591580) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1777875) (lf 1008918474234003532) (lf 1777875) (lf 1777875)) (node (lf 1711431637323710524) (lf 828750301493461000) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 981870491076804746) (lf 981896874993221643) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 141300197695665) (lf 1035922479409578028) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820749) (lf 137998776573974) (lf 6241820749) (lf 6241820749)) (node (lf 3162395) (lf 6272586616372495335436) (lf 3162395) (lf 3162395))) (node (node (lf 2885984291) (lf 1035913683047514136) (lf 2885984291) (lf 2885984291)) (node (lf 5973286981) (lf 954868679756480570) (lf 5973286981) (lf 5973286981)) (node (lf 129757741858980) (lf 1130534358420930582) (lf 129757741858980) (lf 129757741858980)) (node (lf 3244369) (lf 792723697592205332) (lf 3244369) (lf 3244369)))) (node (node (node (lf 106507) (lf 123151744958475) (lf 855785095008075808) (lf 106507)) (node (lf 1062946280693858444) (lf 8264961085922410414108) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1958095) (lf 1035933474525855808) (lf 1958095) (lf 1958095)) (node (lf 974965) (lf 1130514570298343492) (lf 974965) (lf 974965))) (node (node (lf 1812127763) (lf 1026920779927552054) (lf 909831590682116158) (lf 1812127763)) (node (lf 136902151184567) (lf 819749697698054188) (lf 136902151184567) (lf 136902151184567)) (node (lf 53332287332377) (lf 8412724220483030745172) (lf 53332287332377) (lf 53332287332377)) (node (lf 17249018081) (lf 8781397851398063046664) (lf 17249018081) (lf 17249018081))) (node (node (lf 120957017759898) (lf 116555346771979) (lf 120957017759898) (lf 120957017759898)) (node (lf 1728707) (lf 1116992771199549494) (lf 1728707) (lf 1728707)) (node (lf 12913153249393756454942) (lf 855758703843328008) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3260711) (lf 6272640659568023879692) (lf 3260711) (lf 3260711))) (node (node (lf 125905692565667) (lf 954863182198259736) (lf 125905692565667) (lf 125905692565667)) (node (lf 119311039013001) (lf 981896874993221690) (lf 119311039013001) (lf 119311039013001)) (node (lf 7584145481) (lf 1130494776672829472) (lf 7584145481) (lf 7584145481)) (node (lf 3162463) (lf 936856480001851412) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 548899) (lf 3375473) (lf 855785094336987158) (lf 548899)) (node (lf 319525) (lf 918844280247222296) (lf 319525) (lf 319525)) (node (lf 44535388921925) (lf 123152819290170) (lf 44535388921925) (lf 44535388921925)) (node (lf 61030076801099) (lf 1130525563267301412) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 6346382602072256233604) (lf 1008892084880637963) (lf 7969786163542802956324) (lf 6346382602072256233604)) (node (lf 7583834161) (lf 7527172387765978988572) (lf 7583834161) (lf 7583834161)) (node (lf 941365585509941392) (lf 8412724213885960978504) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 1728691) (lf 7674476113383164837896) (lf 1728691) (lf 1728691))) (node (node (lf 10256632915856606773254) (lf 9329000506) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 4362592315) (lf 900814490588217388) (lf 4362592315) (lf 4362592315)) (node (lf 136904298930377) (lf 1026940569324912730) (lf 136904298930377) (lf 136904298930377)) (node (lf 3178761) (lf 7674728314962298044424) (lf 3178761) (lf 3178761))) (node (node (lf 12819095707) (lf 123154631360608) (lf 12819095707) (lf 12819095707)) (node (lf 125908377182403) (lf 8486421108292781178934) (lf 125908377182403) (lf 125908377182403)) (node (lf 123710025113761) (lf 1130517865075179532) (lf 123710025113761) (lf 123710025113761)) (node (lf 3506491) (lf 7969903243938975268876) (lf 3506491) (lf 3506491)))) (node (node (node (lf 2483101701) (lf 3391869) (lf 8191075029336124031002) (lf 2483101701)) (node (lf 11544125578) (lf 1026940568519524376) (lf 11544125578) (lf 11544125578)) (node (lf 130305886871693) (lf 8486403099391829803072) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315693645) (lf 1130522265135022122) (lf 7315693645) (lf 7315693645))) (node (node (lf 1302667) (lf 864785690750451723) (lf 936849888703545382) (lf 1302667)) (node (lf 12282388643) (lf 8412670146501176623132) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 8265096220299510841420) (lf 46734814781461) (lf 46734814781461)) (node (lf 2039929) (lf 7969669054559328321544) (lf 2039929) (lf 2039929))) (node (node (lf 50029725442067) (lf 1116998268757737483) (lf 50029725442067) (lf 50029725442067)) (node (lf 35738356162593) (lf 8486484153190006341676) (lf 35738356162593) (lf 35738356162593)) (node (lf 9224371956933029675162) (lf 1117015860944175200) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326223) (lf 882782497342128140) (lf 3326223) (lf 3326223))) (node (node (lf 106113677910173) (lf 9329049706) (lf 106113677910173) (lf 106113677910173)) (node (lf 1646787) (lf 1008906379203444790) (lf 1646787) (lf 1646787)) (node (lf 15369789635) (lf 1130488178931875862) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 101165404733460) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1122313) (lf 94560952975371) (lf 7674701303260138422298) (lf 1122313)) (node (lf 97318390292645) (lf 7084324429206577840156) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449747535) (lf 8412697187890150195264) (lf 7449747535) (lf 7449747535)) (node (lf 7449960527) (lf 114361558278224) (lf 7449960527) (lf 7449960527))) (node (node (lf 10805715085) (lf 100059450884103) (lf 8191210146121038413866) (lf 10805715085)) (node (lf 135802505339063) (lf 8486529180390187106332) (lf 135802505339063) (lf 135802505339063)) (node (lf 14967054487) (lf 9150611993433217990732) (lf 14967054487) (lf 14967054487)) (node (lf 2105581) (lf 6272631650169745866760) (lf 2105581) (lf 2105581))) (node (node (lf 18143888236557) (lf 1026932874555457612) (lf 18143888236557) (lf 18143888236557)) (node (lf 1153027620231119008) (lf 1116987273641803820) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 14832853205) (lf 138001460928574) (lf 14832853205) (lf 14832853205)) (node (lf 3293467) (lf 7453178237092054122508) (lf 3293467) (lf 3293467))) (node (node (lf 11208532131) (lf 819749693805658136) (lf 11208532131) (lf 11208532131)) (node (lf 48933703852041) (lf 1035933474257109050) (lf 48933703852041) (lf 48933703852041)) (node (lf 1892455) (lf 765696606900404250) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 101166210138132) (lf 3424597) (lf 3424597)))) (node (node (node (lf 1155211) (lf 7516389387) (lf 7453340377673756033056) (lf 1155211)) (node (lf 7449485359) (lf 864776894657544220) (lf 7449485359) (lf 7449485359)) (node (lf 53331750412365) (lf 1116998268758081600) (lf 53331750412365) (lf 53331750412365)) (node (lf 974947) (lf 1130525565817438282) (lf 974947) (lf 974947))) (node (node (lf 12013723795) (lf 100063074762763) (lf 936856486981271620) (lf 12013723795)) (node (lf 33539064422427) (lf 954857684640153644) (lf 33539064422427) (lf 33539064422427)) (node (lf 66526963769417) (lf 9150593983432754987092) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162371) (lf 7231889363602151653384) (lf 3162371) (lf 3162371))) (node (node (lf 1302559) (lf 1117009263874179083) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 8043645207327418089526) (lf 1613893) (lf 1613893)) (node (lf 14967070927) (lf 1130522262853320712) (lf 14967070927) (lf 14967070927)) (node (lf 3244331) (lf 6494019602851450667020) (lf 3244331) (lf 3244331))) (node (node (lf 125905692565637) (lf 100063074762776) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829174317131) (lf 112157702848570) (lf 58829174317131) (lf 58829174317131)) (node (lf 843849) (lf 138001058627616) (lf 843849) (lf 843849)) (node (lf 3342687) (lf 6272586621870053474326) (lf 3342687) (lf 3342687))))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 7231979443291280621590) (lf 1335429)) (node (lf 3288637449) (lf 109958276907032) (lf 3288637449) (lf 3288637449)) (node (lf 59928551710789) (lf 1117018059967332410) (lf 59928551710789) (lf 59928551710789)) (node (lf 13355938164705535475754) (lf 138001058676774) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 7527046286980775231620) (lf 1035913683047514123) (lf 7969903257133114802212) (lf 7527046286980775231620)) (node (lf 105564995944592) (lf 8486403079600620503068) (lf 105564995944592) (lf 105564995944592)) (node (lf 1728595) (lf 9150593976835685220424) (lf 1728595) (lf 1728595)) (node (lf 958549) (lf 738665108095533064) (lf 958549) (lf 958549))) (node (node (lf 18143619768341) (lf 136347495383051) (lf 18143619768341) (lf 18143619768341)) (node (lf 34638576148511) (lf 8043699245025388494892) (lf 34638576148511) (lf 34638576148511)) (node (lf 52232909840411) (lf 9150621008329054142554) (lf 52232909840411) (lf 52232909840411)) (node (lf 3326217) (lf 7674755336560062316552) (lf 3326217) (lf 3326217))) (node (node (lf 14966841503) (lf 125351439925259) (lf 14966841503) (lf 14966841503)) (node (lf 117111478853765) (lf 8412670160794827784246) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345441441) (lf 137998775795732) (lf 141302345441441) (lf 141302345441441)) (node (lf 3277119) (lf 8781587004781436207116) (lf 3277119) (lf 3277119)))) (node (node (node (lf 4630618117) (lf 3506557) (lf 6494019610548032061466) (lf 4630618117)) (node (lf 26941055131685) (lf 123152416636952) (lf 26941055131685) (lf 26941055131685)) (node (lf 130306155323533) (lf 7822338327135587500096) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906676909) (lf 138001058758704) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 954857688331354156) (lf 7969849215037097885734) (lf 1187857)) (node (lf 1507506) (lf 9150539909450900865052) (lf 1507506) (lf 1507506)) (node (lf 102762974726246480931749908) (lf 954875278705459276) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140754200477912) (lf 828747002958528520) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 85232590831888008332066826) (lf 1008916274136809479) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1441187619047604256) (lf 8412724198492798189612) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1810525) (lf 1117018059967381604) (lf 1810525) (lf 1810525)) (node (lf 3277077) (lf 999876089398591500) (lf 3277077) (lf 3277077))) (node (node (lf 123708011454609) (lf 136348770959472) (lf 123708011454609) (lf 123708011454609)) (node (lf 1892553) (lf 1035927976967716918) (lf 1892553) (lf 1892553)) (node (lf 1035953273856082082) (lf 1130496975025029142) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3195211) (lf 747685501624123412) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760533807327459983364) (lf 3892510731) (lf 6494001599448057430048) (lf 79791760533807327459983364)) (node (lf 97318390243469) (lf 8043555121041219354652) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448523) (lf 9150566950839874437184) (lf 14027448523) (lf 14027448523)) (node (lf 16040902862) (lf 1130511271360757822) (lf 16040902862) (lf 16040902862))) (node (node (lf 11879456905) (lf 864791193341919286) (lf 855785096081817648) (lf 11879456905)) (node (lf 105015642742935) (lf 1116978477548781596) (lf 105015642742935) (lf 105015642742935)) (node (lf 1728663) (lf 112157703094348) (lf 1728663) (lf 1728663)) (node (lf 7986864223) (lf 7969732104954111623176) (lf 7986864223) (lf 7986864223))) (node (node (lf 85837127663781805736280084) (lf 112157702848523) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033730115) (lf 918834384642457654) (lf 5033730115) (lf 5033730115)) (node (lf 15101305037) (lf 1130485978969063432) (lf 15101305037) (lf 15101305037)) (node (lf 3473693) (lf 6125039685380314759180) (lf 3473693) (lf 3473693))) (node (node (lf 11476983971) (lf 1026915279751708696) (lf 11476983971) (lf 11476983971)) (node (lf 14564270277) (lf 981894675969933370) (lf 14564270277) (lf 14564270277)) (node (lf 16040911015) (lf 1130507970409906202) (lf 16040911015) (lf 16040911015)) (node (lf 3227993) (lf 855780690384781332) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1155085) (lf 774704907143184412) (lf 8781505950983259668512) (lf 1155085)) (node (lf 4228243495) (lf 85769020981276) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192777) (lf 8486421118188385828936) (lf 62128917192777) (lf 62128917192777)) (node (lf 811059) (lf 1130525566756962392) (lf 811059) (lf 811059))) (node (node (lf 46731190542357) (lf 105557411708935) (lf 7969930293024530235454) (lf 46731190542357)) (node (lf 11584834534455804051498) (lf 94565516656684) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 12691792317210304249880) (lf 1035944469642133588) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 3227907) (lf 7231916385199915925512) (lf 3227907) (lf 3227907))) (node (node (lf 6375612447) (lf 1026940568519524363) (lf 6375612447) (lf 6375612447)) (node (lf 55531042054213) (lf 864791191127326774) (lf 55531042054213) (lf 55531042054213)) (node (lf 53332690051105) (lf 1130485979237498892) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391789) (lf 7453250294686092181516) (lf 3391789) (lf 3391789))) (node (node (lf 3691307043) (lf 123151745237016) (lf 3691307043) (lf 3691307043)) (node (lf 58829979607107) (lf 1026937269984591930) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121000009) (lf 1130514567882424352) (lf 8121000009) (lf 8121000009)) (node (lf 3490145) (lf 6125039690877872898070) (lf 3490145) (lf 3490145)))))))
set_option maxRecDepth 524288 in
private def p36004 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x25c209841502a6002c0cd87c0801700a48fb81cd003e1b4c914826900e609f49138053001648ac6ed8e4f1c8e03bc22e851f0c321014908813ea45b20543aa522b843e08fc37e80611ae51bf613e80730d8e116c30c8b3904621dd437e872f015e033c6e8851f1c09002e7068dd31bda385c70980ef019e002a8e0c33105a647040308e0f1c7e087c6b652278da648a413491fb06620b4c16f8dc2a3f700a48fb802d0d8e02ec0cf819b082637046dd8db71b8e373411f86190a3e2ce23e0c7c11b7d473e16982bca3831b4405980d723811f066f88e2d1bb238e471980cf04ee01c4077800b88ba147c00546f98da6473c37c80770f8247ec91382692453077c11d5227a3f6488c72e5225839e01cc21d84311ce239e4021835f0031488e1a1922185a60caa8fdc7c11c321be48fd8e2b042a47846bd51b586660b1419547c18df2473c12f8e51009647ec8da8e2b04321f028dac1d7236a082a90ec181021d47ae0b29208a3af086472847c180c235ea37cc6f9016e47aa37ccd9d239e486c9098e07018601bc90e8e3b0f8247ac0cf819b032e3a0c6e78deb02ae1be408f8db48df303bc02991cb23ae483405782791c56082c162810f0e861d1437c86fd0eca1d440d8856b027d47ae8e791eb24351f068e7921b0f8247ae8f5832c8f8336748e7921b2426381c01491f71bd6055c90e8e3b0da609b40eb8e2b04f2015401680c323ae01bc36380bb033e066c2098e831b9e39e48e580ef0a3e1f0290fc8330ea148766ce91cf2436484c70380c323ae01bc11e86c704ae08ec70c8029005a00f48fb8deb02ae022439086f90e9e487419680bb033e066c2098e831b9e39e4077851f027d48768e791eb24371b4c135921984de485603d9214a3f7473c36980b101660cb414e91fb04d6485e137921583b208ea8fdd1cf01660cb414e8e51238a1b4406b80d506b647ec6bd47c1827e02bc3a8870590661cba005c13f0ea21d5437e87050e5e1f04057800b0801484e0c883490659473e8e78e5ca4231d5440a87c0a41f1d940d8520d81de014c8ff51c38da2470a905c32d017a0ccc22881af015e47443b252098d8e481e03c814ca40b06441a2832ca40703bc900c0af23ff1cc48fec7010e8e04428fdc2d323f3086471551f7832e46e28fac749102a1dba8f9c74310621c5a8e7d1f305d6473c8f48e3b0daa0cb405980b7032e064414f8e51047e090c70c8d9d009605bc04b51f3a39e47a471d86d50656471419983450686381c72891d7019e08fc1218e191b3a01dc02580971b6a01840a9816f1af6065c8dc812b006a03a48f8c1af020247be3b391ed90661cea8e7d1cf23da39741758330a3db0cb48e7c6c7033e065c0c88e83239e47228f5c3431cb947a603d8236a3cf055c43f51e5886210428b1c07d22c5478e3848770a3c3011403051df908e477641c880ca3b70b5408e51d981b20a8a8e9c6c723a50fb61f68066a3af05dc363817902f637ac6e791d580f2474e07a8150a3a320c439651cf9bd6381c8e686d50d8e147c0b78a5ea39b05546da51cb8d8e11648e4ccd51cf1471e40d8e18a38b02cc198481b83ae082a387c70f1035470e06f91c186b60cb28dfc049228546f606a8064a3771b54347839d098546e636391b780f205428dac2d31cb946ce05d832c8f1b0e642b184c28e271c4c3c651b18a121b0a8d7c1e103c61a62388c711105946b62a681a70b1546ae3d2833a82bf04e40af51a98d421baa8c3d1870f1d469e15882bea31b0ac48c651a58ffe1c443d6833aa34706b44ef51a1a2ce00ba38ac7150f49467e3d28715108646628cec2971695466e25185090989466635386eaa32f128c8cac56509891e263d288450f11464e3ea88390ff5464634d86b8a31f156436e518d85da0afa3ebc82b0fad1f8e3f188450eb1462e07c8698a31321143f15187908a20928c2c0e3053d460e0de85ac8e1b1c343c582cca30300a401585bea2ff158c31e83a3088945f637786be8ffb162424ec82910561ff2249c493016a12728bdc5cd0db6130a8bcc6a706360b2a8bbc01d00560eb28bac4e309ba03f28b9c0df00c145c61b6914c99ab01f4233836d0825334e6698cd50bca17e466e4cd599c6179c66d4cd399ae33542f68cd2a2df17d4611516d816a02ec0e1516b902a1d228b4c0b9005d20163678805105620ea8b3c1db03ba1a628b2c6b108ce0f128b1c4690825458635686be87df03941f78062a2bf03740c781c0a2bb11c405e515b8d0e1a4c27351598d561b128abc0dd031e070a8aac0dd00c11fbe41887ee8397157c22741c5839602cc0e2515381be01928a8c0e3229f0d34153514d80fa119c20645a18b42166c36e45958b2a164436e514b9ae6147c6bc514180fa0d9c8a0514988c20f748a3c3650789165e0c9859708c615ea8a2c46107ca0f128a1c0e107d6018a8a0c42b08be103289fc6cf067220dc41c87a6a27b07e40f8802ea2771a8c27d86b8a273159c36e51378a8a0fec31685230d9e1f8c89ac845106944ce31683fb0c4144c6127912f8d9e1e0440e883ca25b1904895c55f0db944a634b82be89231504292448b8916124405e51278dd244964129123908a210a890c69b0d461ae288fd11f060e0c3c540511f95260c2c5ed511d894e12a4017511b85560c5488cc30705fd445e1498635049d445623d847f19a1) (ReplayFast.packedGroup 6 0x19746e747e5893a474c36a868f0fca131428286c7181630542b584d31b991f968e98c03093a4b743638c0b0a8612846a78b6b0d4e1e3c96492cf05e2280c61484f51b961ae441388390fca14942b58c150a16182c5f3449d8f1e2dac1638a03093a2782388c7110fb1278634882c110364a046f7449d96d6280c48b86c718161e3c96492cf0d22068c4f0818d029a06f415f8c1505e215ac2a08c290d3613ec89d849d0b1527863c78b6b058e4b249678ddd1baa0d3496b85df04211e3e3c79210904b0d0c195478f8f1e1a44160882525be36bc9738a02904b1a44160878f0656280c95e929a8f1f4b943c7882524224af45bf83451ba247143638bad0d0a1a3c90283311b6e067c6f4856b176e139c28589f500d24b12412d2df0f1e4bc46d792e713e91e3e97292f10f1e0cac96f8daf25ce28423c7d21125e21b1c36882f125e64b7c6ef8daf00f24b9c528878f06b2390c0c68151003a45541128d708f1f4b7c6d792e702120aac342868f069a2784180878f0f3221143d88825109e44848d484e90ad2139a4f0c6d506120c2c4f089d104be05d2979d2f10d4e0d141a192bd25e54bd63808e1ca5e70aac36a929b02de376c4e8830b254a0c04025927b0f26358441582190f160b2a978c69105814bbe42392ed90721f92973d2e70242011c6b852eb8256357a94dcddf1b420d146e8811f025636dc6b0804725354ba614b8338a5cb0c1c97282ab06021e643d8884f06660cac72992df02120bcc8cc92e3060e0aac180878f108a1e9496f833b023e36ba971c5690d8e1a143478a390ad64b8c51f52e586660cac7298ddf00f24b7c08486c713ea0bcc9728e690332054400e8daf25cf047c0908dfb22aa35c2972c6c7175a1a1434785690ad62edc971c50d09cd46ae95c878f108a46aa970c82b10514b7e6ef91d31b89486e909921aa5bb370c96dd1d31bb94b6641c87d4a59708ec71852c986664b2c96452d79bd6376c36386e51bd2165c6f292d58cd2309a969c50509894b4657e831716194b3e9658bd8a59b0d0c6ee52cb86420c5c5bf471586721c543c752c986362daa963c1bd06b14b160928d60a58749ac73152c19cc6116c73652bf80f208da95ec19706614aee0c691eaa3a706548e952b985560c8418052b7824a04846d191eb1af94ad6232865c8e771cec4198718a547376430c8de2a5330a14951800b2532086c70f51c3816603748e152a3a5324ac470f82130432383c6b680472545452e8a58d60a56711f41fd8e72a563177c32d52af88e21972956c46501794aae13882731c354aa694e8330a4eb116493a52a7843e3822952d2a5254e35f40aa8d80a54f05740ab8da0a54b368c6e8815b1b094a8e03092a1816a19728edc19b23b54a7e228865ca5334a4c94c929d8176197294dc2d5238a018294cd2990661499e9338db702f236e232cc0550e661dbc0578659040d4a4e1429292a4ff02bc38287748ee720c43b94d87a4fe361c6c5529985d60cb294bc45b08ae49ac6ca8e73252b0f948dec04523794a4e10d8700a5231b1c947ccd51c654a36019808aa517208c3b652899b7e36a46b492878242043a942c0cb018a356a941c2130432359293fc24b0486382a939c2131bd91c6e411871a8e031c04902c19b05aa0cc2380c00b248249cc6de870102f648146f7524180da01c40398dd51c36065c9205273817e49ca380c00b1b7a49b402986f924ee09dc05787310e021d1c93f8def068a0cac1629226a4ff49fc940c11f1b4d49fe936927d80a6044293dc0d500c149e609281aea4ef1b1c22d927599aa388a913c053244d49ce06580c51ace47846c4526d81d203bc936527181a602ba937c8450f1d49b68fb8dd4a4d71b1c66a5269819e032c6b1526782f606046e84d87847e361a932cbc50c9e2efa931c6910d0a064490282e7066149864198722a4bf1b1c06780d31bde165c71251358d061b3c89a881ea4bb210c375525b8d3646a4421c6cf226a210a92cc4e31cf5495e0258096a4ab0f94924525390661dd2928c1bd06b5493e0bc8157015e022c926c72d10621c82925c077008a025a924c063248f1b540228172a3cb117c8f2470b815e1c2c39b52458e6202ba8f2c0770d8e4792921c6d10d221a14173835b065549068dc923f805208ea91dc2c524760caa91ed1eb1be948ee1a28e3ea4731b1c22d922b99aa391a8e9c07923a51bf63a3810e80171be400586fd24211c2606984570e110a6e14d80ae8f0f1e1c22b8d749b4b01840238da4a3f701f422f80bc8dfb486c8f486d50d8e0b4c90291c50662082c05b80bb02ee067c0cb801f005a07340eb8171082647ec37e8df51bb6363c7068e2d1c9e391c0ab851f048e297a37ec053247248ac37e823f0486361a915c0532456384a91cc6d502e21b1c6c58e0b1bb237c47198e390496055c28f8a5ea3f7066c05b91e923f636fa005c00b03ae1f049085233a46602ba91bc8230e8d48d63a388230e6148ce399916b021d489e05787310e021d1c08b478784ee489c6ba8709815e19a414dc73505361c243c352318c32371a917c07100e63762913c0d3019635d2908c691057d480e6ed81811b81473e41887428017002c34891cf041547460299202a38302bc8e887168f830b4c105400b8da601dc91482690df21b1c00f8029005a47dc8e080b3017605dc0cf81910136)) (q (ReplayFast.packedGroup 6 0x4d0666a8dfea67f1d240bb933980a2049408a532981660a9c0c68215267a066405d833326724ca499f8e170cba1b9470c533f8332481471c9205017619743728e3a9bdb37c49028deca67b02cc06480c11bda361412f82a2a6534cdc099849d031a06640bb80bb00a2195440a87490ed64ca470286e526771974703532982ee02dc02886c7024a4ca299cd337026612740c68199032e05dc05d80b700a21b1c6fd8e11019204949028e310caa20543a4876b2653043c0d780e926514cde099849d032e02ec3638b7f058e086410a8e431c224814718865d1cda4cd630c933399aa398a998c0b3054d4cbe190890096ff474c0cb8b7f1b894cb63638459265733546e3532982a6053a993c459015d4c9672182c71b81195613c81d100e61ccc3b780af040e175c32a866126490aa605f80c9018237446c0834d05514c968e58e82a64703bc0c0807305f60b1c09e8829246e1d4a990d2c917b11c1600c80af0e0a1bea39ac735045e1dee3fa877aa63f383490a8e2c8f4307443d0832705f61b9432e8dea8f431e743d088230fea1db439a8207015e175c22e865f23954c6e98d8deaa40b0764902531d8826384a98dc2fb1c754c662098e468f6f208c3db531781b24c4c70d827b1c424c561a182a6a62701dc12c8236a623114493b930f8cba38aa986d24d015d4c2e41993098e5e02ba983c03500a203240aa805f260b1cec08052bb819203046f792bb1b114c0607680eb1baa474c6de52f19c5a0bec72152e380f648a2968d2810681486e06c829ea40b01ec12b8238a30b048497147c183ae1f026f3ce031bcd2c3602880c1161936b60908dac9b4303240608df51bda46a46c24b0d8112017c479c71b0e4920a6077810e8fab0bec1174791832e0cb235cc073045d1276191878f093a1ae46d04711a40a02ba35cd1d300f21a4434286d3031a47ac90d82e505d248a48a8826a829b01e436a86c7053e02cc06c817502991276978878f23a60c8c36386910d1a1b4c980871103f61ae46d081a3057e12741768a5118ee30a46918b5700ba30e41869303062e32c43d388390f221f5418086750d0217341bb839d1a0e150c25d4711a3a61a44342802903ae47dc17446b99b421e3c35091d306461a4434686d303460afc24e85cd0e221ea441588290d72089410e921305a63872388c71116191ae6350869b0d72089461c88f3230a390a61cc12f0252367a388c3770d361b1c968805d2606316c61c839d189e13d425085430d721c4425d5303861a0a341a0530180f21b54363801d0096053c0a8818d02e94b4650188f314220c2419d4b0d95fa4b44586830706754bfe183831706714bf6369823b04d93686191849d1b414bee42392f990721e42979c051019205ec0d7810f246e1da295bc0790d8e053436a817500fe474c95b8d9f25c704ac6dc4da18f1e36844798a0314220c1c971822506714b8e3638a3914061e3c8e986d50da21e9c3d487af107220ac3d887911052213c18086750cf61bac2b492e30ad6294451f86b909d2169a6d0d1d31b42474c97952f79b424bce6dc81211b45368609581251b3d1e3e3c78da0a5d7038c15347298ef61fd4394525781b20aa28d4c07701b2097c92b49f5a426376a3c7cddd13ea374c3c791a91ac21f94023927b00c2455495280b3152229fc19683171bbd46a64fa8dd30f1e0c8c8d48a0314220c5c6ef82d3253708746ea5281a5c21ea28d4c6d5024204ac6db8dd1031e0b646ea82191bb6038c0e081730553097c154470b8e161f4a4fac69103d20b02479ca03062e28423f2c6d502e6491c93d478f8646127634882eb057d0c8e3c7849d06421b443c792c9259e0c4c19181a306b223cc36a816f14e24a9406c8da1093a1f94972812b1ac123ce368878f25924b3c189832303460d6424e86d50d8e01e447989f5033205340ba807f01b246a43f292e5256e35728d4c78f093a0c8c94088f293eb1e3c24e832311e60c848d48db3023e27d28d4c6c7175a068c372856b176e46a46da9281823e1f92479c3210d8e2eb48e981a311e606646e686e50ad64a046e748f3a3a623ca383c77b00321fd43834b7fa3a62dfa479cd9f00f21b4496492cf0626068c1ac86d50d8e05348dc8175003a03643f2806125d50c963678827107220da191c323093a0c843c74323a5360c8c3c792c9259e0c946d0818d237200a46d6834d1b5608641058da6864b1e3c24e87e506464b24967812125ba0d3419282251bb50c968e9818d237237040148219041636f2191d2e70f1e1274192832311ea1b1c5d688f325924b3c6b091d3031a46e48f58d5f029a03a46ad81bd176e15ac6b68d79069a15ec6b58451018a489a973c0dd25cb1a44030804705814a6e47a878f25924b3c18986d50d8e1b441ac8dd11b46474c6dc929b1ac6037c96bc061258b00740228175029d4a6e09089f4a50346a45db5205902a1cca701ce031b7204c46af4e038252049c6b14de79b96380c0928d768fcb0c844fa449d893a1f946db878f25924b3c36a868f1b424a6c6f49205182a135c2628de7180613bc5015205a502481460152818daa4b140b79280a58b06f4940d28114054a6e3f28da10d8e302c3c792c9259e15a4372856b1bd630548d48a03240a06f4601928181fe29fa902c6d50d1e4b4a8d4c6d50da24ad42d44b7f817606646e686e513c3) (q (ReplayFast.packedGroup 6 0x139c28589e700b62d725bfc31b2685209605d8825261d2dde3638b7706422f42412c7011bde064c714810924c61dbe3728e208e032dfc5d6876f0e02364416288251c3d36463808b7f175a1dbc0cf8e2924ea49b492086551baa049406481770176014441492f30e92055c40a8d890e664c4c0578e1b04fa4c3a380cbad16fe1dbc0d1810901763874921865d0e011dbe0cf80c90caa05dc05d80b700a21b1c3b78d911b461da43b58823102a1bfc3a387331c16086410081ff1bb6393c03880ef015e006422c835d2631382e092817700a2000c0884da39b221dbc09280c902ee06d46d18749102a1ccc0cf80c90caa05dc02882190402376c72780710b0a02bc7259239256a39426d1c177024a364432a80510432376c07781109b231dbc162819f104a396c6c882151c1d364632a8ddd00e20494064817700a24814717920d04f202bc22c926b1ca91dbe32a82190ede376c6ee834326011dbe0bb8219024a0324028807101de20a4979874902a6055c40a93010e661dbc10a8e0b068636448d48e0e975b2dfc09280c90caa05dc0288da3267608645d68ddf1c8603bc41492f30e86054c0ab8831251a364c38b805f235200dc7084bada676368c10a821902121a4434282e916fe195405d86c7175a12746ed8dd3240a19746f5933f99aa4a8a5d6c177024a032413f8215034602ec02886c70da201c4077882925e61d243a3881510464c04399879d06b202bc193865d05f604e48c2864b975a192c5d7533b9b4619545bf81251baa03bc6d392f2a6230bec1934da38caa2dfc6d18dd51c424c446d3c1551b4d4c469888d890caa37540928177016e014494782fb1c3608ec98981d9254e3872988c6551baa01c45bf8125019205dc05b805102ae06bc947876b05f6205470d8727046e08f40198088a51f03bc03893110279368e32a8125019205dc02882c71bbe03bc6d191fd82a647f40d74da3858e042499d4b7f82120ccc5bf82c506564a3c1638da326774a3499d8033006e364c70891a904324c9299dc6551bbe03bc09280c902ee014402f871710621d0c08852cb816e07340e892caa51b068c084865503420f1c99f8e65251a397c1e8933aa67f0f5c99d528d8caa377c0778071024a03240bb80bb01660144088874310621c843b29317036215f424a841508764a346c9531782aa36ba6d1c655058a0cac1638ddf01de0494064817700a2054c6d181b123fb47f43b44da38daa068c32a8171058a0cac1638ddf01de04240d0812502ee0144088874310621c5c6d193172677134c7335317878e15f405d80b30b0e39941e884950876397a6d1c6d5034619540b88153058a0cac1638ddf021206842b481250192014402f80370432368c9925311a3fa1d4a947c33316fe0b14195831b1c412dfe1998125019219540bb80b300a22dfc9808dd500e220a43a18749106220543908733262202bc99d8e09006e087c70e8e1f053e4c5c11e928f1b114cee32a8dd500e20ccc06480b3051238748d4829f1b1208f4991c033251d4c0632a80b304324c041538ddaa60305dc10c81250192014403888290e922054399876f2662085470552bb8bae1982947c1570111461671d92051c31382e0bb80bb263e074413c80af040e48e42eb86611ca1368e98992571c2e382c0cf93231c212dfe0d186d502de195605d80b70d8e065c0c6865516fe4d1c6d192bb1c4237bc9a993551c364afc11d823d005200b40a7841302a6388c03a9185066e387499f9313102a36243938088a30b049497993011b4d368e05d92e326be46149a78da2a30b1b1c0398075251d368e971818d032e05dc0288da31c6237c4064933b230a02ba99dd2e301760a0c32e8e3aa30b2dfc0c692e31be204949b04da396fe06348e9933b230a04946d1533ba6764d1c5bf819702ee02dc02886c726c6053c01480e9021e1d2440a8733015e09ec13e820d0bbe39b299dc0c126754d9613d82711c854d8e0cb8177017601449b1933b26c202bc13d827d0cba39b29b0d34716fe05dc02893610e614cee099849d031a02ec06480cd1c0236148f2933b1bfd4d8e0c686d500fe05d29b0c8230e8e04529afd2e3268e2dfc0c68199032e05dc0288e691c0a38e4064812500e609ec9af80af0e62208c3a3810f01d636ca9afc1990d8e4d6e9ad935d99aa39da9adc0bb08b63a0c9acc5df0cc14d1e9a38199058a1954714881b0446385a9abc6191ced4d1e5bf8655031a065c0bb80bb016e01443639347257638846f7812524ea4d4c9aa8e1b257e08ec11e8029005a07640a784131c12054c711807526ae20cc39180891b124c4c10f8e1ca6af1cbc3b380af063206ba9aac6550266127405d926b1c4618649875353806a369a9a8c05100720f4c02f52758d8e49d29a3c0bb268e4d3e22e865d23954d361418e3aa677186499d534ba5c6206c7055347a68e4b8c1628b7f031a065c0bb80bb016e0144363820b005200b40a7841302a637fc7318e3301920494039827b015e1cb44188765063606ba9a3d2e3058a04cc24e93470c32206c9a4c2231c154d1e1629346a38f0b148e35347841608440eb85df0446386299bc585090d4ca619982a68cab2dfc0c680572652195406492691be919569949337026612740c6819902ee02ec0288219042a37d498f8655102a4cfa9a2c45d23954d0e363831716c5) (ReplayFast.packedGroup 6 0x5c0a183ff04690aa63728e4e848b02ec32e86fd0caa0564971922f02ee0144005926d048a382c6fd8ddf1aae39b47188e69031e316c6e280af01de1cbc96188330c32147c3a887750f7e050c09f8405080e0bf417b85530dbe005c1b183610f3a08c2122c24502b24b8c005926d0dfa195436882a918b60c9c6e88df106b20bec98e8bd898b7116c97b432783261bf40ac800b25c649b412282a90caa48bc0bb8051015e1ccc40a879f0dca368c71c82fb064e0b1440d821f1c2d0aa632a815925c648bc0bb80511c0e4c6c0c98e83239602bc39988150f3e0c9c10f91c6848b0564971800b24da1bf432a922f02ee014436382a9048a37ac703931b031e064c6e78e8301de472c057872f10661d446c88142848b014432a81590dfa002c971926d0552091462d931d8c321b1c372930103264d02980c6c726b94bde36387a108ba4bda122d22f0f1e091462dcdf103260cd63728e38848b0cd40bb80b3016e1b1c17d86e10dca091462d877510661cbc05787a125ef064c9ae4c5b851a08ca122c6c71816116c28e8521015e1cbc41987510eea1efc11a8233002e004c0ea81d3047a090c1228403027a44d420a8153013a3532154d2e3245e05dc7058dfb1bbe355c7368e311cd2063c1548dc5015e03bc39788330ea21dd43df92c30c32147c2038361027e101400b814306c60c3c2a986df04620bf43cec24522691bf6991829702b202ec32e800b0da2068c1ac932305224b8c93686550da64c0462d8deb1c764c3c13481d702b24b8c32a931b1bd605dc028820b1cba0b1416c83271b9e1e7409280ef10461bf262dc159017602dc363821f18b6082c9a592cf005a075c30c931c98b719540ac92e3245e05dc0288651015e1ccc40a879f0e5a20c43b281a30d8e0b1419386490f1e316c17d81391c5e06bc16c92f6a60319540ac92e3245e05dc0288ddf1cda194498053238da2068c0ac80bb0cba002c1ac92e30caa1b1c991828d18ba2f6c63a822b1c76376471886e5027604e41908e39033a36fc995c12525e54c8e0ac92e301761974005926d0da2068c1ac865502ee0144991922f05362f6c63a8657263639b2991c3371cda4c8c22d92c2a6470cdc32a8ddf02b24b8c917817700a24c06057821f0e6238449808823103637143a382c5263f049441453199cd206746e253158e5a02ba987c33705f62bc2980ce111ca64b2e16c881aa4db4d9413a8e3082b302ec32e815893c30bec60442a98d8e116499941598552066c0ac8825904a0a041418e20904b38ac13f8e6c82b32784154818f0336209405b81591c56381c7368e8324da38ec11d81d9042a3862936c6551bd601c40bb8051239602bc39788330ea21b1c17d91cd0282364628f91c882b32784154819b104a195436381591c5239a46f48d911c720bec93692bb88b64d72936cd911c72074432a8de900e205dc02886c7015e1cbc4198775046a490630c935c9b2302dc11d876f83b2085470b41598552066c6c881590ede086410a931e82b3364432a8159241b375410c8dda9b2319543638d91093a375499f86551b77481410a8dd29b230aa40c7819b1b221b946fd4d9188ba27840bb805100e202bc0ac872d10621c84154819b0dca01c405b8e31046e4c4c11e93231b25353e3728e3082b311744f0817700a201c4057872f10661efc3ba87510552063c0cd86c719aa01c422e81770d8e1c043728e212596355c731851f0c32302c1188405080e0bdc17e86df02b11c0636387011bf52eb630c8c0a93c30aa40c7819b104a195436380c9019603040668dd11bf638147038df51b0a380498991e51be21c066ff82fb0c32147c60542a9855202dc6de87011b7e08ec0ec82151b751c0615480bb13c20aa46de8279104a373499687010caa36dc0388d4f02ee0144363926b1b8e147c30c8c0b0dbe1b9417b82fd1b8a498c6dc80c9015e1cbc41987510eea1efc1188405080e056631d801506c20d8c89a8159027d2096154819d1b7a08646e0929d0caa36dc0cf8dc5042a36ec9028dbf05f61c04038827f032636e4064817700a220946e786c7046a1dd44198cd50e5e371c22d80ae904b06741548dbd0432370494e82151b7648146df86c71b9e18649954701816e07340e8823b1b7d0aa6348868502121c044128d91241a0c4c17482a88f431b1c22d93408cb308f411b42a9858e09fc32a81770176014410c82150cb237446d18ddd1bb6374c1a69205055223743d08dd88cb3085410c82c704fe05dc05d805100e22eb46fa933d1bda074417d83270f3a1e7c41188150eda196410392bb1c0d2eb610a8219058e09fc0c98bad2482396c1a68e4e975b2eb417d931f1c1e0d345bb81390ad629940dc8b789c1f38bc9028e0e975b1b1c5d68b62a41b2094380926d1bf608647298e43069a483293ac6191c6149b60848701104a498c05982191bee4c546fa4e0b8326067c6fd4d919b220ccc4128701021202cc10c920d24c6382a906c0b3054e390a410c83910421a0a6c8c333104a1c0408486910d0a0c4c1748d91241a49060598219054e393a906c19301660864705c2a71be9368e6f481931ba13646163934304fe0c4c084865501761a1434785690342364437283170ad637ac5b2866109ce0efc2ce8b5d07b237926c8d343062e2eb607780710ad204240bb86850d1e15b42b5922716ca)))) (q (q (ReplayFast.packedGroup 6 0x16e501870124d609140c886c71bb2302c02d86e526a9016e6ec81770caa0564971922f0e0209140c78191140602ec09d80cd0cba0fdc3a988230e8e373c0778e7d0326014436386850d1e139c08883e300b62f7a6ecc2450326063c342868f09ce09140c880bb0276033450182fb1bb23992501c0bb02b21974122819303224b8c9a44701817649ac122819303224d8432e8c5b267609140c980bb02b204ec06080cd0cba316c971935f03224d8417d818f0e02147c30c8dfd1cfe04a45014dfd827603340c98e7b0176376605983e31b43167424d4707a67639e2380cd9f1afe47946e442458276032c06481591bea09149118df6848b04ec06480c11b0a033470091e51bfe05649718df1253a381c30c86c71bf6091417d835f181637f41fc843b17e9091609d80c9018236140668e0123ca37fc0ac92e31be24a7470386190196028c32a922f0daa37ec38082fb1c0a06746dc80ef048a05bc6d0424580a200dc0e78707046904ee0ac80bb0d8e04ec66a9359264504ee32a815925c648bc0bb80bb00a204ec122818f0322064c918935b015e1cbc41987510eea1efc9ac8dd9027e46d49a64dd98d8e33549a483f7262e03bc0a1830b05f60bf46ab8e691cc618642038405002e0d841b185530dbe4cb411843f79b9e39b407782fb0285091609d865502b24b8c9178177017601443638245033e0674918929d07ee33546ec91b50ea220cc39780af26324b0417d8c0b1c2e195c70351b5827e050407782fb1b89376605d8159033e48c432a92e3245e05dc02892411bb202ba1fbd29d048a06740cf813b0caa0564971922f02ee01443638153236a473466a9319258203bc17d8c0b0286195c3a98e072392208c0ab812508a60fdc37f87471b3a20a473e8bef244a471a8e6c153236a4a7405d8159048a067c918819d02761954971922f02ee014436380af0e5a1cbc41888330e2e1d443ba87bf239a335498b80ef02860bec6fd8e63251a0494203800700bd4c5e6e28dc7064e101a8dad29d01760564122819f24624b8c92091b4848b05649719317253a02ec91886f904fa09149118e2ea62f4a740ac824526b604ec32a92e3245e05dc02880af262e488c0cd86f90caa0564971922f02ee0144057872f10661efc09d86c726ae33549a3801501de101c6e353479bee19540ac92e3245e05dc02880af0e62208c3a39346a6af05649718e2ea62f1cbc41987bf0ea248bc0bb86c7262e050409f801526920bec7368cd5080e398a98bd349239a4c5c36382fb181633549a5c6e526ad47368e68e06a6934d0c718413b8caa0564971922f02ee02ec02886c70276063c0c8819326c248c49af935b05f602bc39788330ea21dd43df929d19aa316c6cf934901de04f29a4cdb326771b9473b4db38a8e0bec30c851f0a420c9c11982350806356437083112675367e6e6851f1b8d316e741851f239104ee0ac817701761b1c6d9819f033a367c918813b25ee33549ac92c105f64c6470b8c5aa633373c22d8dc69c2f014470b52f7a5c64d649205231a46209ec13e93591cd948c69718e3126b24b0a09dcd9f1b66067432a815925c648bc0bb80bb00a21b1c057872f10661d443ba8cd526b2376409d813d002603bc11a92311b9d04ee6d98d9f1bb21cc44118747033e15a40bb813b05f64c646fd4dd98e62208c3a3872d10621d940cf815925c638c46ec8df09b3f367c94e92f718b7316c70352f782aa473422d926b1b614906948845b1c75367e6d9819f02b24b8c9b18d9f1c174b0c9a54d9f9b66067c9b1813902a619540ac92e3245e05dc05980b700a21b1c057872f0e6220cc41187510eea1efc3a391b519aa367c7038e0b1bfe0c9c30c840304661054043823d013a36126cfc137033a05dc6cf51b58caa0564971922f02ee0144057873110461d1c39688310eca09147188e3b25ee46a49a44db38caa0564971922f02ee01449af935b248206849b186f904fa02bc39687311062208c3b287471b664d9c6e691b51c094d9e0ac92e326be195492081a126c61be413e935b245e05dc363851f19aa37fc6e3812523a136ce6d986c70a3e33546ff81551b614d8e0ac80bb26b149060ac935b25c64d7c32a922f02ee0144363819b26c20bec13d80af26ce1cbc41987510eea4a7409e8013046a4d8c9208e82a6b702ec363865d268a4d6a9b3c19b253a4d9c6d9ce0502aa36ca9b3d36126c7147c37291c98d8e47229b0c6c71cd2335428f8e62a6bf4a4428f8e38a6ab1864731534f8c9230329a6c0ef1b7d4d2e718827d1cd94c6699f9318a36b04940d791b510514d1e99f8dc2a62f4c5c6fd5343866a38ea9a0c1210221367e0aa8d9f267f01440928110a67b02cc151533b83aa074c996c63b22694c8e0ac92e30caa4c7624e928fa54637aa203c619080d376632a815925c637640bb8051251d4bde0ac92e31be219546ec817700a2362c0ab86e51c724a3e0ce8dbf024a20a49478315035d4b0e13d934ca3970b141054e17824a4a3a6c8d2231cb51e7638d87ce848b056405d82450f3a390c9ac800a8f3b091405d879d24721974728479d82b24b8c1228e2d04f619546ed82fb1aaa48bc0bb80bb00a21b1c057872f10661d443ba87bf19aa391c19393591ca2186460582350466100c370851d0a42004c0ea81d30c7604f437ec31122690c9e13d82fb002a) (ReplayFast.packedGroup 6 0x1f2c38b818308a202d409b807100b60144003801500be050c09f821505f6054c70791851b2237b61a681c09b2311cc36a86c70da216a46f681a71a1e192424349e19c364c4c6c4486188e61b4436a85a9026e1b1c7418e07230a16144f043f59b264c4c718413780b604dc1fa8861017e032406580c1019a4e0c9b79371242601dc7008bf588c602f2430c13717ea21846c892af001536464308bf525c636441fa86c71c8633549ac926d25824e22430cbf524061b1c09b805b1b2215ec1fa813300ae1b549bf8dfd06620b7c91d859301ce379c05e807710c205c409c8854a4771b5436893909bfb36445fa865d00b61b1c09b857b091e0fd4960923a97eb480c363813702664e14322938d272a2fd46fe859709c6499c92192f5267e086491c53978eca06d299fc07100a202bc39888230e8e08649b78dc101de4cfa9cad38d026e016c3488685065a0cc41a184e305cd4e369c2864507ea1b1c9c6939399aa4b029c2c3f5270a39b29c7c65d1cd9480e6c883f5240619747368457271e002c721827727114e3e6c881370d8e016c2bd84730daa1b449c792132723134c2d6538f87ea3644901865d1cda115c91dd2312711480e23986c7026e016c6c8857b07ea1b5436893851cda115c9c6938b17ea138c26985ad240648ec0c082191b7948ee22b807100a202bc39888230e8e08649b3520380e204cc9018dc101de48ec913538d904a4e229c5c6c70af61b5434886850da2484c19683310b5a0d0c26b82e6a71304dc1fa807100a24e1e27184d31b8a399c0778181025248029c1c6c727054e166c8865ca70739942cb8dfaa70304cc0bc92671bf60b7c198537f8d8e165c9098e64a6fb1b1c9bdc07d0825364623681369843364461053799bfe4cac6e34bf584ee0a0470e4bf38daa1b4c03f841d08962fd43298bf287eb04dc02d83f5017e032406080cd26e201dc9bbc46d01794dd616393738c322daa9b8c6c71b2e165c6c2536f8d8e37d42cb8e4aa6db1b1c9b585971be24c4c6c2536b9b2e4c4c71a53699c764c4c6ce41d38ea21dd43df81d287eb1b1c66a83f4a3af19748e44d51879a1202247c07d0d8e104c1b384110da64c8c05e80d903950fd68eb82fb030604dc038805b00a21b1c6a884510af615f41fa84e309a6371c73a80ef025204443a187490e8e20c440a88230eca1de43a9813d091e4d6473c84571ce6165c6ff81b502ae0cdc6ca8e4700ee4d5a247c45104f6388c0e882350cae197473c43f5826e475c6a886c700b611442bd82fb08b6114c1fa83fd17ea245c32e8e7d091e02f29b1c33717b135468eb827b030604dc0388051015e1cbc398883310461d443ba87bf0e8e35440e984e31b8e03bc2698111025239d26a8d1d704f601c40c18051015e1cc44118747026e11b432e823380a208cc26980ef022204a47404d4da4b23722119c4e31b9d04ee0c180710275075605a82a283a70bec13d818300e2148428e83270c32100c11a89170466105431d8013039e07540e9823d0dc204f40a98311010e44d46a68d510096027a406c80d10724d6e42386e6a523118c2388e7ca3af04dc8eb86c708d201f4209802d04760fcc94851d7826e016c95791d726b6116c920807b245249dc10c93571c8d4d6e8eb8283030604dc0388051015e1cc4411874726b64b8c71bc4e31b7e03bc2698111025238da9add1d7026e396c9ad813703060a0c0388051015e1cc4411874726c64d9e02884e31b7a03bc26981110252389a9b1c28300a202bc39888230e8e0c4c27184d30432045602893251c9a37040948114a6b701ec09b805b26af1b5436386d108da15ec05e84d301ce038c2d64e5b850601c40c18e1b09c6396a8ebc137255e38ec03d92291c56475c8c2ce3b00f648a471582152309471e13a827f1c39396e6df813b81de0b1c9134137a4d604ec09b80c90196381472791511cb536463278c26826f1c0409d8e77026e39a48e38e291b22002a8e3c13b26ae36ce02d91c7065904de380813b1d06116c038805103060a0c057872f10661d443ba87bf026e4b8c71c861905f636cc11a8013027904de380813b1d06116c038818300a20a0c057872f10661dd471481371c72186417d81d1046904de09d8e290e023a0c22d80710306014414180af026e4d5e10c8e4e87f3185c89a413780f61cbc41986fb0e5a20c4390813b00e2014498982370476366c11e81cd0066479404483f9026e00629aac0b5054d4d3699192131c014d1e97a8e1ea64701f4991532d86ce0364227532388be039c05e413b8d8e335409d528d8432390a736c6f91cd94796019808c97bf03240658bdf1bfd04ee380851f1cf204ec719827d268a0614038805123ca02bc06480cb1bfe391c909928ca44b0d3472a51e58e02147c0c2805b00a21cc44118747239a398c198832d058a47947119225001504ee28f813aa51b1b94731522585be484c6cf931f1bfd479610c8e550686391a8e6c6e51cf1471e1a18e5aa36b175c32d4e17819603046c74dfd9c4a08647254dd98432388a5efd2131c8d280e6ca826b0edf090c987470188de197232ad22904761dbc714424588d619720acc0d7017904ee03d92290476388c0ec82151c25016e05d865502760304066805b1b0237948f2865d2645016e05d86c7048a06440c9926b0e021974501805b1cd239dc74182fb1759)) (q (ReplayFast.packedGroup 6 0x4bdc32e9345083239b422d841b01ce02f432b898688334d1409b805b0d8e10641b1441b8d8e39ec739848f0af50bf6228845708a64d648e44281800e016c14082fd03064e04909937f04650bf6140800725c604dc038813300b6014436a86c705fa484c196833106660b1416f86df0cba1be4371827d015e1cc441187470836039c99180bd00ee261c0b88619112a37fc0ab8d948dc7016c71a8df11b7e039c09280ef017a4bcc03b81571b151b7e03880510dbe1b8c13e80af0e62208c3a3846108370144700931f1b910bf6140800725c604dc038805b00a2186c32e9231015e1cc441187470e86106c17e88608e87399473680e726461d0a17ec6c705f921866a78e3a8c3711b423786e30c361b941b146e388de118473e46df88c238d217ec2fb12161b9405e80e71cf90a06003805b0502060c0c0938124260bde11984e31b890a0617b800700b60cc416f82c52446484c189828125c60bf49c742f78502001c09b807100b601443639231015e1cc4411874705ee197420d8e6d1cd233549ab86e31cc5106e971813700b61b1c1b1840508330bec4859356880b014471b43638d8e38e47418cd505f62eb473b42f780e201441408007246202bc39788330f7e4b8c09b86c706c610146ab8e311cda335417b8e62880b0a0400392e3026e04cc02d86c7080a038c05e890b0dca4c6a202c5690dca21821b1c2810cb90d8620e89508503001c971805b05020c4c909833124464e0416282df08de1be417ec07100a238bc13e80af0e62208c3a38dc3105204946fb4281850211b41194281800e4b8c2378e0b026e01c402886c7015e1cbc41987bf0502355c7188e6d19aa11b47318e6905ef18649218c0b080a0d841b182fd05ee1b7c20c841b22690a0600392e308de382c0388051015e04dc3638e710dca0a0417d83f7a69e302a140c46d1c7108ce0c181851cd1001e02d86910d0a001c196833106860b9c11984510502197437c934508b6496499184e31ced0a06228847327160fda119c007026e36cc119865d0df2016c19683430d8e396466a80e71caa02f403d89870c3238ba119cdb3000e016c90981370daa1b1c3688473271616a41198def1c521614687865d1a22192437c4233a42608cc1898281271d36ce6d9800700b60cb41a184611cb136ce05c800700b6484c6d99357046536ce003846f0df202e402d832d0686387c02d93570503192c239805b065a0ccc90986d50da216a41408db28c97016c1968343242637da140c07100a20a04057872d10621f2c3b281370d8e161468781b50c92017499b4233830a05e47024007800e08cc73280e7026e016c363864b0cba39b466a87439cc602f4371c6c700f649d44c3464b800e08cc30dc4611cc908ce003813700b61b1c34886850306186c22886e30af619742be8cd509c6134c174931916fe08cc93b82c70c9508ce02b86c71cfa08cc74085970e86380c7038831272d1b8e363929f268a4aec741461b830601c4028861b08da197441280af0e62208c3a393670c36001c236818300e2014402d81370cba2094057872d10621d94363857b0afa15a402b86910d0a04ec6a685970b26138c1748db91bce2dfc0da461b8c3619746fe80070c36197441281370d8e33543718e7f05f64d2c6054e7f80b61bf63728e7b1c72039c6f646e3830601c402880af0e5e20cc3df87750ea204dc3638e7d230a472407382fb03a20c9c200890b028208bc20a808702a608f404e8d9c8cab03b46da461b800e11bc23086159cf61b9473e40f18802185430d86e30aa603cc07886fc800f383c32a800700e20144236865d104a4e1a72dc8330f7d195632a8e0f88a2115c22991d68cab060c0038473026e01c402d80510daa1b1c36886550af6197441280af0e5e1cc441988230ea21dd43df874704664d9c66a84e309a604ec98b85ad1cb6038c6f6c07b0179364603e84108cab11b4003c3f7000e087471043f78d8e1154229935c800f195432e88251bfa1b1c66a807103060144057872f10661efc09b800707ae37b46c8923b030601c409b872f10661d441fb84db1d0137b61e3807103060144057873110461db439788330ea204dc1ae8015002e0f149018142800f1b1c66a872f10661efc3a88183026e01c40038e0f05f605040a9923b00b621846f68e5c9c1f1b1c66a8d918e5e20cc3df813700e239fc8c240078e5e20cc3a8872d10621f2c38b8183026e01c402d8051000e005402f8143027e085417d81531c1e46146c88ded81c637b2933c0e30385195609b807100a21b1c05c84510caa39a46ab818519aa11bc73188251cda02bc396872f106220cc39087510eea1efc9218007002a005c1b08363028604fc18592671c620bf430c8231080a1b7c31d84192269499e98982371b2608f420e808ca487101c2008e31083a4c4c6c9523b880e4cea73fc6e51cee38e42009313083a366a32ac05108de11440388183104a02bc7388dfd0caa0f5c73f52038bae0c841034e7f88a204ec3728dcd09b639fa738c72f10661dd43a8818300e247248c283271ce137f671486e51c5519563638cd50e5e20cc3df8dfd0caa39c639788330f7e1d440c18451016a02e409b80712392461420082fb082a105c20e81411ce236740a9804d0131195622880b9026e01c437286551cee101c71c4dfd8e5e20cc3a8872d1062) (q (ReplayFast.packedGroup 6 0x1b1c2029333000e101496f8ddf0d8e01e402d81511b5e048407480290552353c24e80750e8638849718e31082218647368a0b147206249578e68947301441fb80ae941711449ac43f780a21cc4411874707ed1d0e154928d080b1b1c66a8007093a1c0420292e30dfa474c51c8701080a4b8c37e86c700f2016c0a880e90552353c8e98007093a4b0c02887432392371c6d88e33024201cc5058657015d282e02891fe8e871c0420292e30dfa1b1c03c805b02a203a41548d4f23a6001c24e8d972586014436880750f421d0c057845908b60ff42298db51d0639f4090859706b2381c19b8a0a8e87001c24e92e30f42014439888230e8e1d0c30c8da88e871cc4411874700a237a2202c7010552001c02d86d50d8e1b4c30a91d3080a061c0be80591b82373c6e38db90b2e47ac2698dc9089635fc6e58669083a30e4513440585521d0c6ec84048e871c0441282a90c2a36cc113874310c2116c5d64743a57e08f403a86c700f2016c0a880e92412054c6a791d300a202bc39687311062208c39087470e8608649a980891b120974953474380a237046d587431c3936ce6d98dc49bef0cdc0d74de9a68236d26d4d3411b511e863d08dce9b2f391c71686191ca1353e02d80c9019648f470b4615800e4832208d36524da38b2154c007093a1b1c38084111cda4cd415484118e02016c36a86c70da618546a792e307ea365c37e847300fa1044209932d0179371610e8e2a9b671b1c03c805b02a203a48e98007093a014403a845b0c32386c6d48dbf02420b1c0878749102a1ccc05780c9018237c48f58d8a9a9f1854003805b0d8e353c03e8413005646e494d4d4f8c2a016c3808db307eb1b541fa46fd800e4c7230ac701000e353c37e80590c2a4b8c961870125c6365c8e986c70172016c0a8802901d248240a984510d221a1410582c505ca3714991841b1b9238d403992269b8b02d4003849d22a20a9c1998dbb1b8a18649bc4dc59b9e4cac7034dbb9b7e4cac6f84d97800e127402d8de51bd64c8c95146159a9e185437ec0b9000e127402d86c708c64a442348de51ce6054430c8029047638d230ac7011a9e016c37e93230c291bf600380590e02209405c849d00b61b1c6d991d302a200a4074823b1b2e032406093430dfa18646ff91eb1b2936ce003849d1bd637546dd92a29a9f1c04003846d00b236cc97192c31a9e474c97192c3000e01640668451093a01449a18073015e1cb441887171b8a18646f3c6e52601371606680511b9e36d401a812107b2017a6d9c00708da01643808825019a02e402d86c71a9e474c0a8802901d208ec66a8d9788a2001c24e80511b2e01cc057873110461d1c6d986191c46371c3a18db09b6701446e78db50e8638aa6cbc4510172014402b81371c3636fc03a82c7015e48d49444d4f819a114405c8007093a01443638deb19aa4a8c6f19205262608dc03a8dd31b0208f40578037083a49340464a39830e373c6e387a18c3236fa3a1c2c7250d1bf670391eb1b391b7e36a86c70da601e403b807d1b02112c1b08de28c9709fc70d43f580f248241fa80bc8837001c02d80c9018203347008d9723d637921fbd1cb021d0fd606c80e302e90aa6003805b0d8e377c718811580f2045209bc00700b61b1c6f18e33022b48fc0a84059830e062c6e691d31bd1001e02d8007017e032c0668059022a385c7258077255a0fda08ac059000e03243254059800e033406580c905521b7c09b800707ea0aa408a8e6d019a016c06580c108364c8c73186190d8e016451c4115822a0fd600380cb019a0aa406483f50dbf4dbc3a143f5800e03041fa800701820324066936d05524da402d86fd00b604dc00380cb01820334154846108371b1c7258e651cfa4dac17d86e5181639ec30c8e7308d2106a154d2b5000e033406080cb1c9639949b5811585f6001c09b86c700b227f2003c007022a0aa436f86f90016218410c92768553045400381370d8e1b443d086df268a21841548d4f05f6302c32b8e830b2e0d647038d57866e2f426a7c1150dbe1b1c9c94c0d84862be25bbcb7f16ed1e8608a8007026e1b1c34886850da21b7c9a2886105522eb422d924100f648a4980859706b21e8466a84e305d2398c19b8b76975b38ec03d922923f10aa608a82a90d8e39f422d8cd51ce5218691c8e508dbf4a7c08ac2250229123e20a8496822b001c08a83f7022a0c4c15480071c961914232938e8553383c154441985f60b1c5b144058d8e48aa154c0070e020aa4005840504324d1a202c0070e020aa41fbc00b10c10aa6380813700e20144363811508324b8c70583f7030602bc39888230e8e0aa433486e5181a0d8c17d840485531c0420c92e31c1601c40288137022a0fdc0c180af0e5e20cc3ba875102660aa220cc41905ef060c0c082f68833045436f8701104a01c402880af0e62208c3a3811508321b9410c93671c51106638091f902290fde3638e6d1c6219a466a848e855338ec98d8418822b001c380813700e201447218e5107ee060c141807b245202bc70e873110461d1c15484e309a60452430c21d1c391d0e72186e38552394236fc2191c41123e73186191a41106609b80710d8e050c6068013052208ba1fbc6c725e20fdc72842fd8d8e34843298d1c85034aac13c8e1c800f04dc02d86c7000e4b8c140845105fa) (ReplayFast.packedGroup 6 0x35946ad827f007a10740638059a61a0232018c03100b20bdc209405981e2377c957805881e34abc1194031a45e001c36a86c70da21b4c078814108260cd40188d711cc639b406f86191ca60444193841b0af6134c2d683e500ca011c0229247254a09b47088d93048e298220dc0071ae21b1c9b0861b07ca01940229247254a2b1a193c46d064d044606f834d00b7106c0e040318d221a14174805b05f600c47118dc71cf201540e880ef058e2dac32982070ee21fd43a5811680630bec348868505d2016c363836101be00c436f811118161e8430c82c71c55044617d836101be00c436380810af6134c37c8e2b1b7a49dc713861903a6014c07792c91066387c5ec8745069a04440938dee8df3037c17d86d50da201541638dcf0f424c646e181d3259220cc5ec872f069a02bc2d68db907ca030c03280451afd1b7e348868505d211b4193865581020d8c5bb86e5069a3972040c51f1b3e0b1c714403185f61b1c46b88db16c62dac1fe87a10c320ffc0778e2b03a204ec08b87490e8e205441187030ef21d4c00c822f027a00c4040823d02a6025c6ce464b94c60c6c53b4361800e359c6af93751af50cd60a0841301e2016c00386c71ad238c47198e1b1b7e38ec06f845b066a04ec1b0859707ca37c40618d8b0c2b01140324361800e35a406f86d50da638d40638d8b008a0d84222841987c201921b0c04500ee037c3f2809884530be417a85210a3a1b8430b860d22690506348868501e20ba400386d50da64ad4114878f1bbe378c6b08dd51b6e379406f82c708de02f403b81410dbd08a695a86910d0a03c417486d50d8e1b44369822908de19841b093570af601dc26983bf089616b40d184191cc64e0c6c98e67083a0f5449c44198d8e0bec46d890b122e241c18d83fb244a240a1b0d2b50d221a1417486d50d8e1b4c11680df017a01dc22584191cc64d8473283611b25106636382fb11b6242c48b89071b3e0fec1638e22845b1a4434282e9000e1b1c6b38d5f1ae2452c20c4229a56a1a4434282e9000e1b5436386d31ad238c47198e1b1b7e037c163846f017a01dc47a88e90283112c1fd88e281e31b5436882290e02104c0a080df09c608b407884db0392457c92a85a2845b08a4380841309c6050406f805b0d8e18547318dfb26c239b430c861b07ca49241168ac702ae364a30dce691bf61b5436386d10b5239942c28d0e8c2b138c209922f0c2a379c17d84e302121b1c22d86191226302c28f81d31c0a20cc39780af018603446cd8d4d07ca08b230ac2fb09c6037c3638e0718b60fd41f29249045a29ec24ec1571b390fd674186d50da20fd2078c6910d0a03c220dd24700c10fd62d483f51cf9104e947878e880b186461043f78caa04f2193c461064e1b4436a85a908a2016c1fb8e691c523a0c7028e7b06c60154068930b03a50fde363851f0c360fd46fd8e6d0b0a186468743f58d8e0bec3728c090b0a381a193c7071cc5050600386c71ae235cc6bd82fb0c32302c271914a81e30d34171811d003a4552005c7bf0eea1d4428f80071ace35c46a581d105f60c9c11a800b028603c40a042a9800e358c0688d74850319945e042298e0208a2116c04522a508a6271934880d701240354137808a49ea02dc05b04f609e4710405b8c9638c2005c22f002607440a18e230a3e38a2003c2a9000e016c19882d32421001e154805b0d8e001c03e861523a60544015841308d20cb4198926306660b14005400780b61b1c30a807902a200a411d8615080a0aa4003849d026e4a646cb41bb902a1cfa09bc2a900b6474c196833124c60ccc16292af00171b1c03c805b02a203a4904815323a6002c09b932b0312381209bcdb902fe3732005c2a9026e06ec1408229048a002a114c2a9026e06ec140805b06620b7c162832d06664b8c03e86c72426282c904815107ee0fd40a980e908d636ec13e86f883770aa402d80c9019a1d0c9a68d4e826f0aa4003849d00b61b1c4fa92e3065a0cc419982c505be04dc20d8bdf0e8601e490481511a9e054c0749213256a36ec30c86f8826f0aa44fa805b06620b7c971813703761c0400541bb8d8e06ec03c805b02a203a4904815305520cc4162832d0666001c24e86d50da2484c1fa92b71b7605d413e822d04521be44fe89d9256a11c404a85a913f6281495989fe83771c0437e4137855227d402d833105a60cb402886c70da2282c03c920902a203a41fb835b037602f42288bad015e01cc03a8136975b0aa402d833105a60b14028873110461d1c5d68dad021d2eb6154805b06620b4c00392dc87ef1b1c03c805b02a203a4014920902a60aa419882df058a0cb419992e300a2484c1fa92b71b7602d42288073241602bc1fb8db894170aa44fa805b06620b4c0038ddc93eb0aa4348868505021d0c8e98d4f0f224af41a182e68e87032c06482a9000e27d46e842818552016c36386910d0a1d0c196833106660b14505807923a648240a8926305ce054c01480e9068608ec1408dba94170aa402d832d000e375413992cd1bb51d0e3a182a9000e127450586570df1282e94f87438c2a1b1c03c805b02a203a4014920902a6474c1548051065a0cc4931823b06660b1495b8dbb00e602bc39687311062208c3b28747035e043c6dc46158c2a1016154800700b61a44342832d06620d0c96d82e68553))))) (q (q (q (ReplayFast.packedGroup 6 0xc41ac805908ca471c36383630af615f43c787e505f6209409b88da93b3123403248db800e1b1c6b19269066e2f645e883fd11af04ec2718d5e904b00c402c8363238e1b441ac84650d8e15ec2be878f0feb001c09b8d6a8fcb001c09b8d688f1f01540c180710daa1b4c13581710e220bec0e887e50f1e1fd46c28243018a2bf411783fd24fd1fd63fa82fb0f1e1b543698337261e2f646c383fb008e2f348a1844c8feb001c6b1876f1ab51f9617d805500e2001c3638d6b1bea363c07080c302ae295453f8a7b048e0fec1fe924f00763692388c18300e21b1c7168d8b1be2055c062833703662a44544876b07fa1c4226bc733015d0d8e368803106b2020409b86d50da609ac0b8836305f6135c3c7851f1c0a1dbc6cd478f8d8e2f4457c83370486361226bc6c71bea363c72781570a3e29ea1b1c6c71c5a362c6f88e3902ae0cdc28f8a888103001c3638d691ad6358c8a582fb1aad0166018805906c6386c17d80810e86387470d8e250daa1b4c135844b1b1210741218af481030d8c70d82fb0062387402c86d50d8e1b441ac80811bde0354022833717a2147c26b8e2886c700c402c8363255e1cfa3b8c45324e11cfe39f8743808a455239fc6d50d8e1b4c135844b0e7e0bec32a87431c9639ec121851f15f11956369826b0d8e363c6cd851f0caa2be23a1c6c7083a2bd45f782430a3e393a39fc6d304d61b1c7168d8b1c7238d428f841d163e19566c3861b808e45521b1c03100b2471c36a86c70da20d6404080d5008a0d8c26bc4710af612762d684058a16018a1b1c055030601c41b082fb03a2101439788330eea08bc11e8362880b10147258e011cf6033c993440588a602bc06980d11be90d8e02280d500ee1b54369924b013649241f0844486c31b4436a85a90d8e38b46f88e391c6a0cdc28f858518a90206368803106b21b5436386910d0a1b4c2258171010211c4140c57b0b5a135c174873e81031b4c13586d50d8e1b442d4808105f61d0c28f8a7b17de30245e88af9010e06a46c240818da21b542d48e2d1b1637c471c8e35083a0cdc2c28c4280b3471c0c18071000e359c6ba8d691ad60154069845305f60744057872f0e6620cc40a87510eea1e7c117823d048608fc6ad8d6500ee012c02c80d71aba025c07681530279016617d8183000e1b5436386d11ac61c1c19b84710af64c442d682c709ae357a018c031016e05dc0408ddf1bc6375403a805504fe4a742098deb240a4c4c11b823b08b6374c6c0823d003e00f4140805901861b946d14281800e3584210841d1bc2450c6f240818062020414043279cca398c36a86d31b26112c0b8841d02ae2ab2140c0071ae202cc97241a1808e45ca078c04522e5020601880b7000e1a4434686850fca02046b98e231cf203c41748dc7058e0684719823b005a178c8a285d9050239ca0d0ce7905f62dac0a0c64916d903c63f280811cf20d8401840818fca209401880b70daa1a443468685064e0ba4040819302824814989823b02e200b4078849d00e2001c3638d671abe35ec6b18d651ab60154163845b007a055c0618a71249e0fec53640f1806202dc0a0823b005a08dc11e86d50102064c9898171240a089c3488685064e0ba43f2807102ee02ec34686d10da603c422585e30b9e0f141f386bf0342186c190878f058e38945f989e0834339f46ce841d19a50506018808103261a44342832705d21f94059814103420f9430a86910d0a0ba436a817106c60bec2028619254a29fa202ce2b1c0e36746e782c702ae298a1b1c6c71c76354c70d8d8b1b7e37c4163815714da298c1148a70834305040c9868d0d0a1cfc2f1877105f6101434686850bc61b4c36a8e2b1b9e0b1c5b486df16da11142f783e116b902063488685064e0ba43f28031016e1a340d08363044e4c4c11d802d01020bdc24ec5e32289020634686850bc602021b1d34305f619543fa43278fca00c405980b7031e067419382f707ca492424e801f008a08ec1b1449d816601921b1c6c726860bec46b83630dca29ec24e8e0691af147c62d8e051b3618640ab8a7e8feb1b1c5b58b630e93186462d4327806206740c787e5104a05dc05b82f702360c9c038874905f60fd474183631c0a39ec22d861903a60344419872f122602ba1fac51f0dca0fd23f2d29d00611dc6059800723c235a239fc6d50da6112c0b8877105f61b7c3c782c71c4a37bc39f8d888f1f36e46e4873f1afd1dc671a8df11c36362c6df841d02ae0b1c53447498da21b542d486c71c6a37c49af8e390b0a2e9c1908c088e87366c7028e7b0e7f055c20e8a788e0f1b4436a85a9000e1b1c8a58d791aea358c2c28c088dbf1b1c5b58b6307f62d7a1b0c19d26750bf617d93728283001c6b482fb06c100c601880070dbe3582018c031000e1b7c6b8403180e21c04018807b046e08f4989920503061bf436f870681031b4c36a844b02821cfc30d8081058e0bf43328e248c37186c32992648e7f38ac16386c71cfa4da462d841d17251c1e00380f11ae51bf607386f988c202f236fc03100f60c9e193823a81e3001c6bd845b1ace0154078461b8d8e2eac5df83fb172d0bd617c82f50dc244d219ac0e717e90c9e06f811085ef001c6bd82338dca35e20a0c6d30daa112c3638d9f1b9235fc20e8bef06422e4a088c01f00c103c60038d671aea) (ReplayFast.packedGroup 6 0xc409d8e208283011c032413b8436390a031c01f24f5002e018813b0016388c7238007046e35ca02dcbdb06422e02005c031001604ec0a081930d8e165c147822f05ea0a0422d91c7030601c4003829b00b6359c92f8e2501ba19a40e081c9248e15f403183c7090e1f4c3d187370ee20c5c48c405b80e2060c018800b02761b1c0a08597051e064c11782f505020a6c02d86c70b2e001c34886851aea19a427182e91abe0b1c18b8b6c85370a6c23a4363862e1b7a17ac031001604ec0a0828f0ada1b1c2cb8193045e0fbc02dc0dd00b508be8e3818300e239447158e7d00aa114c06980af0e5e20cc3a88775045e001c14d8d7a845f001c6bd80dd030601c471d931b03a208bc11e82431b3a492c0a983f6851f1b1c2cb818300e20ccc14782f5050211d409b861b01ba01ec369836288eb01ec0038d6700aa1e1c11e823903b24a0a17ad1c7051e1b4c363859705ea0fbc30d826908ea386c7048e2505f608fc3348afe88eb1b1c2cb83ef0c360ccc0c18071026e01546c3870887df001c6b48d7505f6186496a42f58326001c6b58d9725e2037448b93768537037403d861b05360182147c0071af60bd47284141827600c400381411ae6388c72382378c3611d20a0c0310276002c0a08237051d0d8e137811104710bf6003823285eb186c17a428180f6001c6b580dd0c360a0414dc01f008a4bf411c4281800e01846b54141801604ec0a082378e860bda0a0c031027605040058655269105060038d6b1c5a0fbc39f413b801600c48e3818300e21a4434286d106b20a0405b813b1c46391c73c8dff00aa0cdc06791cd1cee06741748dc7259e0b1c5ad82fb0cae19247198659053504ee14080b70da200c41ac800b06c6067409d8237051e09740a08def24e637d20a0c23d0d221a141748b77238e060c0388141066e033c96783fd05ea12746de805305f91276967805505fb192414d42f58e2238aa0a0c6910d0a0ba470e8d551ca24c9417a92c9062e050217acb770a3a148417a92ce82771a4434282e90da20d648e3849d027637bc6f88e071b720b1c17e413b96ee060c0388337019e4b3c1fe87a100a602bc39988150f3e185c30c813b1c35185e0c18e2b1c760b1c988449d9b2e4bc499043638062002c1b186e2880b1b1c5e8874917b10a0636880310016471c0c18071000e1b5436382811ae6388c7238e791bfe015419b80cf093a01ec8e68e77051e01fc02280d50f3615ec20285ad0ede1dac40a8733252e02ba24ece471bfe0cdc73c86d106b238cc17d8bd905f319245ed42818062002c14082f906c60a3c24e8007026e358a17ac6170c1a0bd45ad449d80f6471c0c18071000e1b5436386d1066e033c24e8e2b1ace49dc02280d508da15ec20285ad0ede1dac40a8733015e014c2718dbc893b033c19b807b030601c436a86c70da201543aa845b015e1cb441887650f1e011406a879b0af61dbc24e479b80aa01ec2318237047a0974384c709042638523c7c0cf08b6001c46b476f8afa035402281b302a6276404c475580f608dc12e8711842638621b1c03100160d8c09b82f686c71b441ac86d502e20d8c70386e51c090d8e363833706c61b946ac8d9b07f3055c5448a7704522a421b1c6c71d06367428f815715110be68e38e1d1bea218472886e51c9e1fd46c780c30276138c6e0428f80f61b4c90b823685031b440188359001615b41b18735050201dc06a9376850300c400586d106b215b436a86d304d605c417c828f06c61b440188359238e1b1c14084630af615f43c742818da21b541b186c70d221a14236828085f31b4c13591c70d8e38ec6a98e1b1be2362c02a833702ae1c445448a5714ee2a442a085210c5e0c2417c86e107f11cd60038d7b1ad2358c30c82fb26c515b634886851b2e4bc47288bd90dca4b2472784e305d1002e3698031001601ec11b823b03b209bc00f856d24f601ec11d81d9052915b6003927b1ad511d61098e12852b001c9418d6680174a74005428f9bde1dbc6c4400b8062471c0c18071000e002c6b98e231c6601540e882fb051e1d0c7198e47000e35cc36a86c70da609ac6ca8243018a2be4117877510661cbc057856d1cee165c739844b15ea11d42118af307c239ba147ce3305f6001c6b98e470daa1b1c36883591bfe0cdc02c80d5008a08b4238857b080a16b41f28064845b1b1c5e880071ae61b543688e770ad62f4c20285a680b338cc72386d31405002e01886c700b21f942cb882507de19543a182fb0d8e165c01891c7030601c40038d67045a452c6bc805503a2116400588330e5e1e6c057828f052a2f42147c2fb030601c41999311058a047407481430eaa20543bc828f045d195617d8031238e060c03886c70da609ac46d86550486031457c88b315fa147c1fe8e29015e074439a48db800e1b1c8a58c0d1ab50fbe17d80e50d8e165c00386d30d1e35ac727851f1216186c1348e0d15f2091c6c780450136018c8a183ef0f1a36ac7228e4d09722fea412c6c70b2e471c0c180071ad238b470d8e3900aa116428f8743000e35a436385971c7203940388d8b018a02bc39988150fe620940e1857d0add209692391548fcb01642328031238e060c03886c70da20d643f28e1b1c3a37bc17d8337019e23fc5ec8bd107fa147c0578e290e5a15ec418857d0eca369c0d947e58da2)) (q (ReplayFast.packedGroup 6 0x45a089c0530225043e029810e880301d4200408b80de022a260c69f098112fe34f84be897b1a7c25e423580e608d225dc69f09751cd618691168e6720ac3c5451d90721472398c8390efd1cbe41c875a8823208c208472d90461f7a391c8230e791c464189314881b20c4206470990621ef2383c7b10f5d1c0e3d887988dff1ec43c246fb8f621d8a37bc8010ffd1b8e40087ea8dbf20043ec46cf90021f22341c8010ec1196640e880e8cab20743e34617903a201a209c84508251856422880a8b3f1e8c3fb45978f461f4a2b6c7a30f7514f640a87f28a7720543f04539902a1daa207c833081d14de41987b48a6b21043674521907e1b3a28ec8370d9d127641a86ce88eb20f4367441b90761b3a209c81f0d050066381801888231bfc00c440f8df60062206c6f700311016077805324390ff62b2919a87f31ab48d843f780fa103204fc077013d026e03b809a87eb01f4207423b80f608ea11cc07b04710fbe363853686c71b1c29c43618d8e14ea193c6c70a69026603b8098812f01dc04b409d80ee02720a5c0790295052603c8148829f01e40a743238d8e14f217ec04722a5001e0038d7a85f3001c6bb42f7800e35aa17ac0071ad10aa60038d668537001c6b8428f903a1e02140c43f0b4108ce1a886dd0c7a07ea117c6f3225508b60c7811c839b143c8b04151830601541638828829b16642cf86dc827715ec255853a815f039424b4063a16a0b1c80c4059846e002c1a19331065900c6390801790621d3a005c017001601e400386c7006206340a8801d22aa35cc6b88075031a48240a991eb23a6001c3638d6b1abe4a146ad8d5d04ea014c0c3803b00b2022439188330e5e1dc40578d7508b2165c6bc4059800e08f412192bf1ad100c600580070276002c0038063002e00c497184110016016403a91d3000e35ac9348d5f1ac6014c0c383371aba03ac08f814d033235e422c9200829b001c8e98d5f00a647f490440318016001c018813b80b235c2018c00b000e00c4031c0591ae500c600591d30d221a1417486d1002e0d640188059845e1b54030927b016608b2018cb7702660c8c1fe8075238e474c02c80071ace35ac9348d5f1ac60b1c0c380af0e62208c3a38d5d01d6047c08740178062002c8e980790d8e1a443428017031a0544014820b22a20b9200bc00b039a00c4971800b23a604cc34886850da21b4c00b835705ca0534191881b041609b4031813a802f00c40058133002e0c8c105801f005246e40598061027700c497180071ae635a495886191af5005e00b80df0276002a00bc0310016001c6b992b11af6005c119822980f2066419a4017800e4b8c6b4861908b609ec8e98d5f00a6358c0be80751aea0aa4057872f10661dd43df82eb029a08f41188017039e100c6b2841d24ae356a018c00b00f21b1c018818d02a200a411d86c7001601e4018818d02a2007407191d30d221a141748007045201846b842298d8e01e40c68151003a47ac099832323a61a4411482be846f001c6b6422981c60d340308b77000e1b543698d671ae6357c6b482c707f618641148d7b256a112a018c00b0062073600381cd1ae108be03c86d50d8e4b12116c175241100c600591d30d221a14174803084530d8c5b940318062073606f813b80f21b5436392d680b3014c02a8dbc806304cc19191d300f2001c6b38d731ac6357c13f817d058e00c46bd86191ad208ec01491b9033208ca018c07500aa001c95a8d750552114c057873110461db48da8207039a074411d8d68801700c400592e32562104a018c059001600c409d8e43000e35c406e92e31c62398c36a86d30c3601847088269008a491c024823f1b5e364c1148e5e8277001c6b880dd25c61b4c09d405980624b9c02c803100164b8c95880071ad635cc3638d7b05fa165c1f74229889a056c2108a5a80b300c400592e30da6038c02c813b8c3604ec0e9c0e3054501660718059054d02060c780bc80b3001c1a68d6c8063002c97180070da600c402c8d711cc6390c71892b11cda186404080e103a601940238045248e09a46c392a514c1074e00383e51ae1020602c8e6300164b8c71892b11cda18646fd80071ae204dc19340598da200c41ac800b25c6001c0408d731c8e37fc7198059066e0bec02280d517b208b495782f91cf1020600580310da20d6404081d304520a0417d8237045d0a0607086d106b24b8c7168e3b1be20cdc1f286151be2354c36a86c702e20fe46c54229801600c4368835901024b8c0e9822905f608dc14080610daa1b1c36880b3016a15ec2d6850b00cd08a63638e2d1c76354c6f88e35066e19a463a8c5d04522f6a140c36107ea0bec7278e05066e101211bc6d50d8e1b4c022924700924a942268a7b14fe0fec53c422f81c201820e9d2b10015020697180071ad602049578734806300c40058007045e35c2018c031000e35cc117800a8063002c971922f006208bc0c192e31c16001c3638d7b1ad2358c22d861905f6302c48981d310661cbc05780bf0186356c00392e31ad20bec30c8c270d1a1b4c15185fd04be173c60d4031a55e002c9718007006235c47318e3101be4ac47368619083500c60058031045e0bda018c00b25c64ad4018822f8342037c97186d3054604ee8f0826c8063001c6b482fb0e0d002e018800b1baa086c6ed400b8016) (q (ReplayFast.packedGroup 6 0x11fc7ce842b0925109612e89431ab625b4057898f09d601d46cb895908f2124c888425d9286356c4b680af131e152439a84eb084a2c344d8807500e61f141bf837d133a25646b2825d1cea436c2d586dd04b21bc48748931052e26b212ec9431ab625b421280af131e13ac2a487350f8a0dfc4ce8d6517ea0df44ac8b0d136201bc12e8d99089e1b7422f86f11262126c07281751ed206a444f425d886201cc86e825d0ba91f164a18d5b12da02bc4c784eb00ea01bc8858f95135a11fc886843109251cd64a18d811286356c4b680af131e232c2758549084a1a7c6b287c50e6a363c6ca85cc8e6b2c344d8807500e616bc34686dd13561bc43178623126226b440986ff0e6936564a18d5b12da02bc4c784eb00de013c6ca8d97086610ac5fa8f9c9b2f01d40378f9708762fd48884d959286356c4b680af131e13ac03a806f12b20eb423c83671f2e44446c9c0db0135363e03a806f1eda427c2ea8d8b809a10cc5dfc36707591f1658689b100ea01cc0f487c50de226ac498830d177e18823e2c6bf0d0e173a057c9431ab625b42128b0d136201c403a86ef0f8a27ec4c186c7015e1b726c4c6950ba5361e36f8520815f250c6ad896d084a01d403887c513f6260c3638d7f161a26c4377869f1b0a15c443085a30b4e117c0574d858c4e190453188cb0cb235a423a4d7f8a9e25646bf863d1b0326b42fd899c9aff2c344d88ac78dde1b723e2c9ad0fd2196403a80731ae9109629f8425131e2ab42af85550ac21f9c4ac8983113e1f5c1be84a110e612fa212c53f00e201d403784eb1afe27ec5638983113e15644ac847906fa10943e287d7098221ce07f88729aff14fc03a806f0fd219546bf89830ab2256423c837d084935fe97687fb09d614fc2b58bf50b11356e038807500de35344c18d510a7e158c2ae8959131e11e45f787e90caa356c2134d7b8ad615042c54d4d8aae12942624b0d961a35324ffc62b13fd35e625192d2961b01d40398b0d104e47746bbc9ad1aeb26ac62dc62918b535ce25284c89ae30c5c1814d6d8d961b34037807315f935ae0fa82c09ad30c244874d6780e201bc60d816097bf01c403a806f1ace2f7c5f789830aae13241bb839d0746250c4ac84790849359e29f85410a96260c4ac84a519a70e8c2644b0d961a250c3508cd3131e13dc8c846218c5e127430a86209abf1ad41724b0d8d422c346af4d6580ea01cc313863d12b226b46b1c9ab14c2308462d4d5f99a6263c350919109da25b46acc39d1aa7128c2634cd39aa635646af8cd31ac30e742654d5f8d422c326aec6f30b45356e31989ac9ab31574669c96d19a62eb26abc31b0599354e35089431aa646426aac4750cb2188a6a9c4e909e225b42ae8d51894613126a7c6150ef93536300899c9a970e8c2e94cd389ea21ca62dc6490c4130e63eb8792984f1bcc0de8356984318543e14c1b834e21ca606c39d22f5302e4a18bf588fe26b25f9c5b9005d2fbe2b5852697bf01c403a849f094a14a44c14bbf8c9226b25d6c6a123212e5e0d6858e972711f45bbc633084d2dae2dc85b7005d282e2a68a0a96c7185424e4b5b88e6162258fc4a5064d27ee2a189fa961b13a48c84afd8526094a57ac6270db92ab603880750a7e15542ae8aac958f01c403a85650ab62ab64c189fb12d929c6937875894d3076411c4a638c7a26ac4ff899c94c301d40378a6093ff01d403989fe94c311f42134a0b80e201bc18781a902c1280e970919093ff16c431149fd8de61b724fdc4a10a5127d603a845b0e21056603b815893c315641b049d9809a026248cd1cf0e41245e0ae8088922715840ba490b808a02622bbc57709560c9a47fc19501ea05222d5c641089916962d586d90b49236e07c814891af065408e48b3830e0b1c0874861895615542b88326908b07ec15982be9083031c01f8423011920fe0a4920701f60c9a41ec191039120ee07382a2907316fc34c48378aca1b7241ac37110670dbc34c406380c643ba418c16b054e20ae1a986dc905311841e247a184c61e823c5c0452352097c3c5482581c60d2414f482385620af240fc0e7054d207622a8710902b066c05e480f91e6022a405c19d0239201e3c48338900b473c9074801803601823bbc777246e05421a5c27d24890a9636e834b05491ffe17d818302790cd60cf83348fef067c8ae47f58a0e1fce251878c8fd7066c95647678362022c93087668fcb0da41d842e18a9e14d216dc2e105b61a623f0c7230e491eee3dd81008fbf48dc93e47d98846022a3eac58703611f4e15d86988f9302cc19647c7a4de12723dfc36507591ef68b381fa8f77473c39c47b58e22483a3d8c4b902051ebe23791468f47011c03047a1887e026a3cfc7070a691e6e23780bc8f3306440e0478f8c6214723c5c09b0ace05ba3c3c8050b891e16392872302011e0606d843b01351dfe1b283b08eeb14d43b8c70706750da61b583690d311dbe02582650886026a3b6c5210dee16223b5c0e509291d8e09284048ec31ad4171475b830a47423aac0c3249d1d468b284e68e9f01cc3ea4749819a35423a3c455266d101e03a84068e7f03b4983473d80de2c3239bc06f23c9017e028805e8b8b1a742e2413d80e204f2046c06f011908c60398230827f01c409f414380e2050a044c06f0111100e03a8402840f0154103411780a6) (ReplayFast.packedGroup 6 0x215270bcf6b0486425270ac6f3047a02dc05882a31c270cc41ac4dfb80f637ec709815702b63f02709cdfb00ee01ec79781551ec1261e05b807d0662002a4b4c9871149219e03b807910ce21a62b081bd02e1219e03b807910d2219c2b3817290d3009410583090d3601dc03c863b1c2638242b2855b064a05b41a2886909da106c9708bac90d301f403d88ed12fa382c4c943258d3621a44728969064a44ea709c07700f2384a433c3090d3601dc03c886711c6255489d92e11c22106c709c53f02e53846317895c9c1f128425e4e0580fa01e42ab8e049c1b383470783451f59383e7d08f2502ae3e8a706cfa905f63e826ffcdc5016e02c400d8025124237fc70688ad0272263470785550aae266c4bc887b00c2070c10580ff034e3efc10e8e9c9c1f24846e28dff1c1a22b409c8dd11319383647e80250416382403b807b00f21b6c70688d504d60d340b64e0d8ab626342b3896500fa01dc03d807902da0d144dd8e0b84560fec86a9013058e429a702c4a506c137fe6ff88ad11fa02e4058807700f6009403c820b1c0a235470486db0ace15841358965133626fc24c834308fa415c81e82c71ff9382603b807902e5381603e807700f601e40b985670ab626ec4b2898d04560fec8224dff80f601e47028dff137608ac82183451bf5381647e88d506423812703ce03058e3e847fa815d1e8538160588077003601ec03c887b1c0a09ac31f89a90bfa26fa702c343069a3fec0309031024a3b02701c07700f240ac7d9815d1e99375e03d8079060a375c3e34e018cb21e526ffc32111f937f604389509bf701dc03d80791e9e40b40ae8fb491bf0c8418b88de9beb0c844744df181620a9a6f7c1f504d937ae190888296c72d8c30f4de990861ba20f3c30903cd379e23a870f0cd9261e09c89869bcb01f44618861118d378634a82c09bbf377c4db86351199377e314862f11a1370e03b80791b83370c6e08fc702b63d92386c70d1091370e6e190309bbb1c343c9440d83a210326edc62f11e9376624d844a9bab15a4190925a9ba715ac2924dd180fa01e46e7c4ab06c123ce019805f11e61cda6e6c96709da25f26e5c97109da264a6e4c8e509da23b26e3c07b00f2414486882fb21e5371601180b70239361e6c384ba9b873ee40ae8f529b8305540ab8f349b7f056c7b44dbd83be08326ddd3511b7347cc0874db7809a026a0f3c62f0456127493782fe83cb07940f386989b6b075c1064db381ce12626d8c0e3069a0a7a6d7c3f526f6156419e4dad80ea11643884dab81b2096404d4da98d4a1ba26d3c0e31b4b064405e4da381c6064c05e4d9f88c2125a6cec191065d366e2ff85f9195536662f685f30bce32926cbc30d067536561db802e9b1f15846bc4d8b8b6217126c2c04f0fc9360620e84171e6d35c66b882f29aff1a6c890830d064935de1868293227d35c60c88d709aeb3cf40948f249ae31ab40e48d6d8a1a45f26b4c2191e590b3e07280d71e750b26164867b059d1ca6019841d01151ae612180890e521ae26b3c6f70a411ec602087b09acb12e427f473b87a212e402f873b020510fe21f8498983703e48db4c0b80a648025efc04f005d2c362dd8aad8d661a62531c0b514c3083400f80648f8b119c3e249b18dc621343f486590c9218744d6c6770dcd26ae131899d81b2026a4c7c22b0c924362132c2650581260e1909121224a1baa4b6c567012a05d24acc35b066a16b24a1c58b121f1bdc426489f8fae2122439c12b1e25109637886dc876b15744fe43ab8aba130a19ec4ab07dd02be19e889f015e0c2c48743998c921ba2057c3ab102221cc1d58811128602bc1da86e30d9e1964212898f155a0e6423a869f12d9250e1d58811161a26c43778425131d02be1da868300de0cf444f807102c2068c3718873015e10944c78aad0b5a26b4246863312b121ce1da868300de0cf444f807102c2058c4398c1b131d1096341842490e70cf444f8b0d1362144c439896c884b0ed419e8d67113d0ed619e889f161a26c42a885530a9a151c4b68959131e260c28984a50f1a02ba19ec33d131e2c344d886ef084a0734057433d867a260c038807500e615045f783b50fd124c626186930b990e66057807500de132c6b08377073226744ac86370851109619e8983084a263c2b584e90a8201d40388bef25da1fec2c48b0d1362143c6054425961a14344d8433d961a26c419e8425131e15244b688cb8a123532212c33d0d96156c3638b0d13621bbc6b186dd12da35fc2a7894312b2145c246864114c616b44d688cb102606f437f8d6d12610cf64d6855b0d8e2c344d8807100e6109436e86f117be24c40ba81a3121e0c1c18b830325f21e9c14b833c884b189c21289ab131e3594530899d12b21a746c249ab884a189c58689b100ea01bc03989ab18b619646b1896d0d3e361423a89591ad210a446583810c7e26726b1c5131a99109603a807308492f7e58689b100ea01cc377898f17be232c04a89590c66358a212c4250f85356e1838d7097bf2c344d886f112621bbc4c7806f00e618d46b4829304a61df43c186ff23121b3c29a869d0d3e26745ef896c97eb036c24c47c586da0f1239ac2f10d871ab436144258c2a35d21dac6591aed0eae03a80731aed09761d58021076902be12e89431ab625b4057898f09d601bc2128d8b135a)))) (q (q (ReplayFast.packedGroup 6 0x9c00d86c30a1e2384704856711c612541d6847906fa43da124c8ed0de202dc058807902a604e41fc88e510ba070c0d380ff1f6108ce04188fd0de204d4042c50d0d85020e09a8dc500fa1844119831d0492220c476831f01062184474408391ca15446ed83090d3604e4250849d231218544fd852508b204e447285511bb6214c184807700da01ec03c88f911ea08ac1ff8f4f1fee375c0418085031219fc15782ad0c3e103c3269308863f3814474813900f601e4820822b11e909266e28987026a1844119831d1042381418f878d04920ed44be42498d3601dc03d802500f2151c09c82ab061241047a88ff9049214d43818301058e082c81d478d8c2208cc09a831d063e0aac184869b00ee01e431386d70f1a151c09c85351bae3d4438182430602412c189882d83a60d5a3c6c1350c2208cc410831d063e38144be886b0a0a381403b882d1b8e13f449e84a31bea1e346fe8f8c905b02dc19848218c2208cc09a831d063e02dc410882d06620c8405c807b12ea19744c7432585560c92416c22b0c5e0aac184807700f615446eb8f7902b63f72410c9710c2208cc09a831d063e0c242a886a30d36377c28e8827232213d443a4613891a16b22c6c321131d0c9619081e6863b21a403e807b1c12159c2ad895512fa264c11583fb219908ce308813504660c741928e0506121a6c4ae889510aa150489d88270a3a18bc4524325826a0c742c683250a7e15242a08dd112cd0c962be83091c360c942768612864b0c9431789708c27068c184869b00fa01dc30986f70b1e11cc89088270a3a189c31d8e110897159c225458d826a0c7418fc0b9016e01ec198865d11520c844c788a4863b15f4184869b1bb6220c4ae8dc911ca152429086df0dee01dc03c831d034605b218ec54900fa01dc2c78e090ace156c47188e90942381c25d4233826a208411988e51c0a23a409c81530afa02dc05880791bd62172119c8210a9a15f430883090d3604d46e282330c7214d428e8703104e0c74890831f1b9a04e495c431f80fa01e42558dd506450c766e281350c22208434d854d061208cc31c851d104e44ec29a8703055638141908301027221aa119c6a30a9a15f4184869b00fa01dc036807b00f220b4290851d0dee209c89d919109ee08cc155854d0456079c82090111ef2433418f831d0106055c8e8845308b21632119c4e902a601dc03c8dcb1292381425189690f1a08cc7a8482d80fa01dc313863b0c5e384441689710ac60e8c226482d8afa02e405b807912d638144c0857b027215ac82948218c2213b42a683090d36208430388f8904344844138ddf0a39184e184869b105a14848908dda8c2304d44c388b11bfe22fc710887f0aa20c2c15586a30c22231c3798613104122ee7e28fb702ae3cca410c6a3055622fc18585510c2222ec7068e1c8c27231c2a8830b0abe2bd46f246118d3601f403d84ed2322209c28e8e0d1176230c41088cd0c22184c86648c380fa01e424f84a113c2230a710c6a310d2231c71184a11c42156c4614e2389da152403e807700f24644413882d25b21bdc70d84bb0346163c0b985671176381e21184171f1d37fe09a8dc51c0a230c70385650aba21fc09c8dfe9c0f3814461807d00ee01e442c8e0910fe04e47a8904d1ff2128c6ff85050756414427e812911723afc3c683eb117610748274dff90fe216405b80b100f2231c6f5c1c3034e40ba09acdc505e237fc09a8deb1c0e181c4684e1d861615446f2cde502721a6c70e4e2180fa01e424f84a106c2230a70ec5350e064ae270dc07700f205b2706c62d1199381e70686071c0d385603b807b1bdf18fc6f74e07804a082c1a6834311f201dc03c816d1152370e6fd8dc305f6381a706c07700f609ac31f8e0b8c0e18044d24deb923a0bc43038dfe9af31b6c135413585e237fc09a886692bb01dc03c89518aca05ca434c07700f221a2447c55b1ba1219e303891c900315746bc4233810e257209ac2f11bfe3714433813512a201ec012820b016e02c403b88011bd60d341a281c3046615542af8e0d111e382c0438e211d1e08647b74e0b80fa01ec4418e0b112937ae6fd8883114a37ac155853f0d36079a400c0b11001254611e80b105462542703c07700f2381c6e14951826a1b646e282f11bfe219c05b89511c25383629f83090d3623d44b486a30aae15542ac8dcb12ba18ec501ca030835254611580b7016225444b485550385254605b80b100ee01e44528875038615742af897112ba03fc0438f26826b37141788dff130e006c4a8834d22aa04d470a8233804a082c03d8079207240fc10c8ebc826b006c8aa834d10ce0094105807b1c2a04d41198e0d1dc6087c8504e0d842a084c7784233804a082c03d9083211a086476b41359c2a0d4436e801b22aa0d141a68025041608f403b807b03f608cc2e58e1d0306386c09a8e211c1a3cbc7478f6f1e8a3df406582c7024236ea706c07700f601e40ad80871c1a3f4c16388e29c4301dc03d8f7702b63f6a70ec07b218e429410c8ef49c2b08ac70a4e19848e08fc7c34e158c0e26da4a8cdc505e237fc4338e151c3225446fd8e1b8c0e22a24a8c22b1c35223e447813912a1386e6e889689c3302c400d80791c3208ac0308875114a264c0d38ff51f62048475d4e1980f601e47fb807b00f240b46fd8fb5023e) (q (ReplayFast.packedGroup 6 0x3afe22f85a289831b7c2604ebd86ea16fa75dc36d08ce0fd23b8c771109d3ac67cf866b1f153a5e1a68061046d3a260d481a514753a1e9bd845f089d39167228a8c93a306a44e843a58ac60e942644e83805208ea73ec0bb1cf93a0607080649cff4b448c84e738d4e0c6c3744d558de639ca452c46b1cf9129625286710ce6188c4528528894b12746aa9189094939f611d802d26f539ee27684f1193939e61cd88209cef065407a814a9ceb039424d4e73891a168a373c6a50c9e1b9a738cd050c9e33fa737c6490ca632aa736c6490ca634ba734c6490ca63402326c4a10c99399e25786989ccb34d42b58d229cc70a7413746258b66194c3124e5f862e307a654cca9195d397624685170b45395662d86490cb2212c3744e518c9e36a2727c18d017939360d48d669c9718c429a4e478c523502722c1a71419388634e8e209c8706340e34e3b8c5218ac6944e398c5218ac67d4e218c563882715c61518b538862d88d549c3335243188d3e827b09d409e49838d4e260a3c5c0d90f15385e0208e2a9b3703740344d8b9c32385a5f7c62b1b15057e03b8e20811b0c2c0af403d807a0232406c6491019230e0c288c2887f036c21f45e78bce366a3ecc0c70fb1245e01d89168e9f15045f7474784f61d3a39fc0d10e8d101e22d84068e7b04ac39f42d180661cf20f0c1e105a126060cc89809bd706646f54dc78076371a4bec56712f938de18d919891af03d446b47a181b61e8239bc0c10e6d378e03886c700ea33546f14e358d8e053c015920701764dec0cb800a8a5f066429740858dde0212252c67d0a51127e0388075093e1294294897a9c6706f44334e31a25e094a717c507098538b639882529c5712e408242d185a2083a714c1d7041d35c61a28d709bbf036c04e4d8b8702362a4e3c9c7138a13c44ea4dbf9bbe36fc81a4e278aba1312712c0e701c61692711c5fb0bde181469d4ca98c9e19246544cad8c0e17c46564d998c12181c65345f98bca17ec2fc8cac9943329c6cc8ca08a5f03ec2974e2181aa4572485c0d51215387625283ee82bf151c0af4e118b7a00ba4c0c4691301383e0cd832e9c1b070c4fe81c09c0f159c0ba4dff85620b026fec165013137d62a184a10975359e6b3858e9bd714c40a54ddb82f6376a6f2c343065d377e0ae81551eb1376e0678c0a8def1bdc3d64dd78c7a44e26eac42b092d37360c4927c9b9735341d64dc985260c341a04dc782ba030c0454d978e461d4a018c04100611c1601d80c30e0935b634984c899a7158c25184c8811b092c0464bbf8ade167c3a6470b8e16121257ac22b2235275e860821921d5270e093817b036926ce78f84211d2d26c62a18e0e935f1ab46b649a98b6a173a3aac0710ea91c160ae8704932717243e9498f8946158c66949818a6215ea4bec641012a113a4b8c5570db925ae3f08e9d1d0a055c74d47e18fc23a240ad8eba8fc305740aa8e868e0b022c3f081028b1715242c543878072017c1c385370e3104362a0925c82170434085870485df1abc177823292d318fc36e49678d5a0bc411947358de21cd24b2c2970681255675781231d45254629b838492933c340938eb0822f081c8fa8116928b0c6c8cc893d867223f6383884e91f323e4764821b1d9923e610e822520bd23d62ad86dc91db3a8c10e8fd491d3086410a909291cb18fc0fa8d890579238e31f85d491c3018400f820a8063031c0c2815b0a3e1f64018875691ab156c0ba43ed80920fb2466d1690789231e05d80b503911dee1b383f68eaf03b40ad813e8a5f14bc8db46b9a35e082a09ec2fb04861d5c09e800300261ae23abc757245a1dec393874f000a0222461c51f02851ae613886b8917f061c08b44098ab210242bb48b188d60dd41fa48a58cb21fa243fc20d004a02f243ac9d7010e270a3f1c7e302c121ae35a869890cf15842d4485d89561f141934853832237b2406c6290ad6214c33e8679101a1872429c56b0c5226c432644b78cfa12dc2e248218b6a17323c6c5cf0b9a013c5df46c3856a0b02326c5410ad6148a308c641012a09aa2c6c391074200ba292c31b1b2d0ffe026809e876b1ab41194063826a018c1da823307fe181c207c5f113650ffe4d785f5137d0ed603183b5135e17d435689be876b181c03186090be226cc4a286f10399018e1da81351b8a02e405b83ff0d560cc4031860711fa0c844dd865d0c9243d2031c025041602e403e807b11f2018c19090cb136e197430c90f487ff020c09a823307fe26fc3008e1513490ffe30381350466020c1fcc5fd1c2a26a21dac135123a17c4303891112420c7e35582338de21b02041c083063e219c4904083826a0ed437980850466020c05c80b700f623544df83310cba16344dd43b581060c7c09a823305560ed41fc8e05131a235403b807907fe254445643ff92ca01dc03c808702723d421fcc99b137638144c6854111aa18bc11585631c0a2634184807700f2375c09c817311590ed6041831f11aa266c119897913760c962a4869f06490d562e7869505790c7e3788135016e02c419882a306a90c7618e8f4b082e3d1a18ec41d08424092157c0b90162126a156c0250415092623e876c8467020c09a88fd0466092447486f1026a02dc0588dd10ab60cc40e18356849301dc03c824911062544124888311ca23b437880b90162) (ReplayFast.packedGroup 6 0x46da419c6b510651f5e0fc920a8c9b1f5c326424f8456093a864c5710679425e94c82f6a123089c0998302894f0e5c25384c8a11f448c33786ea9ccf1ac47334ff583221f240e448b9917233dc2a58cc0917315242a78cd090b3216402e88b89b17362c8638f7b0496423a7c4c0b1016e3fd275bc07d1d6d3db67b690c91f12091c84b4f81862a0c027b6cf6d047e092c7c04f6d9eda090c8484ae386360c5c5715249862e0c02923c2f72532002a921cb050a922c1a920c569067930fe2a4854b187d48fe07181c8a47b051c0b9486b895621aa91dc22b05fd48e60248066a46b013c2e651d1856a47423ecc03f0fb13ebe0cb91b69d6f0d9c0174ea79d6e3f2c75381251f5d48c693e800d0e21401e075927c9d6f48bc75b812b200d48be08f81211da508c630c8230a3ef00b401486c7236e47dc05d922ba6fa002a1b9c37307ed427e90b9201213d40661869018a45311b41e25225a36e05ba911c307062e0cea90ec3072571485e158886aa41f0c2495c51698ab612cc0a39169207a0d828b4c55b23920fbc1fa814722d148360a283eea3cb47947f5520ba3c20afa8e9c6b3056e1a625c1d1d317052d7618b8b5ca4130d948f050a58e0e06b498148e9a14a3b6c4749086a407314c18b8c06a4031ad473351f99bc2173a8f0c2b3056a00ba850c39723f90ade15b90a08f0301343c050af89564722852d1f923c1428615c802e9e07118c24a4eed9e0642bc1128eec9e07086c10e8f02990b428450c84fb1909428627a84ed1435409635090a497072f741908b82a027409480990a119ed47fe18b83070dd64bec18151fd8d860b04159802ea3f3087c1098ee6a3eb1ad425782b90d3147ce16182c105620bca8f5c1f504dd112e04a844aa3cb47948105119862e44628f2c1211e25478685488e91df5477e0b586dca3af2f3c1908b74a3a70c6c18b8b6e90931ccc4245173a2e642a410e8efa8b57159c2d551d1a36e05b28e6ccad195617d465951c98ab60c9a8e3c1c902d946d618b90dea2f30aac1029178a3630a5c4a2519f862e39428c2c47b16ed45f62a7913ea2e7086c8b2c2251dcd454e2b089fca2a31ac42f1514b81660cba2f4c5e91a8d451e35985e2a2230e0488846138a16184a8a1c30d0d4e0c6c32482931f7144ee6a78252a26b0bc41ab512791fa1ba23b8c6cd06361dc473951258d561bbc28b86bea22f445c2a185451981445e676854f198d44461bf8c829c231ac434c85bb8b7638421c9c3930991442e01681faa0870c3482151038a0e35423dec04f0f7943068608338a20317f46a44bef8bfa3492260c38109822fba87fc4ab0d3143d63248d08a1df0bcc15f4f47863619247a3453d89ae14f42b74f43861a3d0a4a1c9430dd526b64d6861ea1d30c343cf8524a1bb13bc50950db8bfa31726b3c47d1acd40b628786c49ec30c347b04b4b8a3a1e9c8164b49969218a4317862b169543662a48b28a1ab16c430f50d18a92150467550cd8a92150467350cb81ba05d2860c7a70e62093a853c4e71f2b11b42bd437d86fa4434885841d1f2942968939190a14313e4646509f895a44f2846c2971605420e3d39302a0f317d46804de785260c346f34f45861a06b47a28534a0af1ab417686c4a0a711a46c847e78c0e322a3ebc7e70fae37d2828cce5009a05ca826c6491ce541161d085d0999f153c6675043851a2512820c51d26b540f623483f4a0731b5c2ea50358b6a1742818c41d0cd93d860d68340996b3d8465a502d85260d023fec7fd232140ae815863b0c5a2cba815ccbd0c5e2c72672c16f02e6035c04d4cb7803e00b41d64cb5996e152c2a08cb4996f32dc2a28ce4955b16d45564dd38942374a812d025202513c627684f109ea286a812c4ef09e6327a689c5490a86344a80cc28d067131562a4854318a9404e5218a2309d628ca6ecc07700fa02c405c8dd8a023181c5104ffd8a8233b2323c5b30c8e187a501c69b14053fee0c8816e9ff33fe4880858720f93fe62c1858120f13fde83d90ff0b0a440a7fac1c902e13f760b7817301ae0722743ce8708993f4e08191ef036109262a58248901b0fec4064b23964618b4317862916492ce659c8d210c5e2cea59cc6290c6a2ce27cecf9d0c5e18a45ac4fc59f8a18b43178b269f8b2d5c31d8ce09f7324f43744fb78b7216d44664fb58c5218bc5a14e798c7a39e27d8ce73063624f27d4c1330a513e86324861d0cee1ba27cfc51d0f4e0d027cecd490c6a2d5a674c5490a8233a2591cb2319be18ec5aa4b238c6618d45914b499f3a18d43188b489f3b34f431c8b549f2f2ec418d8c5e9f1f3e3c689854715a93e3e2a0854d15953e36634854d15293e1e35886989efb3df4558854b15a93df62a9854d19a13de68cf833a9eef013c2644f6f863644fa7a1c28d227d36a63298f4323be36a2594cb290a822caa559cab30a82151c55a4ab399ca15345594f6b8c7214727b4c5511ed105a60b4826c9a1f150c2a48d0e9ed3150c2a48ac09ecb12846c34f618a86153c2a48cc291c31ab434c480981be2382260c4c110113d662a784749e9715245374bf38baa173c1d38bf29e8f24f47394f458e0e4c0a6c3c69f1b0d3d0e2d986530c392a9e7a18f45154e152c55a4f458a9a154c65b4f438a9e15242a88aaa9e1b012c04c4ef5957e154c6604ee383521dd2760c31b0675))) (q (ReplayFast.packedGroup 6 0x220c30187e11119215635582b105da26dc17284db22b1130605c86ab081e02dc03e8023004a01e44c3811d0416130435f93170db2178c09d915a898302dc18f8025041608fc00d83bf0162019420781c700fa01dc03c84cf09a60c8c4418eed0fc222642b58894855b02c41538023016e01dc03d80251c2a09ac70186d7023a082c194891d113908fe00d8023077e02c418f80b7081e071c05c802700fa01dc03d802500f2215411f8e150762380c08e820b06522274153849b119226841358d79088e07a436b8dcf196a24e48b084e9098217f44ba423f803602c40138023004a0a7c11f81fb1f6e0ab4355802505da082c98b85e2855b1aac05c80b7016219742f191a70559216610e82251fa908fe00d80b100ca01dc03d8267047e2164123896090ab02dc05881c700f637ec7e08855111606b444c423f80f601dc13380791d363a7411f91e71d090c7e178831e910708744414247848e090c7e7440f935e103a704c6c70aaa1b724a6c6412271103e4df840f077e18244a64d778c6a35da701c6af016201dc03d82ed054e3b5c36048f180ee01e40b680b701620724443c5611c11220e05b80b1038201dc03c88f1016e0ca46e2888b110e220c42a8315201e04847ec4dc3843a0894111908487f30fe44df49b7816e0cb2488c54d061606a47cf490d8c7a37641cd926291e3380c7b1815502b63d7a207c40f137d08fe03b807b1d1e23c4745823f1d2123c612182471db123be2a68e4c914301dc03c816d1142244496688f0913b01dc03c816d11de22746e1890c92c301dc03d8f2f1e5608fc79849579e56170c79b493992ae25842fd8938934326842fe89b682af055c0d84ed78dae09aa48ec5fd0c0607344a548c980ee01ec13388d10bfa2684464822b1219234646889b704562472747ce8f1dae092c778531989560c8a98bc0b90cb92fce31e8bf29d5f1a2c15e4d6d8c7a17326a5c563074635b46a549e1805612c44f08eaf064d2a1e625854d150d4c5655f854915a94c4e2a68549156d29f62a5855314f94c4613680d901314c3e2dc81ef1a95449e18b912724454c36188854d0a394c2e0758112a60f10c406d930188be125a97ec1bd0b4d4bde9308dc6a5eb10ec4ec52f3830e401a978c0cd234128be67884fb145d13b627684f514794b9e27684f514811ace35982e8a5cb0c5496fc307227d093e184824ea5bb0acc15e52db8c7e07d44d452d78c7e173a96ac0dd0385130e2b183a30985496e92d802ea5a711c46d15285840a4a12968c297166106ce2c281b292e31b1c4b852cf82ba00ec06180890c76371a7e9c0eb02f63f4a0a5c5550ac2052a04dc0450135364e0258d92a59348ac1b3800aa05f0c8415582fe9ea3192430f4b7d96fa40bc7a84f4d8c7a1752717c56509912f5e2518e2e96fb05747a8484b82ba05547a6484397ae0c845be461d8c52212c32c861d1f4219c4421484b909611d433786e88e2b446c18a8714a127424c11082172151424e849821b210d40ce2b184ca8a4b39cc47e85249f93168c07285a69ecf1a7c2a8851c9eab3d540ad81551ecd3d567aa815d20653d8e7b18f2c9f7b00840324fbb9e7a3ef40ab8fca9f673eec0ab8fc89ec73ecc0ab8fbe9ea33d8c0aa8f50a05f056c81752c3a5924b0a966c3211b814b262fa86010c0e34e2961d2c3258b35042f88d3aa58717ac960c5fd1a8d4aee3018d40855b0ab405e501d806e017a4a4c9490262049480e52b78066022295ac0ef24f91dee23485310ef54ace0f2823888731b7421c80e7092d1cb639684fe9ff300cc02f4fab85560c02757c19902913a8e7d58eaf1d453d3e03980711e9d2a3e2b6872a939f2b3c4e781ad151d1f5606887d49fef3fe47fb4a6f94de081456752b183be082a7eecfdd031e05ba75fc0dd039115ce2b98ebf064d4abe27a855114054aae2298482a05b1ab48164b27964e181c59243618d260fbc1b0837520794a9e23483f69d830c3c76052a58d2e1a2c27352a38ade04fc90f87f0a53f0bac8d3529b8616147294cc2eb1045463e363918ea52f013c75b4bf588622fd2386c6a70e1a4662021c18d029100661af804300314a468d7820ea4af00d40768155019204fc92b805ea51f0624803528d81da05e409f4deb81ea37aa39dc0350e754a2625c83849f5704ac0928faa9c3b155c70e52878a961472942c2ab05954a0e0f2823aa4ff177c1064e5d8abe397291ec11f24fd43562ad923c8b5702542d54f698c564352719c6f31c652ace7b48ab29a9718f46a5415f833e057a01ec0c50079245e0618916a1931554864524d8c7e4932919ccd50015042e029810a8fbf048c3ef483180a648ca3adc0db10611126038875a888f112436d8446a4ff05ec80351a1879a00e402f4f6b808e4682487c69d1ed516262c4890f0dd549ee14e80bca4ef151420d5275852e44fa939d2731a9218cc67052738c5218b46715271847609b2936c56b2331398e0478e62a4d301340b64f8980f201dc7c45265862e3ee2931c07700fa113292fc07900fa0d8292dc2b72401471e03c8077016202dc8e3409b81aa026a92cc5b7072e173209ec0c5027915de2ad85769ecb150c7b24eaf8256047c7575257a43e1c628e4c1bd1225279e18b89e68aef47241b0857724ab066405e50a187524282927c32d0322065c0b8524d8b7207bc2e7524b831a) (q (ReplayFast.packedGroup 6 0x3847644b7d8052082a0c8ce830052082c7418b7d1e820a0c0c84b7d88de3a0c0118029022202f411d8f2f04f63cd45be8df09d073cb413c8e831e5d3a3e74283d70b0228e4747901d1e5608746da8f2c9d1f119c22a8a390e3e165c24386651d1d100e22b84731e721f44778861906be100a7afc45708b63cec9918f388007061c09280031df21c5c8e793389df328e4779c3d900bd000e0c38053147200040018037021e3cac91b8db50bbe3d0422b828324893b662cf8489878e161c51c84891e7e11540bf88b18902105476c917089130db41e3858709d228e423983f10cd62dec2448457082a3d044589171044214b47958d7d09c23dac15a86989de328e42398f390fa2114c2404eed88de3b6e088813b1b853b6628d856e9daf0324098805e846309f41184ecf81c201a250bcecf06da0d9479b8ed71e76111c3e883cb142d3b5e76780e11f793b3e2368e8b1e5248a426984e31e7a3c9470d8f2d0bbe3d0409d8ecf1daa3b5c79d4ed588ae3b52767c11104ee3b3a76bc13b0222038405e4ed582f6014c51c85870cca0f546e784869d9f370c7984e1b842e086c79582fd1e61045e13f81169b77049c79e4a39819a034451c411182223cb46dd8e1a9d97086c7964e8f8cbe3d026ddc111147708747964715860e1c5251ccf291d163a120c8cb5d1e6904460888f25016606447428061003e0b7e5b3820a832304447478f2482230b7c0888e85147206446dd42df8166082c00f81d700c228ec7424111822202cc104810905be3cc411087a31e550446059811094733a140598223044a3cac7998f3110360b641698f251472453c7944e1b9d0a02cc03080471c3506460c881251e4a066c79a819d13d1064679481911e6a064c4f44a399d0a28e46ddcf41044636ec7954ec99d0a3b1e1128f3094733a140648f3514723c9c0cc89e89b77177c6da4a399d0a28e40eb8a3a947303bc7638e851472115c22d8f3b1e7228ec1b6817702763a146be881b058a36ec79b804f22923adc15b85dd240128e6077807102ee28e2763ce8504fa09dc7978f31240a28ea74dcf3b01ce3a4610f8f309477088c795487184ea0a0c7988f410633039c95642df81be08340308f251d163ca416f80470092255c81a8f3305a63cd47488e8b01be01a41f38f3b1e5204ec79e8587024e177c1de8a3b10e23d0405e85a508ae19940cc83191e4d3a4606f83e500d13a3e1118f2b25963cca746c0e301013a2e06e8f330c363cac110914f1e6139361f28fbd2289386e10b8f2a9c17086c7984e05906a0f1208bc18700a60b1c0079245244e4a2c0098206801f0034007811685bf05ec0be8f2505be3cd25bec0b5016602c41118e851b862df2701c4e31e7d37ee1128e849be33ccc3e08f2a9b9f1f3c3e592372461370e06f80bc9b7f054c0a44d6780e609ec9224bdf86d22f7a088c1110419358606e821f1d0932161a18f3297af115c7a04bd581be2df61108f3096f7034c335848696cf0b647994b5d85a63cca571c3e100d528ae2988cd493d31b9479f408f811e05d2278d013190a13c427e84f71455279e27a84fb19dd22ee5be88ba9387397c63649a593422dec1908bd493430c6c18b8b669087210c18d831716d1266e26c84cf0d31265e5718ae506422bc24c6d0731d9e04a4801498796f20c845e94979825204bc0988fa292eb032493c49618d6a139a49cc55b241924866c08fee8fa31f447f884211e751f4621184171e71101669a84ef1a0d0c660688053024e161c1ea84870f9e1f2c3e892370e2214e420283191385247602783b291e7030447944038f9a396c20148ef882e4aaa476c30f11dd2346468821d042e3b6a468d08704463b9a466c8cd1d22086c74648cd843a08947b848c993ce27a2456c0db087a3c0a454c217043a3b82450c8a120b6087476348a18446085c764489f862e0c6c5b2488f8af6374405e485991da216410d8ea0911b223c6e1888d111e370c76c489d841a0ba244cc5c3190d225618d8b5c911f088411182171dc9223610d8ed49117227c6fa488781be01aa441c0df00d1130618b92de8393128c7c341c38a96359a09dc1c9038604ec70a8607110508fe31e84c08387070c11f813a897b128407f84bc910701dc03c816d115223446fd4855a242461c88d47e19b7e3eea260c5630746498a207c39d17ad0ab62ae85111ac1072615680b70162072444381c087f314d43839222855b018c15682eb0162006c03082a3027601ec30388d11de6089486242ad82763854705423f8c0e26920e1c601027702dc058840f0276266c11f898d055a0fe444781c287f321ec702897909de01dc03c816d07f2069c45643f980ee01e40b68fcb01fe22b2156c07d00f2133c2698322847f04ec11f88ad081e471c156929f01050ab609d83f8847f146c09d887b081e266c05c80b7016201e40a981a7038615ec2b590370272248209dc01b0046103c05c8027047e009446681cd098202dc28786f10da201ec19680b1038e01f403c86d9027640b41768df1041a018415688a10be2220c77688d1132e3be42c18eca89831bc4194423f881e02c411f80b7063e072470d43298db23e2211fc31f0d56103c05b8023047e381428484a3214e215408e423f8036008c1df80b100ca0c7c05b840f038e01dc0128079047e215408e820b0652130414f8e15113a) (ReplayFast.packedGroup 6 0x43c7958e9b02270504742845508ae3cfc7a085df040d043e0eb81411d0a083476381111ebe177c7a04005800a0b1c087400582823a1451d81431e62001479a803782823a1440d8f2b006e0dbc0898f2501c63ca409280e71e76061c05f805125623cbc6b3871b1df1050e00281411d0a087c10c81431e56075c796414382823a1410c820b1e59001679a836f02823a1400282c71e5a064403980751e5e3ce40ef82cf1e6e4a5c7958e9b000a01cc79781df00ea3ce494b8f2b02823a140a18e90859f06440068001058a044c792818706de02fc0a08e8509123cc407380e31e763ca41e681251b72017a0c8c2c502263c940c3836f017e050474280510e2249143b292370322050c763419182263c940c3836f02823a1400281111e760b3c0738f291e621d8c19b8f271b7e25d20a1c36f02823a14071845082270dbc0a08e850bb2038c79481130262136c79e411383223cb408982dd02860dbc2ec80e31e5202fc0a08e8500a208547958f3305aa3cd40be827f0e2201cc9028f2e85bb1de41b7420384ae0a820c8cb67022717641b781411d0a044c79681910d620b72089c36f0bb2038c79484e31e7e05fc0738f3b08aa136c79e858702823a141eb8e25028602fc028811305be0efc5c3894104050b7e5da80af04070804388411386de17640718f2901ce3cec26d8f3d09c63cfc0a180bf02823a1402885d71d1e3ce4101811285bb35f426f86b882870dbc2ec81411d0a35f41638f2d03221ac40a18f3d09a246bc16f414386de050474285d9058e3cb40c886b10e2e038c79480e71e7602fc05880051afa0f5c098814323423cac79b881b03ae0b745ef45d99e623b2c002811116ce04722cfc2bb17bd12260a08dfa88b74ac440d826c88a3000c7944403a53208421b7c13b02823a14088836f043a088c7968f2b1e6602f43e08f351e8211b44f443bda35e08321b7c13b02221e6a163c45b02830b1c7a08eed02823cc2163c2c70bae1764796836f1b6a3caa1b7cbd5058e175c1988f3b0bb23cb46de8f2f02763a2c794811114c20f1c1f083e71e6e3cf42c3840308ce02f2198c0e11c990b1e19880b508c2119c79d8f3902823cc416383bd05fa01ac79b84471b0240d44ab83cb18f90b1e19884611e7619947458f2908da3cfc2c28d2f0b4a0f9c70d8a631e5905061988285016a086c1108f2d1e560b1c1de8140866304ec0028d7d1db63cc410d82211e5a3cac799804703ae00bc1b783710576178434c86b5041d0b1e798820d03ae08847954207822211b4763887f032308440718f2901ce3cec001cf33058a0b641698f2500063cd20a1c0371dae3ca410f80e31e61044e0bf8dac821f3cb4007c11116ba0cc2002c1431e4a00140878f2d1e660b1c79a82c50222003c6f28f30801f003c741410f91860012007c00f077e0074033400f8056003c1e281131e760f9408741138226043e0878e84822700ac00781131e7e134c79e83c5078e050c792819101d2008c74583e11b763ca479b817b0b0e3b5493e8f410e9a3bb42cb859f1e6212247784113947211cc015800f078a0f1c25781431e4a014c0c880e90ad2062422a810f1d0a3a2c1f38dbb1e523cf427385a51816373c39f85830d5a02bc2f68998821f00141628a3b0052083a007c005058a050c792819101d2007401480b508a211b42338461041e3cfc79c8f3b1e5a062403a8a39058e3cd47998c0b001e01946b88e85024a3ca2007cf251b76116a002c1431e4a0644074800508a211b423384611e7e3ce479d818900ea28e49134005803a043c0028f3b001e3a04742400f9d8e001479d802302221bf2002c02b021e0f142eb81431e4a064451c800f1e7e134c79e88bf1d0a08940898d7507ae3cc43a5916b1062478c38e8f2d00be001410348bf9d16285c0938f28801f28e4015810f078a175c25781431e4a06440748d7d031211549138071001e3c9c79680f90bc1043e0878e85117e3cb47638831805204445be8830917f116c087c10f0e9a165c1e380231d160f941f083e71e523cec79b8f3d0b0e3bc476c8f3110623bb45eb410f82863c9408780ab02f620c47948f311d163a146428d688227050c79280e909a635d4089410f917e3cd40a18f2501d2008c0878dbb1d0a04947948da71d8d22fe0a18f2501d222fa6ddce8b07ce36ec794483182863c940c880e90046044405e86fd1b8602fc0718f3b1d0a3ca4092817b021e20c48b580010e3a3bca642c1431e4a00a46be818903023cfc79384dd01f217841064b7d9ebe49fc7a048c38052472a22dc21d1d09050e011814316fa08d67018f2c828702d40a18f3516fa3cb410d8f31190a0a9a0a1c0f51e4e03a4014814308b648b4764847108d63cfc79c88c305f608d2764cb7d1e5a008c701c111043608747988dc31d09116e0a1845b01ea3c9c0c18b7d1e5a015403881910046044426b8451017a1de63bc8e029d070864742477988aa3a0a22dc023022202fc51c80bd08ca3cea0a1c02302223d040a180bf147202f479d846313d108d611d8f2e82873d0407a8f2703062df4796805500e20644074802b005208ec79781d105f6116c11a86191e721de426b922d0286146c8b189e88ef303dc07a845d22ea3cfa22dc071032203a43bc9253245a4c240a1845b0a36335479c4b7d96ce2df22f0c5dd0bc21a62741cf3b01ce)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d8c2a58e4d227d05467f28153234e054416182bf20e20ad4711901b023e076c7c88d9d0076382c87841db826e076a711c1db02a204dc206ce5d02d9076e161815120e2469c0a98fe51e1600d4095840d21e2382c0ed901a9c1703ac0808739239e22cc705440d82a20afc15a82c3081a36760b681750ab63eba3ffd1a7065505467418150881b295c87091a71036086c85b43799cb2036406a90e11e16469c15f86970d161ae410c90b682a33c2c0a891a703b7235c0ed41519fca3c2c01a82c3234e054c80d82df01d60de43ff8101209e1ce48e7881b216e05446ce90f086f33f9401a815301d604040dd871d0e461c9439c8051057e1a2c34b82c3234e01e40b28f9100de03046b08089011608f47268e8121c243dc902881b06f2433c20690b68fff0afc15a82c3234e054c7f281b7023a406c07587ff209e05947c8803b02021ce48e78e831e16388c97990f09d07186c16147ff85861ffc30d8f0a8fff3f9407582c3234e054c01a81010e72473c00b8e2321e205443ff90b72562433a711c34921c2386e10c8e0b903642da0edc2bf056a469c7f28e0b234e37147f2904f01da01c401a8051057e0ad416181db02a6040439c8e1b017e03040658f9121c2012c12f800f240a00bc85b90cf06ba103270dcfe5006a054c82780ed020206ec38e91a71b8a0afc161805f1c36388a740c04f2411386e1e88e1b009e43da72ec8d51909393607580c50076396408087230e4a022412192b3219d389616183c703e638940338f0a9c4b0afc16181f3234e371470d8e2389b643e270dc3d1241243da705c12b1c0704740c790709bfb039c24d4dfb834a449a6f8c68b0d2a178a454c8a90675379e34e86312535201e18a880722f13796284827889234be497683010d0212426eac31523552a668e7923c89fb13d427e8a989ba73a940948fac9b9f049c74c4dc380ee099a6dfc11901f936ee2d3818f1b7536f618d8f788c97192c18b832114c90eae25183aa9b773f240e085a69b7315347714dad81fa16ea53ccbf10a9a29e26d2c1a91d8136560d692229b1306a49114a3f895628fa543ca870aa215245454d7d9a6e13bc6844a3f9afa0c9a13fcfe320de047c80b427b84fe09ec85145238a46319456881a5147d36065208a130352274a6bec4ab067a23fc3a84d75864246620abc17902ad11960728464897b150c25e4871835a21c23e9c1790fa523c617888f093c3102c4f04d698c523d42127c62f049d15ce2aa8572977f00a45df413d830604f23b5c3e30ed524e6073893893f31bcc4fc48ad8c82463a2c8c5911159359e073829e8727158c1c94d6181823fe25fac45f17e93566091928e9a7305549464d138a0e3562650c6ef1cb92c7e2ab8b1e990f01bc7a74c85832a475263ec0db25e91f7e07587de8aef12ac2bb4bd78c523e825eac6351bcd2efe00e9168976b048c9174b93860e4922435c6c710d5184e2af861296fb152c5c94b678afa43625aec5431ba51dae230876a951f2efc8034a6381ae37f20abc0c302ad29860c092b494af097c8ec4a5584864ada51dc45f1ba928460cb8dec93a314c48b144458abe18f4246839b0889148e29181a7035a2a42291c9d11421107e2908f650dc6107c2914871a4464a044384a398d5a142435f46a98d524a122c4c56b0b1123f60d488fc8b1706b4277858a92b31bcc2b08959184d28be2b09182942f069491149f98ac24bf2232c4651b4927a6187927491fb38dc47e8ec0931b26346a386531a912636324864f1a8924e6232849a8af315e449c42558622021c2a9912f04a925d634e869f190d1dae2ce876a92c316d47c34957a38a0a8a4a4d061201a049477349418656437a464c2ed1045230e1788084917f0ac484f48a98f120b2a43fc03f070a2a3c045487189f62eb2418c17b0361207609687b08fa704ac92b47c18de244d23bcc39b1e991dde4b081191b291db63b18a57060e29523b1c30d061229da0a7c149029e0664193474d9e2e107478a474b863a408a3a3c029005a32dc5f983b08e7f035c04e473b8c923da22b7c4590b0615ba20fc417083e1db2360c12d0faa47bc3d8464781da1cea2ffc04b02e517e60e887770e8d071e05880b7038d17ce11582348bdb187c70082fe842b2dac0fa82148bd307d42f3c6db2142362416045d98fa61b022e9d1e124561a62276ccc70c762cf2002c0051c4613b42ff85f31a7113b67118d410b82388c2f444d1808e019a261c8a91dde088c84544979bc21742244c5b52089114694c87c888970c3c1838a7a86df13b45174337891a072a16fd01b1fca048478542dd831a4b52167c641092d0b1e4a4898c84f3128c2614273856a35aa11ac6290c8d085631f85d2840f1a1c3448c0c840708ac155832106120bfa0efc1f30581064698a85510a9a33da0a1cd131ffa33da0a0c6d90dae111422680db012d044e320844a822311540c58710821f232418d832113f102b636c8174806f034440e400f90364a7c14f40059942179c2fc8cb2800700140a08e8500063cb4139827f04f208547988f351e5e3cac79983430405000e0878f29000a02b41b780b102823a14088800f1e6a09d44388f311e76000c01b410f86de038c798800504ea3cd41398f2d1ac237c2002c10f000a0dbc05a80b101ce3cec0898234821f00140878e0b1e59043e1b781411d0a) (ReplayFast.packedGroup 6 0x293435084f52322209c97092d90eee07d40f881f916a23edc08c929f1a863cbc638862f088a3474186927719b51dde285813b0b9e175434985b906ee0e843bb8df50ae234722b9cf570d6e15cc36985b5027622fc7de4573877e3d5c4d4813b0b6a4b6c7d088bf05eb29a417a86070c1632bc5f4822b1631111666a844487d3142c430857307e90dbe81a836f07d216a64d486db0dae16b426985a886df26a436d86d7206a0f742d641e19eae3e246568d131f123d5c1b7887103ea181c2fa8d2f16a207841758bad149a31c4852882e83c321c47ab8f8903c2116c7ee48719f124a6430385f51a5e29346388871184539fe31f91ea9b6b17d45a841e19f1232b47ab81e11a260dba0f0cf891eae07846da81f50c0e17d46978b510d423f941758a4d18e20a341868e7e9fcb3d5c7eeccad03f207c4158813b0d6a0b9c08c8f910da63eda6dacf5703c24a646da8fd3856235aa6dac2a1111907867c48db510463e240f082c09f9f181c2fa8d010a9234ba7e4cd430c5e2d42656c60b0d6e32b42fa8caa9f130efc7c44fc1a542178a7c4cf5725b63d5c2da86b7056221ac7c481c90da617347d0925907464a7c8a682a1248d3e262da813b0a3213c47de84d11f113ef694c91f29f77181c61d4f659eca002a7dbc13b0b1a2dac2e64fa9939e06940d48a3c9f471ad42518f689f43134491c85d49f2344f42db88be9f130be445f41518b6e05421f8c3ff01360fc27c3c54f140532ee2a4854b19753d7e8c091f495e318dc943476d8eda3d7c185831115e13de62a78cee8af312ac2bc436f8bea0dba7b8cebb00153da634c86d509893d9602c90969cff06b473f4f63861a2bea7afc30f0ed930262a1854918111ff635085410ad61ff27abc6b725861adc1df8d9884ab18ec12a4f51851a4bfa0edc14703b53d3e2b291029973152c2a48cb8838718cc0e14f418c6a0a4c2604f3fa62615445664f3d861e3d9a79dc4ad1c213ce627a8a209e6f024c1d74f35823e3f4a248c30b064249b42b581390922211a799c1f3005d3cc628283aa9e5f15c409e4eef9dde389a796c1331e57156c19e475189560cf4857851911ae1d441e087c49e5302542b38170821b15ac0864f279b7a37542b481331c393c9637a91389df31bcc9634ef5826649024acc1bd10d225644fc4c398ace30e274aceed1947328c6524895912a2dc444a832117951f8e3f1852898f7128c7084a6794ce15345c34a97952e154c2a68c7a952f2a6c2a58a9699473bb43148ca2936702d405d81c08e9b1d344d9841708463a52763cec702e53b267648bcb061a2bca779c8d71fb93bc60cb8ffa9ddf1a5c877409d81b2027276dc30f034a0d02646ccb31906323476d8c9e9ddb18ac3188cae9dc70c245014d879b0e19e45014edb88fa443261cc0950b5605cc1f98fa8897b04e425e8c391f553b66320809504d93b56184923a9d9748541354ec986120c1c5814c8d991a4444653458fa34a163a763d24b02e9072e31e81ca9d2708248a3474d8e9a3a4a1aac1f50c7e0d5274dc63d045d3a6637992509d2325a46cc4e819d020b02747c2c10d2e38ba745c2c10d2e1312742c6a70642250a6b9c5571ae53a0e47c815d11993a0634b84c89cdb18fc41b4e5d812a190413746f78dee0cfa72cc17f0361395e8948e2e9c9f151c94d4e4d809e2112498c39b1ad914561ce85150d7e1b5c36c8930981b159426546898d0e1a2428a8c0c9c4b083c711c5b903ae173a70dd2e304cd382e332866b21d9380e03c8e4e9b33380c3008d990c163292701ce03257632ca701c5fd1b3136ee68c856b1a55116e22d84d08a5b01bc03a8f5686e714b423483728c3b192430e4dad851a0a5c5ac4ab18d3a1a7c67e48b38a220eaa419d11d09911d8e1908bda8e9718cc96f473d9066496a259c4b900820e22258c6c70d3212cc258802e8bf30bb4816445b877e36d2208c6931b590c7618e874b1e92108c813437986360c3c3ba435d8aaa1bbc25586ad0ae20b7e6dd84e684c339b4699424788d60fd20edc4b301f9074603d915c82a348a48ad413d8956139a07ccef50aa2153c55840c5848e000a02ad1130cce43aa007cfe502a2003c47f904f01da01c48d382c3057e371415a80c521c246a4902881b1f22433c85b81d100aa03e499e811c81f300ec15a823d03e647841ae84110e4a245c70140c5857e0ad400791a7018a43c40cd811c818b0b0c7f28151001e23fc82780c506f23e440ad813d14d2433a062c2bf056a0b0c8d38151001e23fc8278fe503e6389408e80b3031e0184838873d1e15003e00780c521c2469c3b182c2818b003c0a88043a3520b0a007c2c31fca3e4401d81db203603ac0a8800f047a0afc15a8043209e056c07c90e1018a382a07cc1db02a2003c15f82b50086413c8d3823d2036098412b845b05be433c85b92130bf243c2007cfe51f2200ec0ed901b01d6054470d90e101c6003c85b82df242643c4459874523da03e408042df83420b7a70dca691f223f940ed8151219e386c07cc15b209e010c07c82be9c37090c0628fe50076406c0758e0b81121c9439181010c360b7a1bcc15100960de404b41db9fca406c8388151234e0b0c15f86970d16076c7c891a921c21d8e09b8e1b1e15076e0bd811f01d6395c01d815d018604048f88e0b0e460ccc39287690112022c96781b1047a)) (q (ReplayFast.packedGroup 6 0x11fe23c847f144d0d6e17886f106b5350e88683d91e3108ce1788eaf0465343e88583b0889f113c6c842af89260abc5a7435788c237f21a4c34906ad186677b8f1d0c323c522d3c04f058510e6379834d0872118c2d3413585d604d2686c98d0985255e4ab83d907963c22674c4d10585337e1158b3299b715442a18aca99b311e467144bd861612f2666ce2922e5255e78583d321ed0d5e1ad895706ad003e249800e906733ac2a38abc847f08fc6a545638a9615142a98ac0847f08fc1d185630c7a129c743804b10664c3c04b80b501b64dec8bf4aab8a8e15145554acf959e151c6864b0d961a16ec8e94ae9a5063b62568cae90a922bb21d2c3a50a9215445684bf397e6153c2a48ccc999318c469346a18d4237d265fc07b00ee09b265ed1bd1dcd27164e283071ec51dbe3b790cd0a86342a1d4c4a71d020ea48fe4b218a9e2c825f6c54b17d90e860fa8e1511ca0af41c883a123c132ee0f691fc91c70e8c6b945e98bd238540fa88e31ad6129c1d491e097830e548f04b4f956244f45e049c5969e2c1a27bc9cb09ee27121c9c393057d2fee4ae8bfa839316d40e44cad932a282c4534c81834a2f62622c4d123e530e69758e5c92bb395c4ae83970fad308e10c90de981325f475b811297f70b0c7268e5697e732f42a58cf297b732045544bd9952606b456949cd939a3a247228c6082a316d40a8435d8a1a0d7252ac0c114a91d1e0128746836703440d94bc195622fca53fca7f098b25742624a2f8de628ba254c95d09512efe2de8e9293c315644f04b2580562efa566c6d502e92ac62db8c228a5b01c4296469b8d362ac2546c18525451d1e00f87468adf05fc2b74647825e191a01bc17f006d06ce0bf81b2803301d400c45e99c2a17a210ace1504291f5e3eb82c2939b2a344e681ad15992aee55d8b0506122f3a55dc30d060e2bda53fc95d2141280e5018bd906162a42501c30f060e29fa4e9cebb10c126765dc8549174522ce3638dd1095638421d2ccf30a9a2aea1c9c69707260e923bbcb9f0a922eca1d2c3a523c11ade59486b71a1e08ac60446b78d6e08ac5fd854117f91dbe8668cee8d6f33a4679422f9eae08bc351c63f03ea173c34a8d6a845f08bc65d86a30612181c8b746a38c0e36d202ace0b00a91a861bb8c388d1f21241cc42f583e219f2117c60705ea1a847a7822e898b3a3c71781f90989023e28885651dde3a2c71388b30de606f48e4868f1f121b74047876e8beb26d44ff89a2845f0bd435b822f09eb0efc961425f84be2672117c2f5077e41e45e08cad09ea1a8c3bb822f1f9e280a117cbc1195a1a8c27a82f503c204ec35b87771406153c2fa839b1ada1de431e868d0b6e08bc59245f58bea336a350cf570d42344c17a482fa23a141c1ce84c68d433d5c3bb82f50d4220bc4e98abd188a13d473c8bdb140520be3508f570eee20bc65d92af20f120be17a83bf1959075e10581d70cf91dde17a8cbf0eee20bc0fa8778997f39e496d8b2299770efc17a4cb982760ee2244c1f909110ee61dc91e0988b181c6224cad8bea293255ccab90a9215445674ab999e2153455c4c818a822aaa5edcd4317b531162fa8ada978307845e04bf797ee2af42a68cf497ef15242a88ad2978317d45e04bdb997e154c55e4bb78a0e354a5d0c6970d161ae46f84b9983e23eda5cacc610a9231325c8ccb91ef233225a7c30917a529ae1cf838f23c121d643a8b950a9e2e724f6cbb70a922e8243ac54b0a922e4242accd9173a153453547e790ea27b233ec2b30581171633e85c48c174c4c79f8cee87e3377c1f842f5995a1adc17a92db1b3113160f8911c85eb182c3f386b705ea3662254c565094e3a2c26284a922790bd62b285b50276128c6a88e2f07da0ea48508cbb05ea0722305c7e70c161adc6cc8855169e181c640855315452d3e30587e717b62d3c3518caf1732280a5edc60716320c445514b998d6e36642da84e9094645ec1d492391976072436982f513512d3e3058fa0955f2d3c557854515912d3e2a98547198921562da8b4e904f425c1ac47e7999e4b6c413860b0fcd209e66785b50c16209c42a8b9909ea40425cccfbb195e07845cc8607171a2c64640854f1afd2e6635b81e10276308c592c2f30fad21563058827199e078481a89a90c7a181c1bb8caf1e722152413c60703c2182c5c68ccf0d4616d479c8b990de62c646579191104e4b645ed8c810a9e2c925edc63d1ada463c1bb8df519292e6658c8caf1cf632742a48b259dc62fa242acbdb0a9e337c5928b99188a21545fb4bdb9b0e2f6c183830d15fd2f6e587830917b53e1e31e918e995f3e1c657862f16313e860f08f4a9f1328bc3c091c89f0f18a431a8b169e97181c5c64d438aa2153c5574cd98aa23d2a667c6b71b3121561158854997704ec5b3c3c123c12cd631f81f50ba92ca65b38b290a862cd2611c3951ad920be2fa882e975b012c0ba482f905e3f223bbc5f50eee350c3168cda969f0e8c6b6493d927a0e62438c63f13f920be3148635169d1dde314863319b115ce65d8ccb0a9e33c227dc4fb19ea152c65f44fb8a92333a222d2e719ea13ec51841e183c220047ab84450c7e18f4313857302761ddc94c86070bea34045268b5119b631c435084f5061a3e1a3bbc6d30b8e22fa222c573195a07847ab869b0d6a142c30385f51a02) (q (ReplayFast.packedGroup 6 0x48e409a82f11b6a0ea47a684f10a320fd47b687e114b629641be8a5c820f4a0c133408399d2001694f8107000a020c74c82f500b349ac02c42f5820e020c00286f3010a15847488e99054603648e44083800a020c1aa82f4855f0b0c0f9920a810700141da8083000a0bd43eb802b169e00ac1578021020e00144ae85190782139217ac005076a366215ac3090f8e483a083c00524224a7c0028107010a0ad417a81f51b310bd600282f5056a206c8b942f5800a041c3798349000a041c379882c856b001415e868b0d2e1ae446842198daa1b1c369800b2592113a083c005076a4a7c0028219020e33341614107820e08641ab800507820b0c15f82b505e90d5e03d8077010635e41ff42198726041c002835708720b0c15f91a9056a0864223836d05e910e600d807700fa020c2238e150efd0ffe1ff80828727041c002806307250ffe3208dd8820f4a7c00283b5020d0ace85e90b10dca42ea083c005020e0afc0318219144a4732083c3ff000a0b0c15f82b50566041a1ffc00500c60b0c15f82b507fe3662083c0050a3213c408383c106aa07e4041802e87ff44f492c86db094d0bd689e8d988433169c9044005800a054617586c719aa002c1a182f725524a4a002c2f105ea001474d8d98800b0bd40028567026a0bc41758db51bae0d441a7815107460e541d3851909e24784703816f058210ec46b81f11d4e08643d7822f00aa294a0a8c63d0ace131428c816f11ae054217ac00505ea0d341a78db507fe13348bb84390ac225a441d8e330aea15c49124439800a0bd41a78db507fe133417885190871133653f85cb106d10e61788135000a36d417a83ff09260d348cb9177196e10e415d81f90432139221cc2c12412013493488d5081a46dc0cc92a487ff001417a8db5069a1a8c41d83ff1c6615848a98575239205bc4d58bad087105460a885cc85eb00141758db505ea13346c79153196e082c2e5888c899b0bd46da813505e2133415d81f903e217240d991cd045e18242fb8d46899b0bc40028db514fe1464175813505ea13c4160917724120134667822d254a15a473f8cb704723db42668a4115e6260c58d44cd845e18245ac42f59b6a00141ff81bd0ac21bcc77c915302de25a4778843905760bd42e38a2f1c66133426a869888730b044e98c1a87ff00146da84c5026a0bc428c849308720aec0fc81f1043213248e642f59b2647220a7c8b31f5d00160028343029e1b1c919414f800a04d40a784f71b6a2d3c31e83a705ea0ad410c91f903ea0ffa2ccca270cb6130a27bc14f000a0d3c6da8ab11f0e3d346b691a90b6a33544148446829f36d4351814e868b07d434a92d6829f053c1a28db509ee0aec2e4899a89ef053c6da8005069a04d417882eb10760ea433e8519041616a426cc65b045e34321a2cdb5166a36d40a78005026a10e415d81f903e2086426c8835068910e624b8db4829f001409a8db50872053c15d81f903e207d410c83ff86ca0d160ea83c4829f0d1421c8db5000a0d3c1a6813505e247e436d863f0b5a0ffc16083a90d2e0ad42788ebb029e1f841178aa50c122b821a2c4391b6a00141a286db23f207d441d44398872132409a8db5092e0aec0f881f904320bc48e644399b6a125c0fa883b00090d1621c8492800b0bac6ef800505ee206c154c21b055106fe0278d0e800b00146ef82bb026a0bc41758db503f207c44c78e9b043214642788e29013e47341ec89d7156220a204fcf0104363baa002c0051002027c1a28db5037e1b4c346878d001506fe6ef8db503e207e4002809f037e200415d813505e208646cf84e50b3227f42e3899a89cb47343df84c9993e0f6c1e783d51e2d11fe18e81230fa1027e6ef8db503ea0bc415d82eb103607e404f8827026a07c410c91cd045e272417cce8310b107261e8896a800b0bc4002851909e2377c0e4810703f2124c8e687bf193d072617880050a3213c417c8ddf057604d40e481f903e208662da81b283930bc4002851909e2041e2498920800b377c15d810722da07240028219072e0f1210cc4a31aa6132436a8d42800b072417880048393377c08382bb05e245b41a283c1245607246cc41079bbe0aec6da882708fe172408383590db2266c6a8410785e2377c6da81f5057607e404f882703920bac71484a308fe17248e68135072e44f407486990b96124c25a8333068e25c427284e10432216446688f9020e057409784f713a911fe6ef8db503ea07e404f82eb0576209c0e48e29094604d4178833309921b6c36c925906b244f418980e91aa613a46b98493096a272c26d84d30433216446688f9020e057410c847f0ff9272e32d8a27204a32a24e4c5f715b9209e36888269243097464641b39cce3cec017410790b2233447c815d0076041c39c8723239e1da491e8eb903663ad23e8c7d112423fb210cc9c9024204ac7ff8219200127264e48fc304323efa4e4cea3024a08647d347fd939627543fe89c89bbf0bac33e820b111936d61788d988bcf00ac1d843a98bce0ea2646cc9f1919350e26c8e04999f02b46ce8358944728843038a22991b333c2498c8c993f350c1e583d31e41320e6598c8308fa327a6c3c5650ace09726bfc1eb04a932a66588b1b19062a946598291010e19247c54a419e962e3a512c49312ad11fe23f8a4108f62892513ce6f1951) (ReplayFast.packedGroup 6 0xcc41ac80ad0de600141f283bf09c63fdc1088a6f1ba50cc613f87c105e6001409b81a301be2024030801d16da32046e18dd311ae202c6e083bf066216947fb8a6e96db09fc3e082f307ce001213fc1a304fe364a3e0c7c116da364e879812d1fc52db63e081a304ff136c13f47c196da1f04023806108b61aac6c985b51f81364e26891250d5604dc0d189cd0d7e1bc46da49cd87ce13423e0c2ed16da37546c98db90f824494033801f0416373a3e0cdd51b2636e41f68dd90b862db481a87c1139a0f9c66c47c183461f026ecd01f023e3f9a6eacb6d0d5604dc0d186bf0dae1bbc37889a91b6b02b46da4dd3a17e04b47ec4dcf842e374a5b6cdcf16da143c66cc4d119b1374e7ec811f201d373e176813716da370e0d18c8111ae05b25b6c9af16d936fe84e812d1fa12db60d187c116d936e67e8811f20112db66dc89cf939e2db40d38c629b27143c03480670166007408e487385da364c640887311ae04dc6e089cf1b7317c45ec4d939b2636d64e685fd17b121ce6da88731fd536d609681311d493206640811f024e3faa640cfad025a40825eccbd9034e32026c9c6ab0b6a1afc36b86d113520aec34c8d9309be34326c9ccd71b1b0f844104c819902319a6bfd06b0436418a136c6d705424cc46f6826c974b2e942a48bba9afb0fcc430473f9be61cfc6c64d7b8d3e3d626b9c32b001535564f2822b140d350e27084dd22cd1b1635686c4976b114c20b874893b7350c6aa89da92f33a9c4bc8d73176a04b47544d7392f2373c74e4d55852e0a344f14b059aaa0a5c1488b049aab2cc41468c509a870a441468a129a1f343c77e82232129274e14689d29a1f08841128edc9a1b47946e9812f02463aca5e7c175179e05ca66cc13700d2336416080b301ba156c8e84ce58dde44b22f3c01d0bcd337e4638e7485f30be43254cdb8c7a44aa66cc137219601a266bc4d12472125a667c6d9015a05cc0c68ebe999b2c248d18b3e99770a348ce4c8f83ea208a003c65b000d319631f927098ab0adc017873d1c6a0ae24d8c9b11af52f3e0c6923e9363464c4d8450596b22b8412a8ce285730ae465d42798a0a09e25e0c98d179d2c864c6865b1fe516ce2d98b62874f15ac6474395872a0e9c15b4af18d3a2bc2555cd370a923422326cd070a9234d2125c97d02260ddc1f9864c818b319c2a48c508007000c062824b1fb5187e1c685aa8ac7314c2a48c6889ab187c5908b2a889f113c69b8cd9196507960f284d486af158c5e08aab06ad312662a8c48989f313c2a48c64997712bc6df426b80f601dc1354ca98a9e312a64fc07b1b853126624854118952b3604a86f3225a06f45664c8d91ae139a5aed29d0632091408949e182722d72262c9e10ab215c46aa84c49907320c2a0854715a5320e688854d1591306e79a82cc897f0e0425f4bdb8a3645c25e7c56920812f361488d7e9783158c5ed4b73803e32ea555c54115551a263448514849318cc12447e38a8e1f8a5b6c3331f5111761488254852b0a5417b40ef88ba03ba5afc63b19892c763498e2e9637002c1a1823695e706f42b0816e95ab0e7481a4a8f8aa610a2109d09b2162084c86f4a7d8a1628ba1f4c6f307d129e60c48a8e94b729f453c4a59843a42b2521cb430a922cc21b4c3691071290626785e0947f38ec6994a258c7a173a48ec3691239275e1878db8939336b463c8dad1391274e18690c089ef1a7c27b8e489073459c41c45ff8bfe339230fc54b0a922c722e3d1dd0a3a1a7c3388d070b8e187a12fc04b04bd023e04780048953141c25449cb860e375248ec91d058127261488b1091c730ac2fe8c1e877312241dc44118d2a10422d6c20f1c524b721a6c34d091616b211fc8e3047d261e6958ad9035231b23a8c55b077e1d4247ac8f5152a0c2c5ee49839c3218ac7234971982e319c7c08bb892d72b742a98cdc8f0f1a743c342f585ea338a3bfc77f1a7d25767aa8fb30005248667e84ef1a5523d61878307150523b67518fc31d9a04848004125824a3e92470c0c51f9920ce41985510a862b2246dc47d11d923562a48c10919b305c2a48c0491672f4c2a48bce913f153c5fe4859a1a234442a18cf4906f18dc29a47d1913e261a077c0ef1519163e0d6858e87ff0ffc3e881ad15a920b6768812120091f4650a83ff15291d3618b831b16d90c763e8874d02420c72413cfe71e1e04ac83a47fd98ee0c3c56f47bf94a219245294393872627522e5c68b0b951e363c6832106362f323c6cb5f062e2dca3bfcc1f04562d3235cc3a717811a2e184830d17b912b625688e08b972c041838b108b8f341c66f8c068b4f39a473845198d8e23d2272cc79060e30aa1d4c3a909ca3502258c021005a01f42588d9089ef33dc684847d19811396318863719c513569888268899b336c6768547157d13162b88a3e894f475c18b831b16c1113e88a8c828873439c10d90be87ff069c0d28c68875318cc3188cd68727290c0d48a1486fb43f41e98f1286af153466143558d3a1a7c67d43499afa294a17ac3811a11099e36c835302e108e631a86391a81020e5ac8d49185634dc5e483251a110016002823901061bcc674806905d602cc06e80df1c2508e600281358d2213441604083810600142688067003e01a48de80df05821a5c3458107047202cc06e801d199e236c01080e1016a)))) (q (q (ReplayFast.packedGroup 6 0x4b8c8a892c2895b0bc436684ad0c022e94353864d074a0c84262813325721c0c42783991555131629f819107d204a404a8172895b04a435182f1084b08bc20943b591aa2ffa094c12905e303cc1da82f101e50fa607984d50a7e32d436381f70de225a43058b9083ef08bc45c40f381e60fa40fb441399fa152469543e9832208bc45c864102861b1c79243a5980e152460c41f781e604a61178b330a922d12079c0f3248646345688a430d9a0e9418a92e90f4a448c82683e881e7109429f819103ee374435186cd095a15cc0798b95097a268435381290a920a5c49e8cf882531a9c35186cd052e24f469340f38bfa03cc2a485eb0c0634041df812881e715cc2fe80c5032207dc29f8dd1095a233418a82ab012a435428d81530d921b343538d330b6203cc3d292ff244617ac14281a31a5e184472e8bad0d5616ec97184c481e7448c93784130dd21bac4b880f30cae2a322b9c19103ee14fc6e884ad0d4626742fe877689f72dd42a48b78895b025486a86c70d5e232415882ed03da2f7c157840b0b550dae18a8612868b30fc6548c4283ef13ec3058b910c7e07dc41085f10ae507de3058b91249a1b1c29f81911ba20d14380858d03ee0dac2564701964a06421a2c60b068a2e420fbc3ad012607dc63246138c26227c5f846138a922fb2305c5fd09f51626190831b1165131638085e2897b33ec2a48d28884b2ca442c86a30bfa1dba1fdcb5d1cba485430843e99682152459743a595ee152457d41918322182c2fe8bf683230e94553863d0a7e0fa40c88ab30d8e10921f4c60717ed0e9654383e910aa0c6c35386cd17ee0a5c7dc864907490fa61f481e103210fa65fb83e90bfa182a1f4c53f15662a9c48683e9072b18f435786c7104216d41ca90fe87d32fdc2f88ab8864f1aac35f432597b23602114c2b70ec1044e2b3811304520c9a156c63311b5021e0438c24847f0fec30e4087811a31cc18b832503d2021c56e823f16a607ac69d8a7f1bc2340c34f8d471aee153c5128cdc810f054c1f4896b097a1e9c0438b531a8e0ab46f38d3a810f12f43d3873107d233740468c73060e0a3431d808704a608ac6a244bd811a31cc18b830725d2351a1f4d2c307d20ab45a943e9864a07a40468c73060e3d440f587a71a76352c6818f670c5e3512156c08d18e60c5c1838d4725d21e9c2f48d03055a3d9a192c23f16a60234639828d1ea21e9c398824f1a890b260d382c8855b18a46a2408d811a08fe35192c2813b15042c4408d9a8e0234698823f19ba2d4c1928add010e0ab40028a4f0522069c1f48d3b073a12f439f933d013a499c6c144bd88ba07a424b43e98d3a2f3211fc3e9055a0c9411f42ad864a2b740468d310a9a2d4c18888491786340c34f8d470c6a0ab461243e99a8e17f469d42ad8d4e0c844c68de8811b00149608d3b055a340c4248bc30d4e0c9456e8b53184a0aac1908a4f01fe0fa468f84bd0272023490781271bb90fa628584ab098a0edc1f4408d82720234538920e864b2d4c192830918490c965a983250c263374424808f1a06153c34f863b17861a9c4a58bc113f1252e19288e18a160012192cd3116a621245e180051a8a30941928f4f1a05222e445926c90bb3d3c0024849931a4a6417588491a8a309442e8b530456196c869485d83ea4b0a424d21525311f5e18b89d28c2706f437986130009165602287a10b291e2629892a68bb31a4c34a80fc8b33156442e45258d3e129c7354003800623821a5c07306950aa628f8a8c80b300842928059004214942cc82a905ed1666016820a8a4b46f403280b501c2471410c432f95621f5a109c129045e32ca094c2131546001461d89af02523272109c3fd042504a61978129194a1a7477689d6842726bc64e8c8b0a9200144d78c9d144230ec0d6832f0252329434e8be904263bb43ba4213860e084a197cbe9062e084a094c1291441084e0028c3a82530cbc5c6800518762fa4195830702520a14150880703ea18fc4d48caa8253001461d832f171a0c6c09490df051a2c640fa863f135216b4109432f800a30ec0948c8f16320a841468be9190232740d690691fea46d2165c6a7059621248cc42c989de26c2094c94b05da1ab429286d70da21af409485b51352208415d81f11cce2f7a094ccd7171a32ac2cc82051c4a001461d8b8d063628841648129217e273485642c986563ba410f9088825317649988129065e3ba2094c12902620b243c4833e8bb342ac77281291c1e402a2cccb8d195608145108005187607d471484d116320a841468fd5215a04bc772452585da2e34353800518760c6c3568a210d7e335c51c89af09d2322c64e869f035a15244a1856b192a1b1c25585d9252216640fa8b19144e14922ecc005187616d496d85d9163226a43138f4499030bb404246a986421aa25b6c3210bd929be427870725d11a3e353868f059527368a582a6901732ec6358291161120261468b3a8f8341b410d906483df07dc0f7802e85f30be410e4331800a0bca10ec331044a087485543319dfa086c774427f8f820cc413f82210436202422d89cd1ba5202684482d91b711f063e0833104fe20240d08c8105b2374c10b8dbe90131f04873812d1fbd1f061f388831fbe047c26d901486b3085c84a433184fe1f04179800507ce04dc0d18c8111ae370413f87c105e6) (ReplayFast.packedGroup 6 0x3dca019c0d1003600cc6b087190e3a498429c808b0e52055c20a80d881e7246453040dda2e6295c46840d78e3a14ec27f40aba5e2105c1af89510e31006e055801b216e02461f280908037006c09b80ab9fae02ac77340d59b4e45ca055c121025e0cbc806401b8156403400d90b902463f5a00dc01b216602ac80683ed1dce04847eb40ab815641840c7801b216600dc06a811d003a3f5c26d90b9025e106477340d581aa02ac83092130276006c8598fd706ca136c11490b9009204bc773408188d6020206ac037003642cc5719172806311141a4401b806e006c1e383cd00d23b9a00dcf7308460ddc23980ab20c2006c06a803124260372018c0ab20c2035c77380510846031c0379213216203cc11e88410e5649842cb87490afa4bac018926702ee4c2413d825711a100c6055906106a608f442087212162035c70f81b724f6044413d828304b642f436e92d308d6059c7eb90bb216a00c481d4111a162031c03780ab20c200dc3888111030e060c85d900d207611a407a8577249503ce01b82a281bb42c403c807b00fa40ec851844705f6241a06ac01b032100fe26d900c80373dcc06a801b008e421c7eb85c30122424c211803f0156418406b80dd0f6e0f9c1c584b92171037621180c70156418439287cf0fb212040a9815b0afa0b7481d40d788ae115485e92d32175035601b8060817f108c43f40ab81e63b9c7eb812d217202a61f38091806e01a202bc7d3207500de01b80a91ee500de05880b5006e015c8308da3215202448b2405781223b9c0198057217200dc1278143216e161c76b81310e321c74930853902ae40ec05590b30226105420e80d6815702447738057217200cc1278ed70e3249840a190b70846044a048c0d501ba3dcc830809102ba3f5a048c0d51ee6050c85b80912166108c02b90b901ba41842c38037049e02fc3ec87270e5614e42cb848101561f5409380e389c64032048c0df2152093c0a190b707c2024206cd03b01af1dec85a40a981aa03640c840918cd6084a02bc4d3006f050c85b90bb006e161483080dd1dce038c0944037a17600dc06b90b506da015c7b980d501b242a413b8271217a428c123809114d223a202bd0bb028642dc22a80a90e4a1cac38d8597062a42a407180df00ae3b9a054d0bb006e035c85a836d01523b9c06f80dd2152418413b90bd048e105408940a981ae42d414390a901c602a2143c36d04ee42f41238415050e1cda054c0d7216a02a40a190b708aa093c05f80570e2e1c7c3f785971161015e830803300ae093c1a240d7828642dc22a824f01ae1f3c3e6871b24c20bc485480d901c6037c7b990611dce00cc1a2cd611dae0d12178c143216e0bc47b9841d044a3b9c06e811320c10bc614280d522e5035e1278143216e02fc240841d1ee603645bd90a8806f050c85b90bb08aa0bc47b980d501b2035c85483151dce41840a190b7049e02fc01b8131068b2524197c4db217100de02887cf0f961c6c01b800100bd0c56127814316f642da178c143216e42ec22a824f017e01bc18a900d00a606241784315816a02c418a906101ba3a340c84315a17605fc0378143216e115412780bf062a0bc6388853d0f96146c2408415083a0bc218ac1a3049e050c0288ee7062a0f9c85c85a510da04b47eb4315927e136c2d2424f828642dc12783d52171093e1e38143216e02d40588e1f07b20f2c77390b301be035406e804906ca134c8548f7320c20f1426d84cf217619ac2c2817f201a014c18a8277217a176c8e9824e862b050c85b845500de02fc385853d082a107428d82f1a2e242d2127c275238a42c2121c15d100a48f20fbd239216506468b290a8807b23cc01e823d0486421c53490a2828f134c85d414381c23b9c0738129844a42a2089cdc71fad03ce0958fd6818b1a74318849c811b03cc0a1808d018903ce0a380f3025208ac089828d0e2904a60a18128828f23340a1c0f3022602340a188b32286051a0a1c11301e608f429f86cd02860a4c18a871506721adc3d392f9128a3bd490e414382260aac079808d049e16242564113828603cc11e811303220c5c046832b0542267414989ed045647a486341918286023427d4143811a03cc11e82a1032203cc0468c49051a08f435b822f068a050a0c8c19103ee233429f8dd1045e0e942fe83b5072a17c41784191865e064429f8dd103ee04a42f883e906d60e542fe840886d70784326419181e60a340c881f7047a1b1c04682a104560d1437a8dd706d6104c555436b8bfa10921a2c2ed23d24312197c53f1ba207dc04680c5045e17f42b18b9505da0cba127c08d189d07de0fb80f3011a0d1414686cd049e07a4464887506d60ce43d392f90979093e079808d068a0a345f98613049e0a3c3d592fe897b02341a280f317e62bd4309408d845e0232256c22b05fd104e30084bc811b259c45c8aab000a17c40468e790bfa104a17fc6490d961b3417f85ed0e0619dc42783988813349c2a48cf887d334b42a48cfe85e330042a48c12828f300c2a48c14825334142a48d3282272d842a48b6481e70bc425680f303c2050a079c53f1ba2064425680f30d8e0fa409480950c821a8c28c84090d261a543438ae922ce08ec30882671056044c0a38bad161a3af2204c3e9081214fc0c880f302520fa46e883fb0d460bc42bc927b0c22)) (q (ReplayFast.packedGroup 6 0xf8405f40178102054c1b684670066010c81d8057217606147eb80ed00d63dcc85c801b0f621ce400b813f0a360fdc21890b70d8201f2040c06b1ee600cc02280572176010c81d90b91fae006c01b8099086210cc85b90b30792160425c84ff1fae03b400d87dd23da1ec40aa807c8067015c85d806b1ee60fcc0198111010242da03ec74320c1015e02b806b1ee601f404a8fd7217210cc85984b9008210c485b83c9086e10d420a8043207603b400d80c7210e035c3d887410ada170c1c540d79fae00dc70f80d6818f015c0358f7300fa02547eb8437086a010c81d80371c3e46a406380d782aa41840c98e0c818f42a40358f7300ae10c485b866b00fa02547eb90b9086642cc25c9033157901f67eb90b900d63dcc02b8433216612e40208431216e0f2420a8043207603b400d803700fa025c0a987b10e8215b41c585c1108a0b0a03ecfd72172006c022815680af015c010903c80af015c859837308d23f5c021903b01da01ac7b990b9003600dc70f809902a61ec439c801700fa41840b58d91164a0d8428d813f0302060c80690b105b608b203ecfd72172010c81d80ed02f21b0406390b680af01ac0988f72808703a406b90b700d63dcc85c8fd700361604021811302ca41840bf80d103621da491b8d59201a065403e83f3006e015c05e4113808601ac7b983f301ae42dc08890b90b0215a47eb890b086610d4859903309722ad42d186ef01a72afc3038abc808701ac7b983f301ae42dc08890b90b0211547eb801b02a6242c20a8433216612e41e4804309021cb43e7404381ae42dc0358f7302a6034c02190a882233b9c066803281af01ac7b9843108be032e1b683f480d742e47eb807f007601ac83080c302ba032c00a90bb01ae40ec2989141216612e4088900d1e6a15f44c041119bd6244c4c040d780d6418406590bb1fae057400a90b9018f04a40ce825680d70fcc06b80c721763b9c85c806b145640ea035c36d01823f5c0ad8647024601ac85940d781220bc485984671fae42dc00a842302a6056c81d80d7201a03cc074ca2b2175035e0c68deb22be455c07a814b1ab9032e1f980c71fae00ec85c801b006e030c0bf815d0b061d9c00a841507ca4c02063cee7018200ca040c431260e0f9477380cb2152097c4684033806642d202bc467216900ce85c8033216e160477383d700363f5c01a805f02861c7201ecee7217242dc1eb8fd7003600d402f8717239e3564806803d0e3e165c2c08455036d00f67eb818f032a015c8304033a1723b9c01b845f006612647eb8035003600dc70f8415086210b4215842f1ee642cc1e8805f02221c640a9815d02b64984830903b1c8620ac01e90a8809f0f4401fc4b9143100ce773803700660f7451d40338afa42e47eb8035003642cc1e884b901ae017a00ac34522e60d147eb803f01d64034089834505a208f477380150546013c7eb803f01da40ec03c80eb201a002407490b7018e00ec00d80370222358420a841d0e3642d41b38eb70f12076485d90a308aa00cc8308081104a42f4858818b06950a8e00a82f105460b467738fd7007e03ac806801b02260b4201fc0151fae00ec00d803f00d60d1477393051ac10a8e11e8037054623a21a2c2f1002902fe1b38dcb22e100fe01f801500363f5c01d90b7217242d420e80bf1dce0bc601b8ae2817f0f5c088403fa16e031c7eb803b003600fc77380bf216a1e1439440bf8116005201fc3ed002b42dc7eb803b003642cc3ec87250e4600541e4803e802b42dc85987d90e4a1c8c00d8fd70076005401fd0b902023f5c075803e802b1f643928723018e12e43d88015017d048e03e8fd70076006c6b08111082a45c43c4851b024640ea12ecfd70036136c947900c826300dc219807d06ce0abc6db408b9fae006c03584d309b642ec8068189200e45ac38e8d6107da3b9a019cfd702ba1614019406b878e00dc03582f1026101ae1e3803721760974035808a84bb0f1c1b38467006e09748b8851b0a560d1451d90b6868b3f5c00d803708e611541a2900d14f2161423c80f320c23dcc0b289d8868b0f1c26d81131aa201241d6425d878e119c01b8415085610cc7b980f3201a01ac08940f39fae006c01b8189200e1d1470192611b8e4182045cee705e20f1c7eb8035003640ec12e8415085610cc85b81131ee6031c806815b01e6022a12ec7c506ce45c470e833d075a097436d804f13510c56117844e85e30f1c01b84d321720f5c85b9141085614c48648f0282473f5c0ad80ed0e2e1c6400b9261024604fa16ec59d0931048e7eb815b006e06140c190bb216211a44298da702450a1e7eb80eb02ba00ec00d87bb2479096e7eb84150862371c7b94257806e47ea094c1791fae03b480681291dce03243ef86470ea642cc09f851b228104a68068fd701da006c8df90b30f6204a439c424f819e37da123c51f0ead08a620a841d075a01347b941b7827600dc24386650f3642f20c8cfd7003606740c98199201a418481d81551061061e1f3806882ef4bc43ce8bb482af3b9c978871923da385a01cc0391dad050e29d822f0a0504c60358ee681bb0f8406e4129a39e2982093d1bf1dcd00ce060801b1ac200cc38e90bb0a723962091d0a314aa42a2090c3dd1b3d044e85b8ee707ae0cba088cd610182203a06ccee7003635848b988d12352) (q (ReplayFast.packedGroup 6 0x359200cc3e5008a40340048569002e3f5c00c80ed2076321485788fe80330114806806b21520bf484380a70146004c859800902fe005c85a8fd7003600dc03d90a304f609f40e790b1217a00643f589390a7201e403b857d109606c203dc045201a01ac854807b00fa42f414190b103361bf203ec017216a002422c8fd7063224e40ca857d20760554154406b806e09d413882772162428c85e807b0fd501167eb923d008a3b9c14392951ee501168b5871d246e1da40518fd7002642cc020800902fe006c01b805f078e118424d857d00d606d2009c00902fe3f5c00d80130102403491e92370ed20114051807c808b0024040900d1fae03ac02283c7002e42d422c817f00ea006c6058ddb019242a44438ee6810301148df8ee707b60cba03ec1af00d70ccc144881f21510116022903b00f201ac0ca80370df101ae7eb801b201a46fc77380350192017c54c8716808b002400b90b51fae147c3e9812680273f5c0a9815d18fa3dca004c017216a3f5c85d81472172002422990b70026011477380351dae1c5c8e784e3247a4032022d0bb028e005c85a800908a642dc1f291bf2166138c01dcfd7217212e400b90b50036403407591bd01123dca009d0b907b63b9c8df83cf216500260a390b900120f6c77390bb01023dcc27182872019002600490bd00d642c40be8147217242ec00b90b500ea3f5c01b80131dce00d40648ed701821c6438e827504f6498429c90a903a200ec0c881991ee6161c81d8259216e055432387812165004e00490bd00d642c40a390b92176005c85a8fd7006e0114045807d04ea09ec85481d103420664843903b01da055400991bf2166170c1af881d096615b43a040139fae42ec00490bd006e01ac8588045011601f413d81d1033240ec0aa80ed02fa051c85c90b7002a1b040098f72811742ec02980e2808b42ec23881472172068c7eb801b1c3e034406180cf216e3dcc8548077008a0c643d081990f1646fc2ca90870baa46f48598db30b861fcc25c8a2c80fb42ec00490bd08e201ac858817d028e42e400b90b500ea3f5c01b93090e2249843b2803b1ee601dc03e815524aa40ea03ec17d002e42d403a930924c21c443b2803b1ee649143db801b0f6a093c3ea857d215242dc49c83eb00fa42ca01dc17d1fae006c0ae8015122e093c0d7823d21520ccc6b3400980d642c40be81472172005c85a80751fae0a0c00490b301163dcc01d80c3002a02fc09380c180a2030205fcfd701163dcc061806b21620a0c0be8147217242ec00b90b500ea02fc7738051248a1f7c07140bf878e00240fb408b801242cc0a390b9017e022c01b83d7216e10ec09040bf80d642c4141817d028e42e400b90b500ea3f5c05f8ee700a200d406480c1a3823b5a05fc009002742cc1f091bc801301ac858828302fa051c85c8017216a01d47eb801b06ee12e401c8ee70026014c004900d01123dcc04080bf082a105c48590b7181a0f9449d40bf802e42d41af8fd70082006c1c287b30f721c240dd84010206146c0a981551cee40ea044c4210e09004e00b90b500ea051c85c806b216205f414180391dce3f5c00980811ee6030c21092f72611004e00b90b500ea051c85c806b216205f414180391dce3f5c25c83772176004c06880c3019e42dc7b990a9008a1e841f282fd0b22421c2ea84cb113101f600b90b506be3f5c25c804109660e142e1841504be421a009c017216a01d40be828300723b9c1af8fd70972010400d9245261227d439187b724a61d941c2841508423dcc022890b0136054c11e824f0f6242a40098dab0462428a01cc05107a203248e0803880d7051c85c90bb002e42d47eb8037033e01ac2318ded214601f4859804109720d7c0448ee700a20f4406480390e2e1c6438d87090a6e0e142108f7300ee1fdc85e834b080e05e40bd851b2076321480640899fae051c85c807d216612e485d8017216a006c01b8089217a057c3fb8f7300f21084382809981da40ea044cfd700fa42cc02090bb033e00dc03584631bda428c0a381a3002e42d413e8089066a01e403b903b02da22ec7b9885108421d52044d0a9217242cc1e7866707ca084a03ec06b024e051c85c83db01923f5c01a90bb033e00dc03584631bda428c0a390b91dae1c64930807d1ee605740448a55047a20ec854407d8e3247b438b87731fae00d40cf803708c637b48518017216a006c03b878118fa1fdc11e8153217a08c4009810080d742ec00a8f73006e01dc0cf9376802b3f5c0ae801480af04ec01b866522ba42f2021c3870e3e165c2fe88ee806711b42c983e30935005e00b8147008641840bf80331ee63f5c0ae801508be030c00b801b006e0f8c26d825d201a1d1412192610afa096c24a403380ae10c485b804320c201f485d858508aa034420a80332166006c03587170f964bc4240808b9dce02061e391bc80fb134c00b4057802e134c021906100ae42dc06880332166006c85d817f0b0a01f40d8815312163b9c978806b0e2d01f6035876480af005c1f193068087005c01b80431ee6015c22f843105b9015e85b80332166006c035871725e2015c773406b802e473c269825d2175010e0218057806e061c00b4043806642cc00b801b1dce030426990bb04ba45ac38e93508067005c098808b1ee5005e0358f730066011400b90b30866) (ReplayFast.packedGroup 6 0x5b46d78447002d00661df84af0032139c1f2861b0056008c023801323c203f44e8822f131a021c32d81370342006c02a8b21210240a408f8a528037111c2f88ce308fe294a00cc3e50c36116c1df81e900261a1c10384e10b9a35b42d286db0c7e026c0ba81a1002f196c1178087131a005c2f8821b0692430a00bc4f70be21412009c50f039a1b643568013002e04f419e85f911ad005e00983b7039a1b5c35686f10a1e1b144d780170032139c8ad84af0b9e17341f082ed227a043c47881c712f1006600b850f039a1b5c1df8cd5076e1b4435686c509be32142fc929100321a5415d85ce80330734378850f0d5a145425389af0fa20c4c36c86d10d32006400e810f05821a8c77984ef0b9205041f881c50fc2192a00cc5b91b8a1b6436886f1045a2dac2c6816f20723dac0f7804b05420be200bc50f039a1b5c1df8cd500261ab428a86f10d8a26bc176832b00321a8c00b82a107c2389410e401985da0cac32d808d038a00642918a031bf241f483f801b0cc617c43ba8c6e803734842b58d3280330714176832b0cb6023400c911f064a37e483d907720fe18342d382610eea437200cc2ed0656196c32481c5220e441483f85f110e6160c51e40178d8a0bb436c86d70de226bc2e68ef322b5004e00981f9002607d40e686d70a1e1b1435686f10da20edc26e80131326173434a8d4309c60efc1dd86d90a2a26bc1769291002e429c92f802f0bb2076c4c0814107e20cac59181c50542196c2b4808d111e1db400c80e10036148c19286491d62149482086a70d4a273c3f3401b8f8235fc3e884a709de043a00cc1c505f1005e05b81990bb200ba009c1cd0dae47e2004c009006a42ea004c03b2166004c1ee90b7002e42d400d841d1ee6013420a800920c2298c81d80191dce033401c851f007900d60049061027600dc0c993768037006c00c8ee700260f1c7eb8035007642cc1ee90b7019a017c38f8597002e42d422980392172002483084810906160485d819300ad00ee01c90b900260f1c7eb80191dce00d40049061002e42d400d8e1f097202ac85b84610446421c01d87191ac203647b991730eb6097c140843e80773f5c01c90b90972006c00c8ee7002e42d41af8013006a0f1c11190870012418401b853723da0e1420a84211ee63c340a9816501321ec201cc013078e00647738017216a006c1f183df216e42cc06692f1082e0d7c021401380323b9c0049061006e004c859803907a20f3401f90b8807300e485d801321660064773800920c2006c01b803b04ba45ac38e92f1007f42dc2308da08077004c8598fd7003642e46a9803e8073004c85980191dce3f5c00d84d309ba42e4263804e806708bc4c6401380323b9c0049061002e42d47eb8037002642dc2308039201a00ec7b9804107b642e4019876b217610540c4825d01e61d1481d921f048d01067eb80eb02760064773801b1ac21c5c8e7927d25e6062485890bb066a45ca01dc43b1b3d00e609d8019001241840c784e300720acc18c91728073118409d80190012035483040139fae006477380350012418400b90b50036114c06683d900be1c7c2cb8013201a063c27184db036e42ec2c090b88027006c00c8ee707b23f5c01a80cd00be1c5c8e7801280330bc405490b9012242dc00b90b51fae006c859804106be0f2420b84b9070a1ee429d822f0a0100563dc81bb0209004e9858a6125e60b1481d92bd216100260048013216e161406880151ee600e48598037007610544ec8153003215a40d18017216a3f5c1b28229096a159458f816f190a403479a8035197900ee00980151ee6006401d8051197900ee0048013216e16140688017216a11640bf80751fae006c01d87b502a6055481d8013216e034400b90b5001211640bf80751fae006c47f8045201900ee00980151ee600e4859804d003201dc01b803b201a01ac85e827700a642a2035c3650f5e11bc35885db102a137c2e9403b8026002485b858501a205fc00d8037007642a403592370ed24ca40da406ba47a3f5a029c013002a3dcc01c90b3009a00dc70f828304fa42c48518dab04b2110c22082a480773f5c0048013216e16140688017216a116401d84850f9e48dc91e403b9fae03ac0048013216e1614068817f00360a2c0da8769246e373201cc019002600547b98009216e161400b90b5003605dc65e40198012004c85b858501a2005c85a84591fae006c1e38019216601041af841702ee120477387cf07ce1edc94490b88033004c00a80dd1ee5004e01c83e30072004c8598009002e42d47eb80191ee610846e38725246e097200cc0390032005c85a800908b205fc03a84db04ba40348b580530076135a022c0eb181500ee0648cbc807342e400990b3002e42d47eb84b90012011481d807900ea11640bf801900723b9c01d806b0a3639dc60683cf0036286203cc017216a01d400990b3001211640bf801900720f94773406b802642cc00490b91fae12e42c1801b00d61f6c03c83c709fd01e685c8017216a002400990b308b20d7c01b856f0fe2396c2008461091d01ae00b90b500121fbc2b7404581da055428f881d1b2e34e200cc0a30026011480680191dce01ac26d8ee7216600247eb801b2172160c25c83d114360eac50c406b9fae004c85980410012006c1e3805f0e3a14ec1f190b90b06))))) (q (q (q (ReplayFast.packedGroup 6 0x1d4037807316fa1f0c9378111027f24546ad8932827b01c403a8073124e257c4ad8c5b10261c0c6ad8904826339f408a4129915e1a9c8ff40619202410c46c404380c2230c02141279c6a378a021c07500e626e409389bd008625dc094881118b5010e0308131134e049c0214131937227fc40987030262247a093c6db0da6189c4dc81271156018403a806f00e604f44d3887111a626f41888c5b052244ea09ec5fd137904c609388ab00e201cc185830505564a7c47d412980c21bcc03880750dc627ec704898a824f049c09480610ac206f4379807500de023c566897712c626e4098854f0c5a1f0c213842908e60e0443389a7033e21c413991b91bc5049e094831300c206f403a806f00e6234c4dc862f02621df440b89bd0522192412881271b5219b40f489a7015e11cc2d4413180ea01cc30a8c5b137904a60308c2705d623ec4dc86a700ea01cc4de8e550642247a093c62f00de01cc0f589ff1a9e0942030c061024e259c4c5807100ea1d3c371884d0ad64a7c47d8d75123d049e4b3899880c3259c03041219c02316a088c07500de01cc5be8c2118b5018603088ab00ea01cc42e8977011a26f434f89b90206316c32c84750bfa269c35188d30612247a030c99900c2234c05bc9bd016e17f44d340b7937a4b6c2f880ae80c7316c4dc406180c218d44de406186221534038806f00c225dc34f85350df6058c07f887880c300142a6807100de155c43c81a702c21bec29a869d081e269a024c061000a0184031807b045e15948cd82f310020cac5c18e53016e01243208095179e486430840b78aca466c40086f51cd9012603d856523360bcc2518e2f100201841d781271eee01245e78e1b11d1018e2b2919b094638bc1cb8d9880c32edc1cf850700f6128c7a78d4d0222008c05880b700c204740318129016202dc0e08023023a0bcc163822f10f504461df8131176e0e3c1ce8111094629ac090883882632edc1cf838f00f647f40588c9f00c60a9a094c6ad135e429a090c6ad2585044e5db839d013613d2088c5070d0a128c348811280f7128c35a82b100f6141c08881138d1a3da2088c11105623f4c03d8bb70d6a128c1df8368820b08bc082411180f6141c3fa8fd305621ad4251910302262edc7d191950db61b541cf8111197e31ec09041279e6e38ba03dcfd300f63662091c6c719aa08dc8ed800a80cb08dc8e18064824316fc41c801f03c9044e1c78bb682230efc15c8e351ebe005c015801d004600a42e48c54820b0ffc1c9410393061a8c7ce4101820217ac2f88a46820329142fe8a4c81fb3a8410b8e9e81ef25740e487e08193032464c84ef1911016602c922a81e7084c148908c81db07d415e40eb861e1e7c76d40e981d2085c110905e81d3417410d905a81c71b6c0b440c7818e05944d940e18d3a1e3a06cc0d9140217f450240d9940a03643048013011503665028607140d022e50f80d913ba022c07089eb000a00dc50440e19446084c06c89dd052221942f885fd05de287404882a10b6a0bb44118e3f117d03760fa88c881b3084c06a85f11439035e96d85fd0121035606780d1a5b60242067c5fd0425033636392212465013e317804e819313e4279803880d71bbc03540c7831a056201bc6a7006d030e07f82c88183153c25f408fa53e023a053c30d014d02fe0128b7281570d3c1a640a9860e3c9a053c63515f9028e4f389208137466c36c8a388123024404d8be3060e0c5c1098b891b321a9c1558ca30146029c64b83fd011a25d420d853525be1dd46f4925d0e661c0c14c828b035a194416684491f55029e4d78d9881472e246518a9d014626bc64b40a3860e0c5c47e89d703520e9c7938974813746340f08ca6813317c41094091800a30d2045c649042502263378fb8807b4b64976803c81030e44410407da0320c3471687a680f30a5c109407780f201dc4b38bd2807f16b401f407780ee01e43518afb01120a3419989c5011602045b2807d0d1200e434f8f6e811701f404684a90fea296a040c08103c23062044c635182d02062fc807d982e18245f0407b8a12415a03bc077182101e61178c1880ef17f460b406b8de21f4202fc31718f1015e1cd81ca80ab0a5c260405380a613f44e3405393aa2a942798abe80a348d42e7404f84561f5a026cc231e0d011e5808317162101165a783b0808700142ae8511237627f2020c22b05fe079a01fc205001100f625086a08077157c563403999ea00e459585fd19de18fc0fa89a9007500e601c822f19ed00e667a803918960c7c01dc5f119e100e667a8039173a450c679403997fa00e40f08cf6807333d41498333047a023417682a11c7a3d0201bc30d051a0c6c7dc40359f6a2d0431a8d32803718bc11582ab16d9005e1df8017002600ca00bc0170036196c01a401b8036005c15081d50cbe100c2614035806a08941108ee0806b3c1411190988037004c00b924d25ae16d410684d8802f0f8424b8017008e018405883b72279005e1f08016803308bc0434017802e011c01580232415005e1df8013002e141c2858019023203dc6b5801a8033005c2858507077e004c00c81f505d6006e11780870be2020a00cc047095e00ac011845b05e61ad415b80fd0f220ba200bc3e50776186c257802b08b60efc0f480130032138c07a80f70342169409b84c71ad6) (ReplayFast.packedGroup 6 0x2ec03186ef015e204437180c50d9e204c37d865900c2049c02180b7125626240008cdb129d02de00680bb00c602bc40886e3018a1854021807100ea151c4fd85290ce602844948973061e18a424e40af80c61bbc006807100ea01cc05b80c518b6189405783271312144c4fd8972818b01c403a898513f620044b740b780ea01cc8c480b7018a316c2fa40c5801a010c4998985133e0c3c2a380c5136902de3f68703008601c4039813f00ea01cc31280b6817701b4030807500e6225c05d87e90cb2228c62d88a68177018c0068061112601c403a89fb112202862ae919a80db0034030804300e201d4036888911261d3c05087e911021964031806101ba226c4ff88a280db0034021807100ea01b4187892b0e9e1fa432c8933008601d403989ff0c4a24bc05bd2db015d01b62a6800d008601c403a806f00da24ac3a787ed0df605840d3886280db1534006806300e201d40398a0b03521d6434191890f5a1d3c03680dd12fe38844c2406d80da0cea00ac69d106d004634e8e4a801b00344da800d0086004403880731236356c49a4011801a01d403987950cb227fc31280af25b6268a006c06100ea01cc00680111146048400a401180e201d4039854d0022282c3af87590cb249bc62d8d5b12290046021806300ea01cc4808933061618747108321022e0374497400d80ea01cc0068c5b1026204432c86fb0e061b3c0088015000202da00ac061008601c403988851ab62222008c01100c601840938043124e3394496401180ea01cc62d88130e06018c030812700e2356c03b8ce512090036021806300c2049c03880731146245449989911ab61e543818655109e467c0579125128e0034672895a801b01d40378553230900063148011001a0004038807500de01cc1878553151e35ec5bb8e2102c6058423d81a5002a0e2205bc04300c2018c088835d1259029649a80630086182449180130bfa24ba031c0611156018c2a6855101762662031c043126e26f403088ab061e01c40378073014a234c05387830d06018a052c9b9008624dc4de806111560c3c03a80730c520294715849c814b010c49b807500e60184455830f1c42269c34f85e912ed018e0b081a510f10186052877d0c2a018403a807300c626f2052c061016e234c021893700de01cc05240b780c202da05dc80112ed029605389bc80c3010c4d7806081430c6c03880750e9e4bbc936406d8636239a030d18d00c201b403a806f0656029405088b511b20c6c7c9891b0526486c87140a180da0184052832b00e201d403780731ab60c5c3ca870320aa3e4c730828f109e05947f49077014235d408a80ba814301c40398d5b0f2e1b8c03a8569014223ac3a790af11cd02862b4807100e6356c3cb86e30f2a0a3c3c98733062e054c03a86a7014223143a790af1181028615580a1000201bc03980a7025202342bf84b5183504a60f389b4814b01c403a88b7120224b446e830906424ae43cb87030dc6213c3a79199125615a4857406180da01c40528569231a018445b890111ba0c2495c92fb1ae901868c680a50ad201b4038806f00e602ec0308d5b23fe1e54353828f022b029c47b40bb80e201cc09488b4814b01b40528073022a04c405d806f1f060594833813d120206b442f413d80e604c408a813d231a0cac46e832121ad04f60368131017601bc03981151f060594833813d062e052a09ec8c5116e06b442b413180da01c40398131118a22dc45a8d5b25f21e9c6ca8856826304c403a806f00e604f4480891b014e1df4891861517ae245209ec06d014a04c4038807306120c0c97c87a70f2a19641478703028204f40a1414b80e201cc184830325f205163d38f50828701bc03989b5014e24ca0a0c07500e615fc19d893518b624ca09ec07500e618bc31186710a6904c6098918d022d04c618d932e822f237418b88d8822b02ec03692be817701b48f4824500e601c48248c8700da2fd41509047207e19a4467828d12690296038806f00e624b403b88c51ab61e5414780a7132901b605d8143026214b4037807500e63dfc0368f930f922842036c075026201bc0a1806d022a3e6a036c0bb00da050c098852d00ea01bc3c88f9300ea01bc2968c851e92198405080a500ea01bc2eb81170bbe3dd208ac14b027902ee0368143026201bc03a80731efe14b405d8114826301b40a280bb08d60cb40988140828b01b40a18145190e45c43089331236e00ac975896d07ed05060a18c870f22050c0a58140828b01b44528155065a04c6098814b028601c40378f5b028a3d720aac06d1cf9052e0a1814b0332064c0b6414b80da3e520a2c6e51ea5050603780731f0a3e0c3728f7a827b1b947cc406d827a050c036855b02e501b603686c707f643544a68145065a0504299840b055e1aec57491671e65050603a806f1f263e6c37286e1028219240aa8934828301c4039891523fe24ca09ec3fd0ab6050c038806f0296055c0a0924f027a3d4a0a0c3fd0296055c0a1807500de051475d832d1f2604f609e814102a9055e046807100e6254c03b8039132a18cc1838d5b0d3e1f1a0a5c935029624b20aac3171235052e0a08926828f24ac6ad89088287025403a8073028604f42a58141126a26d448d83071c421a8c4d1414380e201d4039892d1322265462d88130e06356c03b414180e2)) (q (ReplayFast.packedGroup 6 0x25e149926480fb02341fe8a668097012c31f805280cb0aac347404b8096014e067809080970014764863d054203cc025800b000a124c1098627112a0cac72090e500a644fc616847d1865014e0228a9707fa0232025c9af008b08bc0028c3d008a0c1c5f5404580162e3c1098005187a0a5c7a38cb0805b089c2d94029805230bc3048c50805308bc6298013189a17f462840278142027a000c0010215002e6ff84d1000a002c10985fd012207d415080f305ee07c40fc813b0562469c176809723990096318869d052e03aa011c7bd0581002e0138025001648e41b286b5056200140148023005a26dc5ef82c0805b002c1b282b10d6a00940138023247200a417282ed017e04ec2cf40238d6a0ac4002802323660f0c44e402386ca48e401491f5003a008c15883c50b6a179c03d80970d8500a635a82b1000a08dc06682e9236602c2013c00b004e046491c84df0246485a013c4db0016009408c802706ca0f142da86b5000a00a482b85b50d1a1a4c03d87bd23e500a682b868d056200146c291f2804f1a3435a82b1000a02e40134025801648e41b286b50562001400f8025005200b434685bd03c62dac0ee83c50fca02d403d829f111900b601492390d6a0ac401684df02461a62016c2b1005a21ac4cd8cd51ec900b6022802d232e001440081c4805b0d94012802c808b25e402586b5056200148d9804505c9012e1b286b505620f1410482e7008b0bb4017c22f008500b6014801f008a32da013cbdf119247ca005c02f005a0ac4013802106da012c00583710e79012e01783710042009c01682b100ce012c032873c80970db415882d71eca20d2017c005009600bc3e48068805f00bc03e804b05da0ac400291b3078a133c05889611b31012e35a82b1005e136c26782e900960f0c915805280971f1400583bc805f00bc03e82ed000a3114264402f88c220a476780b1005e012c029c2b109b6266c2ee86b28097014c230849b1e6201f44148053000a118476780b1005e012c05d82ed0d6a0ac409d80bd023615d43598f2f22b6177c8f48cd503c2010c0628109117e1742062c3db079e13cc30c8d06817f00148f940bb88c20bb41588005059e09ac05e811b0d6608242ee81b303e647ca025c00500a60a9a017c00500a60a9c0178197000a0cb2017c07d00a600bc002804b057236740b9859b1fe9012e05d807d00a6118400289b705aa20a476780b105621e64208899b009502ee03e82d31d9e223403e82ed03f23662025c2d5017500be158802f00960b02017c02f032e118400289b7018e0b4c4148ecf01620bb41588d9f19a610f421891f3029e00a404b8095240e20fc43084d309e204140508ed2812f06cc2da81fa805f0ac41768ecf000a118405882d3012e02fc4db82b9005e012c8f940bf977e20a204bc005136e20a423285db018a367c0d9843d017e05bc04b40c580962232058d37d1ec9014e767846101ce014c84b922a80a720a403e82ed0562014c2578aad1b31014e06280e501b602cc0588ecf105201f417682b1000a03747c887c90d66136c2068d53029203dc029810986fa078430189c281bb031476780e711190316414807d056217744cd82d901ca3b3c05dc2ed12f20784021407d81761ad44148ecf046e01f400287fe81771ad44ab91bd00d202d41e280bb00fa1344228407d8562357c03e82e2817702d48e18218816f0e8c28983aa815f084440d820b0e8e40d2052cd15224a342a030c63503524c3403040a1844a296203ec4df0bc101d6231925480e723844fc406f854237ca030c7a71b91010e02186a300c1010e06c8043142a0c5c4f28f510f4e4be48ee8a511aaa3b5433f8d6914a5018e34f82e080870184529807114a6010c514807313ca18ec002806315aa28cc52887bf00dd018e002807313ca294c1488043145218ec43d81e903e201d4519869f0a9e018c5284075891220ba039d2db010e17c4529404394a600140218a491cf201c62f88086807b00f412587fb16b501be2a7869f01b227946aa8291061201b67188d7b0c421c3c818406393ca03646aa83092261018652480438bfa294a006c6290a390006117800100860292000c06100020034187806300e201bc42b81a500da22bc76087a70e5e282c0b088c50a8e15444608d63117901b6000806100c60bb40368085118901b60008061001a01c40398a0b0eb249bc6ad88b480c30034187807100de01cc146806100da094c36581610d061eb4981406180c200340d2885b051a01bc0398877063618d403e406d851e1eac9814061801a0c3c000806300c2010c038806f00e61abc0368293014e0a8414787ab06720c4c17682b1209623fc172406d80da07a4464806280db0034187806300c201bc039828d049a1e0c3418c811959003602180611112000443e828d00de01cc453863500fa0c5c442400180da0034031804300e201d405d8001125a25ec2a380af007202843ae87590e6646242938529093e15a433c86810d5a142403d84e711d604246ab40a180da000400680bb12f6151c021892d061e01c403780a102c102be4bd8043125a0c3c038807500de12843f180a1834a21ba000c0bb001a01c403a8073015e204c40887030dc6031400080b70a8e27ec050830f094a388431489a28143018c02180a1125102de006804300e201cc0a34001801a) (q (ReplayFast.packedGroup 6 0x1842051c0051a8217c41df8086809334ac05780a30092023434d8c1f075201ba051c049011a032435a80c51cbe34ac04a82b103be292405180c10b1e006c23986c7095621ac86a8c0903ba2ba2066c33b0eea423c3d240c9977a307c0628d2b0192006c2ad84ab019a15a41f781330132272a066c0af1b79032669580c50ad602646de40c5860e307a061c4a10a92107a060c57d011a33f4061803d15b102fe97f82971a8102ee6a08d3f0f4a448c3d391dd1afa2f5a054c0a900f62ef2057c1ad1491029669f8317060e35044c18649052e4ba47dc87a70cde0034727854315b2363c67e409f98da0c5c186823d0afa0a3480c87a725f2029411c89110a3a2b640468f4f013e2fea052cc6d0cea1dfc88c409f80160bca04cc1ad008502460f6867c80c32f1c1908c2880773b0c28f8f14806f156400dc01b008a00dc03080050037006c2878735006e031404c4037817600dc01d8ce70122175c00d809f014a02fc5d4831b0666143c68b8297146e0cac0d684ef20f64bac873409f808a02ec04f803781224b6c0628045006e182459d4037818a006c04d80c1017e02442da86ab006e191405785e2818b004c00d40c1817e006c04889af174e2ebc96d8aeb0c6a2e6c046869f1e8a27c2048c0bf01222ebc2f88baa8123030406280910d462cda048c091018b17c40628b3b006e194c69040c58d46030605d80c8817f463400d40bd8c06011201dc01b07fa00ea05dc603018a0efc02240b789f2011200dc22f0035029e35383211aea483c37480ef0599006e05b801b1a4a4b6c038401b80362cf46078d23045634943248309014e13b466382910176445c2e386211c62206481840bb967a303c691822b014e13b401d8d1314fe022c00281e91706274c62f401b9a4a348c3248b3d181e0c2434f867119da006c0458bb0814f34945f78d19014e0e6c05040a79a46192401d8bef1a321a8c59e86350c7a159c05d85af0d1a16dc2da8b1d1d0e021c676807f181e17cc34f83090456204c5b186ff011a029c8a98c5e81772fbc6b68d1881730dfc02240b58702171406040919a3a450c68d403b816a0efc05c8967007602f401d80bf0076179401d8631019a1a7405d80b9016a02445628bab052e0c6c8d88f6f13ae15a46508ace819b02e4176902d016900ee05a803b019902ee05a803b017603361df80c99a2e17c468a40bb817603162fe80bf8bd6347205ec5eb18b102ee05c80b5224a0d5c18f809101762aa46208cc5198606a400840bb816a02e489280910176005438380bd158234440128a34817b02e405d85fd017202d45648da50bf22eba05dc31f21b502e6117803b016f2fbc68c40b5808a00ec301809f8c12345a01dc09f008a02d401d92db0bee347205ac0a1013f00ec0fa8016807708bc01d809f167a2b2c6928d13052233b434f85f1010e39e46638255016307a400b409f802600ee01d809f01422aba04fc03b000a002c022860905422cec5d78c5d1012027c18d8f430656390201dc22f007602c47c78279099902c601d80a1190602dc41940a18c12011201dc005008a00ec030c60918b900ee00282a1001608bc01d8061139202841988e3c80c301143048de519d500ee31e8005001608bc34f80a101622dfc18d8baf14da2bac030803b174d02c634f80b114be2cec59c89e881631a7c59c8f4281432cf46928f971aed027e5af8b3a81230284048809f045e3462050c22f17de027e04f8ac90122027c2fe8ac2813f259c048830f0133436c62b40918896024411781f501320c2c5448233159502665e88233181d02460488a5f06162be2048c309062229ea045cd13001501f62f78605010d01e6329864f1a7900f6277803c80df0c1c1fc405387220852028c55b0c820254205838d0899012e0218045001633a402e8b8306563c1a022c045135e002c025403d8ad600f2025c00500a601bc619807d150a2dc44928079009616d40288bcb092230c436384ab16ce258203ec06f01320234014806f16e230cc03c889501aa2f2c34f86a716063b24109863524ba0ad4086856902663cac618401192ca1c1c008406f80de022c54d830f00fa084c14b8f471935022e109807900de01f40458091013e0c6c7a180d71625027e04c808c8117011434f809b007101be03e831b012201e4022808b035a027c03780a107fa02343ba92db12e90286037807d011606b418d8079013e0cec3d291230f4e084c8268aa10a9a0384068406f80fa0ccc04581ad0636027c19d87a522460244109904d0142071410981ad06662a8458b854d06f20a4c03740a180fa022c0d6831b013e0cec3d291231b7a084c826856b0ad22f9c6498f2d1395027e1998ec901aa01e203ec21300f2035c03e409987fa011203ec21315ce0a4c5c3809101163d843d3804500fa0c34022851d0d3e026c5c24091995e01e496d8e9480f3027c0488eed01322e2c64c809f0122001461b807901420c6c34e89d700922a7a050c31b0d3a1a9c04c8045162a0c3431c810d1196324203cc08d01322e2c0028c370636027c048869d1dda01e41838be480f301e489f409f808a027c36c919b01322e2c02286f1186e0c6c109808d19121a7c6bb86a31629027e00280451472026461b821301160264644869f011a2e2c18d86a71932012c0d680c9128615a42b58c910a32166454f82ad18fd) (ReplayFast.packedGroup 6 0x1ba011c48d00ad003e04d800f0092044c05e400f8136044c01183310226026c400898f062a003a045c193022d01ee78f851f1e45008e04586b500f6128c158800b22062edc36a80228087159c02181050ace15842b2814d023603ac0a180290246030c09e40eb823605342b081050aca159c06d807701a2030e34f80eb0185050e18b811b029a04142b285670a7e04a40a1869f0cde01c453786ea825304a4090869f00a9050e29f925d0cf2050a08dc14d0ac204142b285670a7e15ac09e811b00ee00e418b869f02f214d438392e901cd05e631980e6829b15840a68567020a05fc06d817901ad05fe2b0814d0ace04141838123026205e64068014829b04f41838076828744dc00a40eb89de00ba04cc6a300921a74320813101ae057c0a680e71e4a02640759223028615043cf414d81ae017c0af80950ace19040bc802f24de05fc0f981ed12da06e430d832d053616840a68c0902e603d4686417f98723b648488f2882f31e9409880d72446068c4b64161826604520adc3bf007d05661df8018808b0f64022415387aa011202ec05d0089052e2fb8044828f0f2c022414587a60112093c4f3008904962758044822f146c2bd401b87de006a08ac36300350446191801a821b102c00d41098ae2006a082c55b003503f62aa801a81f312ac00d40eb8d8e006a05ac637016903960fc8b9881bb151411f40c9860e201a05dc6911741025e1ba84b080db153c0364041812e0c5c337867b0081021e07f802e80fb01f4400808680fb032402480bb01f201f473c80a0819317f405dc0710aa2046203ec0870192056431e807d0736123405d407d80fa0112064c279010f037400a8649028e02343fa8005001603240ad8771010e039206ec1190a9a039a043c54d010d03260028104814f2284053812b023e3aac10b8eac814f03f4111812480c311e402240178ad63a1200ac0c9021a028400a80491a26029a00ac10d01ba005c08a80eb05260c3419c87a70e0e018409380a715e200540848545003617ec02285111a99037600b8115062e0372030c0a70fea03ac00b8115021a0a4c00582a1066201844a040a7814e052c0bf80a7802e045408880a7022e3cf43d38161021a05ec4b2410b9db600ba053c17902221a7c00b8115019203ac0c0810b01ba05142a4828d0556005c08a831b061a054c19c87a70f521e9497c87332246029a0a2c017022a0c3428e8144830303240758017022a037418b810d002e0454186829306721e948918e5100320efc00540c98d4603220bfc10d02864b6c0bec5f1003105e60bc80dc82f7069401741798222150c34f8017022a040c02a810c807f08bc01f4049845e012204cc22f013101861178060809708bc0254103845e040a02fc22f00bd011e117804682ef08bc6d64171845e238a0b5c22f11e905a611782f482c308bc3fe415f845e13920aec22f21e9056e1178f8c82b308bc2664083845e020a0abc22f0b950556117868a82a308bc4e440f9845e03e20a7c22f2405052e1178f9c828f08bc7be4143845e260a0a0c22f137d04fe1178bdc827b08bc6344131845e31e2094c22f1981049e1178ce0824708bc6234121845e338a08dc22f19a104661178ae0822f08bc56f4115845e31da088c22f1a0d04361178d48821708bc5e34109845e34d207bc22f166503ce1178b5881df08bc58840eb845e2d5a073c22f1a6d03961178bba81bb08bc61440db845e2fe206bc22f185503561178b6e81a308bc60340cf845e2f22063c22f1529023e1178a82810f08bc53a4071845e3422021c22f24e5005e11780c7002e4b6c1178042802f08bc5ab8005002e2b7c0648d131a0e1a7c0388ce11a9202c422e4017845e03240388fc5002d01c611780051cf2010e0388d48802f08bc00280430192344c683869f011e34d45ab8c29061210144dd8ce1019e1b1c5928d49049217c42b48087002e3e443a840cf845e1a7c69a801b1cca030a066c22f0bfa0122047c00514fa08bc7ce808f1a0e1a7c0028b57185212346708af30a9e04cc15a929f178d032611780c7a2020122054c0a9160d03160628b51052e2c2a062c28d052231c205fcaef052e2b9205dc3370aaa15c4864850b0b4a357406340ab82664c6400d40518056159c04a80511d8d02a614b8b42814b2d2428e407580ea1b4c052826f026e01d436980a504d24b8c14a40a58da601d473180a524e2028c00f8e96814b025409b823706863dc2051c6d50da649c48fb817080eb01d436a861b026e05d203ac151046d01ce0398137239101ce03a8ef900e6067c0028869091629f40024075800a2b3403a80a3014a0f8c71940a58d8e414c58d40a390d215844ac89f90aea02aa03ac29d10d206f42b089fd04c605c44708a2f00ea27e2024d2c5009231b404fc3bf000900fe162803f010d012604f80a300922b6204fc09f0036029460f40a39306010c0d2809f0036151c1878333014636ec4e180cc8147200402181a5061e33f479e87a712ca350204fc3331386307c0518b4d013e02ec695409f8666027a051c3331386307c0518ad9017634ac4c38d890f4e02fc79e80a919f902fe1998c1f138602ec37a88ad075102ee05d80be8147028c63680c51a820a5c6368c1f138602ec97f40c5814631b4024c0491a56028c5a6809f183d03069618cb91c2102be099822704ce)))) (q (q (ReplayFast.packedGroup 6 0x1ee015911e80eb00ac532407380562a2a038c02b18c501be0158902805300ac014406d80562a4a034c02b0655019e0158c6a80c700ac63040618056071202fc02b1419016e0158a1280af00ac63a405380562a42028c02b141d013e0158b80809b00ac150404b80562c22024c02b161d011e0158c6680871af40004041805629da01fc02b139900f64a681750dba024c4d5403b80162af201bc00b156d00ce015883c8063143c0004025935e0002008c127016e00e2005c00b011a151c018400b8022002c012801d173d0036006866f0731009667d802b00520c3c14b8f4719f1002e0008013001600040098003005e028401584a700520c3c5d18c0514621a9c1558a1700ba37ec3d38d6f25f21474682860f223100768c68000802300ac000801100720074176869d00520c3c0198631052e3dbc01289ee8067004401c802b00020074176869d00522e8c51881a506f218ac6824031800200ac28686ad0dde03f407c810905bd00460158001005206a434e85c1000a0bb40088ba300620de2008c02b005206a41878010806338e46824023921e420a010c27f1d65007e1128ea48033028405e8a468013002400c801f028a01ec762401fa212147c82c4019808a051c01d4009801201140a38f1a80133c8c0a2910e800b00040118021005e007c0018f070062001440f802f0006007c026801910360022018c04521e100be002832a805b08142f889f6803f00044b3801e8057259c000401fa34e007a011d02d0015007e000801f205a000a00fc10f0046007c02e83a1054204ec8b985ad07720afa00fc023003e23941d080ed1c2a1ae4015401f8542265c00f8efa805700743e884931e1601843c64023934a02f4010d02d0001007e148828d00b50076042800080333c1c84d821f21bd000e00091bd0016001419584d119b2019c03481351b36220c00786ad003e0074059820b02920b0434b81072566000c6e08d8b1382005e13f8d7e8007043c253864b132e03fc0014015800241a4176835b0655001e07487a311f100060078041000a05642f880070002046418580d680030104003814101ae0c240798001055e4a7c06783c1007d0006020814100e2001c36680d7061203cc03980e700320484175802f0062033c15583210d4e00542b58017013a222c165870d035611dc1c1837b03fe080400040158082001c00280d7061203cc0a0807501f20054015802100a6030200ac041000e001406b830901e6041403a801512d213d200ac041000e035c17580cf06420c240798073028201c436680e700320d441a38015026e024c351802f00920ecc0b48826803301d4002894d012a00bc01e8019002a0aba00cc10d0c3d00561a880ac800f001c073808d002a01c434f80410206035c00c81190a6a147424e87030ff646244f08037004604cc95c80468047039c07c801b0ad200bc01891ac8033035c003808d002a01c434f8041020614d4381801900ea02544a68023019e40bc05792b88047050400282eb00a20aba00cc00700824a7c0414007802a010400284f5000a3a6c0118e79026e00cc00340158082027c96180710d3e040c090854f0082005400c80f30086001405891308033040c038869f0242153c29a871300824b6c0fa80192532033c35480d6802b0a1400a810300e21a7c090854f0a6a1c0c020802d01e6035c1018047a53e033a021c043002900b600a81030c7e4b6c0fa8019006600b413440438456035a020c103008201f402180710262046434f805701ad010e0238043024605f42fe80a11cf20122023c0470d3e010403e810300960154047404b8086011c00a869f0c92010403e816b001a211c739804b01b6035402f800a8097010403e81030a6a1c0c0068847062e18746f486ed07e619ec2b48b93026604e409480370229011e023801480870054021804782ba00a402080d3061e01f408180d1029e0a5c044805480870054020807d0d3e010c023816b011e00343d382970215011e09f8043802a040c020869f00fa05ac00680631af6211c37d87030cb2010c063804b009e089c11582fb008e021c0b1807f0bfa37bc024404f9af61964324869f0e7608d4024801925b603bc0a8806c809719241cc8bd701ba1bb433d83f30ad202ac1804043808201f408180548083013c061804300960104037810301ee2c9c02381510d3e45f2025c04101de010e04d804e80830104014806f0246153c34f804f0086040c0aa813f00c635ec28e87030cb2211c00a8649045644cc5b18621135a19fc1f9856902c20c12020c30d009e01bc00a86490082012c068854f01b5012e0258015061a013c0378649008208f404c86430dae1b4c021810301a2036c00582b10d3e018c0178bd50e0e17c47a284731b92006403b81a3155a0dbc433852f0bfd0266186804f052608f4037804b0086040c00a864900160104150802f01a2036c2fe8063009217c438380191b9247e441080e51b1a414407a8ea280df013c025817d001639e4066405f82e217c473c8018809f01c4098804b0206002c06b805f02420264079804f03d207ac3bc8048809f013c00a405f81ae017c0af802f02621a7c2a78d7b0a424b7c03786170dbe05dc11091f303ea01241c080b5096e04b425d40c382ae026e35180cc8097012c06785f100320efc050404b85e6056c025405782f6) (q (ReplayFast.packedGroup 6 0x21c05e400d801e0aac014830706361a9c89388a9009207f468080011afd002e00780090d4600740058ba30bfa2e7a005c00f004a002c0148039035a00140048091003a0c6c19f87a5224649b4082800d002a00040258033041e087200ac06920d50036060803f01ea03c4074882c8017003c00486a3007617f401b4009804a01fc0078009009a0394005800d026e004e06a808e8013003c0148039035a0234072804d0012018401d8df30c6a3d12006c00f005200e40d680e5009a0074002800d09d204bc4aa808500563b32006c00f01ca013417b8029007206b4007808d01ca0134014801d012a01a406190e71c8244fc83580270c4e40ac89c80608017003c014801d00fe00bc001801f004a025477e808d0072011402c4005800a028400a4005804a003c0058029001a13bc00e8069002a0014009801b803a17f42f880b325b602c2009c0311fd5003600a80050be201c496d80fc801700740068077019e003c002801500721a7c04682970be2002c3a592db166a0e6c665400b801e00e434f808d00160152006c00f011a007400a81ad00360254009800f00460c1c91187a70f4a0384891800d19f1008e00785fd17fd006e27781ad003a0054018808f0db226c403780f9003615a42c587f91006448c3838e370dce488c5b4401f801e13a400880830109005600e8069009e007c06b8285002a008c01280d2804700740278069000a3f1c012800f011a00740d686a3177201dc1aa800b25c90056007801d0052009402384ef002a00fc0278feb0062220c02e8ea4802b0074034804f003d00160338025000a01ac050804d002a03b42f283bf0189005600780290bfa018c27780311fc1001603580a1003a00142fe869f01da005406e8b3f09de17c40378b46802b003c0468635061a3dbc02b8f9e800b003c046804d003a01ac0728039035a17f45968023238a001400a406f800200c47e5406b80ce004c0504067803a01a4027804d003f007c13f8fdf1f8e088430d8fd0803f007c7ef404f8e9a013a005c00b147d006e03f8c8d0035017e04f806e809f03dc0274059835a1bdc5cb4057835a2eca024c64f0092194c00e8bc480930124329864f00ad0126024864f051a17ac064814b00263072024c5eb00f2194c32786a316a9010e057809509de033a002cd710009009e0218004801738ec664400980162972000c001004e16741f180ea80030124013802500c200042b3810502ce022c0188d9b1b0e2f6c0044001803a0002025c137013606340b9400183ae00140138043011e001401380250066026402180590dba189c0028027004a02640198d9b009647a4000808d1b62012403e865d0176178c16085af03d206fc03380a9015602bc059805d1dee3bfc12087868097009c0008005004e00940308099008601f400e803300d6012c040805f04ca477a02fc005004e009404c80e900c201f400e8033008601ac025808103be4554024891d01960244105823b1af2030402f821c81030014030807d0d2e0aec06883c123c203a4049404b8d22012c079406b92fa4b244a6406780ce051c0a28f1080cf43ec0228f0e80bf111c057831d0199012e04b922a809316d4013807d004a026400e80330062016432e85e301762902013c01d00fa021404180270122082c0748061013a00ac04c86d70cba02ec2f181df058210440b28eca804f003c013402b8106018436c80c0804f01ac014807d010a009c0418061013a00d401581d3003a00cc024804b00b6013c03384ef03d603dc21c881b2139012e03e8085010600cc14885fd00be13bc05990e68093012c2fe804880d701f404280270106018404e803503a60074019808d034602040358023165a17f45984023861a008c5cf8cfb063618d47208774810301f404280270106018404e80350056007404681a30102074c1868033014a13bc4f185fd13bd0296186830701c602ac873408180fa0214041809d006a02045a4869f1f3e1dd418d80be81031a7c1468341014a1e9a01ac6d90da21b5c03e89a90b6a24c4040913d017217fa015c07d010a020c00e808d034600e434f8103018e03ec015807d010a020c01a90e880572d0c0158fb10cc63dba081c02700fa02140418047002603f62fe806281f72ee45768635169501ae14692d0804f01f4042808301d6007403e80851b36013404186d70066009c07d806b02a64392013c04d01b60044013805d1036082c7118f131dbe03b40f580aa81f73c0402290ea8117026404540e3851a0a5c57f40938126041a01ec0e7009a37b4071803c8067471401940b981f6462a035c06b024a0252054c095017202ca044c3e7011100ae01580a8817f00ac05f40c58056031207bc02b0ec503d60158bce8003142400040f3805635ca035c06b0001004e009800081df00ac13640ed8056202a075c02b19bd03a601592ea81cf00ac9aa40e580562c1206ec02b1999036e01589da81af00ac99840d58056333a069c02b247d034601591c6819f00ac3e840cd80561e32063c02b1389030e0158aba818300ac77940b780560c9205ac02b0c9502ce01589a4816300ac42140af8056043a055c02b132d027e01588de813b00ac194409b80563afa04cc02b118d025601584a6811f07340004089a2c20002043c5170001021635f800081071bbc000407f8d5a000203ec6ab0001) (ReplayFast.packedGroup 4 0x1b2006c001000a002407f801d043a07f400f800d00ea01b4020806500a5001e047803101aa018483d4001803a001c14b800b0026000400f8021002a008e2f880b080430074034401f800200741084015843a42ac30d83588027001c00580090d3e007400f8069002a003c14b801d002623b446b816f0ac2159c0678043019a06b40e1830d003602aa00fc007052e002c002800901fe007403480b520d604ac13f8efc8017001400480ff009a1a8c074800b0be217f405083bf15ad002e026801b002d001e00e8007009e002c0748017803a001402680910416035c034896d002e007c12f840d105a047c0958020803f007405386c30239005e02680d701ce04dc06f81a101de028c01e816c801700740278069001600560068017043900360068d0f002704dc00180ad0111003600e881a8017007402780690002002c6878e290439002e09b8003004a004a003c007000a002407f801d14e60c6c0348a8100f6032497f894515b61e9c3d28569000200941e092f922462b4c05b921d24da41ac09980f90222039c6d74007800a002407f801d14e60c6c3538285150201ec1558025016e001c0fe88a8800f007403080b71afe47140034009801e002c142800500121a8c014801d052e2e8c67d831b00d23014006812b035a04b413f80391e26))) (q (ReplayFast.packedGroup 2 0x40435180da800b000402d85f100a100060108001000a002407f801d000e013c05a805f014200c40058085003a006c2fe85f1016600d4058400b803a01f40114007804a003c0008005001203fc003801109de023c039800b026e0352003c00b026e000c13f8006801700340008005001203fc07480170016) (q (ReplayFast.packedGroup 1 0x4041df8018800b1a8c0264003800200740578069043a000c1df801d000203640028307000e00b452689f3052e3d1c5254007803a01a400080af2156) (ReplayFast.packedGroup 0 0x801d03ad000600180050002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36004 : (runProg 6 (evenMask 217) (s36004,get4 s36004 0) p36004).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H3 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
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
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2879 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4021 := (m.poolC true [11, 47] [2] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 39] [57] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h20 h28 h52 h63 h64 h74 h76 h84 h87 h90 h93 h94 h99 h107 h117 h120 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u43 := (R u107 Z2189 107)
  have u116 := (R u52 Z2666 52)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s36004 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3763,Z7191,(R u1 Z4 1)⟩,⟨(R u20 Z922 20),(R (R Z4820 u76 76) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1893,(R Z5546 u93 93),Z1893,Z1893⟩,⟨(R u52 (R u20 Z2681 20) 52),Z6332,(R u52 (R u20 Z2681 20) 52),(R u52 (R u20 Z2681 20) 52)⟩⟩,⟨⟨Z259,Z4063,Z7485,Z259⟩,⟨(R u7 Z1148 7),(R (R Z4976 u93 93) u120 120),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2052,(R Z5660 u120 120),Z2052,Z2052⟩,⟨(R u57 Z2947 57),Z6700,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4371 u93 93),Z7788,(R Z461 u26 26)⟩,⟨(R Z1470 u61 61),(R Z5233 u93 93),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨(R Z2266 u43 43),(R Z5780 u120 120),(R Z2266 u43 43),(R Z2266 u43 43)⟩,⟨Z3322,Z6835,Z3322,Z3322⟩⟩,⟨⟨(R u7 Z716 7),Z4628,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1729,(R Z5440 u120 120),Z1729,Z1729⟩,⟨Z2459,Z6040,Z2459,Z2459⟩,⟨Z3531,Z6978,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3835,Z7261,(R u65 Z23 65)⟩,⟨(R u52 (R u20 Z983 20) 52),(R (R Z4846 u76 76) u120 120),(R u52 (R u20 Z983 20) 52),(R u52 (R u20 Z983 20) 52)⟩,⟨Z1931,(R (R Z5577 u93 93) u117 117),Z1931,Z1931⟩,⟨(R Z2743 u61 61),Z6416,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u7 Z302 7),Z4104,Z7567,(R u7 Z302 7)⟩,⟨(R (R (R Z1230 u84 84) u87 87) u120 120),(R Z4998 u117 117),(R (R (R Z1230 u84 84) u87 87) u120 120),(R (R (R Z1230 u84 84) u87 87) u120 120)⟩,⟨(R u57 Z2089 57),Z5693,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z6735 u74 74),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z548,(R Z4416 u93 93),Z548,Z548⟩,⟨(R u63 Z1566 63),Z5261,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2313,(R (R Z5832 u117 117) u120 120),Z2313,Z2313⟩,⟨Z3372,Z6874,Z3372,Z3372⟩⟩,⟨⟨Z754,(R Z4680 u117 117),Z754,Z754⟩,⟨Z1754,(R Z5469 u117 117),Z1754,Z1754⟩,⟨Z2500,(R Z6108 u74 74),Z2500,Z2500⟩,⟨Z3611,(R Z7037 u74 74),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3879,(R Z7333 u28 28),(R u1 Z44 1)⟩,⟨Z1078,(R (R Z4886 u76 76) u120 120),Z1078,Z1078⟩,⟨Z1968,Z5600,Z1968,Z1968⟩,⟨(R u126 Z2818 126),Z6497,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z335 7),Z4223,Z7623,(R u7 Z335 7)⟩,⟨(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),Z5029,(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1339 u74 74) 90) u94 94) u122 122)⟩,⟨Z2162,Z5715,Z2162,Z2162⟩,⟨(R (R Z3119 u116 116) u122 122),Z6770,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z623,Z4487,Z623,Z623⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5294 u117 117),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R u62 Z2351 62),(R Z5860 u120 120),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3420,(R Z6900 u74 74),Z3420,Z3420⟩⟩,⟨⟨(R Z805 u76 76),(R Z4734 u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z5500 u120 120),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨Z2560,Z6192,Z2560,Z2560⟩,⟨Z3666,(R Z7070 u74 74),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R (R Z3996 u76 76) u93 93),(R Z7413 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,⟨Z1115,(R Z4933 u117 117),Z1115,Z1115⟩,⟨(R u99 (R u71 Z2010 71) 99),Z5632,(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6577,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4324,(R Z7692 u28 28),(R u71 Z367 71)⟩,⟨Z1386,(R Z5054 u120 120),Z1386,Z1386⟩,⟨(R u107 (R u99 Z2232 99) 107),(R Z5748 u117 117),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,⟨(R u63 Z3229 63),Z6805,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z676,(R Z4544 u120 120),Z676,Z676⟩,⟨(R u1 Z1677 1),(R Z5421 u93 93),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2390 126),Z5968,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3456,Z6934,Z3456,Z3456⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z4780 u76 76) u117 117),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u99 Z1848 99),(R Z5525 u93 93),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u99 Z2659 99),Z6264,(R u99 Z2659 99),(R u99 Z2659 99)⟩,⟨Z3729,(R Z7124 u74 74),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3782,Z7206,(R u1 Z9 1)⟩,⟨Z958,(R Z4826 u76 76),Z958,Z958⟩,⟨Z1899,(R Z5559 u93 93),Z1899,Z1899⟩,⟨(R u52 (R u20 Z2685 20) 52),Z6352,(R u52 (R u20 Z2685 20) 52),(R u52 (R u20 Z2685 20) 52)⟩⟩,⟨⟨Z268,Z4071,Z7492,Z268⟩,⟨(R u20 Z1187 20),Z4983,(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨Z2056,Z5667,Z2056,Z2056⟩,⟨(R u121 Z2956 121),Z6716,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z493,(R Z4391 u93 93),Z7803,Z493⟩,⟨(R u62 Z1509 62),Z5241,(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R u107 Z2271 107),(R Z5786 u120 120),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3326,(R Z6840 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z723 7),(R Z4639 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1736,Z5448,Z1736,Z1736⟩,⟨(R Z2475 u64 64),Z6052,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3572,Z6988,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z7289,(R u65 Z31 65)⟩,⟨Z1027,(R Z4857 u76 76),Z1027,Z1027⟩,⟨Z1949,(R (R Z5582 u93 93) u117 117),Z1949,Z1949⟩,⟨(R u62 Z2774 62),Z6440,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4112 u120 120),(R Z7578 u28 28),(R u7 Z314 7)⟩,⟨(R (R Z1234 u84 84) u120 120),Z5004,(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u121 Z2119 121),(R Z5698 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3033 57),Z6749,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z555,Z4431,Z555,Z555⟩,⟨(R (R Z1600 u87 87) u93 93),Z5269,(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨(R Z2320 u61 61),(R Z5840 u120 120),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨Z3378,(R Z6886 u74 74),Z3378,Z3378⟩⟩,⟨⟨Z774,Z4688,Z774,Z774⟩,⟨Z1758,Z5482,Z1758,Z1758⟩,⟨Z2504,(R Z6124 u74 74),Z2504,Z2504⟩,⟨Z3616,(R Z7041 u74 74),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3883,Z7342,(R u65 Z65 65)⟩,⟨Z1086,(R Z4892 u76 76),Z1086,Z1086⟩,⟨Z1973,Z5609,Z1973,Z1973⟩,⟨(R u63 Z2827 63),Z6513,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u7 Z339 7),Z4232,Z7639,(R u7 Z339 7)⟩,⟨(R Z1362 u28 28),(R Z5033 u120 120),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2187 u74 74) u122 122),Z5732,(R (R Z2187 u74 74) u122 122),(R (R Z2187 u74 74) u122 122)⟩,⟨(R u62 Z3189 62),Z6780,(R u62 Z3189 62),(R u62 Z3189 62)⟩⟩,⟨⟨(R Z646 u93 93),(R Z4500 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨Z1640,(R Z5299 u117 117),Z1640,Z1640⟩,⟨(R u62 Z2360 62),(R (R Z5869 u117 117) u120 120),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3427,Z6911,Z3427,Z3427⟩⟩,⟨⟨(R Z809 u76 76),(R Z4743 u76 76),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1829,(R Z5506 u120 120),Z1829,Z1829⟩,⟨Z2596,Z6216,Z2596,Z2596⟩,⟨Z3677,(R Z7074 u74 74),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R (R (R Z192 u67 67) u76 76) u84 84),(R Z4012 u76 76),(R Z7434 u28 28),(R (R (R Z192 u67 67) u76 76) u84 84)⟩,⟨(R Z1124 u94 94),Z4955,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2018 71),Z5636,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2888,Z6592,Z2888,Z2888⟩⟩,⟨⟨Z387,Z4340,Z7719,Z387⟩,⟨Z1393,Z5212,Z1393,Z1393⟩,⟨Z2242,(R Z5764 u117 117),Z2242,Z2242⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6809,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z687,Z4564,Z687,Z687⟩,⟨(R u65 Z1694 65),(R Z5426 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2401,Z5984,Z2401,Z2401⟩,⟨Z3471,Z6942,Z3471,Z3471⟩⟩,⟨⟨Z864,(R Z4800 u76 76),Z864,Z864⟩,⟨Z1855,(R (R Z5529 u93 93) u120 120),Z1855,Z1855⟩,⟨(R u52 Z2669 52),Z6284,(R u52 Z2669 52),(R u52 Z2669 52)⟩,⟨Z3738,(R Z7139 u74 74),Z3738,Z3738⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3808,(R Z7228 u28 28),(R u1 Z14 1)⟩,⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R (R Z4834 u76 76) u117 117),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨(R Z1921 u117 117),(R Z5566 u93 93),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨Z2725,Z6368,Z2725,Z2725⟩⟩,⟨⟨Z289,Z4083,Z7508,Z289⟩,⟨(R u20 Z1195 20),(R Z4987 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2074,Z5682,Z2074,Z2074⟩,⟨(R u121 Z2960 121),Z6720,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R Z515 u43 43),(R Z4404 u93 93),Z7833,(R Z515 u43 43)⟩,⟨(R u62 Z1520 62),Z5245,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2279,(R Z5820 u120 120),Z2279,Z2279⟩,⟨Z3337,Z6851,Z3337,Z3337⟩⟩,⟨⟨(R u71 Z739 71),(R Z4659 u117 117),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1741,Z5454,Z1741,Z1741⟩,⟨Z2482,(R Z6064 u28 28),Z2482,Z2482⟩,⟨Z3591,(R Z6996 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z35,Z3866,Z7298,Z35⟩,⟨Z1046,(R (R Z4865 u76 76) u120 120),Z1046,Z1046⟩,⟨Z1954,Z5590,Z1954,Z1954⟩,⟨(R u62 Z2783 62),Z6460,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u71 Z318 71),Z4196,(R Z7588 u28 28),(R u71 Z318 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5010,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u121 Z2126 121),(R Z5703 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 (R u107 Z3058 107) 121),(R Z6754 u28 28),(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z564,Z4451,Z564,Z564⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5274 u120 120),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨Z2336,Z5845,Z2336,Z2336⟩,⟨Z3385,(R Z6890 u74 74),Z3385,Z3385⟩⟩,⟨⟨Z780,Z4703,Z780,Z780⟩,⟨Z1762,Z5486,Z1762,Z1762⟩,⟨(R u57 Z2512 57),(R Z6148 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3620,(R Z7053 u74 74),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3898,(R Z7358 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1099,(R (R Z4899 u76 76) u117 117),Z1099,Z1099⟩,⟨Z1977,(R Z5614 u120 120),Z1977,Z1977⟩,⟨(R u63 Z2833 63),Z6532,(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4244 u120 120),(R Z7648 u28 28),(R u7 Z343 7)⟩,⟨Z1369,(R Z5038 u117 117),Z1369,Z1369⟩,⟨(R u107 Z2219 107),Z5736,(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨(R u126 Z3195 126),Z6784,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z651 u93 93),Z4524,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1651,(R Z5304 u120 120),Z1651,Z1651⟩,⟨(R u62 Z2367 62),Z5898,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3443,(R Z6922 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4747 u76 76) u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1833,(R Z5513 u93 93),Z1833,Z1833⟩,⟨(R (R Z2610 u116 116) u122 122),Z6236,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3692,(R Z7086 u74 74),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4027 u76 76),(R Z7448 u28 28),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1132 7),(R Z4962 u117 117),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2023 71),(R Z5644 u120 120),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z2935 57),Z6628,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u1 Z404 1),Z4352,(R Z7736 u28 28),(R u1 Z404 1)⟩,⟨(R u90 Z1433 90),(R Z5222 u93 93),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨Z2256,Z5769,Z2256,Z2256⟩,⟨(R u126 Z3303 126),Z6818,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4576 u117 117),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u99 (R u65 Z1701 65) 99),Z5431,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R u107 Z2428 107),Z5996,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3505,Z6960,Z3505,Z3505⟩⟩,⟨⟨(R u90 Z899 90),(R Z4805 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R Z1870 u116 116),(R Z5535 u93 93),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u52 (R u20 Z2673 20) 52),Z6304,(R u52 (R u20 Z2673 20) 52),(R u52 (R u20 Z2673 20) 52)⟩,⟨Z3752,(R Z7158 u74 74),Z3752,Z3752⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3827,(R Z7251 u28 28),(R u1 Z18 1)⟩,⟨(R u20 Z976 20),(R Z4839 u76 76),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1926,(R Z5570 u93 93),Z1926,Z1926⟩,⟨Z2735,Z6400,Z2735,Z2735⟩⟩,⟨⟨Z295,Z4096,Z7521,Z295⟩,⟨Z1202,Z4992,Z1202,Z1202⟩,⟨(R Z2080 u120 120),Z5688,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z6731 u74 74),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩⟩,⟨⟨(R u107 Z535 107),(R (R Z4409 u93 93) u120 120),(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1558,(R Z5255 u120 120),Z1558,Z1558⟩,⟨(R Z2294 u76 76),Z5826,(R Z2294 u76 76),(R Z2294 u76 76)⟩,⟨Z3352,Z6859,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z746 71),Z4667,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1749,(R Z5461 u120 120),Z1749,Z1749⟩,⟨Z2493,Z6088,Z2493,Z2493⟩,⟨Z3596,Z7024,Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3875,Z7320,(R u1 Z39 1)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z4879 u76 76) u117 117),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨Z1962,(R Z5594 u117 117),Z1962,Z1962⟩,⟨(R u62 Z2790 62),Z6484,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z326 71),Z4208,(R Z7593 u28 28),(R u71 Z326 71)⟩,⟨(R u121 Z1277 121),Z5016,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z5711,Z2151,Z2151⟩,⟨(R (R Z3094 u28 28) u64 64),Z6761,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩⟩,⟨⟨Z609,Z4472,Z609,Z609⟩,⟨(R (R Z1628 u28 28) u64 64),(R Z5288 u117 117),(R (R Z1628 u28 28) u64 64),(R (R Z1628 u28 28) u64 64)⟩,⟨Z2345,(R Z5854 u120 120),Z2345,Z2345⟩,⟨Z3412,(R Z6895 u74 74),Z3412,Z3412⟩⟩,⟨⟨Z788,(R Z4715 u117 117),Z788,Z788⟩,⟨(R u99 Z1794 99),(R Z5491 u120 120),(R u99 Z1794 99),(R u99 Z1794 99)⟩,⟨(R u121 Z2542 121),Z6176,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3637,(R Z7059 u74 74),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),(R Z3984 u76 76),Z7372,(R u20 Z158 20)⟩,⟨Z1105,Z4925,Z1105,Z1105⟩,⟨(R u7 Z1992 7),Z5627,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2842 63),(R Z6552 u28 28),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4315 u93 93),Z7659,(R u71 Z363 71)⟩,⟨Z1375,Z5045,Z1375,Z1375⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z5743 u117 117),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,⟨(R u126 Z3202 126),Z6795,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z656,Z4535,Z656,Z656⟩,⟨(R Z1656 u94 94),(R Z5310 u120 120),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2382 126),Z5942,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3451,Z6928,Z3451,Z3451⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4770 u76 76) u93 93),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u52 Z1837 52),(R (R Z5517 u93 93) u117 117),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u52 Z2620 52),Z6248,(R u52 Z2620 52),(R u52 Z2620 52)⟩,⟨Z3713,(R Z7098 u74 74),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4043 u76 76),Z7456,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1141 7),(R Z4968 u93 93),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2041,(R Z5650 u120 120),Z2041,Z2041⟩,⟨(R u57 Z2940 57),Z6672,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4360 u120 120),(R Z7759 u28 28),(R u65 Z430 65)⟩,⟨Z1459,(R Z5227 u93 93),Z1459,Z1459⟩,⟨Z2260,(R Z5775 u117 117),Z2260,Z2260⟩,⟨Z3318,Z6825,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z707 7),Z4584,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1713,Z5436,Z1713,Z1713⟩,⟨(R u107 Z2440 107),Z6020,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3522,(R Z6972 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u90 Z910 90),(R (R Z4813 u76 76) u93 93),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1876,(R Z5540 u93 93),Z1876,Z1876⟩,⟨(R u52 Z2677 52),Z6313,(R u52 Z2677 52),(R u52 Z2677 52)⟩,⟨Z3758,(R Z7178 u28 28),Z3758,Z3758⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3764,(R Z7192 u28 28),(R u1 Z5 1)⟩,⟨(R u20 Z924 20),(R (R (R Z4822 u76 76) u93 93) u117 117),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨Z1894,(R (R Z5547 u93 93) u117 117),Z1894,Z1894⟩,⟨(R u52 (R u20 Z2682 20) 52),Z6336,(R u52 (R u20 Z2682 20) 52),(R u52 (R u20 Z2682 20) 52)⟩⟩,⟨⟨Z261,Z4064,Z7489,Z261⟩,⟨(R u7 Z1149 7),(R Z4977 u93 93),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2053,Z5661,Z2053,Z2053⟩,⟨(R (R u57 Z2948 57) u61 61),Z6708,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z462,(R Z4372 u93 93),Z7791,Z462⟩,⟨(R Z1471 u61 61),Z5235,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨(R Z2267 u43 43),Z5781,(R Z2267 u43 43),(R Z2267 u43 43)⟩,⟨Z3323,Z6836,Z3323,Z3323⟩⟩,⟨⟨(R u7 Z719 7),Z4631,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1730,Z5441,Z1730,Z1730⟩,⟨Z2461,Z6041,Z2461,Z2461⟩,⟨Z3533,Z6979,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,Z7266,(R u65 Z28 65)⟩,⟨(R u52 (R u20 Z986 20) 52),(R Z4847 u76 76),(R u52 (R u20 Z986 20) 52),(R u52 (R u20 Z986 20) 52)⟩,⟨Z1937,(R (R Z5578 u93 93) u120 120),Z1937,Z1937⟩,⟨(R Z2744 u61 61),Z6428,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u7 Z305 7),(R Z4107 u117 117),(R Z7568 u28 28),(R u7 Z305 7)⟩,⟨(R (R (R Z1231 u84 84) u87 87) u120 120),(R Z4999 u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120),(R (R (R Z1231 u84 84) u87 87) u120 120)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5694 u117 117),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z3022 57),(R Z6737 u74 74),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z550,Z4423,Z550,Z550⟩,⟨(R u63 Z1568 63),(R Z5264 u117 117),(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨(R Z2316 u61 61),(R Z5833 u117 117),(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨Z3373,Z6875,Z3373,Z3373⟩⟩,⟨⟨Z758,(R Z4683 u120 120),Z758,Z758⟩,⟨Z1755,(R Z5470 u120 120),Z1755,Z1755⟩,⟨Z2501,(R Z6112 u74 74),Z2501,Z2501⟩,⟨Z3613,(R Z7038 u74 74),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3880,Z7334,(R u1 Z45 1)⟩,⟨Z1079,(R Z4887 u76 76),Z1079,Z1079⟩,⟨Z1969,Z5601,Z1969,Z1969⟩,⟨(R (R Z2821 u117 117) u120 120),Z6500,(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩⟩,⟨⟨(R u7 Z336 7),Z4224,Z7629,(R u7 Z336 7)⟩,⟨(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),Z5030,(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1340 u74 74) 90) u94 94) u122 122)⟩,⟨(R Z2183 u122 122),Z5725,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R Z3120 u122 122),Z6771,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z625,Z4495,Z625,Z625⟩,⟨Z1637,(R Z5295 u120 120),Z1637,Z1637⟩,⟨(R u62 Z2354 62),(R (R Z5863 u117 117) u120 120),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3422,Z6901,Z3422,Z3422⟩⟩,⟨⟨(R Z806 u76 76),(R Z4736 u76 76),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R u107 (R u99 Z1808 99) 107),Z5501,(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R u52 Z2576 52),(R Z6196 u28 28),(R u52 Z2576 52),(R u52 Z2576 52)⟩,⟨Z3671,(R Z7071 u74 74),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u76 76),(R Z3999 u76 76),Z7414,(R (R Z189 u67 67) u76 76)⟩,⟨Z1118,(R Z4952 u93 93),Z1118,Z1118⟩,⟨(R u71 Z2012 71),Z5633,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u52 Z2879 52),Z6580,(R u52 Z2879 52),(R u52 Z2879 52)⟩⟩,⟨⟨(R u71 Z368 71),Z4328,Z7699,(R u71 Z368 71)⟩,⟨Z1389,(R Z5208 u93 93),Z1389,Z1389⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z5750 u120 120),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,⟨(R u63 Z3230 63),Z6806,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z677,Z4547,Z677,Z677⟩,⟨(R u1 Z1678 1),(R Z5423 u93 93),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u126 Z2391 126),Z5972,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3458,(R Z6936 u28 28),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z853 65),(R (R Z4781 u76 76) u120 120),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u99 Z1849 99),(R Z5526 u93 93),(R u99 Z1849 99),(R u99 Z1849 99)⟩,⟨(R Z2661 u116 116),Z6272,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3733,(R (R Z7128 u28 28) u74 74),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3801,Z7216,(R u1 Z11 1)⟩,⟨(R (R (R Z964 u67 67) u84 84) u87 87),(R Z4830 u76 76),(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1902,(R (R Z5562 u93 93) u117 117),Z1902,Z1902⟩,⟨(R u52 (R u20 Z2686 20) 52),Z6356,(R u52 (R u20 Z2686 20) 52),(R u52 (R u20 Z2686 20) 52)⟩⟩,⟨⟨Z269,Z4072,Z7500,Z269⟩,⟨Z1191,Z4984,Z1191,Z1191⟩,⟨Z2061,(R Z5669 u120 120),Z2061,Z2061⟩,⟨(R u121 Z2957 121),Z6717,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z496,(R Z4392 u93 93),Z7804,Z496⟩,⟨(R u62 Z1510 62),Z5242,(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u107 Z2273 107),Z5817,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3328,(R Z6843 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z725 7),Z4643,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1738,Z5449,Z1738,Z1738⟩,⟨(R Z2477 u64 64),Z6056,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3575,Z6991,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,Z7294,(R u65 Z32 65)⟩,⟨Z1032,(R Z4861 u76 76),Z1032,Z1032⟩,⟨Z1951,(R (R Z5584 u93 93) u120 120),Z1951,Z1951⟩,⟨(R u62 Z2777 62),Z6448,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u7 Z315 7),Z4115,Z7579,(R u7 Z315 7)⟩,⟨(R u57 Z1248 57),Z5005,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5699 u120 120),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u121 Z3046 121),Z6750,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z557,Z4439,Z557,Z557⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5270,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2330,Z5841,Z2330,Z2330⟩,⟨Z3380,(R Z6887 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z776,(R Z4695 u117 117),Z776,Z776⟩,⟨Z1759,Z5483,Z1759,Z1759⟩,⟨Z2505,(R Z6128 u74 74),Z2505,Z2505⟩,⟨Z3617,(R Z7042 u74 74),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3884,(R Z7343 u28 28),(R u65 Z67 65)⟩,⟨Z1088,(R (R Z4894 u76 76) u117 117),Z1088,Z1088⟩,⟨Z1974,Z5610,Z1974,Z1974⟩,⟨Z2828,Z6516,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z340 7),Z4235,(R Z7643 u28 28),(R u7 Z340 7)⟩,⟨(R Z1363 u28 28),Z5034,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2188 u74 74) u122 122),Z5733,(R (R Z2188 u74 74) u122 122),(R (R Z2188 u74 74) u122 122)⟩,⟨(R u62 Z3191 62),Z6781,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z647,(R Z4504 u120 120),Z647,Z647⟩,⟨Z1641,(R Z5300 u120 120),Z1641,Z1641⟩,⟨(R u62 Z2362 62),Z5874,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3428,Z6912,Z3428,Z3428⟩⟩,⟨⟨(R Z810 u76 76),(R Z4744 u76 76),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u52 Z1830 52),(R Z5509 u93 93),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2605,Z6220,Z2605,Z2605⟩,⟨Z3689,(R Z7078 u74 74),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R Z4020 u76 76),Z7435,(R (R Z193 u76 76) u84 84)⟩,⟨(R Z1126 u94 94),Z4956,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5640 u120 120),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u52 Z2897 52),Z6597,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R u1 Z389 1),Z4343,Z7723,(R u1 Z389 1)⟩,⟨(R u90 Z1421 90),Z5214,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2253,(R Z5765 u120 120),Z2253,Z2253⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6814,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z693,Z4568,Z693,Z693⟩,⟨(R u65 Z1695 65),(R (R Z5427 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u63 Z2404 63),Z5988,(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3472,Z6950,Z3472,Z3472⟩⟩,⟨⟨(R u20 Z877 20),(R Z4801 u76 76),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨Z1857,(R Z5530 u93 93),Z1857,Z1857⟩,⟨(R u52 (R u20 Z2670 20) 52),Z6292,(R u52 (R u20 Z2670 20) 52),(R u52 (R u20 Z2670 20) 52)⟩,⟨Z3739,(R Z7141 u74 74),Z3739,Z3739⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3809,Z7232,(R u1 Z15 1)⟩,⟨(R u20 Z971 20),(R (R Z4835 u76 76) u120 120),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R Z1923 u117 117),(R Z5567 u93 93),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z2726,Z6380,Z2726,Z2726⟩⟩,⟨⟨Z290,Z4091,(R Z7512 u28 28),Z290⟩,⟨Z1197,(R Z4988 u120 120),Z1197,Z1197⟩,⟨(R Z2077 u120 120),(R Z5683 u117 117),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u121 Z2961 121),Z6723,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z517 u43 43),(R (R Z4405 u93 93) u117 117),Z7845,(R Z517 u43 43)⟩,⟨Z1553,Z5251,Z1553,Z1553⟩,⟨Z2280,Z5821,Z2280,Z2280⟩,⟨Z3339,Z6852,Z3339,Z3339⟩⟩,⟨⟨(R u71 Z740 71),(R Z4660 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1743,Z5456,Z1743,Z1743⟩,⟨Z2485,Z6068,Z2485,Z2485⟩,⟨Z3593,Z7003,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3868,Z7299,(R u1 Z36 1)⟩,⟨Z1047,(R Z4866 u76 76),Z1047,Z1047⟩,⟨Z1957,Z5591,Z1957,Z1957⟩,⟨(R u62 Z2786 62),Z6472,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4197 u93 93),(R Z7589 u28 28),(R u71 Z320 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5013,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2128 121),(R Z5705 u120 120),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3059 121),Z6755,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z599,(R Z4455 u117 117),Z599,Z599⟩,⟨Z1606,Z5275,Z1606,Z1606⟩,⟨Z2339,(R (R Z5847 u117 117) u120 120),Z2339,Z2339⟩,⟨Z3386,(R (R Z6891 u28 28) u74 74),Z3386,Z3386⟩⟩,⟨⟨Z782,Z4704,Z782,Z782⟩,⟨Z1763,Z5488,Z1763,Z1763⟩,⟨(R u57 Z2518 57),(R Z6160 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3632,(R Z7055 u74 74),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3914,(R Z7359 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1100,(R (R Z4901 u76 76) u120 120),Z1100,Z1100⟩,⟨(R u7 Z1981 7),Z5615,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u63 Z2836 63),(R Z6536 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z344 7),Z4247,(R Z7651 u28 28),(R u7 Z344 7)⟩,⟨Z1372,(R Z5039 u120 120),Z1372,Z1372⟩,⟨(R u107 (R u99 Z2220 99) 107),Z5738,(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,⟨(R u126 Z3197 126),Z6789,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z652,Z4527,Z652,Z652⟩,⟨Z1652,Z5305,Z1652,Z1652⟩,⟨(R u62 Z2368 62),Z5906,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3445,Z6923,Z3445,Z3445⟩⟩,⟨⟨(R u1 Z828 1),(R (R Z4748 u76 76) u120 120),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u52 Z1834 52),(R Z5514 u93 93),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R Z2611 u122 122),Z6240,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3696,(R Z7095 u74 74),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4031 u76 76),(R Z7449 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1135 7),(R Z4963 u120 120),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2030,Z5645,Z2030,Z2030⟩,⟨(R u57 Z2936 57),Z6656,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4355 u117 117),(R Z7737 u28 28),(R u1 Z405 1)⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5223 u93 93),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2257,(R Z5770 u117 117),Z2257,Z2257⟩,⟨(R u126 Z3306 126),(R Z6819 u28 28),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z4579 u120 120),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R u65 Z1703 65),Z5432,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2429,Z6008,Z2429,Z2429⟩,⟨Z3517,(R Z6961 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u90 Z907 90),(R Z4808 u76 76),(R u90 Z907 90),(R u90 Z907 90)⟩,⟨Z1871,(R Z5537 u93 93),Z1871,Z1871⟩,⟨(R u52 Z2674 52),Z6305,(R u52 Z2674 52),(R u52 Z2674 52)⟩,⟨Z3754,(R Z7169 u74 74),Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3829,(R Z7252 u28 28),(R u65 Z20 65)⟩,⟨(R u52 (R u20 Z977 20) 52),(R Z4842 u76 76),(R u52 (R u20 Z977 20) 52),(R u52 (R u20 Z977 20) 52)⟩,⟨Z1927,(R (R Z5573 u93 93) u117 117),Z1927,Z1927⟩,⟨Z2738,Z6404,Z2738,Z2738⟩⟩,⟨⟨Z296,Z4099,(R Z7522 u28 28),Z296⟩,⟨Z1206,Z4995,Z1206,Z1206⟩,⟨(R Z2081 u120 120),(R Z5689 u117 117),(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z6732 u74 74),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u107 Z538 107),(R (R Z4411 u93 93) u120 120),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u63 Z1560 63),Z5256,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2295,(R Z5828 u117 117),Z2295,Z2295⟩,⟨Z3353,Z6860,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z748 71),Z4668,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1750,Z5465,Z1750,Z1750⟩,⟨Z2495,Z6092,Z2495,Z2495⟩,⟨Z3608,Z7026,Z3608,Z3608⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3876,(R Z7322 u28 28),(R u1 Z40 1)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z4883 u76 76),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z1963,(R Z5595 u120 120),Z1963,Z1963⟩,⟨(R u62 Z2792 62),Z6492,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4212,(R Z7594 u28 28),(R u71 Z331 71)⟩,⟨(R u90 Z1316 90),(R Z5017 u117 117),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨Z2157,Z5712,Z2157,Z2157⟩,⟨Z3104,Z6764,Z3104,Z3104⟩⟩,⟨⟨Z618,Z4473,Z618,Z618⟩,⟨(R (R Z1629 u28 28) u64 64),(R Z5289 u120 120),(R (R Z1629 u28 28) u64 64),(R (R Z1629 u28 28) u64 64)⟩,⟨Z2346,Z5855,Z2346,Z2346⟩,⟨Z3413,(R Z6896 u74 74),Z3413,Z3413⟩⟩,⟨⟨Z798,(R Z4716 u117 117),Z798,Z798⟩,⟨(R u107 (R u99 Z1796 99) 107),Z5492,(R u107 (R u99 Z1796 99) 107),(R u107 (R u99 Z1796 99) 107)⟩,⟨(R u121 Z2547 121),Z6180,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3641,(R Z7060 u74 74),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z159,(R Z3991 u76 76),Z7398,Z159⟩,⟨Z1106,Z4926,Z1106,Z1106⟩,⟨(R u7 Z1993 7),(R Z5628 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6560 u28 28),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4316 u93 93),Z7674,(R u71 Z364 71)⟩,⟨Z1379,(R Z5048 u120 120),Z1379,Z1379⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z5744 u120 120),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,⟨(R u126 Z3207 126),(R Z6796 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z657,(R Z4539 u117 117),Z657,Z657⟩,⟨(R Z1658 u94 94),(R Z5418 u93 93),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2384 126),Z5956,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3452,Z6929,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z845 65),(R Z4771 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u52 Z1838 52),(R (R Z5518 u93 93) u120 120),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R u99 Z2651 99),Z6252,(R u99 Z2651 99),(R u99 Z2651 99)⟩,⟨Z3725,(R Z7107 u74 74),Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4044 u76 76),Z7457,(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1143 7),(R Z4971 u93 93),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2042,Z5656,Z2042,Z2042⟩,⟨(R u57 Z2941 57),Z6680,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z431 65),Z4363,Z7771,(R u65 Z431 65)⟩,⟨Z1461,(R Z5228 u93 93),Z1461,Z1461⟩,⟨Z2261,(R Z5776 u120 120),Z2261,Z2261⟩,⟨Z3319,(R Z6829 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u7 Z710 7),Z4623,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1717,Z5437,Z1717,Z1717⟩,⟨(R Z2451 u127 127),Z6028,(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3524,Z6973,Z3524,Z3524⟩⟩,⟨⟨(R Z913 u84 84),(R (R Z4815 u76 76) u93 93),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1879,(R Z5543 u93 93),Z1879,Z1879⟩,⟨(R u52 Z2678 52),Z6316,(R u52 Z2678 52),(R u52 Z2678 52)⟩,⟨Z3759,Z7179,Z3759,Z3759⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3778,Z7193,(R u1 Z6 1)⟩,⟨(R u20 Z926 20),(R (R (R Z4823 u76 76) u93 93) u120 120),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨Z1895,(R (R Z5548 u93 93) u120 120),Z1895,Z1895⟩,⟨(R u52 Z2683 52),Z6340,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨Z264,(R Z4067 u93 93),Z7490,Z264⟩,⟨Z1182,Z4979,Z1182,Z1182⟩,⟨Z2054,Z5665,Z2054,Z2054⟩,⟨(R u121 Z2954 121),(R Z6713 u74 74),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4379 u93 93),Z7793,(R Z464 u26 26)⟩,⟨(R Z1472 u61 61),Z5237,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u107 Z2269 107),(R (R Z5783 u117 117) u120 120),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3324,Z6838,Z3324,Z3324⟩⟩,⟨⟨(R u7 Z720 7),(R Z4635 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1734,Z5444,Z1734,Z1734⟩,⟨Z2463,Z6044,Z2463,Z2463⟩,⟨Z3534,Z6981,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3858,Z7267,(R u65 Z29 65)⟩,⟨(R u52 (R u20 Z989 20) 52),(R Z4852 u76 76),(R u52 (R u20 Z989 20) 52),(R u52 (R u20 Z989 20) 52)⟩,⟨Z1946,(R Z5579 u93 93),Z1946,Z1946⟩,⟨(R Z2745 u61 61),Z6432,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4108 u117 117),Z7569,(R u7 Z310 7)⟩,⟨(R (R Z1232 u87 87) u120 120),Z5000,(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u121 Z2115 121),(R Z5695 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z6739 u74 74),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z551,Z4424,Z551,Z551⟩,⟨(R u63 Z1569 63),(R Z5265 u120 120),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R Z2318 u61 61),(R Z5835 u120 120),(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨Z3375,(R Z6884 u74 74),Z3375,Z3375⟩⟩,⟨⟨Z770,(R Z4684 u120 120),Z770,Z770⟩,⟨Z1756,Z5471,Z1756,Z1756⟩,⟨Z2502,(R Z6116 u74 74),Z2502,Z2502⟩,⟨Z3614,(R Z7039 u74 74),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,Z7337,(R u65 Z62 65)⟩,⟨Z1080,(R Z4889 u76 76),Z1080,Z1080⟩,⟨Z1971,(R Z5605 u120 120),Z1971,Z1971⟩,⟨Z2825,Z6504,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z337 7),Z4227,(R Z7633 u28 28),(R u7 Z337 7)⟩,⟨Z1341,Z5031,Z1341,Z1341⟩,⟨(R (R Z2185 u74 74) u122 122),(R Z5729 u120 120),(R (R Z2185 u74 74) u122 122),(R (R Z2185 u74 74) u122 122)⟩,⟨(R (R Z3121 u116 116) u122 122),Z6774,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z629,Z4496,Z629,Z629⟩,⟨Z1638,Z5296,Z1638,Z1638⟩,⟨(R u62 Z2356 62),(R Z5864 u117 117),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3424,Z6905,Z3424,Z3424⟩⟩,⟨⟨(R Z807 u76 76),(R Z4739 u76 76),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R u99 (R Z1814 u67 67) 99),(R (R Z5503 u117 117) u120 120),(R u99 (R Z1814 u67 67) 99),(R u99 (R Z1814 u67 67) 99)⟩,⟨Z2585,Z6200,Z2585,Z2585⟩,⟨Z3674,(R (R Z7072 u28 28) u74 74),Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u84 84),(R Z4004 u76 76),Z7419,(R (R Z190 u67 67) u84 84)⟩,⟨Z1121,Z4953,Z1121,Z1121⟩,⟨(R u71 Z2013 71),(R Z5634 u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u52 Z2884 52),Z6584,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u71 Z369 71),Z4332,Z7700,(R u71 Z369 71)⟩,⟨Z1390,Z5209,Z1390,Z1390⟩,⟨(R u107 (R u99 Z2235 99) 107),Z5761,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,⟨(R u63 Z3231 63),Z6807,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z680,Z4548,Z680,Z680⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5424 u93 93),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨(R u126 Z2393 126),Z5976,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3469,Z6937,Z3469,Z3469⟩⟩,⟨⟨(R u65 Z854 65),(R Z4782 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u99 Z1851 99),(R Z5527 u93 93),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u52 Z2667 52),Z6276,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3735,(R (R Z7132 u28 28) u74 74),Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3803,(R Z7217 u28 28),(R u1 Z12 1)⟩,⟨(R (R (R Z966 u67 67) u84 84) u87 87),(R Z4832 u76 76),(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1919,(R (R Z5563 u93 93) u120 120),Z1919,Z1919⟩,⟨Z2722,Z6360,Z2722,Z2722⟩⟩,⟨⟨Z270,Z4076,Z7501,Z270⟩,⟨(R u20 Z1193 20),Z4985,(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨Z2067,Z5670,Z2067,Z2067⟩,⟨(R u121 Z2958 121),Z6718,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z499,(R Z4400 u93 93),Z7808,Z499⟩,⟨(R u62 Z1515 62),(R Z5243 u117 117),(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨(R u107 Z2274 107),Z5818,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3333,(R Z6844 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u71 Z733 71),Z4644,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1739,(R Z5451 u120 120),Z1739,Z1739⟩,⟨(R Z2478 u64 64),Z6057,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3579,(R Z6992 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3863,Z7295,(R u65 Z33 65)⟩,⟨Z1038,(R Z4862 u76 76),Z1038,Z1038⟩,⟨Z1952,Z5587,Z1952,Z1952⟩,⟨(R u62 Z2780 62),Z6452,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z316 7),Z4116,Z7584,(R u7 Z316 7)⟩,⟨(R u57 Z1253 57),(R Z5008 u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5700,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6751,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z559,Z4443,Z559,Z559⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),Z5271,(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨Z2332,(R Z5843 u117 117),Z2332,Z2332⟩,⟨Z3382,(R Z6888 u74 74),Z3382,Z3382⟩⟩,⟨⟨Z777,(R Z4699 u120 120),Z777,Z777⟩,⟨Z1760,(R Z5484 u117 117),Z1760,Z1760⟩,⟨Z2506,(R (R Z6132 u28 28) u74 74),Z2506,Z2506⟩,⟨Z3618,(R Z7044 u74 74),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3885,(R Z7356 u28 28),(R u65 Z68 65)⟩,⟨Z1097,(R (R Z4895 u76 76) u120 120),Z1097,Z1097⟩,⟨Z1975,Z5611,Z1975,Z1975⟩,⟨Z2829,Z6520,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z341 7),(R Z4240 u117 117),(R Z7646 u28 28),(R u7 Z341 7)⟩,⟨(R Z1364 u28 28),Z5036,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u107 Z2216 107),(R Z5734 u117 117),(R u107 Z2216 107),(R u107 Z2216 107)⟩,⟨(R u62 Z3193 62),Z6782,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R Z649 u93 93),Z4508,(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1649,Z5301,Z1649,Z1649⟩,⟨(R u62 Z2364 62),Z5878,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3430,Z6919,Z3430,Z3430⟩⟩,⟨⟨Z811,(R Z4745 u76 76),Z811,Z811⟩,⟨Z1831,(R Z5510 u93 93),Z1831,Z1831⟩,⟨(R (R Z2607 u116 116) u122 122),Z6224,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3690,(R Z7083 u74 74),Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z194,(R Z4021 u76 76),Z7440,Z194⟩,⟨(R Z1127 u94 94),Z4958,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5641,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨(R Z2902 u64 64),Z6600,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u1 Z392 1),Z4344,Z7729,(R u1 Z392 1)⟩,⟨(R u90 Z1424 90),Z5215,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2254,Z5766,Z2254,Z2254⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6815,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R (R Z699 u74 74) u94 94),Z4571,(R (R Z699 u74 74) u94 94),(R (R Z699 u74 74) u94 94)⟩,⟨(R u99 (R u65 Z1698 65) 99),(R (R Z5428 u93 93) u120 120),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R u63 Z2415 63),(R Z5992 u28 28),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3501,Z6955,Z3501,Z3501⟩⟩,⟨⟨(R u90 Z895 90),(R Z4802 u76 76),(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1859,(R Z5532 u93 93),Z1859,Z1859⟩,⟨(R u52 Z2671 52),Z6296,(R u52 Z2671 52),(R u52 Z2671 52)⟩,⟨Z3741,(R Z7146 u74 74),Z3741,Z3741⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3823,Z7239,(R u1 Z16 1)⟩,⟨(R u20 Z973 20),(R Z4836 u76 76),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1924,(R (R Z5568 u93 93) u117 117),Z1924,Z1924⟩,⟨Z2729,Z6384,Z2729,Z2729⟩⟩,⟨⟨Z293,Z4092,Z7513,Z293⟩,⟨(R u20 Z1199 20),Z4989,(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2078,(R Z5684 u120 120),Z2078,Z2078⟩,⟨(R u121 Z2962 121),Z6725,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z518 u43 43),(R (R Z4407 u93 93) u117 117),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1554,Z5253,Z1554,Z1554⟩,⟨Z2282,Z5823,Z2282,Z2282⟩,⟨Z3341,Z6857,Z3341,Z3341⟩⟩,⟨⟨(R u71 Z742 71),(R Z4663 u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1744,Z5457,Z1744,Z1744⟩,⟨Z2488,Z6080,Z2488,Z2488⟩,⟨Z3594,Z7012,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3873,Z7303,(R u1 Z37 1)⟩,⟨Z1049,(R Z4876 u76 76),Z1049,Z1049⟩,⟨Z1959,Z5592,Z1959,Z1959⟩,⟨(R u62 Z2787 62),Z6476,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4199 u93 93),(R Z7591 u28 28),(R u71 Z322 71)⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5014,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨Z2136,Z5709,Z2136,Z2136⟩,⟨(R u121 (R u107 Z3060 107) 121),Z6759,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z605,(R Z4459 u120 120),Z605,Z605⟩,⟨Z1608,Z5285,Z1608,Z1608⟩,⟨Z2342,(R Z5848 u117 117),Z2342,Z2342⟩,⟨Z3388,(R Z6892 u74 74),Z3388,Z3388⟩⟩,⟨⟨Z783,(R (R Z4711 u117 117) u120 120),Z783,Z783⟩,⟨Z1764,Z5489,Z1764,Z1764⟩,⟨(R u121 Z2535 121),(R Z6168 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3633,(R Z7056 u74 74),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3976 u76 76),Z7364,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1102,(R Z4923 u93 93),Z1102,Z1102⟩,⟨(R u7 Z1986 7),Z5625,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2837,(R Z6548 u28 28),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z361 71),Z4248,Z7654,(R u71 Z361 71)⟩,⟨Z1373,Z5040,Z1373,Z1373⟩,⟨(R u107 Z2221 107),(R Z5740 u120 120),(R u107 Z2221 107),(R u107 Z2221 107)⟩,⟨(R u126 Z3198 126),Z6793,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨Z653,Z4528,Z653,Z653⟩,⟨(R Z1654 u94 94),(R (R Z5307 u117 117) u120 120),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2377 126),Z5910,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3446,Z6924,Z3446,Z3446⟩⟩,⟨⟨(R u1 Z830 1),(R Z4749 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u52 Z1835 52),(R Z5515 u93 93),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6244,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3708,(R Z7096 u74 74),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4036 u76 76) u117 117),Z7453,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1137 7),Z4964,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2031,(R (R Z5647 u117 117) u120 120),Z2031,Z2031⟩,⟨(R u57 Z2937 57),Z6660,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4356 u117 117),(R Z7740 u28 28),(R u65 Z424 65)⟩,⟨Z1450,(R Z5224 u93 93),Z1450,Z1450⟩,⟨Z2258,(R Z5771 u120 120),Z2258,Z2258⟩,⟨(R (R Z3315 u120 120) u127 127),Z6820,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R (R Z704 u74 74) u94 94),(R Z4580 u120 120),(R (R Z704 u74 74) u94 94),(R (R Z704 u74 74) u94 94)⟩,⟨(R u65 Z1704 65),Z5433,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u107 Z2434 107),Z6012,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3519,Z6965,Z3519,Z3519⟩⟩,⟨⟨(R u90 Z908 90),(R (R Z4809 u76 76) u117 117),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨Z1873,(R (R Z5538 u93 93) u117 117),Z1873,Z1873⟩,⟨(R u52 (R u20 Z2675 20) 52),Z6308,(R u52 (R u20 Z2675 20) 52),(R u52 (R u20 Z2675 20) 52)⟩,⟨Z3756,Z7173,Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R Z7253 u28 28),(R u65 Z21 65)⟩,⟨(R u52 (R u20 Z980 20) 52),(R Z4844 u76 76),(R u52 (R u20 Z980 20) 52),(R u52 (R u20 Z980 20) 52)⟩,⟨Z1928,(R (R Z5574 u93 93) u120 120),Z1928,Z1928⟩,⟨(R Z2740 u61 61),Z6408,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨Z297,Z4100,Z7535,Z297⟩,⟨Z1222,Z4996,Z1222,Z1222⟩,⟨(R Z2082 u120 120),(R Z5690 u120 120),(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z6733 u74 74),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R Z4412 u93 93) u120 120),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨Z1564,Z5258,Z1564,Z1564⟩,⟨Z2304,(R Z5829 u120 120),Z2304,Z2304⟩,⟨Z3355,Z6862,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z749 71),Z4675,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1752,Z5466,Z1752,Z1752⟩,⟨Z2498,Z6100,Z2498,Z2498⟩,⟨Z3609,Z7027,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3877,Z7327,(R u1 Z41 1)⟩,⟨Z1076,(R Z4884 u76 76),Z1076,Z1076⟩,⟨Z1965,Z5596,Z1965,Z1965⟩,⟨(R u126 Z2815 126),(R Z6493 u28 28),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R (R u71 (R Z333 u67 67) 71) u87 87),Z4215,(R Z7596 u28 28),(R (R u71 (R Z333 u67 67) 71) u87 87)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),(R Z5018 u120 120),(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨Z2159,(R Z5713 u117 117),Z2159,Z2159⟩,⟨Z3116,Z6767,Z3116,Z3116⟩⟩,⟨⟨Z620,Z4484,Z620,Z620⟩,⟨(R Z1630 u64 64),Z5290,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨Z2347,(R (R Z5857 u117 117) u120 120),Z2347,Z2347⟩,⟨Z3415,(R Z6897 u74 74),Z3415,Z3415⟩⟩,⟨⟨Z800,(R Z4723 u120 120),Z800,Z800⟩,⟨(R u99 Z1797 99),Z5497,(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R u121 Z2548 121),Z6184,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3661,(R Z7064 u74 74),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3992 u76 76),Z7400,(R u20 Z161 20)⟩,⟨Z1108,Z4927,Z1108,Z1108⟩,⟨(R u7 Z1997 7),(R Z5629 u120 120),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R Z6568 u28 28),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4319,Z7678,(R u71 Z365 71)⟩,⟨Z1381,Z5049,Z1381,Z1381⟩,⟨(R u107 (R u99 Z2226 99) 107),Z5745,(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,⟨(R u126 (R (R Z3210 u94 94) u122 122) 126),Z6797,(R u126 (R (R Z3210 u94 94) u122 122) 126),(R u126 (R (R Z3210 u94 94) u122 122) 126)⟩⟩,⟨⟨Z663,(R Z4540 u117 117),Z663,Z663⟩,⟨Z1659,(R Z5419 u93 93),Z1659,Z1659⟩,⟨(R u126 Z2386 126),(R Z5960 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3454,Z6931,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z847 65),(R Z4772 u76 76),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u99 Z1845 99),(R Z5519 u93 93),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u99 Z2655 99),(R Z6256 u28 28),(R u99 Z2655 99),(R u99 Z2655 99)⟩,⟨Z3726,(R (R Z7108 u28 28) u74 74),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4055,Z7458,(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1145 7),(R Z4972 u93 93),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2044,Z5657,Z2044,Z2044⟩,⟨(R u57 Z2945 57),Z6688,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z436 u74 74),Z4364,Z7772,(R Z436 u74 74)⟩,⟨Z1464,(R (R Z5231 u93 93) u117 117),Z1464,Z1464⟩,⟨Z2262,Z5777,Z2262,Z2262⟩,⟨Z3320,Z6830,Z3320,Z3320⟩⟩,⟨⟨(R u7 Z713 7),Z4624,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1723,Z5438,Z1723,Z1723⟩,⟨Z2454,(R Z6032 u74 74),Z2454,Z2454⟩,⟨Z3527,Z6974,Z3527,Z3527⟩⟩,⟨⟨Z917,(R (R Z4818 u76 76) u93 93),Z917,Z917⟩,⟨Z1885,(R Z5544 u93 93),Z1885,Z1885⟩,⟨(R u52 (R u20 Z2679 20) 52),Z6320,(R u52 (R u20 Z2679 20) 52),(R u52 (R u20 Z2679 20) 52)⟩,⟨Z3760,Z7183,Z3760,Z3760⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3780,Z7198,(R u1 Z7 1)⟩,⟨Z943,(R (R Z4824 u76 76) u93 93),Z943,Z943⟩,⟨Z1897,(R Z5549 u93 93),Z1897,Z1897⟩,⟨(R u52 (R u20 Z2684 20) 52),Z6348,(R u52 (R u20 Z2684 20) 52),(R u52 (R u20 Z2684 20) 52)⟩⟩,⟨⟨Z267,(R Z4068 u93 93),(R Z7491 u28 28),Z267⟩,⟨(R u20 Z1183 20),Z4981,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨Z2055,Z5666,Z2055,Z2055⟩,⟨(R u121 Z2955 121),Z6715,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R Z465 u26 26),(R Z4380 u93 93),Z7795,(R Z465 u26 26)⟩,⟨(R u62 Z1504 62),Z5240,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u107 Z2270 107),(R Z5784 u117 117),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3325,(R Z6839 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z722 7),(R Z4636 u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1735,Z5447,Z1735,Z1735⟩,⟨Z2472,Z6048,Z2472,Z2472⟩,⟨Z3550,Z6983,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3859,Z7278,(R u65 Z30 65)⟩,⟨Z1023,(R (R Z4856 u76 76) u120 120),Z1023,Z1023⟩,⟨Z1948,(R (R (R Z5581 u93 93) u117 117) u120 120),Z1948,Z1948⟩,⟨Z2772,Z6436,Z2772,Z2772⟩⟩,⟨⟨(R u7 Z312 7),(R Z4111 u120 120),Z7572,(R u7 Z312 7)⟩,⟨(R (R (R Z1233 u84 84) u87 87) u120 120),Z5002,(R (R (R Z1233 u84 84) u87 87) u120 120),(R (R (R Z1233 u84 84) u87 87) u120 120)⟩,⟨(R u121 Z2117 121),Z5696,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6744 u74 74),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z553,Z4427,Z553,Z553⟩,⟨Z1574,Z5266,Z1574,Z1574⟩,⟨(R Z2319 u61 61),(R Z5839 u117 117),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨Z3376,(R Z6885 u74 74),Z3376,Z3376⟩⟩,⟨⟨Z771,Z4687,Z771,Z771⟩,⟨Z1757,Z5481,Z1757,Z1757⟩,⟨Z2503,(R Z6120 u74 74),Z2503,Z2503⟩,⟨Z3615,(R Z7040 u74 74),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3882,Z7338,(R u65 Z64 65)⟩,⟨Z1082,(R (R Z4891 u76 76) u120 120),Z1082,Z1082⟩,⟨Z1972,Z5606,Z1972,Z1972⟩,⟨Z2826,Z6512,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z338 7),Z4228,Z7634,(R u7 Z338 7)⟩,⟨Z1358,(R Z5032 u117 117),Z1358,Z1358⟩,⟨(R (R Z2186 u74 74) u122 122),Z5730,(R (R Z2186 u74 74) u122 122),(R (R Z2186 u74 74) u122 122)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6779,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨Z632,(R Z4499 u117 117),Z632,Z632⟩,⟨Z1639,Z5298,Z1639,Z1639⟩,⟨(R u62 Z2358 62),(R Z5866 u120 120),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3425,Z6909,Z3425,Z3425⟩⟩,⟨⟨Z808,(R Z4741 u76 76),Z808,Z808⟩,⟨Z1818,(R Z5504 u117 117),Z1818,Z1818⟩,⟨Z2593,Z6212,Z2593,Z2593⟩,⟨Z3675,(R Z7073 u74 74),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u67 67) u76 76) u84 84),(R Z4008 u76 76),Z7431,(R (R (R Z191 u67 67) u76 76) u84 84)⟩,⟨(R Z1123 u94 94),Z4954,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z5635 u120 120),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨(R u52 Z2885 52),Z6588,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u71 Z370 71),Z4339,Z7701,(R u71 Z370 71)⟩,⟨Z1391,Z5210,Z1391,Z1391⟩,⟨(R u107 Z2238 107),Z5762,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),(R Z6808 u28 28),(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z682,Z4560,Z682,Z682⟩,⟨(R u65 Z1692 65),(R Z5425 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2394 126),Z5980,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3470,Z6938,Z3470,Z3470⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4799 u76 76) u93 93),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u99 Z1853 99),(R (R Z5528 u93 93) u117 117),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u52 Z2668 52),Z6280,(R u52 Z2668 52),(R u52 Z2668 52)⟩,⟨Z3737,(R Z7137 u74 74),Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3806,Z7218,(R u1 Z13 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R Z4833 u76 76),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R Z1920 u117 117),(R Z5564 u93 93),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨Z2723,(R Z6364 u28 28),Z2723,Z2723⟩⟩,⟨⟨Z287,Z4080,Z7503,Z287⟩,⟨(R u20 Z1194 20),Z4986,(R u20 Z1194 20),(R u20 Z1194 20)⟩,⟨Z2071,Z5681,Z2071,Z2071⟩,⟨(R u121 Z2959 121),Z6719,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z514,(R Z4403 u93 93),Z7809,Z514⟩,⟨(R u62 Z1516 62),(R Z5244 u120 120),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨(R u107 Z2276 107),(R Z5819 u117 117),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨Z3335,Z6848,Z3335,Z3335⟩⟩,⟨⟨(R u71 Z736 71),Z4655,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1740,Z5452,Z1740,Z1740⟩,⟨(R Z2480 u64 64),Z6060,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3589,(R Z6995 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3864,(R Z7297 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z1044,(R Z4863 u76 76),Z1044,Z1044⟩,⟨Z1953,Z5588,Z1953,Z1953⟩,⟨(R u62 Z2781 62),(R Z6456 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z317 7),Z4195,Z7585,(R u7 Z317 7)⟩,⟨(R u57 Z1254 57),(R Z5009 u120 120),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R (R Z5702 u117 117) u120 120),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z3048 121),Z6753,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z561,Z4447,Z561,Z561⟩,⟨(R (R Z1604 u87 87) u127 127),(R Z5273 u117 117),(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2334,(R Z5844 u120 120),Z2334,Z2334⟩,⟨Z3384,(R Z6889 u74 74),Z3384,Z3384⟩⟩,⟨⟨Z779,(R Z4700 u120 120),Z779,Z779⟩,⟨Z1761,(R Z5485 u120 120),Z1761,Z1761⟩,⟨Z2507,(R Z6136 u74 74),Z2507,Z2507⟩,⟨Z3619,(R Z7049 u74 74),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3886,(R Z7357 u28 28),(R u65 Z71 65)⟩,⟨Z1098,(R Z4896 u76 76),Z1098,Z1098⟩,⟨Z1976,(R Z5613 u117 117),Z1976,Z1976⟩,⟨(R u63 Z2830 63),Z6524,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4243 u120 120),(R Z7647 u28 28),(R u7 Z342 7)⟩,⟨(R Z1366 u28 28),Z5037,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z5735 u120 120),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),(R Z6783 u28 28),(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨(R Z650 u93 93),Z4523,(R Z650 u93 93),(R Z650 u93 93)⟩,⟨Z1650,(R Z5303 u117 117),Z1650,Z1650⟩,⟨(R u62 Z2365 62),Z5886,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3441,Z6920,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z817 1),(R Z4746 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u52 Z1832 52),(R Z5511 u93 93),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨(R (R Z2608 u116 116) u122 122),Z6232,(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3691,(R Z7084 u74 74),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4023 u76 76),(R Z7444 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1128 u94 94),Z4959,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R Z5643 u117 117),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨(R u57 Z2933 57),Z6608,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u1 Z398 1),Z4348,(R Z7735 u28 28),(R u1 Z398 1)⟩,⟨Z1427,(R Z5219 u120 120),Z1427,Z1427⟩,⟨Z2255,Z5768,Z2255,Z2255⟩,⟨(R u126 Z3302 126),Z6817,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R (R Z701 u74 74) u94 94),(R Z4575 u117 117),(R (R Z701 u74 74) u94 94),(R (R Z701 u74 74) u94 94)⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5429 u93 93),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2423 u43 43),Z5993,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3503,Z6959,Z3503,Z3503⟩⟩,⟨⟨Z897,(R Z4803 u76 76),Z897,Z897⟩,⟨Z1862,(R Z5534 u93 93),Z1862,Z1862⟩,⟨(R u52 Z2672 52),Z6300,(R u52 Z2672 52),(R u52 Z2672 52)⟩,⟨Z3750,(R Z7147 u74 74),Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3826,(R Z7248 u28 28),(R u1 Z17 1)⟩,⟨(R u52 (R u20 Z974 20) 52),(R Z4838 u76 76),(R u52 (R u20 Z974 20) 52),(R u52 (R u20 Z974 20) 52)⟩,⟨Z1925,(R (R Z5569 u93 93) u120 120),Z1925,Z1925⟩,⟨Z2731,Z6392,Z2731,Z2731⟩⟩,⟨⟨Z294,Z4095,Z7518,Z294⟩,⟨(R u20 Z1200 20),Z4991,(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R Z2079 u120 120),Z5687,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u121 Z2963 121),Z6726,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z519 u43 43),(R (R Z4408 u93 93) u117 117),(R Z519 u43 43),(R Z519 u43 43)⟩,⟨(R u63 Z1557 63),(R Z5254 u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2285,(R Z5825 u120 120),Z2285,Z2285⟩,⟨Z3351,Z6858,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z745 71),(R Z4664 u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1746,Z5459,Z1746,Z1746⟩,⟨Z2489,Z6084,Z2489,Z2489⟩,⟨Z3595,Z7023,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3874,Z7304,(R u1 Z38 1)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z4877 u76 76),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z1960,Z5593,Z1960,Z1960⟩,⟨(R u62 Z2789 62),Z6480,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z324 71),Z4203,(R Z7592 u28 28),(R u71 Z324 71)⟩,⟨(R u121 Z1276 121),Z5015,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,Z5710,Z2145,Z2145⟩,⟨Z3071,Z6760,Z3071,Z3071⟩⟩,⟨⟨Z606,Z4463,Z606,Z606⟩,⟨Z1614,Z5287,Z1614,Z1614⟩,⟨Z2344,(R Z5850 u120 120),Z2344,Z2344⟩,⟨Z3390,(R Z6893 u74 74),Z3390,Z3390⟩⟩,⟨⟨Z787,(R (R Z4712 u117 117) u120 120),Z787,Z787⟩,⟨(R u107 (R u99 Z1793 99) 107),(R Z5490 u117 117),(R u107 (R u99 Z1793 99) 107),(R u107 (R u99 Z1793 99) 107)⟩,⟨(R u121 Z2541 121),Z6172,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,(R (R Z7058 u28 28) u74 74),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z141,(R Z3983 u76 76),Z7365,Z141⟩,⟨Z1103,Z4924,Z1103,Z1103⟩,⟨(R u7 Z1987 7),Z5626,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2839 63),(R Z6549 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4313 u93 93),Z7657,(R u71 Z362 71)⟩,⟨Z1374,Z5042,Z1374,Z1374⟩,⟨(R u107 Z2222 107),Z5741,(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨(R u126 Z3201 126),Z6794,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z654,Z4532,Z654,Z654⟩,⟨(R Z1655 u94 94),(R Z5308 u117 117),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2380 126),Z5918,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3447,Z6926,Z3447,Z3447⟩⟩,⟨⟨(R u65 Z840 65),(R Z4769 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1836,(R Z5516 u93 93),Z1836,Z1836⟩,⟨Z2613,Z6245,Z2613,Z2613⟩,⟨Z3710,(R (R Z7097 u28 28) u74 74),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4039 u76 76) u120 120),Z7455,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1139 7),(R Z4966 u93 93),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2032,(R Z5648 u117 117),Z2032,Z2032⟩,⟨(R u57 Z2939 57),Z6664,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4359 u120 120),(R Z7743 u28 28),(R u65 Z427 65)⟩,⟨Z1455,(R Z5225 u93 93),Z1455,Z1455⟩,⟨Z2259,Z5772,Z2259,Z2259⟩,⟨Z3317,Z6821,Z3317,Z3317⟩⟩,⟨⟨Z705,Z4583,Z705,Z705⟩,⟨Z1712,Z5435,Z1712,Z1712⟩,⟨(R u107 Z2438 107),Z6016,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3521,Z6971,Z3521,Z3521⟩⟩,⟨⟨Z909,(R (R Z4810 u76 76) u120 120),Z909,Z909⟩,⟨Z1874,(R (R Z5539 u93 93) u120 120),Z1874,Z1874⟩,⟨(R u52 (R u20 Z2676 20) 52),(R Z6312 u28 28),(R u52 (R u20 Z2676 20) 52),(R u52 (R u20 Z2676 20) 52)⟩,⟨Z3757,Z7176,Z3757,Z3757⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,Z7257,(R u65 Z22 65)⟩,⟨(R u20 Z982 20),(R (R Z4845 u76 76) u117 117),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1930,(R Z5575 u93 93),Z1930,Z1930⟩,⟨(R Z2741 u61 61),(R Z6412 u28 28),(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨Z298,Z4103,Z7553,Z298⟩,⟨(R (R Z1229 u84 84) u87 87),Z4997,(R (R Z1229 u84 84) u87 87),(R (R Z1229 u84 84) u87 87)⟩,⟨Z2083,Z5691,Z2083,Z2083⟩,⟨(R u62 (R u57 Z2971 57) 62),(R Z6734 u74 74),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z547,(R Z4415 u93 93),Z547,Z547⟩,⟨Z1565,Z5260,Z1565,Z1565⟩,⟨Z2310,Z5830,Z2310,Z2310⟩,⟨Z3359,Z6869,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z751 71),(R Z4679 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1753,Z5467,Z1753,Z1753⟩,⟨Z2499,(R Z6104 u74 74),Z2499,Z2499⟩,⟨Z3610,Z7030,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3878,Z7332,(R u1 Z42 1)⟩,⟨Z1077,(R (R Z4885 u76 76) u117 117),Z1077,Z1077⟩,⟨Z1966,Z5598,Z1966,Z1966⟩,⟨(R u126 Z2816 126),(R Z6496 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z334,Z4216,Z7601,Z334⟩,⟨(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),Z5019,(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122),(R (R (R u90 (R Z1337 u74 74) 90) u94 94) u122 122)⟩,⟨Z2161,(R Z5714 u120 120),Z2161,Z2161⟩,⟨(R (R Z3118 u116 116) u122 122),(R Z6769 u28 28),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨Z621,Z4485,Z621,Z621⟩,⟨(R (R Z1631 u28 28) u64 64),Z5292,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2348,(R Z5858 u117 117),Z2348,Z2348⟩,⟨Z3417,(R Z6898 u74 74),Z3417,Z3417⟩⟩,⟨⟨Z804,(R Z4724 u120 120),Z804,Z804⟩,⟨(R u107 (R u99 Z1799 99) 107),(R Z5499 u117 117),(R u107 (R u99 Z1799 99) 107),(R u107 (R u99 Z1799 99) 107)⟩,⟨(R Z2556 u117 117),Z6188,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3663,(R Z7069 u74 74),Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z163,(R (R Z3995 u76 76) u93 93),Z7412,Z163⟩,⟨Z1114,Z4929,Z1114,Z1114⟩,⟨(R u71 Z2007 71),Z5630,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6572,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z366 71),Z4320,(R Z7688 u28 28),(R u71 Z366 71)⟩,⟨Z1384,(R Z5052 u117 117),Z1384,Z1384⟩,⟨(R u107 (R u99 Z2230 99) 107),(R (R Z5747 u117 117) u120 120),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,⟨(R u63 Z3228 63),Z6802,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z675,(R Z4543 u120 120),Z675,Z675⟩,⟨(R u1 Z1666 1),(R Z5420 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2388 126),Z5964,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3455,Z6933,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z849 65),(R Z4778 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u99 Z1846 99),(R Z5524 u93 93),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u99 Z2658 99),Z6260,(R u99 Z2658 99),(R u99 Z2658 99)⟩,⟨Z3727,(R Z7119 u74 74),Z3727,Z3727⟩⟩⟩,⟨⟨⟨Z247,Z4056,Z7460,Z247⟩,⟨(R u7 Z1146 7),(R (R Z4975 u93 93) u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2047,Z5658,Z2047,Z2047⟩,⟨(R u57 Z2946 57),Z6692,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z453,(R Z4369 u93 93),Z7787,Z453⟩,⟨(R Z1469 u61 61),(R (R Z5232 u93 93) u120 120),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨(R Z2264 u43 43),(R Z5779 u117 117),(R Z2264 u43 43),(R Z2264 u43 43)⟩,⟨Z3321,Z6831,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z714 7),Z4627,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1726,(R Z5439 u117 117),Z1726,Z1726⟩,⟨Z2458,Z6036,Z2458,Z2458⟩,⟨Z3528,Z6976,Z3528,Z3528⟩⟩,⟨⟨(R u20 Z919 20),(R (R Z4819 u76 76) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨Z1888,(R Z5545 u93 93),Z1888,Z1888⟩,⟨(R u52 Z2680 52),Z6328,(R u52 Z2680 52),(R u52 Z2680 52)⟩,⟨Z3762,Z7189,Z3762,Z3762⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36004 ok36004)
