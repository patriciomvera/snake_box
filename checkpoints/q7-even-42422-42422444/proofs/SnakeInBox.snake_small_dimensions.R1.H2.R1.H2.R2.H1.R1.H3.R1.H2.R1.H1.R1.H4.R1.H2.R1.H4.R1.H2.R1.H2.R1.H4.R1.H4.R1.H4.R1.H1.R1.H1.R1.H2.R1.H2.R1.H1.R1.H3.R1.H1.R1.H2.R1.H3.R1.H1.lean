import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s38979 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3227973) (lf 1071984265401319456) (lf 57349)) (node (lf 123156108116112) (lf 981886979388424216) (lf 123156108116112) (lf 123156108116112)) (node (lf 936859236700815496) (lf 8043744288718243676218) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 130307497681061) (lf 828759097586614280) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 79791760605869320014209030) (lf 3252619) (lf 7305793455477668479024) (lf 79791760605869320014209030)) (node (lf 4093992997) (lf 981870486713860124) (lf 4093992997) (lf 4093992997)) (node (lf 14966989007) (lf 8855355999663247949896) (lf 14966989007) (lf 14966989007)) (node (lf 131407411765419) (lf 7674566187574735667212) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 14026940553) (lf 136348502523944) (lf 14026940553) (lf 14026940553)) (node (lf 1396180759362289686) (lf 102258876825640) (lf 1396180759362289686) (lf 1396180759362289686)) (node (lf 122609976631495) (lf 9150639020528540401750) (lf 122609976631495) (lf 122609976631495)) (node (lf 1007735) (lf 7453232284685629177876) (lf 1007735) (lf 1007735))) (node (node (lf 102814874558611) (lf 1117010364661170262) (lf 102814874558611) (lf 102814874558611)) (node (lf 55530505183301) (lf 900819985864589366) (lf 55530505183301) (lf 55530505183301)) (node (lf 53332690034775) (lf 1044912088490803208) (lf 53332690034775) (lf 53332690034775)) (node (lf 3211535) (lf 7674755344256643710998) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1597573) (lf 3293521) (lf 127555698196516) (lf 1597573)) (node (lf 8338730055520019054755) (lf 136347495432216) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 129207314784459) (lf 8855473085556978401338) (lf 129207314784459) (lf 129207314784459)) (node (lf 13208400242012121219142) (lf 8781532959386884407304) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 5167620109) (lf 3383707) (lf 127556637884486) (lf 5167620109)) (node (lf 7449468971) (lf 900805692213428252) (lf 7449468971) (lf 7449468971)) (node (lf 101553310987325458780586000) (lf 8486511190180933402696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 893029) (lf 909828289194442764) (lf 893029) (lf 893029))) (node (node (lf 14161207443) (lf 109960491499584) (lf 14161207443) (lf 14161207443)) (node (lf 1531963) (lf 963880277192015912) (lf 1531963) (lf 1531963)) (node (lf 5839069209) (lf 9150612004428334268512) (lf 5839069209) (lf 5839069209)) (node (lf 8121147447) (lf 1044946174157078548) (lf 8121147447) (lf 8121147447))) (node (node (lf 85837127663781805736230924) (lf 1080990363735162982) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1026930679425286276) (lf 8265060179407863906358) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 14967070935) (lf 5682272789415183171592) (lf 14967070935) (lf 14967070935)) (node (lf 3277083) (lf 7231862351899992031258) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409392645) (lf 3514795) (lf 891813892429758502) (lf 1409392645)) (node (lf 88859811120685952352403462) (lf 1080976068271767576) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 100344827939109294114947084) (lf 1026932871938015296) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071984270166769830) (lf 6124985642184786214924) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 1187979) (lf 117656804573208) (lf 1044949476047454278) (lf 1187979)) (node (lf 7583834161) (lf 8633977032190565351452) (lf 7583834161) (lf 7583834161)) (node (lf 132505178546321) (lf 9150548943038434689100) (lf 132505178546321) (lf 132505178546321)) (node (lf 13503521126143398363182) (lf 6124994653782087483412) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 84023517438318590189256710) (lf 918844280247222283) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 499741) (lf 981902372551442472) (lf 499741) (lf 499741)) (node (lf 104576584825608357357961242) (lf 666609718919331852) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 893021) (lf 6493992586751244533782) (lf 893021) (lf 893021))) (node (node (lf 2214846491) (lf 1035913683047514136) (lf 2214846491) (lf 2214846491)) (node (lf 127007083520195) (lf 8634085132875273601078) (lf 127007083520195) (lf 127007083520195)) (node (lf 123709890896033) (lf 7305604282303086018568) (lf 123709890896033) (lf 123709890896033)) (node (lf 3408169) (lf 7674755346455666966554) (lf 3408169) (lf 3408169)))) (node (node (node (lf 1105927) (lf 3539307) (lf 909828291207708714) (lf 1105927)) (node (lf 3959775267) (lf 1035951066443415576) (lf 3959775267) (lf 3959775267)) (node (lf 8707854109071898132620) (lf 1053965465221333056) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117024664621465800) (lf 7453160222693544607756) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1140957193) (lf 1008892087766876188) (lf 1140957193) (lf 1140957193)) (node (lf 12550856883) (lf 8412724189696705167388) (lf 12550856883) (lf 12550856883)) (node (lf 14430134419) (lf 9150621000632472748108) (lf 14430134419) (lf 14430134419)) (node (lf 1657386792662171696) (lf 6051252713483388846100) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 18143619751945) (lf 1080973870792310856) (lf 18143619751945) (lf 18143619751945)) (node (lf 5033746499) (lf 1080987063388209192) (lf 5033746499) (lf 5033746499)) (node (lf 6241869901) (lf 127555160989744) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 8191147084731138834454) (lf 3350935) (lf 3350935))) (node (node (lf 1318945) (lf 136347495235608) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 1053944574500143162) (lf 4899528713) (lf 4899528713)) (node (lf 15369789603) (lf 7305649318299359805448) (lf 15369789603) (lf 15369789603)) (node (lf 3408183) (lf 7231916398394055458848) (lf 3408183) (lf 3408183))))) (node (node (node (node (lf 548869) (lf 3260743) (lf 7453232293481722200100) (lf 548869)) (node (lf 2886000675) (lf 1053944574500093976) (lf 2886000675) (lf 2886000675)) (node (lf 1044949476249731208) (lf 8265123232001670463546) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 128108474179749) (lf 7674638242969750470664) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 900799099506311300) (lf 3449251) (lf 7674737344151785357360) (lf 900799099506311300)) (node (lf 4094042149) (lf 7379517370382741323804) (lf 4094042149) (lf 4094042149)) (node (lf 16040714443) (lf 8412679177889687191624) (lf 16040714443) (lf 16040714443)) (node (lf 1071986469458493610) (lf 6494001588452941152268) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 7674638256168252833928) (lf 1053942377423388726) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957927) (lf 1053944574500093992) (lf 101717107957927) (lf 101717107957927)) (node (lf 122060220809414) (lf 8855446081551400173658) (lf 122060220809414) (lf 122060220809414)) (node (lf 1007715) (lf 7305703368091958116372) (lf 1007715) (lf 1007715))) (node (node (lf 6862900449933387776138) (lf 1080983766665396314) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6778560517) (lf 1053942375476887606) (lf 6778560517) (lf 6778560517)) (node (lf 12913153249393756520526) (lf 6051198663690790535176) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3326223) (lf 6051252716781923729434) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1204363) (lf 3490133) (lf 7674755351953225105444) (lf 1204363)) (node (lf 55528088969221) (lf 1008916274136809496) (lf 55528088969221) (lf 55528088969221)) (node (lf 8634004080183119200394) (lf 9150666026733141884986) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 128108608643271) (lf 1044943974328483848) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 702640716170477700) (lf 85770966892568) (lf 130857454469230) (lf 702640716170477700)) (node (lf 1450159) (lf 1008892084880932892) (lf 1450159) (lf 1450159)) (node (lf 114912858317001) (lf 8486529204579442917448) (lf 114912858317001) (lf 114912858317001)) (node (lf 15906726093) (lf 7453367388276404027404) (lf 15906726093) (lf 15906726093))) (node (node (lf 1220629) (lf 119855827861568) (lf 1220629) (lf 1220629)) (node (lf 11585104750433446281242) (lf 1035937872303685672) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 794649) (lf 9150639026026098540640) (lf 794649) (lf 794649)) (node (lf 2039929) (lf 7453178242589612261398) (lf 2039929) (lf 2039929))) (node (node (lf 86322065875085) (lf 1117021359777448042) (lf 86322065875085) (lf 86322065875085)) (node (lf 43435608825923) (lf 9150503894947532996662) (lf 43435608825923) (lf 43435608825923)) (node (lf 14967038159) (lf 6493929528659879837704) (lf 14967038159) (lf 14967038159)) (node (lf 3178785) (lf 7453232287984164061210) (lf 3178785) (lf 3178785)))) (node (node (node (lf 4630814725) (lf 3457381) (lf 7453367402570055188518) (lf 4630814725)) (node (lf 1035927981061849222) (lf 1026938369496236056) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130306155323595) (lf 1117004865827602496) (lf 130306155323595) (lf 130306155323595)) (node (lf 128108608659657) (lf 7231790286609372577804) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1695889) (lf 123154362794008) (lf 1695889) (lf 1695889)) (node (lf 16107577518) (lf 8265060165114212745244) (lf 16107577518) (lf 16107577518)) (node (lf 8855378520966094717072) (lf 8855419052257054507084) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16175194343) (lf 7305586274501646270484) (lf 16175194343) (lf 16175194343))) (node (node (lf 118209782145171) (lf 981894678989979720) (lf 118209782145171) (lf 118209782145171)) (node (lf 1499311) (lf 1053959967663112232) (lf 1499311) (lf 1499311)) (node (lf 122610245066955) (lf 738672810515529750) (lf 122610245066955) (lf 122610245066955)) (node (lf 1941725) (lf 6494001593950499291158) (lf 1941725) (lf 1941725))) (node (node (lf 6375596059) (lf 100059182333976) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 9150611981338590085174) (lf 127008023044291) (lf 127008023044291)) (node (lf 123709957996704) (lf 6493974564656153624584) (lf 123709957996704) (lf 123709957996704)) (node (lf 3162411) (lf 6125057710773940551712) (lf 3162411) (lf 3162411)))) (node (node (node (lf 581639) (lf 3309935) (lf 7453367404769078444074) (lf 581639)) (node (lf 90068884532267569981440010) (lf 1035953265466703896) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 5436465227) (lf 1117018059967332416) (lf 5436465227) (lf 5436465227)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 2214731785) (lf 109960223064104) (lf 2214731785) (lf 2214731785)) (node (lf 12550824083) (lf 9150611967044938924060) (lf 12550824083) (lf 12550824083)) (node (lf 761925) (lf 8265123247394833252438) (lf 761925) (lf 761925)) (node (lf 132507192107217) (lf 828750302298767380) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1269787) (lf 1117002668079775816) (lf 1269787) (lf 1269787)) (node (lf 14161584323) (lf 1117018059967332392) (lf 14161584323) (lf 14161584323)) (node (lf 6510321693) (lf 5460866824533992112136) (lf 6510321693) (lf 6510321693)) (node (lf 3383707) (lf 909828289865531414) (lf 3383707) (lf 3383707))) (node (node (lf 53330676293657) (lf 918834384642424856) (lf 53330676293657) (lf 53330676293657)) (node (lf 5436416009) (lf 7896107285733515526202) (lf 5436416009) (lf 5436416009)) (node (lf 15772442819) (lf 8781388844198808289288) (lf 15772442819) (lf 15772442819)) (node (lf 3359035) (lf 1044931881311010848) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 1044928583044513828) (lf 286739)) (node (lf 11476967587) (lf 112155286831128) (lf 11476967587) (lf 11476967587)) (node (lf 99739700883462732043010058) (lf 8855419042361449857082) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1044961022799544484) (lf 891813890416492552) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 221195) (lf 3219847) (lf 1044946176036126768) (lf 221195)) (node (lf 11068532865974057386020) (lf 9150404801462079504412) (lf 11068532865974057386020) (lf 11068532865974057386020)) (node (lf 1712209) (lf 9150548940839411433544) (lf 1712209) (lf 1712209)) (node (lf 7584194667) (lf 828755799320117260) (lf 7584194667) (lf 7584194667))) (node (node (lf 1812127763) (lf 102263910039610) (lf 1812127763) (lf 1812127763)) (node (lf 101717107859607) (lf 112155286831144) (lf 101717107859607) (lf 101717107859607)) (node (lf 999917328870719638) (lf 8855473103149164445786) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 811059) (lf 909828289731313684) (lf 811059) (lf 811059))) (node (node (lf 8043618172539877081226) (lf 1035951068658057312) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 125907840311491) (lf 7896107283534492270646) (lf 125907840311491) (lf 125907840311491)) (node (lf 123710025195735) (lf 828743704423596040) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211543) (lf 828750302701420570) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597587) (lf 3391835) (lf 1044928583178731558) (lf 1597587)) (node (lf 125355399856260) (lf 1080973869248479256) (lf 125355399856260) (lf 125355399856260)) (node (lf 1679437) (lf 1008916274136809536) (lf 1679437) (lf 1679437)) (node (lf 128108608413863) (lf 8191291192222633558024) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 918820095354028164) (lf 100064618266648) (lf 7674755369545411149892) (lf 918820095354028164)) (node (lf 16040452267) (lf 1080949679992602652) (lf 16040452267) (lf 16040452267)) (node (lf 123709085556937) (lf 8634112164368642523208) (lf 123709085556937) (lf 123709085556937)) (node (lf 1080994218402152652) (lf 1044943974596919308) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 10537312389) (lf 126452897726528) (lf 10537312389) (lf 10537312389)) (node (lf 12550824091) (lf 963882476215304232) (lf 12550824091) (lf 12550824091)) (node (lf 8120967241) (lf 8855491123045232099428) (lf 8120967241) (lf 8120967241)) (node (lf 2039992) (lf 6493974572352735019030) (lf 2039992) (lf 2039992))) (node (node (lf 121506840682637) (lf 837755296490422296) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630151012419) (lf 8855401025763917086774) (lf 56630151012419) (lf 56630151012419)) (node (lf 6510338129) (lf 7453160220494521352200) (lf 6510338129) (lf 6510338129)) (node (lf 3195173) (lf 1044928582373425178) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13221568645) (lf 3408231) (lf 1044943976341749798) (lf 13221568645)) (node (lf 22542605918217) (lf 1117010363385823256) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912724033677) (lf 1080981565829988416) (lf 114912724033677) (lf 114912724033677)) (node (lf 136905372803301) (lf 8191020978444014092300) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1302663) (lf 128651921014808) (lf 1302663) (lf 1302663)) (node (lf 16107577488) (lf 9150503880653881835548) (lf 16107577488) (lf 16107577488)) (node (lf 1728595) (lf 8634085144969901506636) (lf 1728595) (lf 1728595)) (node (lf 16040943823) (lf 6051225691885624573972) (lf 16040943823) (lf 16040943823))) (node (node (lf 963870386419851398) (lf 1008916277022687304) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 175926223011888) (lf 1026940568519524392) (lf 175926223011888) (lf 175926223011888)) (node (lf 999920078253867210) (lf 909817292937314340) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3162371) (lf 7674593214670058078230) (lf 3162371) (lf 3162371))) (node (node (lf 1319071) (lf 112155286634520) (lf 1319071) (lf 1319071)) (node (lf 8486466157489772093574) (lf 9150639002936354357302) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 7181475939) (lf 7453205256490795139080) (lf 7181475939) (lf 7181475939)) (node (lf 3309867) (lf 828753601639006240) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1630343) (lf 3441009) (lf 8191264189316566958122) (lf 1630343)) (node (lf 1053937981793255562) (lf 1053968763756265496) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 5302214727) (lf 1117021358502264896) (lf 5302214727) (lf 5302214727)) (node (lf 109412288167125515646877738) (lf 7674539165976971395084) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 5436088337) (lf 123154362794024) (lf 5436088337) (lf 5436088337)) (node (lf 12416491669) (lf 9150638988642703196188) (lf 12416491669) (lf 12416491669)) (node (lf 1761367) (lf 8634085150467459645526) (lf 1761367) (lf 1761367)) (node (lf 132507057856689) (lf 7674566191972782178324) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 50031738707987) (lf 1053954472051294284) (lf 50031738707987) (lf 50031738707987)) (node (lf 15235342531) (lf 1117021358502264872) (lf 15235342531) (lf 15235342531)) (node (lf 15101305051) (lf 6051162634893771505672) (lf 15101305051) (lf 15101305051)) (node (lf 3260681) (lf 7305793441184017317910) (lf 3260681) (lf 3260681))) (node (node (lf 87046201075363972919787536) (lf 1026920777309929496) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 128107132035271) (lf 8486403096093294919738) (lf 128107132035271) (lf 128107132035271)) (node (lf 1603340847750594628) (lf 7305658325498614562824) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3522875) (lf 8191237162221244547104) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3490125) (lf 7453277329477995986980) (lf 1106053)) (node (lf 12013854883) (lf 125351036977176) (lf 12013854883) (lf 12013854883)) (node (lf 120410416455883) (lf 8634085135074296856634) (lf 120410416455883) (lf 120410416455883)) (node (lf 56631493189671) (lf 7453367386077380771848) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 1269899) (lf 3441021) (lf 909834889216999492) (lf 1269899)) (node (lf 3288719403) (lf 8264979100320919928860) (lf 3288719403) (lf 3288719403)) (node (lf 53331750395977) (lf 8634058121173113978952) (lf 53331750395977) (lf 53331750395977)) (node (lf 7584194661) (lf 7305703363693911605260) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013707411) (lf 1053944576715079738) (lf 12013707411) (lf 12013707411)) (node (lf 12282290327) (lf 126450682822696) (lf 12282290327) (lf 12282290327)) (node (lf 712729) (lf 9150666044325327929434) (lf 712729) (lf 712729)) (node (lf 1728691) (lf 7674737328758622568468) (lf 1728691) (lf 1728691))) (node (node (lf 15944730714125) (lf 1117015861950873696) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 8486403093894271664182) (lf 125907840311429) (lf 125907840311429)) (node (lf 15101321431) (lf 7674512142180183867400) (lf 15101321431) (lf 15101321431)) (node (lf 3326231) (lf 7674566195271317061658) (lf 3326231) (lf 3326231)))) (node (node (node (lf 872488965) (lf 3162463) (lf 7453277330577507614758) (lf 872488965)) (node (lf 56628540203047) (lf 1008918473160097816) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 1080973869248479296) (lf 51132458688525) (lf 51132458688525)) (node (lf 131407143297191) (lf 5534689831825006821388) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 385055) (lf 9060220952) (lf 1044957172494745668) (lf 385055)) (node (lf 1450033) (lf 8043681221830785957916) (lf 1450033) (lf 1450033)) (node (lf 123709085556881) (lf 9150639012831959007304) (lf 123709085556881) (lf 123709085556881)) (node (lf 62129856929839) (lf 8781559983183671934988) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 30238650343447) (lf 131950724382784) (lf 30238650343447) (lf 30238650343447)) (node (lf 499771) (lf 1035940071326973992) (lf 499771) (lf 499771)) (node (lf 12691900407449786056728) (lf 9150639029324633423974) (lf 12691900407449786056728) (lf 12691900407449786056728)) (node (lf 1007675) (lf 7453205264187376533526) (lf 1007675) (lf 1007675))) (node (node (lf 990879889489084556) (lf 963856087935844376) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821732469624815622) (lf 8855419040162426601526) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 6510223393) (lf 6051225685288554807304) (lf 6510223393) (lf 6510223393)) (node (lf 3260711) (lf 909828290133966874) (lf 3260711) (lf 3260711)))) (node (node (node (lf 11074183301) (lf 3391851) (lf 8781559997477323096102) (lf 11074183301)) (node (lf 1333088032240467976) (lf 1053962166686400536) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 130305886822541) (lf 1080983764853276736) (lf 130305886822541) (lf 130305886822541)) (node (lf 9150666052579048063176) (lf 6272568601973985820684) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1695903) (lf 136348770959384) (lf 1695903) (lf 1695903)) (node (lf 1499315) (lf 8265123215508996046876) (lf 1499315) (lf 1499315)) (node (lf 6107619411) (lf 8634103159368411021388) (lf 6107619411) (lf 6107619411)) (node (lf 8855513644349823500462) (lf 7231817312605183361044) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1677910037) (lf 1026930675532202056) (lf 1677910037) (lf 1677910037)) (node (lf 1441187618913386528) (lf 1117012562409111592) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 999919527894007962) (lf 909820591472197674) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3252619) (lf 7231916392896497319958) (lf 3252619) (lf 3252619))) (node (node (lf 14966579355) (lf 125351036780568) (lf 14966579355) (lf 14966579355)) (node (lf 4899528773) (lf 981886979388473402) (lf 4899528773) (lf 4899528773)) (node (lf 7181459523) (lf 6272631650169745866760) (lf 7181459523) (lf 7181459523)) (node (lf 3440941) (lf 1044926383752790048) (lf 3440941) (lf 3440941)))) (node (node (node (lf 79790579942186610048679940) (lf 3359091) (lf 891813893100847152) (lf 79790579942186610048679940)) (node (lf 3288686629) (lf 1117021358502264856) (lf 3288686629) (lf 3288686629)) (node (lf 7449731143) (lf 8265060189303468556360) (lf 7449731143) (lf 7449731143)) (node (lf 130307900334251) (lf 6493974566855176880140) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 11879456909) (lf 128651921014824) (lf 11879456909) (lf 11879456909)) (node (lf 12349374612) (lf 1008906378532012072) (lf 12349374612) (lf 12349374612)) (node (lf 52232641470535) (lf 9150611998930776129622) (lf 52232641470535) (lf 52232641470535)) (node (lf 1085498367919587504) (lf 6493992585651732906004) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 85232590957988797898440714) (lf 1035945571099918422) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1613893) (lf 8264979114614571089974) (lf 1613893) (lf 1613893)) (node (lf 15101304989) (lf 7231754255613330292744) (lf 15101304989) (lf 15101304989)) (node (lf 3195149) (lf 7453376400973216923670) (lf 3195149) (lf 3195149))) (node (node (lf 1008894837821505680) (lf 102258876825624) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 114912455598217) (lf 8043699252721969889338) (lf 114912455598217) (lf 114912455598217)) (node (lf 1603340847750348836) (lf 6494019600652427411464) (lf 1603340847750348836) (lf 1603340847750348836)) (node (lf 3440961) (lf 8191264183819008819232) (lf 3440961) (lf 3440961)))))) (node (node (node (node (node (lf 90117) (lf 3162439) (lf 828753601907441700) (lf 90117)) (node (lf 1335331) (lf 1008908577555300376) (lf 1335331) (lf 1335331)) (node (lf 8560226109437932765320) (lf 8265105217603160948794) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 125909316706469) (lf 7231916385199915925512) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 110510650499205) (lf 3375481) (lf 7453367408067613327408) (lf 110510650499205)) (node (lf 2885984269) (lf 1008892084880736284) (lf 2885984269) (lf 2885984269)) (node (lf 16040730831) (lf 9150503904843137646664) (lf 16040730831) (lf 16040730831)) (node (lf 129207851638955) (lf 1044923083875680268) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 11879587985) (lf 100064618348598) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 900822184887795752) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 122609976631447) (lf 9150666042126304673878) (lf 122609976631447) (lf 122609976631447)) (node (lf 974947) (lf 1044926382947483668) (lf 974947) (lf 974947))) (node (node (lf 120407060603027) (lf 1008926172358901850) (lf 120407060603027) (lf 120407060603027)) (node (lf 6778593349) (lf 918834384642506806) (lf 6778593349) (lf 6778593349)) (node (lf 53332690034767) (lf 5534689829625983565832) (lf 53332690034767) (lf 53332690034767)) (node (lf 3244303) (lf 8191264178321450680342) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1204359) (lf 3342673) (lf 7453367401470543560740) (lf 1204359)) (node (lf 1351717) (lf 918844280247222296) (lf 1351717) (lf 1351717)) (node (lf 129207314800843) (lf 9150620990736868098106) (lf 129207314800843) (lf 129207314800843)) (node (lf 13208400242012121219110) (lf 7453376393276635529224) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 81000833945388945089052676) (lf 85770966892555) (lf 936859785516154954) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 918820090991345692) (lf 7449468967) (lf 7449468967)) (node (lf 101553901283135817486237712) (lf 8634085142770878251080) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 893005) (lf 936849886958714892) (lf 893005) (lf 893005))) (node (node (lf 12013756563) (lf 112159246352448) (lf 12013756563) (lf 12013756563)) (node (lf 33539064422427) (lf 981894675969933352) (lf 33539064422427) (lf 33539064422427)) (node (lf 8120885273) (lf 8855473106447699329120) (lf 8120885273) (lf 8120885273)) (node (lf 7986798679) (lf 8191291198819703324692) (lf 7986798679) (lf 7986798679))) (node (node (lf 88521223397525) (lf 1117019160485757030) (lf 88521223397525) (lf 88521223397525)) (node (lf 1026932878448541828) (lf 8412634131997808754742) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 122610245099679) (lf 5903633718300100444168) (lf 122610245099679) (lf 122610245099679)) (node (lf 3326235) (lf 7453223280784909303834) (lf 3326235) (lf 3326235)))) (node (node (node (lf 2483134469) (lf 3375461) (lf 909828290939273254) (lf 2483134469)) (node (lf 127005875298467) (lf 1117004865827602456) (lf 127005875298467) (lf 127005875298467)) (node (lf 100344827939107644646129676) (lf 1035940071326974016) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1071983720075411622) (lf 6272559594774731063308) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1187975) (lf 117657073008664) (lf 1044957172628963398) (lf 1187975)) (node (lf 62126769446953) (lf 8855337961075482624028) (lf 62126769446953) (lf 62126769446953)) (node (lf 132506252353681) (lf 8265123241897275113548) (lf 132506252353681) (lf 132506252353681)) (node (lf 13503516619794991923246) (lf 6272568606372032331796) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 84023517546404981246148614) (lf 918844284475113544) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1532087) (lf 1008923970718318632) (lf 1532087) (lf 1532087)) (node (lf 104576584825608357357895706) (lf 720652914447876108) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 892989) (lf 7231862349700968775702) (lf 892989) (lf 892989))) (node (node (lf 2214846487) (lf 1053928081825431576) (lf 2214846487) (lf 2214846487)) (node (lf 118211393167559) (lf 8855446061760190873654) (lf 118211393167559) (lf 118211393167559)) (node (lf 123709958095056) (lf 7453178234893030866952) (lf 123709958095056) (lf 123709958095056)) (node (lf 3424553) (lf 1044946174559731738) (lf 3424553) (lf 3424553)))) (node (node (node (lf 73735) (lf 3162479) (lf 999900283755282474) (lf 73735)) (node (lf 7181131819) (lf 1053965465221333016) (lf 7181131819) (lf 7181131819)) (node (lf 8707854107422429315212) (lf 1080987063388209216) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1117024664621449416) (lf 7674521151578461880332) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 2214731789) (lf 1080949681804935196) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 8634085118581622439964) (lf 12282388643) (lf 12282388643)) (node (lf 14698569923) (lf 8855491109851092566092) (lf 14698569923) (lf 14698569923)) (node (lf 13577312605488510795824) (lf 6125039689778361270292) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214797333) (lf 1080973871060746312) (lf 2214797333) (lf 2214797333)) (node (lf 6644359235) (lf 1117015860944044072) (lf 6644359235) (lf 6644359235)) (node (lf 6241869853) (lf 111063023444042) (lf 6241869853) (lf 6241869853)) (node (lf 3449251) (lf 1044931880639922198) (lf 3449251) (lf 3449251))) (node (node (lf 35736342732825) (lf 837769590141796376) (lf 35736342732825) (lf 35736342732825)) (node (lf 5436416069) (lf 1080966172667019322) (lf 5436416069) (lf 5436416069)) (node (lf 15772475619) (lf 7453223270889304653832) (lf 15772475619) (lf 15772475619)) (node (lf 3424567) (lf 7305703374689027883040) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 1044926384021225508) (lf 155659)) (node (lf 3422871587) (lf 1080966172666970136) (lf 3422871587) (lf 3422871587)) (node (lf 1663051) (lf 8412697184591615311930) (lf 1663051) (lf 1663051)) (node (lf 130307497435301) (lf 8191147077034557440008) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 109960357789828) (lf 3473785) (lf 1044943977012838448) (lf 109960357789828)) (node (lf 3288637453) (lf 8043600157037493141532) (lf 3288637453) (lf 3288637453)) (node (lf 14966972615) (lf 8486466154184659615816) (lf 14966972615) (lf 14966972615)) (node (lf 1062978719843958954) (lf 7305658327697637818380) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1204243) (lf 1053942377691824182) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 1080966172666970152) (lf 101717107957911) (lf 101717107957911)) (node (lf 122060220809366) (lf 9150593986731289870426) (lf 122060220809366) (lf 122060220809366)) (node (lf 1007699) (lf 7453277320681902964756) (lf 1007699) (lf 1007699))) (node (node (lf 8043492070650799079562) (lf 1117012563415990362) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 97926681079912863791333380) (lf 1080963973643763766) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 105784551419033653416149022) (lf 6124985639985762959368) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3178773) (lf 6125039693076896153626) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1335435) (lf 3539285) (lf 8191264186018032074788) (lf 1335435)) (node (lf 10773348921001831055364) (lf 1026930672914726936) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 8634058124478226456714) (lf 918844280247222336) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 128108608643239) (lf 7674755336560062316552) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 7526974222789667537028) (lf 85771235328024) (lf 7674737355146901635140) (lf 7526974222789667537028)) (node (lf 16040468655) (lf 1026906483658850332) (lf 16040468655) (lf 16040468655)) (node (lf 123709085573325) (lf 8634103157169387765832) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175177957) (lf 7453376395475658784780) (lf 16175177957) (lf 16175177957))) (node (node (lf 1946361877) (lf 119856096297024) (lf 1946361877) (lf 1946361877)) (node (lf 11585104750433446215706) (lf 1053952271081603112) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 991305) (lf 9150666047623862812768) (lf 991305) (lf 991305)) (node (lf 25233924214) (lf 6051252714582900473878) (lf 25233924214) (lf 25233924214))) (node (node (lf 121506572230805) (lf 1117024658312331376) (lf 121506572230805) (lf 121506572230805)) (node (lf 56630151028807) (lf 8265105215404137693238) (lf 56630151028807) (lf 56630151028807)) (node (lf 14967038111) (lf 828744803935240200) (lf 14967038111) (lf 14967038111)) (node (lf 3211553) (lf 6494019610548032061466) (lf 3211553) (lf 3211553)))) (node (node (node (lf 9463472261) (lf 3506533) (lf 7674728331454972461094) (lf 9463472261)) (node (lf 1035927981531652230) (lf 1035945568885194776) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 121509793849541) (lf 981902372551442496) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803303) (lf 7305577262904345001996) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1302667) (lf 123154631229464) (lf 1302667) (lf 1302667)) (node (lf 131953275027600) (lf 8412634117704157593628) (lf 131953275027600) (lf 131953275027600)) (node (lf 8855446076609906966672) (lf 9150566957436944203852) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16175194319) (lf 7453160227091591118868) (lf 16175194319) (lf 16175194319))) (node (node (lf 819742003734659206) (lf 981894675969933323) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1499295) (lf 1080981565829988392) (lf 1499295) (lf 1499295)) (node (lf 122610245066907) (lf 792716006044074006) (lf 122610245066907) (lf 122610245066907)) (node (lf 1933532) (lf 7231871356900223533078) (lf 1933532) (lf 1933532))) (node (node (lf 6375596055) (lf 102258474024984) (lf 6375596055) (lf 6375596055)) (node (lf 7896134315035445444742) (lf 8855473083357955145782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 123709823778976) (lf 828750301493461000) (lf 123709823778976) (lf 123709823778976)) (node (lf 3195179) (lf 6493992592248802672672) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1122439) (lf 3342703) (lf 1044942877098541098) (lf 1122439)) (node (lf 129204361715875) (lf 1053967664244621336) (lf 129204361715875) (lf 129204361715875)) (node (lf 5436465223) (lf 1080990361923141696) (lf 5436465223) (lf 5436465223)) (node (lf 58830516477995) (lf 7231817308207136849932) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 3288473609) (lf 109960491499560) (lf 3288473609) (lf 3288473609)) (node (lf 12416606373) (lf 8855473069064303984668) (lf 12416606373) (lf 12416606373)) (node (lf 761877) (lf 8855419057754612645974) (lf 761877) (lf 761877)) (node (lf 132507192074449) (lf 7231844334202947633172) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 32437673631771) (lf 981896878281670732) (lf 32437673631771) (lf 32437673631771)) (node (lf 15235326147) (lf 1080990361923141672) (lf 15235326147) (lf 15235326147)) (node (lf 761933) (lf 5534653800828964536328) (lf 761933) (lf 761933)) (node (lf 3178761) (lf 936849887629803542) (lf 3178761) (lf 3178761))) (node (node (lf 87045020344130017658339344) (lf 963870381587218456) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 114912455614661) (lf 8043681238323460374586) (lf 114912455614661) (lf 114912455614661)) (node (lf 15772442787) (lf 6494001586253917896712) (lf 15772442787) (lf 15772442787)) (node (lf 3391803) (lf 8781442900588476366880) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548883) (lf 3342667) (lf 828759099465662500) (lf 548883)) (node (lf 12013838499) (lf 117653516058648) (lf 12013838499) (lf 12013838499)) (node (lf 99740291179273090748661770) (lf 9150566947541339553850) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1062975421309026468) (lf 909828288926007304) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 352267) (lf 3375485) (lf 8781560002974881234992) (lf 352267)) (node (lf 11068532865974057385996) (lf 837755296893321244) (lf 11068532865974057385996) (lf 11068532865974057385996)) (node (lf 44535523156041) (lf 8265123239698251857992) (lf 44535523156041) (lf 44535523156041)) (node (lf 7315742821) (lf 7453250294686092181516) (lf 7315742821) (lf 7315742821))) (node (node (lf 5570256915) (lf 900822189384204346) (lf 5570256915) (lf 5570256915)) (node (lf 12282388647) (lf 119852807749672) (lf 12282388647) (lf 12282388647)) (node (lf 794711) (lf 9150621008329054142554) (lf 794711) (lf 794711)) (node (lf 13651140118577370775602) (lf 7305793440084505690132) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 1286173) (lf 1053965467167572064) (lf 1286173) (lf 1286173)) (node (lf 125907840344261) (lf 8043681236124437119030) (lf 125907840344261) (lf 125907840344261)) (node (lf 123710025195727) (lf 7231790284410349322248) (lf 123710025195727) (lf 123710025195727)) (node (lf 3227927) (lf 7231844337501482516506) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597603) (lf 3440987) (lf 828759099599880230) (lf 1597603)) (node (lf 1368103) (lf 1117002666804314136) (lf 1368103) (lf 1368103)) (node (lf 44535388921925) (lf 1026930672914726976) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526599) (lf 1044949471886704648) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 253969) (lf 100064886702104) (lf 1044946177378304068) (lf 253969)) (node (lf 1433767) (lf 1116978477548437532) (lf 1433767) (lf 1433767)) (node (lf 132505178579145) (lf 8855473093253559795784) (lf 132505178579145) (lf 132505178579145)) (node (lf 1957999) (lf 7674755338759085572108) (lf 1957999) (lf 1957999))) (node (node (lf 85771907383428) (lf 128651921014848) (lf 85771907383428) (lf 85771907383428)) (node (lf 12550758555) (lf 981896874993221672) (lf 12550758555) (lf 12550758555)) (node (lf 6510157849) (lf 9150639028225121796196) (lf 6510157849) (lf 6510157849)) (node (lf 16712007864) (lf 828750302432985110) (lf 16712007864) (lf 16712007864))) (node (node (lf 121506572181645) (lf 85766202163224) (lf 121506572181645) (lf 121506572181645)) (node (lf 56630687883331) (lf 9150548930943806783542) (lf 56630687883331) (lf 56630687883331)) (node (lf 6510338081) (lf 7674521149379438624776) (lf 6510338081) (lf 6510338081)) (node (lf 3162407) (lf 828759098794573850) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000375941) (lf 3424615) (lf 7674755353052736733222) (lf 10000375941)) (node (lf 26940786663433) (lf 1008926169741606936) (lf 26940786663433) (lf 26940786663433)) (node (lf 121510062301325) (lf 1117010363385823296) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789388489) (lf 1044916486805815308) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 1433735) (lf 128652189450264) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 8043744272225569259548) (lf 3959873587) (lf 3959873587)) (node (lf 712787) (lf 8855446073854818779212) (lf 712787) (lf 712787)) (node (lf 16040943791) (lf 6125012668180596998164) (lf 16040943791) (lf 16040943791))) (node (node (lf 7896026205551422750854) (lf 1026930672914726919) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 175926223011872) (lf 1035947767908483112) (lf 175926223011872) (lf 175926223011872)) (node (lf 999920078253867162) (lf 792724802137096230) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3187075) (lf 6494019608349008805910) (lf 3187075) (lf 3187075))) (node (node (lf 14966595743) (lf 117653515862040) (lf 14966595743) (lf 14966595743)) (node (lf 8486466157489704943750) (lf 9150666024534118629430) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 6778806339) (lf 7674566185375712411656) (lf 6778806339) (lf 6778806339)) (node (lf 3326251) (lf 7231871362397781671968) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1122313) (lf 3457393) (lf 1044946175633473578) (lf 1122313)) (node (lf 1053944579064422538) (lf 1080990361923141656) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 6375989323) (lf 1117024657037197376) (lf 6375989323) (lf 6375989323)) (node (lf 131407546245323) (lf 6051252709085342334988) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 5436219409) (lf 123154631229480) (lf 5436219409) (lf 5436219409)) (node (lf 12349489316) (lf 9150666010240467468316) (lf 12349489316) (lf 12349489316)) (node (lf 6376054855) (lf 8855446079352376918102) (lf 6376054855) (lf 6376054855)) (node (lf 132507057660081) (lf 8191075026037589147668) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 85231410240267290920763402) (lf 1053954472319729740) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 14161633475) (lf 1117024657037197352) (lf 14161633475) (lf 14161633475)) (node (lf 14832853197) (lf 6124949611188743929864) (lf 14832853197) (lf 14832853197)) (node (lf 3293449) (lf 7453367393773962166294) (lf 3293449) (lf 3293449))) (node (node (lf 123705863954589) (lf 1053942375476805656) (lf 123705863954589) (lf 123705863954589)) (node (lf 114912455614601) (lf 8633977048683239768122) (lf 114912455614601) (lf 114912455614601)) (node (lf 1603340847750594596) (lf 7453232278088559411208) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3350935) (lf 7674737335355692335136) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3178833) (lf 7674638258362913259556) (lf 1138821)) (node (lf 15235080355) (lf 126450682822680) (lf 15235080355) (lf 15235080355)) (node (lf 129206509478091) (lf 8855446063959214129210) (lf 129206509478091) (lf 129206509478091)) (node (lf 65428391780423) (lf 7674728314962298044424) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 1400971) (lf 3473789) (lf 936856486981271620) (lf 1400971)) (node (lf 3288719399) (lf 8412553052910864777244) (lf 3288719399) (lf 3288719399)) (node (lf 62127843418185) (lf 8855419050058031251528) (lf 62127843418185) (lf 62127843418185)) (node (lf 7584194637) (lf 7453277316283856453644) (lf 7584194637) (lf 7584194637))) (node (node (lf 14161191059) (lf 1080966174479351866) (lf 14161191059) (lf 14161191059)) (node (lf 828762948696850582) (lf 131948912050216) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 6510272585) (lf 8486529217773582450784) (lf 6510272585) (lf 6510272585)) (node (lf 15168323762) (lf 8191246162823429537812) (lf 15168323762) (lf 15168323762))) (node (node (lf 18143888187405) (lf 1117015862219309152) (lf 18143888187405) (lf 18143888187405)) (node (lf 1026932878649893058) (lf 8633977046484216512566) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 15101321423) (lf 8191020976244990836744) (lf 15101321423) (lf 15101321423)) (node (lf 3162395) (lf 1044923084815204378) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1409359877) (lf 3277151) (lf 7674638259462424887334) (lf 1409359877)) (node (lf 88858040197222780681601030) (lf 1026932871938015256) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 59928551710733) (lf 1117002666804314176) (lf 59928551710733) (lf 59928551710733)) (node (lf 1071984270166999238) (lf 5682263784414951669772) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 647199) (lf 9328656408) (lf 1071984267817238596) (lf 647199)) (node (lf 62125695688745) (lf 8265042150715703230492) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579089) (lf 9150666034429723279432) (lf 132505178579089) (lf 132505178579089)) (node (lf 13503521126143666995246) (lf 1044949472155140108) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 47832447000599) (lf 136348502523968) (lf 47832447000599) (lf 47832447000599)) (node (lf 4094124061) (lf 1053954470104891432) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 9150666050922397696102) (lf 1794139) (lf 1794139)) (node (lf 1007725) (lf 1044923084546768918) (lf 1007725) (lf 1007725))) (node (node (lf 990878240020267148) (lf 981870486713761816) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 98531217821735768226848774) (lf 9150566945342316298294) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 123710025212113) (lf 6125012661583527231496) (lf 123710025212113) (lf 123710025212113)) (node (lf 3309863) (lf 7305793443383040573466) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221666949) (lf 3441003) (lf 828759099868315690) (lf 13221666949)) (node (lf 1333091880732491784) (lf 1080983764853276696) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 8707854109071898132676) (lf 1117012562409111616) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1117024664621465828) (lf 6493929530858903093260) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1695919) (lf 85770966990876) (lf 1695919) (lf 1695919)) (node (lf 1532083) (lf 8412697168098940895260) (lf 1532083) (lf 1532083)) (node (lf 6107586627) (lf 8855464088253328293964) (lf 6107586627) (lf 6107586627)) (node (lf 1974385) (lf 7305604288900155785236) (lf 1974385) (lf 1974385))) (node (node (lf 18143619768329) (lf 1035937874518523976) (lf 18143619768329) (lf 18143619768329)) (node (lf 1597507) (lf 1026943867054456872) (lf 1597507) (lf 1597507)) (node (lf 1810525) (lf 882802292242808880) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 7305703369191469744150) (lf 3260675) (lf 3260675))) (node (node (lf 1302679) (lf 126450682626072) (lf 1302679) (lf 1302679)) (node (lf 40136939708425) (lf 1008908577555349562) (lf 40136939708425) (lf 40136939708425)) (node (lf 15504023779) (lf 6493992579054663139336) (lf 15504023779) (lf 15504023779)) (node (lf 3457325) (lf 6494019613846566944800) (lf 3457325) (lf 3457325)))) (node (node (node (lf 79791760533807327459983364) (lf 3424627) (lf 909828291610361904) (lf 79791760533807327459983364)) (node (lf 4094042155) (lf 1117024657037197336) (lf 4094042155) (lf 4094042155)) (node (lf 7449862223) (lf 8412634141893413404744) (lf 7449862223) (lf 7449862223)) (node (lf 130307900137643) (lf 7231844329804901122060) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14026940557) (lf 128652189450280) (lf 14026940557) (lf 14026940557)) (node (lf 1499191) (lf 1053942375476805672) (lf 1499191) (lf 1499191)) (node (lf 65427317907527) (lf 8855473100950141190230) (lf 65427317907527) (lf 65427317907527)) (node (lf 1085498367919390896) (lf 7453223277486374420500) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 85232590957989897410068490) (lf 1080981567373705302) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4899512387) (lf 8633913996089433210934) (lf 4899512387) (lf 4899512387)) (node (lf 14832738461) (lf 7305541231908302716936) (lf 14832738461) (lf 14832738461)) (node (lf 3244301) (lf 7674737329858134196246) (lf 3244301) (lf 3244301))) (node (node (lf 123156108132508) (lf 900822184887795736) (lf 123156108132508) (lf 123156108132508)) (node (lf 128106595131529) (lf 8265060181606887161914) (lf 128106595131529) (lf 128106595131529)) (node (lf 130307766132963) (lf 7231889363602151653384) (lf 130307766132963) (lf 130307766132963)) (node (lf 3473729) (lf 1044946174962384928) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 155653) (lf 3211591) (lf 7231871364596804927524) (lf 155653)) (node (lf 2617548835) (lf 1026922976333217816) (lf 2617548835) (lf 2617548835)) (node (lf 1044945627757707400) (lf 8855401027962940342330) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 130307766132933) (lf 7305703361494888349704) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 79174032212100) (lf 3408249) (lf 7674728336952530599984) (lf 79174032212100)) (node (lf 4093992973) (lf 1080949679992406044) (lf 4093992973) (lf 4093992973)) (node (lf 13893198023) (lf 8043744296414825070664) (lf 13893198023) (lf 13893198023)) (node (lf 1071986469458690250) (lf 7453223273088327909388) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 14027071633) (lf 900819985864507399) (lf 14027071633) (lf 14027071633)) (node (lf 1396180759362191382) (lf 981886979388424232) (lf 1396180759362191382) (lf 1396180759362191382)) (node (lf 118211661586583) (lf 8412724223781565628506) (lf 118211661586583) (lf 118211661586583)) (node (lf 974931) (lf 6494019607249497178132) (lf 974931) (lf 974931))) (node (node (lf 120409073885339) (lf 1053962168632688730) (lf 120409073885339) (lf 120409073885339)) (node (lf 6778626117) (lf 1008906378532094006) (lf 6778626117) (lf 6778626117)) (node (lf 53332690001951) (lf 5682263782215928414216) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260687) (lf 1044946174291296278) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1335431) (lf 3424597) (lf 7674728330355460833316) (lf 1335431)) (node (lf 55528088969251) (lf 963880277192015896) (lf 55528088969251) (lf 55528088969251)) (node (lf 129207314768067) (lf 8855491099955487916090) (lf 129207314768067) (lf 129207314768067)) (node (lf 13208400238163494748198) (lf 7674737322161552801800) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 112710479126669) (lf 9060024331) (lf 127556906319946) (lf 112710479126669)) (node (lf 11879702699) (lf 963856087936139292) (lf 11879702699) (lf 11879702699)) (node (lf 101553901350691461298487312) (lf 8855446071655795523656) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175177963) (lf 127555697999884) (lf 16175177963) (lf 16175177963))) (node (node (lf 14161240211) (lf 112159514787904) (lf 14161240211) (lf 14161240211)) (node (lf 32439015923739) (lf 1008916274136809512) (lf 32439015923739) (lf 32439015923739)) (node (lf 794697) (lf 9150621011627589025888) (lf 794697) (lf 794697)) (node (lf 7986798647) (lf 6493947550754970746902) (lf 7986798647) (lf 7986798647))) (node (node (lf 88521223397517) (lf 1080992562489983082) (lf 88521223397517) (lf 88521223397517)) (node (lf 1026932878649892996) (lf 8633995060882726027318) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14967070927) (lf 6051207670890045292552) (lf 14967070927) (lf 14967070927)) (node (lf 3375389) (lf 6494001596149522546714) (lf 3375389) (lf 3375389)))) (node (node (node (lf 4630618117) (lf 3391845) (lf 127555698212902) (lf 4630618117)) (node (lf 819750800901554310) (lf 981902372551442456) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 100344827939109294114897932) (lf 1053954470104891456) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 132506789404901) (lf 6493920523659648335884) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1302673) (lf 119855827861528) (lf 1071984268622544976) (lf 1302673)) (node (lf 62125695639569) (lf 9150485866255372320796) (lf 62125695639569) (lf 62125695639569)) (node (lf 8855446076609906966728) (lf 8412697194487219961932) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 132507192090855) (lf 6493929535256949604372) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 84023517546408279848181766) (lf 963880280480464968) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1532079) (lf 1026938369496236072) (lf 1532079) (lf 1532079)) (node (lf 104576584816600607743361050) (lf 909804098797781004) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 761917) (lf 7305649325995941199894) (lf 761917) (lf 761917))) (node (node (lf 6375612447) (lf 1080949679992307736) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 9150593966940080570422) (lf 127007486189767) (lf 127007486189767)) (node (lf 123709958095008) (lf 6051252706886319079432) (lf 123709958095008) (lf 123709958095008)) (node (lf 3457321) (lf 8781559990880253329434) (lf 3457321) (lf 3457321)))) (node (node (node (lf 188423) (lf 3244399) (lf 127555698245674) (lf 188423)) (node (lf 58827831894059) (lf 1080987063388209176) (lf 58827831894059) (lf 58827831894059)) (node (lf 8707854109071898083468) (lf 1117015860944044096) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1925227) (lf 6051225687487578062860) (lf 1925227) (lf 1925227))) (node (node (lf 3288473613) (lf 1116978478823964700) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 8855446047466539712540) (lf 12282388627) (lf 12282388627)) (node (lf 14698569875) (lf 9150639015030982262860) (lf 14698569875) (lf 14698569875)) (node (lf 1657386792527724592) (lf 6272613642368306118676) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 1677893641) (lf 1117002666804314119) (lf 1677893641) (lf 1677893641)) (node (lf 13356277955) (lf 1035953265466703912) (lf 13356277955) (lf 13356277955)) (node (lf 794717) (lf 15570763899) (lf 794717) (lf 794717)) (node (lf 3482023) (lf 8781442895090918227990) (lf 3482023) (lf 3482023))) (node (node (lf 53328528777241) (lf 100059853537304) (lf 53328528777241) (lf 53328528777241)) (node (lf 44535120437257) (lf 1116994970222854202) (lf 44535120437257) (lf 44535120437257)) (node (lf 15504007363) (lf 7674584199774221926408) (lf 15504007363) (lf 15504007363)) (node (lf 3473719) (lf 7453277327278972731424) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286731) (lf 3342663) (lf 828755800930730020) (lf 286731)) (node (lf 6644097059) (lf 1116994970222805016) (lf 6644097059) (lf 6644097059)) (node (lf 50033081294923) (lf 8486484160886587736122) (lf 50033081294923) (lf 50033081294923)) (node (lf 1062977070778040516) (lf 1044931879700398088) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 109960827576454) (lf 3539321) (lf 7674755358550294872112) (lf 109960827576454)) (node (lf 7315267597) (lf 8633895967397272535068) (lf 7315267597) (lf 7315267597)) (node (lf 16040714439) (lf 8634040106774604464200) (lf 16040714439) (lf 16040714439)) (node (lf 1071985919098699946) (lf 7453232280287582666764) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1543675923) (lf 1080963975456096310) (lf 1543675923) (lf 1543675923)) (node (lf 12416639143) (lf 1116994970222805032) (lf 12416639143) (lf 12416639143)) (node (lf 118211594469526) (lf 8634103167064992415834) (lf 118211594469526) (lf 118211594469526)) (node (lf 1007667) (lf 7674638249566820237332) (lf 1007667) (lf 1007667))) (node (node (lf 8043618172539944263818) (lf 1117012563684425818) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 112713432342723) (lf 1116992771199598646) (lf 112713432342723) (lf 112713432342723)) (node (lf 12913153249393488019486) (lf 6272559592575707807752) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 3195157) (lf 6272613645666841002010) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1597579) (lf 3277145) (lf 8781559996377811468324) (lf 1597579)) (node (lf 15369281699) (lf 1035937872303685656) (lf 15369281699) (lf 15369281699)) (node (lf 8634058123378647646346) (lf 963880277192015936) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407277777095) (lf 8191264170624869285896) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 918813498284261508) (lf 9060024344) (lf 8191246189211708604484) (lf 918813498284261508)) (node (lf 11745452199) (lf 1035913683047809052) (lf 11745452199) (lf 11745452199)) (node (lf 123709085573321) (lf 8855464086054305038408) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175177933) (lf 7674737324360576057356) (lf 16175177933) (lf 16175177933))) (node (node (lf 10182728842672787832836) (lf 123154362794048) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 94905178115550791936065562) (lf 1080973869248479272) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 598041) (lf 8855473108646722584676) (lf 598041) (lf 598041)) (node (lf 2040040) (lf 6125039690877872898070) (lf 2040040) (lf 2040040))) (node (node (lf 88521223348365) (lf 85764591550488) (lf 88521223348365) (lf 88521223348365)) (node (lf 56630687899719) (lf 8486466144289054965814) (lf 56630687899719) (lf 56630687899719)) (node (lf 8265145767599913156766) (lf 7231799291609604079624) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3244321) (lf 828755800259641370) (lf 3244321) (lf 3244321)))) (node (node (node (lf 10000343173) (lf 3539301) (lf 7453376409769309945894) (lf 10000343173)) (node (lf 8486322024707295297670) (lf 1053959967663112216) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 121510062301381) (lf 1008923970718318656) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404873) (lf 7453151215494289850380) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1433739) (lf 125353386082328) (lf 1433739) (lf 1433739)) (node (lf 131953275027600) (lf 8486421093999130017820) (lf 131953275027600) (lf 131953275027600)) (node (lf 8855446076609906933904) (lf 8412724216084984234060) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16175194287) (lf 7674521155976508391444) (lf 16175194287) (lf 16175194287))) (node (node (lf 963857191810515078) (lf 981894679258415176) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 102266796621982) (lf 1117010363385823272) (lf 102266796621982) (lf 102266796621982)) (node (lf 122610245001371) (lf 127553416159254) (lf 122610245001371) (lf 122610245001371)) (node (lf 1958111) (lf 7305658333195195957270) (lf 1958111) (lf 1958111))) (node (node (lf 10805829787) (lf 4295295000) (lf 10805829787) (lf 10805829787)) (node (lf 8486430125394151096454) (lf 9150620988537844842550) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1859683) (lf 7231844327605877866504) (lf 1859683) (lf 1859683)) (node (lf 3244331) (lf 7453223284083444187168) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1237127) (lf 3375473) (lf 7453376411968333201450) (lf 1237127)) (node (lf 129205167022243) (lf 1080989262411497496) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376005711) (lf 1117019159478976576) (lf 6376005711) (lf 6376005711)) (node (lf 109412288176133265261609034) (lf 7305604284502109274124) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 5435957257) (lf 117656804573224) (lf 5435957257) (lf 5435957257)) (node (lf 12416606357) (lf 9150620974244193681436) (lf 12416606357) (lf 12416606357)) (node (lf 565269) (lf 9150566962934502342742) (lf 565269) (lf 565269)) (node (lf 132507192074417) (lf 7305631310497920057364) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 50031738724379) (lf 1008918475777507404) (lf 50031738724379) (lf 50031738724379)) (node (lf 13624729795) (lf 1117019159478976552) (lf 13624729795) (lf 13624729795)) (node (lf 761885) (lf 5682227753418909384712) (lf 761885) (lf 761885)) (node (lf 3211529) (lf 127555698081814) (lf 3211529) (lf 3211529))) (node (node (lf 87046200935750735069642768) (lf 981884780365135896) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 128106595147973) (lf 8265042167208377647162) (lf 128106595147973) (lf 128106595147973)) (node (lf 8634112179769926238370) (lf 828753600028393480) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3440955) (lf 909828290536620064) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 548899) (lf 3375437) (lf 7231916400593078714404) (lf 548899)) (node (lf 15235063971) (lf 119852807749656) (lf 15235063971) (lf 15235063971)) (node (lf 99740291233317385855918090) (lf 8412724206189379584058) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1062977070777794724) (lf 127555697967112) (lf 1062977070777794724) (lf 1062977070777794724))) (node (node (lf 614411) (lf 3391869) (lf 1044949474571059248) (lf 614411)) (node (lf 11068532865974057336844) (lf 7379535384781250838556) (lf 11068532865974057336844) (lf 11068532865974057336844)) (node (lf 53331750412365) (lf 8412697192288196706376) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742797) (lf 1044928581433901068) (lf 7315742797) (lf 7315742797))) (node (node (lf 10134659219) (lf 981886982677020730) (lf 10134659219) (lf 10134659219)) (node (lf 12282388631) (lf 123151745286184) (lf 12282388631) (lf 12282388631)) (node (lf 712777) (lf 8855491117547673960538) (lf 712777) (lf 712777)) (node (lf 1859795) (lf 7453367392674450538516) (lf 1859795) (lf 1859795))) (node (node (lf 18143888236565) (lf 1053965467436007520) (lf 18143888236565) (lf 18143888236565)) (node (lf 112713432342661) (lf 8265042165009354391606) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101321435) (lf 7305577260705321746440) (lf 15101321435) (lf 15101321435)) (node (lf 3277079) (lf 7305631313796454940698) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7231916401692590342182) (lf 7158066364012550996100)) (node (lf 30239321546787) (lf 963882476215304216) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921869) (lf 1035937872303685696) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407143526567) (lf 8781587002582412951560) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 647185) (lf 102263641554968) (lf 8191291225207982391364) (lf 647185)) (node (lf 16040452263) (lf 7527172387765978988572) (lf 16040452263) (lf 16040452263)) (node (lf 114912724066449) (lf 9150620998433449492552) (lf 114912724066449) (lf 114912724066449)) (node (lf 62129856929895) (lf 8191264172823892541452) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1237015) (lf 128652189450304) (lf 1237015) (lf 1237015)) (node (lf 102816283967642) (lf 1008918473160097832) (lf 102816283967642) (lf 102816283967642)) (node (lf 8120967193) (lf 9150666049822886068324) (lf 8120967193) (lf 8120967193)) (node (lf 1007723) (lf 7231844335302459260950) (lf 1007723) (lf 1007723))) (node (node (lf 720662262378037388) (lf 900805692213133336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 98530627489893313900199942) (lf 8265123229802647207990) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 53332689952801) (lf 1044917586049024008) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211559) (lf 7453277323980437848090) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074117765) (lf 3457383) (lf 8191264187117543702566) (lf 11074117765)) (node (lf 26940786647049) (lf 1026940568519524376) (lf 26940786647049) (lf 26940786647049)) (node (lf 130306155323533) (lf 1008926169741606976) (lf 130306155323533) (lf 130306155323533)) (node (lf 136904835899593) (lf 8781316788803793485836) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1695879) (lf 131950455947288) (lf 1695879) (lf 1695879)) (node (lf 3959840803) (lf 8855401011470265925660) (lf 3959840803) (lf 3959840803)) (node (lf 745555) (lf 9150593979034708475980) (lf 745555) (lf 745555)) (node (lf 16040911055) (lf 6272586620770541846548) (lf 16040911055) (lf 16040911055))) (node (node (lf 18143619768341) (lf 1026930675263766600) (lf 18143619768341) (lf 18143619768341)) (node (lf 1441187618913386528) (lf 1053962166686400552) (lf 1441187618913386528) (lf 1441187618913386528)) (node (lf 999920078253801626) (lf 882796794684669990) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3195139) (lf 7453250300183650320406) (lf 3195139) (lf 3195139))) (node (node (lf 10671579287) (lf 119852807553048) (lf 10671579287) (lf 10671579287)) (node (lf 1646665) (lf 900822184887844922) (lf 1646665) (lf 1646665)) (node (lf 7181492323) (lf 1044923083607244808) (lf 7181492323) (lf 7181492323)) (node (lf 3375405) (lf 7305658338692754096160) (lf 3375405) (lf 3375405)))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 8781559999676346351658) (lf 40134926016521)) (node (lf 1053944578863022218) (lf 1117019159478976536) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7449731147) (lf 7896125307828606435400) (lf 7449731147) (lf 7449731147)) (node (lf 131407546245291) (lf 6125039685380314759180) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 9731940489) (lf 125353386082344) (lf 9731940489) (lf 9731940489)) (node (lf 12349489300) (lf 900819985864507432) (lf 12349489300) (lf 12349489300)) (node (lf 6376054807) (lf 9150593984532266614870) (lf 6376054807) (lf 6376054807)) (node (lf 132506789224625) (lf 6125057704176870785044) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 85232590831888008332066826) (lf 1117004867103031372) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 15235375299) (lf 837769590544482358) (lf 15235375299) (lf 15235375299)) (node (lf 14832853149) (lf 6272523563778688778248) (lf 14832853149) (lf 14832853149)) (node (lf 3326217) (lf 7674728322658879438870) (lf 3326217) (lf 3326217))) (node (node (lf 123705863938193) (lf 1080963973643681816) (lf 123705863938193) (lf 123705863938193)) (node (lf 128106595147913) (lf 8855337977568157040698) (lf 128106595147913) (lf 128106595147913)) (node (lf 1603336999258325028) (lf 7674593206973476683784) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3375425) (lf 1044943975939096608) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1204357) (lf 3211601) (lf 1044931881579446308) (lf 1204357)) (node (lf 12013887651) (lf 128649974513688) (lf 12013887651) (lf 12013887651)) (node (lf 120410282221763) (lf 9150593969139103825978) (lf 120410282221763) (lf 120410282221763)) (node (lf 61029808136231) (lf 8191237149027105013768) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1663115) (lf 3506557) (lf 909835988728627270) (lf 1663115)) (node (lf 7449485359) (lf 8855274910680699322396) (lf 7449485359) (lf 7449485359)) (node (lf 62128917192781) (lf 9150566955237920948296) (lf 62128917192781) (lf 62128917192781)) (node (lf 925805) (lf 1044931879968833548) (lf 925805) (lf 925805))) (node (node (lf 10403111059) (lf 1116994971498381370) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 136347495432232) (lf 16711622839) (lf 16711622839)) (node (lf 6510272537) (lf 8634103170363527299168) (lf 6510272537) (lf 6510272537)) (node (lf 8121147495) (lf 1044943975133790228) (lf 8121147495) (lf 8121147495))) (node (node (lf 85837127663781805736280084) (lf 1117018060974129252) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 918844288368394372) (lf 8855337975369133785142) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 15101321375) (lf 1044916486537379848) (lf 15101321375) (lf 15101321375)) (node (lf 3195163) (lf 6125057707475405668378) (lf 3195163) (lf 3195163)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 1044931881713664038) (lf 2483101701)) (node (lf 88859811084653856798556166) (lf 1035940071326973976) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 44535388872717) (lf 981896874993221696) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071984270166999206) (lf 5903624713299868942348) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 647215) (lf 109960223064088) (lf 1044946177512521798) (lf 647215)) (node (lf 4362477609) (lf 8412616103305648078876) (lf 4362477609) (lf 4362477609)) (node (lf 132506252353737) (lf 8265105227498765598796) (lf 132506252353737) (lf 132506252353737)) (node (lf 110620845065368920025317422) (lf 5903633724897170210836) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 47832447049751) (lf 136348770959424) (lf 47832447049751) (lf 47832447049751)) (node (lf 532541) (lf 1080976068271767592) (lf 532541) (lf 532541)) (node (lf 52232909840411) (lf 9150666053121420951658) (lf 52232909840411) (lf 52232909840411)) (node (lf 1007709) (lf 6125057705276382412822) (lf 1007709) (lf 1007709))) (node (node (lf 990879889489035404) (lf 1008892084880637976) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 98531217821735768159698950) (lf 8412724203990356328502) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 123710025212065) (lf 6493947543058389352456) (lf 123710025212065) (lf 123710025212065)) (node (lf 3326247) (lf 1044942876024799258) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221798021) (lf 3457387) (lf 7453277332776530870314) (lf 13221798021)) (node (lf 1400875) (lf 1117012562409111576) (lf 1400875) (lf 1400875)) (node (lf 8117504253868195217548) (lf 1026943867054456896) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992019110461640) (lf 7231799293808627335180) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7600842271574581133446) (lf 85771235622940) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1466531) (lf 8855419025868775440412) (lf 1466531) (lf 1466531)) (node (lf 14698602707) (lf 9150611993433217990732) (lf 14698602707) (lf 14698602707)) (node (lf 62129856716849) (lf 7453178241490100633620) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2214797335) (lf 1053952273028038728) (lf 2214797335) (lf 2214797335)) (node (lf 4765294659) (lf 1035951066443415592) (lf 4765294659) (lf 4765294659)) (node (lf 6510321755) (lf 909823890007081008) (lf 6510321755) (lf 6510321755)) (node (lf 3318163) (lf 7453277321781414592534) (lf 3318163) (lf 3318163))) (node (node (lf 14966579351) (lf 128649974317080) (lf 14966579351) (lf 14966579351)) (node (lf 5436416071) (lf 1026922976333267002) (lf 5436416071) (lf 5436416071)) (node (lf 15772459235) (lf 828752500516749320) (lf 15772459235) (lf 15772459235)) (node (lf 3522861) (lf 828755800662294560) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760605864921497911300) (lf 3473779) (lf 936849889374634032) (lf 79791760605864921497911300)) (node (lf 3288686605) (lf 85766202261532) (lf 3288686605) (lf 3288686605)) (node (lf 14027448523) (lf 8486421118188385828936) (lf 14027448523) (lf 14027448523)) (node (lf 131407411962059) (lf 7305631306099873546252) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805715081) (lf 131950455947304) (lf 10805715081) (lf 10805715081)) (node (lf 1396146124410372118) (lf 1080963973643681832) (lf 1396146124410372118) (lf 1396146124410372118)) (node (lf 52232641372183) (lf 9150621006130030886998) (lf 52232641372183) (lf 52232641372183)) (node (lf 1085498367650955440) (lf 6494001592850987663380) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 102815008792731) (lf 1080981567642140758) (lf 102815008792731) (lf 102815008792731)) (node (lf 6778560579) (lf 8855274924974350483510) (lf 6778560579) (lf 6778560579)) (node (lf 1008927827197264028) (lf 7453115184498247565320) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3260685) (lf 8191246163922941165590) (lf 3260685) (lf 3260685))) (node (node (lf 1008894837821505680) (lf 918836583665713176) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 128107132035209) (lf 8855355991966666555450) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474425541) (lf 7453250292487068925960) (lf 128108474425541) (lf 128108474425541)) (node (lf 3522881) (lf 8781559994178788212768) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 7305658340891777351716) (lf 286725)) (node (lf 2885984291) (lf 1035930175722176536) (lf 2885984291) (lf 2885984291)) (node (lf 1044949476249747592) (lf 9150548933142830039098) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 130307766132901) (lf 7453277314084833198088) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 900799099506311300) (lf 3424633) (lf 7453376415266868084784) (lf 900799099506311300)) (node (lf 7315218445) (lf 1116978477548240924) (lf 7315218445) (lf 7315218445)) (node (lf 14966972619) (lf 8265105225299742343240) (lf 14966972619) (lf 14966972619)) (node (lf 1071986469458690218) (lf 1044925282898968588) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 14027202705) (lf 1008906381149601846) (lf 14027202705) (lf 14027202705)) (node (lf 12416639155) (lf 1008908577555300392) (lf 12416639155) (lf 12416639155)) (node (lf 122609976533143) (lf 8634085152666482901082) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 7453250299084138692628) (lf 974899) (lf 974899))) (node (node (lf 120409073868947) (lf 1080983766396960858) (lf 120409073868947) (lf 120409073868947)) (node (lf 5167947781) (lf 1035927976698970166) (lf 5167947781) (lf 5167947781)) (node (lf 52232909938767) (lf 5903624711100845686792) (lf 52232909938767) (lf 52232909938767)) (node (lf 3293455) (lf 8781559988681230073878) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1597575) (lf 3473749) (lf 7674737337554715590692) (lf 1597575)) (node (lf 6778331173) (lf 981894675969933336) (lf 6778331173) (lf 6778331173)) (node (lf 8043708269824413548682) (lf 9150639005135377612858) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777123) (lf 8191246156226359771144) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 112710479093893) (lf 123154362793995) (lf 1071967774337515594) (lf 112710479093893)) (node (lf 11879702695) (lf 981870486714056732) (lf 11879702695) (lf 11879702695)) (node (lf 101553901350691461298454544) (lf 9150593976835685220424) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 15906726117) (lf 7305793435686459179020) (lf 15906726117) (lf 15906726117))) (node (node (lf 7748434236364146507923) (lf 117656804573248) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11585104750433446281258) (lf 1026930672914726952) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 991329) (lf 8855491120846208843872) (lf 991329) (lf 991329)) (node (lf 7986667575) (lf 7305604289999667413014) (lf 7986667575) (lf 7986667575))) (node (node (lf 121506840682651) (lf 1080992562758418538) (lf 121506840682651) (lf 121506840682651)) (node (lf 1630279) (lf 8855355989767643299894) (lf 1630279) (lf 1630279)) (node (lf 14967070879) (lf 6124994647185017716744) (lf 14967070879) (lf 14967070879)) (node (lf 3490077) (lf 7231871359099246788634) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3424613) (lf 7305793449980110340134) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1008923970718318616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 114912724082885) (lf 1080976068271767616) (lf 114912724082885) (lf 114912724082885)) (node (lf 136904835916005) (lf 828743704692031500) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433745) (lf 119856096296984) (lf 1433745) (lf 1433745)) (node (lf 11879694480) (lf 8043699236229295472668) (lf 11879694480) (lf 11879694480)) (node (lf 8265082710607389065360) (lf 8634058123372137234508) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 16175194347) (lf 828744804740546580) (lf 16175194347) (lf 16175194347))) (node (node (lf 84023517546408279781031942) (lf 981894675969933319) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1532063) (lf 1035945568885194792) (lf 1532063) (lf 1532063)) (node (lf 122610379350219) (lf 675621316220600340) (lf 122610379350219) (lf 122610379350219)) (node (lf 1711434935858593852) (lf 7453223278585886048278) (lf 1711434935858593852) (lf 1711434935858593852))) (node (node (lf 2080595991) (lf 1116978477548142616) (lf 2080595991) (lf 2080595991)) (node (lf 127008023060679) (lf 8855464076158700388406) (lf 127008023060679) (lf 127008023060679)) (node (lf 1013431976714698912) (lf 6125039683181291503624) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3522857) (lf 1044949473094664218) (lf 3522857) (lf 3522857)))) (node (node (node (lf 319495) (lf 3285391) (lf 7305793452179133595690) (lf 319495)) (node (lf 58827831861283) (lf 1117015860944044056) (lf 58827831861283) (lf 58827831861283)) (node (lf 1695823) (lf 1080989262411497536) (lf 1695823) (lf 1695823)) (node (lf 59930564976683) (lf 6125012663782550487052) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 5435957261) (lf 9060220968) (lf 5435957261) (lf 5435957261)) (node (lf 12550824099) (lf 9150593952646429409308) (lf 12550824099) (lf 12550824099)) (node (lf 981902380672499858) (lf 9150666036628746534988) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 132507192107241) (lf 6493974571253223391252) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2214797321) (lf 1117002667811340360) (lf 2214797321) (lf 2214797321)) (node (lf 13624713411) (lf 1080989262411497512) (lf 13624713411) (lf 13624713411)) (node (lf 6510321741) (lf 936859781422514250) (lf 6510321741) (lf 6510321741)) (node (lf 3547567) (lf 891813891356016662) (lf 3547567) (lf 3547567))) (node (node (lf 53330676293661) (lf 900819985864507416) (lf 53330676293661) (lf 53330676293661)) (node (lf 4899512329) (lf 7527172404258653405242) (lf 4899512329) (lf 4899512329)) (node (lf 15504007331) (lf 1044925282630533128) (lf 15504007331) (lf 15504007331)) (node (lf 3522871) (lf 7674638256163890004000) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548875) (lf 3195211) (lf 7453250307880231714852) (lf 548875)) (node (lf 11208532131) (lf 109955995140120) (lf 11208532131) (lf 11208532131)) (node (lf 58829979623499) (lf 8634058113476532584506) (lf 58829979623499) (lf 58829979623499)) (node (lf 1062977070778040484) (lf 8781442887394336833544) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 106507) (lf 3187075) (lf 8191264192615101841456) (lf 106507)) (node (lf 4093943821) (lf 8855256896282189807644) (lf 4093943821) (lf 4093943821)) (node (lf 16040845519) (lf 8855401035659521736776) (lf 16040845519) (lf 16040845519)) (node (lf 1941613) (lf 1044926382410612748) (lf 1941613) (lf 1941613))) (node (node (lf 1812111379) (lf 1116992772475125814) (lf 1812111379) (lf 1812111379)) (node (lf 12416639127) (lf 109955995140136) (lf 12416639127) (lf 12416639127)) (node (lf 122060220711062) (lf 9150612001129799385178) (lf 122060220711062) (lf 122060220711062)) (node (lf 811091) (lf 1044931880505704468) (lf 811091) (lf 811091))) (node (node (lf 8043618171440365453450) (lf 1026943869403299936) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 125907571876035) (lf 7527172402059630149686) (lf 125907571876035) (lf 125907571876035)) (node (lf 12913148743045081579550) (lf 6493920521460625080328) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3162391) (lf 6493974574551758274586) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1335443) (lf 3359067) (lf 7453250308979743342630) (lf 1335443)) (node (lf 15369281669) (lf 1053952271081603096) (lf 15369281669) (lf 15369281669)) (node (lf 8634058124478159274122) (lf 981894675969933376) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407277777063) (lf 8781559980984648679432) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 918820095555379338) (lf 9328459800) (lf 1044943978355015748) (lf 918820095555379338)) (node (lf 1433771) (lf 1053928081825726492) (lf 1433771) (lf 1433771)) (node (lf 132505178595529) (lf 9150611991234194735176) (lf 132505178595529) (lf 132505178595529)) (node (lf 15906676941) (lf 8191246158425383026700) (lf 15906676941) (lf 15906676941))) (node (node (lf 10537312403) (lf 125353386082368) (lf 10537312403) (lf 10537312403)) (node (lf 12550824107) (lf 1117002666804314152) (lf 12550824107) (lf 12550824107)) (node (lf 991257) (lf 9150621013826612281444) (lf 991257) (lf 991257)) (node (lf 16712007864) (lf 6272613643467817746454) (lf 16712007864) (lf 16712007864))) (node (node (lf 121506840682645) (lf 819740897712504856) (lf 121506840682645) (lf 121506840682645)) (node (lf 47834057990211) (lf 8634040096878999814198) (lf 47834057990211) (lf 47834057990211)) (node (lf 1843297) (lf 7305586267904576503816) (lf 1843297) (lf 1843297)) (node (lf 3277089) (lf 7453250302382673575962) (lf 3277089) (lf 3277089)))) (node (node (node (lf 11074084997) (lf 3359079) (lf 7674737338654227218470) (lf 11074084997)) (node (lf 26940786663461) (lf 1080981565829988376) (lf 26940786663461) (lf 26940786663461)) (node (lf 130306155323589) (lf 1026938369496236096) (lf 130306155323589) (lf 130306155323589)) (node (lf 136904835915977) (lf 7674512144379207122956) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 1695883) (lf 126452897726488) (lf 1695883) (lf 1695883)) (node (lf 131953275027600) (lf 8855355975473992138780) (lf 131953275027600) (lf 131953275027600)) (node (lf 8855446076609772716176) (lf 8486511192379956658252) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 16040943847) (lf 8781325800401094754324) (lf 16040943847) (lf 16040943847))) (node (node (lf 963870385950048390) (lf 1008916276754251848) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 35738221944865) (lf 1008926169741606952) (lf 35738221944865) (lf 35738221944865)) (node (lf 120410684874907) (lf 882793496149786656) (lf 120410684874907) (lf 120410684874907)) (node (lf 1949918) (lf 7453232285785140805654) (lf 1949918) (lf 1949918))) (node (node (lf 10805829783) (lf 109955994943512) (lf 10805829783) (lf 10805829783)) (node (lf 8486466154191170060422) (lf 8855491097756464660534) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 6913040483) (lf 7305631303900850290696) (lf 6913040483) (lf 6913040483)) (node (lf 3260715) (lf 6494001599448057430048) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1368199) (lf 3408241) (lf 7674755355251759988778) (lf 1368199)) (node (lf 837765199679471754) (lf 1117018059967332376) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 7449747535) (lf 1080992560946430016) (lf 7449747535) (lf 7449747535)) (node (lf 109412288176133265261609002) (lf 7453178237092054122508) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 3288604689) (lf 119855827861544) (lf 3288604689) (lf 3288604689)) (node (lf 12013838485) (lf 8855491083462813499420) (lf 12013838485) (lf 12013838485)) (node (lf 1531274456344330260) (lf 8412724221582542372950) (lf 1531274456344330260) (lf 1531274456344330260)) (node (lf 132507057856721) (lf 7453205263087864905748) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 50031738740763) (lf 1026932874555457612) (lf 50031738740763) (lf 50031738740763)) (node (lf 14161600707) (lf 1080992560946429992) (lf 14161600707) (lf 14161600707)) (node (lf 6241755165) (lf 5903588682303826657288) (lf 6241755165) (lf 6241755165)) (node (lf 3227913) (lf 1071957876451164182) (lf 3227913) (lf 3227913))) (node (node (lf 87046201075363972919820304) (lf 1008906378532012056) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 110514274869385) (lf 8412616119798322495546) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 7231871349203642138632) (lf 1876069) (lf 1876069)) (node (lf 3506491) (lf 7674728328156437577760) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457357) (lf 7305703376888051138596) (lf 77978150488493595035746308)) (node (lf 11476983971) (lf 123151745286168) (lf 11476983971) (lf 11476983971)) (node (lf 99740291233317385788735498) (lf 8486511182484352008250) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1892455) (lf 7305793433487435923464) (lf 1892455) (lf 1892455))) (node (node (lf 1155211) (lf 3416479) (lf 1071984266475061296) (lf 1155211)) (node (lf 1433647) (lf 8043618171436002656284) (lf 1433647) (lf 1433647)) (node (lf 53331750412361) (lf 8486484168583169130568) (lf 53331750412361) (lf 53331750412361)) (node (lf 893035) (lf 828759097855049740) (lf 893035) (lf 893035))) (node (node (lf 10403094675) (lf 1008908580172857402) (lf 10403094675) (lf 10403094675)) (node (lf 100617327796375) (lf 125351036977192) (lf 100617327796375) (lf 100617327796375)) (node (lf 991319) (lf 9150639022727563657306) (lf 991319) (lf 991319)) (node (lf 1859763) (lf 7674728321559367811092) (lf 1859763) (lf 1859763))) (node (node (lf 18143888236557) (lf 1080987064931844192) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907571875973) (lf 8412616117599299239990) (lf 125907571875973) (lf 125907571875973)) (node (lf 123710025195679) (lf 7453151213295266594824) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293463) (lf 7453205266386399789082) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3490139) (lf 7305703377987562766374) (lf 1089541)) (node (lf 56628540153895) (lf 981896874993221656) (lf 56628540153895) (lf 56628540153895)) (node (lf 42336231399437) (lf 1053952271081603136) (lf 42336231399437) (lf 42336231399437)) (node (lf 127008828350631) (lf 1044957168468213768) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 253963) (lf 102263909990424) (lf 1044949475913236548) (lf 253963)) (node (lf 1958063) (lf 7896107269240841109532) (lf 1958063) (lf 1958063)) (node (lf 132506252353741) (lf 8855491107652069310536) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856929871) (lf 1044946173620207628) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 30238247673875) (lf 131950455947328) (lf 30238247673875) (lf 30238247673875)) (node (lf 4362575931) (lf 1026932871938015272) (lf 4362575931) (lf 4362575931)) (node (lf 8120770585) (lf 8855491124144743727206) (lf 8120770585) (lf 8120770585)) (node (lf 1007707) (lf 7305631311597431685142) (lf 1007707) (lf 1007707))) (node (node (lf 990879889489084564) (lf 918820090991050776) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 98531217785703672605851654) (lf 8634058111277509328950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 6510321697) (lf 5903651732698609958920) (lf 6510321697) (lf 6510321697)) (node (lf 3227943) (lf 1044931880908357658) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221601413) (lf 3359083) (lf 1044946175365038118) (lf 13221601413)) (node (lf 1333091880732508196) (lf 1035947767908483096) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 121509793800333) (lf 1026940568519524416) (lf 121509793800333) (lf 121509793800333)) (node (lf 136905372803273) (lf 6051207673089068548108) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 1433759) (lf 136348502523928) (lf 1433759) (lf 1433759)) (node (lf 3959840787) (lf 9150548916650155622428) (lf 3959840787) (lf 3959840787)) (node (lf 680003) (lf 8486529206778466173004) (lf 680003) (lf 680003)) (node (lf 16040911023) (lf 6493947549655459119124) (lf 16040911023) (lf 16040911023))) (node (node (lf 13745439023113) (lf 1026930672914726923) (lf 13745439023113) (lf 13745439023113)) (node (lf 175926222913568) (lf 1080983764853276712) (lf 175926222913568) (lf 175926222913568)) (node (lf 990912328639266970) (lf 909818392448942118) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3227907) (lf 828759098526138390) (lf 3227907) (lf 3227907))) (node (node (lf 1302683) (lf 123151745089560) (lf 1302683) (lf 1302683)) (node (lf 44535120453701) (lf 918836583665762362) (lf 44535120453701) (lf 44535120453701)) (node (lf 6913024067) (lf 6125057697579801018376) (lf 6913024067) (lf 6913024067)) (node (lf 3391789) (lf 7453232291282698944544) (lf 3391789) (lf 3391789)))) (node (node (node (lf 40134926082057) (lf 3539313) (lf 882806693846089776) (lf 40134926082057)) (node (lf 8633913991695749628042) (lf 1080992560946429976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989319) (lf 8043699260418551283784) (lf 6375989319) (lf 6375989319)) (node (lf 130307900334283) (lf 6272613637970259607564) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 10805715085) (lf 126452897726504) (lf 10805715085) (lf 10805715085)) (node (lf 11946721428) (lf 918834384642424872) (lf 11946721428) (lf 11946721428)) (node (lf 5839052823) (lf 8855464093750886432854) (lf 5839052823) (lf 5839052823)) (node (lf 1085498367919587536) (lf 6272631656766815633428) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 85232590957989897477251082) (lf 1008923973335646294) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 8338874188302428700867) (lf 8043618185729653817398) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15101305037) (lf 6493884492663606050824) (lf 15101305037) (lf 15101305037)) (node (lf 3178765) (lf 1044942875756363798) (lf 3178765) (lf 3178765))) (node (node (lf 88521290514576) (lf 1116992771199516696) (lf 88521290514576) (lf 88521290514576)) (node (lf 128107132035269) (lf 9150485882748046737466) (lf 128107132035269) (lf 128107132035269)) (node (lf 13134568224772871192612) (lf 1044926382142177288) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3408193) (lf 7674755349754201849888) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 909828290805055524) (lf 1335429)) (node (lf 15235113123) (lf 131948912050200) (lf 15235113123) (lf 15235113123)) (node (lf 129206375243971) (lf 9150611983537613340730) (lf 129206375243971) (lf 129206375243971)) (node (lf 65427854647335) (lf 1044942874816839688) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 1155085) (lf 3539325) (lf 936857586492899398) (lf 1155085)) (node (lf 3154468903) (lf 9150422815860589019164) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192777) (lf 8412724213885960978504) (lf 62128917192777) (lf 62128917192777)) (node (lf 7315693645) (lf 882806691430170636) (lf 7315693645) (lf 7315693645))) (node (node (lf 12013723795) (lf 109960223064128) (lf 12013723795) (lf 12013723795)) (node (lf 16644513974) (lf 918844280247222312) (lf 16644513974) (lf 16644513974)) (node (lf 8120885321) (lf 8855464099248444571744) (lf 8120885321) (lf 8120885321)) (node (lf 8121147479) (lf 7674755343157132083220) (lf 8121147479) (lf 8121147479))) (node (node (lf 85837127663781805736280076) (lf 1080990363466727526) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 8412634141899923931268) (lf 9150485880549023481910) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 122610245099727) (lf 8781316786604770230280) (lf 122610245099727) (lf 122610245099727)) (node (lf 3244315) (lf 6493992588950267789338) (lf 3244315) (lf 3244315)))) (node (node (node (lf 4630585349) (lf 3342687) (lf 8781442903887011250214) (lf 4630585349)) (node (lf 88859811120685952419553286) (lf 1053954470104891416) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 100344827939109294114947140) (lf 1008918473160097856) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1044962122311188646) (lf 6051198665889813790732) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 81605370723245044590002182) (lf 112159246352408) (lf 8191291226307494019142) (lf 81605370723245044590002182)) (node (lf 7583703081) (lf 8486403079600620503068) (lf 7583703081) (lf 7583703081)) (node (lf 123709085524113) (lf 8855401037858544992332) (lf 123709085524113) (lf 123709085524113)) (node (lf 13503521126143666798638) (lf 6051207677487115059220) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 84022336846697872777953286) (lf 918844280247222279) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 4362575901) (lf 1117004865827602472) (lf 4362575901) (lf 4362575901)) (node (lf 104576584825608357357961290) (lf 675614719150833672) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 1007677) (lf 6272631657866327261206) (lf 1007677) (lf 1007677))) (node (node (lf 1302559) (lf 1026906483658555416) (lf 1302559) (lf 1302559)) (node (lf 118210990497987) (lf 8486511180285328752694) (lf 118210990497987) (lf 118210990497987)) (node (lf 123710025113761) (lf 7231817306008113594376) (lf 123710025113761) (lf 123710025113761)) (node (lf 3375401) (lf 1044943975536443418) (lf 3375401) (lf 3375401)))) (node (node (node (lf 7231862348606289805445) (lf 3506539) (lf 1044931881982099498) (lf 7231862348606289805445)) (node (lf 3959808043) (lf 1026943867054456856) (lf 3959808043) (lf 3959808043)) (node (lf 8707800064226900869260) (lf 1035951066443415616) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1117020816129425608) (lf 7305586270103599759372) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 1187857) (lf 900805696709787676) (lf 1187857) (lf 1187857)) (node (lf 1466515) (lf 9150566931048665137180) (lf 1466515) (lf 1466515)) (node (lf 14430134467) (lf 8855473095452583051340) (lf 14430134467) (lf 14430134467)) (node (lf 1657386792662171728) (lf 7674539170375017906196) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 1677910025) (lf 1053952273296474184) (lf 1677910025) (lf 1677910025)) (node (lf 5033730115) (lf 1053965465221333032) (lf 5033730115) (lf 5033730115)) (node (lf 761947) (lf 936845487771353136) (lf 761947) (lf 761947)) (node (lf 3326211) (lf 7674638250666331865110) (lf 3326211) (lf 3326211))) (node (node (lf 1826975) (lf 131948911853592) (lf 1826975) (lf 1826975)) (node (lf 44535120453641) (lf 1035930175722225722) (lf 44535120453641) (lf 44535120453641)) (node (lf 15369789635) (lf 7231862342004387381256) (lf 15369789635) (lf 15369789635)) (node (lf 3359031) (lf 7453250305681208459296) (lf 3359031) (lf 3359031)))) (node (node (node (lf 79791760605869319544422404) (lf 3539315) (lf 127555698294832) (lf 79791760605869319544422404)) (node (lf 7315267627) (lf 900805692213231644) (lf 7315267627) (lf 7315267627)) (node (lf 14027448519) (lf 8633995070778330677320) (lf 14027448519) (lf 14027448519)) (node (lf 131407411962027) (lf 7453205258689818394636) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 11879456905) (lf 131950724382760) (lf 11879456905) (lf 11879456905)) (node (lf 1396180759362289702) (lf 1116992771199516712) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 65426780905495) (lf 8855491115348650704982) (lf 65426780905495) (lf 65426780905495)) (node (lf 1085497268139327664) (lf 7305658332095684329492) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 120407194837147) (lf 1117010364392734806) (lf 120407194837147) (lf 120407194837147)) (node (lf 5167980613) (lf 9150422830154240180278) (lf 5167980613) (lf 5167980613)) (node (lf 1826911) (lf 7674476113383164837896) (lf 1826911) (lf 1826911)) (node (lf 3162383) (lf 1044943975268007958) (lf 3162383) (lf 3162383))) (node (node (lf 123156108132496) (lf 963872580610506776) (lf 123156108132496) (lf 123156108132496)) (node (lf 1044949476249747652) (lf 9150503897146556252218) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 128108474425509) (lf 7674611221371986198536) (lf 128108474425509) (lf 128108474425509)) (node (lf 3547567) (lf 1044949473497317408) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p38979 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x12c88f47858f0a02fa8e8c46923a148fe027911ea47b0fd4044523b820e11fc06e5239820e48de24080dca2f345e40a5523580da05348bcc01d22f148ce1ef92318dba128a917c0fb037913ee27d84f921dd48b6401876a8ec3018c04a8761242948ae43b87ff0ffa0d62914c79d1009489e03783f10c620f428dad1b5017d489614f9186a44715bc8775221820e487290fc805101f2244407521d81360a9406e442b813a10aa90dc063017e1dfc447876b00fa001c8c551b7817e46dc0a0442f813a10ba90cc3e509414856234806306c2485290bc063242b0f7c1db47838f0602fa909c81b09451e0e3c191d500f91e263c480bea423018c0ad8140a41f19a420b520da3aa207a3acc0630eb1482e3bf80bea317462c11e520980c6094401e8078a37f4614040519b82b603a4129829b0ee51eee2da84a68ee7018c3b9883d0f7608ec008800723351dce03187730f2e46fa8dad1b5047d481e0c981eca40b1bd416552038f261e7a900c35d08d6468600b80bf23421d523e8c83d0fa120064408800a3ff1bb488851fd822a476a406c7f3101947ee37682ce8f031e0405f510f817e1284887877ea3f30aac37b51f78076018c074819500f61e363c6812ca3eb0e3c87c51f3a3ae07aa8d4c20f235147c68ea877aa2ff01bc8bf51ef867a0af41ac51ed857a0afc63747eb912e1faa3e7c8670f9d47ae07c82c6a397025c07c91caa3d3221c3fc475d8eba208a8f3c2a7048947963958747110a225c44a47c590ea1f128f1c0c501a246ea8bfc2a722fd20c644b88308feb0fc426447e98fd222843fa48879112221a3c3c787017d1da61a887690fd1460e07b9182a3c300bc00e91df84620bda3c6c78d11221db28eec48301b9476e03681db061e052a8ecc0fd03ed1f2644787c88f6f22043db51d78f5a4756440876ea39b019c12991cca3a7019405f91b7028d474607980bea39f22843f451cd807601e23bcc8910ef143be389874721de21e28c8c7132322210a8e5c05501511f2e44887caa36b46d43db51c980ce470a8d8c1c1032e02fc051877f111e1dda3b0c80d0ebb02fc3b087888ea71ecc3dd87530eba1dac40591b0900f1e0c05f4759817e1dfc3c187530eb21dac40391b1a36201f28e3c881100d47163dd883d1015470e104823ca3830d8427e83bca37f01e4002813ea37b013c88b51bb809a02128dcc09d08fa03728d9d1b3017d1e4e4408792a36f1e4c8dac8810f0546ce3c29141027d46c600483b6a307025c0d69182a35f223c3c751ad80ca00f4074815b235701e48c2c0bf230a1daa8d4c2b300de0c3412251a790ce1e828cbd1970f6546960e3813ea347223c3d9479d91221e72401c88f100546864488780a33f1d4c3d481ec831b02640c6519d822a052a3cac79510ce1ee28cdc13f00f246663c79197911e1daa8cac12d0f56464e448878ca323228443c518981364622896c09d2259463e3ae87baa31b012c0424859912e21628c5c7bb017e1d743c35189855e09ca0c8c0990321461e104823a832304740c85185911e1dfa8c1c0530151460603782b322ff083c122517d80d6022a8bdc06f0566083c12348738dc21d963b28872810f0144043517981fa02123f3c09903211d9e3b387e6a2ef086410d871aa2eb193c39647f58fea0d4a8b9c16d03391d8e44387630ff20d428b8c2d905e945be18e8730a2db44c401a47698ed21fd28b5c055046145a63fa87df91421f7a8b3c5730e95459609d8300a2c708dc17f487b90f61c4a412c88910494586091871aa2bf20dc42087ee905f2284417515d8c961cb28adc6570e5945662a087131066222443d51578e36455601780310bd9454e2bd80a503ea06e28a8c2af04dd133e1568270898b131406484cea29f0074018839c8427084c1088334a29b0cd404d8211055e09c28a5c5070a02049a8a4c06b01fe0212886c36d2219451e04e848506da10ba8a2c0c5019214342d6400180120014000846b07ba13dc1da8141228720248a0c8670f2944fe1e6913d8c521c6a89dc2db05e544e606780d5006944de34c91358bf244ce3a3884711122262898c213042a1c6a897c071090a0f2a896c487085d44ae24780dca253046c27351278aee1182892c7150a15448e240912183a616b288fc0fd223b01ac042511b88da12942c6881b1073223c41c5119822a04ca100c57708c907ee10080c503f5445e03583fd011144562df84810999444e03583fb0111444608182cea21f223c40d510d813a1214213510b8b821d2a884c5bb0e95441e0e981f90b7a1d2a880c09d06ce4402882c47f00e20fac1b283cca20701ac23f83f30799021e035810107f2021a880c44708fa109a87fc47f07e60f2a87ec4df09c21c6487c82f2a1f71d1c1a88895112e1fda87cc22f045a00d287bc57b0e9543d62b08737081e1a54879c53f21e31d1c41790ef9142224a876c67521d70ac413950e9842e09ba873c72b0be643964428845912e2112871c7470fb621d444d50e18aee1d2a86fc7370ac2103c2a250dd8aba150286dc4ad097e037286cc1250315435e38a863f0c760ad41224cf38a4e145c67950d5a1aa0cdc19f8a9ca1ab2ac419d8be2a1a70cf455850d18d3a0b0437250cf8e720b4c19b8326849b085c156824ca19b157439b858109b214fa865c69b0ace10fa864c2c10d3a0a42863c23704ad) (ReplayFast.packedGroup 6 0x9fc91e8f00a49b414c826860908a20d941cf47678ece1c4a91ec27924bd07c6088815b03821dac8e881f102e909fe03180ef0382355c14c8093032a0584087803b00f247343b58771069e474442087af02ea07b426a855f0b0614fc417827f112548ee3bf87ce860f0c1c3e752338a2a0502913c1f703fe15e40dd5217820a07e28f6c7470ffa0d4a183d1ed242e460c7809043244e402402a82fb061e0c1c9208f4f1be6055c075803b234a415c8a0877100f60f541f383e92092414c1b5860908a20e7a913c255248237ca90bd1ed242e410a912c57703f90dae1b583690e35486602a9219015a1aa41608a1ca433015405686ad0d5229da90bc2fb061e460c7a78f01248237cc0758157007647de03c9199234947b607b92411be647dc12a9009242e06c43a58055015a1ab435491eca42f015493251f7a08649046f980eb23ee460c78051f781ee07440fb81ff032647dc7a79211a3b6054408f8335241f0d3415b920b8b321d3a8fbc03b021e055c3c6c78d00f147ce1289286a3cf03f48ecc04d223947161788fcca38304142635185a30a49b28ddc819113146d61788f06811748fc04551b1899a49ac26451ada38a0eda05fc0f3017d462e033918aa337019c8da518d81c646c289fc071227d437607992328ec311c43b0475380d21d4a869c1c32359432e07692188f7711b43dd50c9812a483a450c4732381227e08791f6913b070c926489b80e248f244bc0ff23192256038923a9123070c908488f8386466a444c46b242d01f6031807c80f3018c03c407f80c601fa03dc06300f5020603180808ce31cd4338466f8e6a19ba336c7350cd9150e39b85428a7f1cdc29f4173812205ca11dc067047505d6048817482f702440bd43b980d20ee21dbc069076d104e04a8412876b01a41da43bd80d20ef21ddc069077505de04881768483019c120423d80ce08f211fc067047d051e0328146828301940a0414380ca050a0a2c065028904fe032813e882302542084415812a1052051c08f0145220624e90ca84d3024c1344417812a105a193c739064d151639b85448a831cdc2a0487b8e6e4372196c73906590cae39c832a86531ce41944179812205e243ac34121a521ae19e90c890d301b48dd4867911221ea429c88910a51f8e44487e28f8722243e148479112211a431c89711291f5e44b87d68eaf22043ab4841911e482a3a8c88f0ea11ffe44788628ffb1ffc3fe47f18ffe1fc23eec7ff0fb91f1e3ff87c6906f210441b4829908220a240cc84110311e9e42087a690bb21d442e485590ea215240bc875102d212643a88488ebf22843af48579142215a427c8a1109d1fce3f9886a907f1fcc41f48238fe6208a41ec83d10d120ee433883a905b219c41647af90ce1eba3aac8910ea91ec644887b08e8f227c3a34899913a1d1a44ac8950e8d224e449874690ff226c3a3487d91321d1a389c87f0e2521e643e87128ebf21e438940178ebe005a3adc75b002d1d5e3ab80168eab1d5400b47518ea2005a8e6c0e900c647ca8e1c067244946960888065234946f60e0927ca30f11fc913515180de479a897c1d123b1133e04d84cea22b026c8a850ff80e243fa876c1052229109e04e84268163025c05840ad812e02b2122c06f048910a604e8428885b0274216424980de0922123c06f048d092e037824a84ef026c13b426f813609ba138c09b04e109ce04d8272a1d3026c8744275813609d286cc09b21d90f3603883cc829701b40a5415180da05420a9c06d02a50236035808c8157025c05540af812e02ba0a7c06d029d0536036814c811301ac04447b3813243620c5c0990315062604c8188831f02640c743cf80e20f3a1e8c07107a10f2e03883ca8f370db4897476f820246f2126c06f0499175e15b91dc89b7094c07781c10412024414d8067021e05840ca9275007647341a7876b0ede223c44087510f361ecc3d6801724fa05d48e1918703da175c26d83250e4a09fc2b290eea513157c877528785e240628f9d1f300f14a1601c928385e23a12940c27d1c9949fe13e8d7ca4e303ac01d810f24e146760e7806d233949f6048810f032a05ca93dc5e9006949e6178900ea4ef1144264527581d605840ca91f3239949ce07592718f1a47323edc8750fb549be13c82f11f4549b607591cca4d7115488552698462499e357874aa4cb03dc054c0970151498e03681cf0295022e145900e810b01b4042811523c6052a042ce931fbe03bc7d7809100ce3c1c0208085011641cc08083f507f641bc836906908d610f48d85261836a26b28bcc27d1d41448e8918197032a3932891ce7f03323bba878c27d04f23a12866c06d039e45e23c7c5bf22451dfe02580f5223907c608881c701d602443b5876f111e22043c7879b0f5a48440b981ed064609fc866855d21e102fe05f846d0b6a1dfc44787a9103607c416084a4a4ab024492a525f85e2402292ec2f11e01496e1788f0a87630d6c1d884f10c2e119c92cd08707a701c41e952579cde09f47d7525582f61e8413447cf84fa3a323d0c7cf0f41494e13e8e60a4a341ec1298e1290271fcc409524f809e45228e8c88f0f35467e077809523a216e48cf877ea49b04340aa813ea49702640ec9238a493073c06e5247841e08c2922c3c70a1943ae04d90eaa48701ac0278088817f03cc23680bea483)) (q (ReplayFast.packedGroup 6 0x37f414d809104a603ac0b58f0723fa3d540e3811123063f7c93c815b00ce0814904803d21a61dac3b6875508ce46bc8d1835b028208f427883b30c2e0f4c836416b9f5e043c01d816b1fbe06540b0927282d705ac83780fb1f5e043c07580910536019c04b81d103de3d540e3815724da1dac8d791d1108205042788e2d20ea11ec83885bf0f1e4ae40fe4e2d88ce0adc06e80710e9a41b423b907082d703ac7d780910536019c0b58fdf03820584936876b10823546237846d20ea1d34838416b81d63ebc048829b00ce025c07b816b03de3d540e38157230907be07b81d1242207fa0b5d24108d601c483640bf8efe4a7c05f81ef049e094c6f18eb905e205aa3d4c0fb0366114c055416b9bc6015407d816a83df02fc07d929f0efe4aa493780bf01f64aa494f8e2d03de059c8fe805301f609e405480ad032611449628279038203bc104829902221e8439c87a9007e07c403c47a985e2408a0f7c16703c203ec77d805502d702a40568453036d02fe94f80670efe07bc06f80f7017e093c1298de31b8638ac6e8816b05e2365a0b5c1c1032a058c14c8093057a07ac3d4924d108102fe0f780f7253e1dfc0b580bf1b863b7406280c7053205846a8926c817f07bc07b816b253e02fc7164d6787d202046a8d2bd0ed502fe6b391fd258e359c8fe82791d9602fc0c982f11aa102fe02981c101be019c14c8093016210c405f82f120561d34945902ca37f1fcc35f4ecb84f20bc48144d679ace059c7654f2190821e243b5880d251d3b2e0e080df00ce0a640498efb1d9626b405289d124a207b424a8499237d3b2e02a8193032a02c479089dd0d521a2c2f585ff046105ae0b58f969c470fa42dc80810ee202a43d792069aa309e40778f47205235449604d679ace136c78f41efa53e019c14c80930efe025c765824f04a6378c6e18e2b00aa489c0e080f31c4621043d482bd0152064c2dc81eea4e344c41184ecba53e1dfc9548ecb24df370c9388edda4de3b72938c2090532058401d926d04f21dac3b68fa323461f248c9805504764724134872504f60b4c054832903261fb409687e3021a0c02765d2a9253e38b4938801d00a601548ed8efb02c2056c7655271a4e247f496192c782b609e4962c2f11e8d4b0e178827901de40a46a88f470152064c960c1f125770fa4040527182ce49c2947c07d00120ed2938c1e124e24a3c4d65271832602a277dc27924e2065477d52a9a53e1dfc0b58dc31f2e07440ff81f72306064c76e921100763ca40ab810d24e51e2e8d7878aa53f09fc7d4529388da4a4c0ef908ea53313f40a3529388ce11bc06e82b721254906236924103be41c2909c84124254906233846f01ba0adc83a4e2f8fe21c4a716d22704fe490471780f51c5938be13f922724824a4c716c2792561388e233846d08d611bc7168e231c5e077c0388306a527014c88e5195a32a07b2945c46f0dba1e1c41e86bea48307041048299248203d46cb8195021e1e841908163018a031c1a682fb061e1f3c6d85251818a031c14c92bd0f51490613c81e10efe378c02a928f0151489e13f816b244e4a7c1299298a4770d941e9522784a64a4c75cc25303a203dc9138eb90efe07dc0ff81ad2552365a913d24124a13ae6129824f1d7148660e8834d22f30b6c19a4eb981ee07443bf81f71bc606c490c416b82d64a7c0b5928b04fe489c063923b22f24b048fe827d25753ad6236846f1d723ad2960c27d257f0594726523ba47645e2942c07900723a8291dc27903a203ac14c92bd0ed601e4942923aa57b08248d187c924cb08ec9328268a47703ac936807900723932913c16b2476489a95dc15f1cc148ee13e82791d0a0bc47504eb98e9a3ae2913c16b03a2489a0b5d23b02d63fb295cc53b257105ae91d928b02d6059477791fd02be3ce295cc19302e9471619290ee9f9b014c054416ba47605ac7f6827923891e860b987a104d105ae91d928b04f23f3402a80eb04fe0824033829901263bbc087926d00761dac3b687c9232609a4096819302d602a442080fb25433fdc237846d1ffa1d347fc523ba51609fc95092b923063c440ab8f6903a248ec18a82f4a57303dc0e881ff03ee06b490892b582ca4ad295bd1d500f94ad60af8ecaa5670d941e6523ba476052a950c0f703a207fc0fb8579032606b490c927184f249c477d528ba5164a82958c2f11bc54abe027911ca5174a2c94952ad869a4aae15b874ea5174a2c3bf91831b2e384c07b81d103fe4aa60ac8db124230c3c908526b815649ac0fe52a788fe0f4a952c32101b60d32951c45501594a2e94592a1a5324a7e13e8e7ea5334a6493f529d8ffa1d1a94dc5cf21cd4a6691f90f0a52f12f437f5295891a0372945d28b25271dfc6e8529189661bfa947c0ad0af606da945d24101ee09e46f18055015206c4945524d88da11bc926528d8d521d2a945c0f724314936716874d1c5d486690c874aa477047c17a4f4f8d5e43da3e7d1c30f2a4692183c2b701b909fe1838fd704fe48ec6f990430f9e05847a747cf8f9e48ec6f9905704aa493292ec60907414936821900924ba493480452878f1604b293ec82f0a7d493602a889f07aa0f9c1f083e9249a412293ac11103821dec3bb879323a204fc0b9926585f648f6190834c84ff0c1c7eb923b04fe37ca7a7cf0102b647f47a7427fa086) (q (ReplayFast.packedGroup 6 0x9f40008fb900023a8491380bf00021dfc709816703820104023825301de0a6c7b481db03e2031c03f41f183b6094c02980ef01260a6c03381f121461ea405480ad0326114484c803f00f21dac3b88841257a1ebc23382b703da429485385af0eaa11e426683f1213907c602980ef1c4502168eb81ec808f094c077829b008e031c062807f81f6359c851404784a6358c020805301de02a4056819303e201e4040803f07d2426422890a28083358c26d8f10800301fc00090391f6a417474d80471fca0a0c80c80411c0e496c14f8209032e0a1c14280391df6038c1419019038202440338d5d021e424494391af23a21d44420817506b6119c0428f5d051a01ec1ea83a907ce421c84183cb00ba18242829270851b038c3b687710ef21ebc05181eb0ac243ea042c46706b6224427883af210e0f2c1ea83b30eb64232020ce9b050640641788e9b1f6a3f940cb80e305063c2c0da804102c640e414f81c10412043c80c804f0122019c94391af23a21d444208175135a021414681411eba076c8ed8151138645f44d7802f046e08c44e08649078e1b3c320428d86b613c41d78587210e423c87f908d0e9a11bc849408585f60c3c09f8f5c808f41747da8e9b008e381c0708039010a3c2c8fe8f5d038e47cc0af83b0810b059414f820900ce02141289019212207441468f5d061e498c017801d0242047c3c5c2310bfe1c6a146c199021e02440e3828c869f1e2c096428d80720384045877b100e028c2338431051a423408283b303fe13242df86eb211e11ec849428d87d21d6a045d1d50f2648cc03d40858332043c01c80e10f19011e0e880fd225e07fc2bc91e70375000603f80bf0116495c00080471d2602140b0815b1e0e09fe8fe8f54810b00e40cb8d5904a6070407791cd00f20d3c3b5876d0ee247443bc91930f5e028c0f6828d0ace1d1c3f880851e0e47f47aa8111111e433c0b94085821e04b2023c27d1a8a136c6a88e4c80030004023815d1eaa47f40b18f06808f00046fe81e10536011c7aa830f23b60074042404780023a4c6fe8047006e0114834917d07f641ca023c0011d2637f40778047049e403c839804f0ede41bc0cb911d22fa031c06283fb24ea41a421e80a2808f0004749819703c23a4c4d681b5051649e2000c00104fa057473091fd02c63932000c2090536019c13f824f1d960004815827d008d3a160809116808f00dc75b8e6123fa45f472683fb008e3aa2000c067053608241278ecb24fe09f401b81c11d6e3a143b78eb322fa0fd40008eaa9d97070404880ef04fa35f475b8e85009e1dbc759902d1cc2476c8be810b1d9540b63b78eb3009e0704048811122fa3b2e1fd83f51d524804755427f84fe3b2a815cd7d1b6201048fe8d969d973b2c8fe92529d970784891926084ff09fc01b927f1d96040488e4ecb9d960bc48784ecb838203bc0f0912304f24a0402080471d663a1475485b9000207b475583ef24a2490a13fc27d1afa354413f8e4d010e13b47544d5184f24a0a13fc111038203bc0f0912304fa3acc72685b92329022e03f9257017e01fc9138e931fbe022c6fe827f02be3d548fe84d782ca3c1a13fc08b1bfa00e412980e5053601e43b6919304fe3d5418791fd24c63c1c085816a84ff00e403c876b235e07440488067038e04440a088411aa241bc08281ff0b7e13d4838416b833204b205fcfa904fe40ba03fc0970efe02fc81c8fb520ba381c0338209053e024403f8fe5038203a477d816b211a03ec26b825120324244765902b1eba01b40ed91fd1e16043c0ca928710821d44233835b01ba0adc849847b08f2423c84383f10a0e0f2a815c1111df603a40e08091076640ac03d876b235e21043a8814108ce0d6c27883af0796421a815c0910382044477d83b3203203a41788f0b032a4a1c8d788410ea205041ad84f120460ea4843502388fe0f2a26bc0fb1df603a40e08091053e08240338097204601e43b591d123461f2442091c3239209a423382d30e4a0ec47ae830100da076c8fe87e101ba3c2c41882b7021e0654849875102ea135c23d855f0a7d0ec604881110761408e07d8037007e420c22880ac87630a7c104806700f21dac8d791a310821d440a083b123913bee0b0815b1e1647f47ae416b81d207040b58f5d23fa3c2c1f4889e82d7024414f820900ce04440b58251203242441f4875b1d9700ec92d4eb987da0f2a3adc07b0ed646bc42087510282119c235846f06b613c484390930c5a0f4a0b5c111012205ac01e803b24b640620b5c29f0412019c03c876b235e468c420875102824724233846b06b613c4765407f9f6a024482e829f0412019c0e880f703de460c7ae8f0b038e04440ab803b02d601fc128901921220154935819303621e843aa832107663b7487680db08fe120c847834d210e424c27e82fb0c3a05043ca824087670fc41fb9087210613dc1ae814122821d6a03fc091038e05ac08881d1053e082403387cf05f6424475c807f0ed646bc8d192bd0ea205048e480db06b613c41d98ecb8c2e496275cc1d107aa3ae40c981b10f424a9476e4eb99d96015c75c4edd8eaa1e3a765c0f70156114475cc3e7210538b623f84c68f1f03dc8d847558dde1d2a0b5c0f7053e019c04b908d01da05ac03d876b10824a4c2358071210d05ae1f4908c817f1dfc05f902f1f5e) (ReplayFast.packedGroup 6 0x1f3c6e182a9051a056c1d58f849ac717ac93d47cf8f9e1f4e062878c8f9f35643e98dc305520a7c03380931df6384c0ad8f810f9e3e0c4208d63103601dc3dd86db0591384e15482c91ff61bb43a747d39ab21f4c6e1d1fd02ce3fb23e9c2a9053e019c0498efb0fa61e1c41e8e1302b61d341648dc31f0d384e14f809300ce1e1c41e82a90e9a0b247fe8dc38db61afa3e9d2a102b61d343e94d5d8c661c6a6acc16502ce3bba6a8c5ed0e351f4e7c0846f1f0d1f4604b81ba8f9f3e042368f828227010414f8209021e000482a87cf1b86044c709878d01f235f414192b0822737440e08d970226055482647cfa0ae00023bec5990b85010608780411be61df40b38fd68f930c2c3d5c37106de1c6a3bed043021e01046f981651e02460c746828324bd125e2bb845a8363114c0d880aa8927014c951902c869f20ec2c6428d85520eac7fd41fd86d60e720f5c47f0799043e08780010552037c163416b90ce20cc29f41139b2e06546e8410f822600040f58493021e4182096c6cb0e9d043e0968251201e46d415491eb1d2600e483983ab20de3ebc0cc810f1eaa0c3c0fe816b0f3e1e748d38fdf23aa1eac3be81c100f607b424c80a2821f04b4128900f20e60aa48f58e93075641bc7d781991d5641a4304805d021e0d3c8d282fb058e08c40628213069905ae1549218825b0aa47d78d59057204b478391fd1eaa071c0888d5d1d2600e403c91f70ed61db417d91d10ef205ac051817302ea0ce43518321051a0d340e88fde82d7064c0cb8ecb1fbd04b67d7810f007601e43b69193025a05ac74941fd821e076c1879009064246f40b98fdf0392040c83881ff0b320542096c03b00f21db48c98faf021e04b407c8097007601e43b591af021e0aa40c98497032a3d547ef81c7028207440fe84f509ee41c4836859b0f5f01c406e434f80720d3a3d0c2052412465c11d449781f2064c7548fdf032a3f34783449383d6000482b8dfc87630b6417941eb8226019c000809304120a7c82482a903d6357473780391f863ee47858f9707563f04849807b0ed61f24134832120120b243768f291f8a070c6a843ab820e48120f5c2a903d607041d58f0b1fd90eae0f581c1039202ec154829f04123da477d8ff920120c843a6826905923ff43e986db237d0ea624583d283d70a7c104809300ce35741d4825103d63a8480f90a500721e340648103020e3fb485181971d56426402e8609046200cc1d58807231a4754218807b07aa0e7a1d5c46f08d6429c84e862d050f0fb41e641eb85721e34062810709260eac3e78039032e0ec403d8285050e1dac3b687710f921de43d78269014607ac0f687392255124e15480930f0e201c3e8883d0f2609a41909009069a0b2417d86db234a1afc7c286ed1f0d0ec63c68107018a0aa41d587cf032e0ec47598493021e3e043d083212011124e08887a106420d3494382fb235e22721d8c49709260ec2759d02905e23c7a3e7c10702064a821d5ceb51d650ea66ae912304120a7c1d587cf04d21ce419192850ee21ebc3b6877905723a847f6803907520a1c0cb81ed014644ae2b390faa24735743e782a9053e074495e876b25091f3e104829f075609a419082a920120b1c06292bd069a1dac17d80790f9e00e4730511780da076c06e50f18b7e07fa849c3e91f813aae01c83e5087a01ec8f880a29d53073c0fb47cd83ba052a1d5c29f0126019c3e687cb23aa1edc3c0807901024724233803f00720f541d586171d524acc755508f8d521a2a843d16906a1420e4ee905d8d5243da824c1130002412482b8dc2a0b31b443a7505781fe1e32829c0ff23b1412614f82090f1a031407f80f90206041c6be8dd11c56065c0e09049209b36c470991fd2012365c190810f0f4141260e082a9053e0824049806702221e84190834d05f646948a0924d0f0940b63d4874aa0571774306500983b60aa4187834c9f531a9479cc6c70d113bee0e081c71e71358e14f82090126019c40387870f6e1f449324d57855647ea3bbc4530e951256036924882ef035c0fb411380023ea46ab902f008237cc6b18e8d007203841548efb20aa3f5c0e084950542416481680c9020e414c3bb807b0ed61db43b88285050e097c8e887790f5e05cc0bb80a303da044c2b085b521e51dde1ea83e507be415c824904d06ca18b41e6449580023ea481780411be6358c74690551fae070477d80e10072018c04882832012417408390530eee01ec3b5876d0ee221043bc87af014612540f6477781c200e403183d507ca0f7c82b9049209a0174304836520560e7c3bb90758862028a82ec78d000141567b480008de71bcc3a5502d8542416416786ed20ad40ae048884108de11b482c874d20a93da61548f0b82060b1a77dc193032e3f5c765c10303a207da75bc103098e1324379910a9d37442c2634e238a7605ea6b3c5bf03f9358e0008d5d81f21e326a8c46f108135160ef834c912f1ab43a5404180020104746902f0506493c804478d85520b1a020c04100011d6e15481df24711d4635690f6817f077c05f45d78b721282020c06b112d0006000804120f5161e3f987bc89b704540a943b383b601b42eb43b183da028c3bc87aa808300040209060875f0dac1d043a98072065c8e641f1862a1c6a05fc2b7225501fe245850707a1011e2ee868a8083)))) (q (q (ReplayFast.packedGroup 6 0x4cc64be897b0e9e1b5436780dd266215842b19337997e2b5499ac4b926673f0c98e533199fe1c1c38092c0a65f1c04381840f0d2a4cb643f885d0cd94cae42e8834a65301bc123802b01b94c9e44288450be145662b1873705a605b48ac53258d921d3a98cc69f26314a9e20292a708114c8e026917ca6430e0c98fc5d10be14c762bc85c6a63713742a891130a214c661c085f0a62f07449194445888a44d4431828b10de1b928ddc34123754c563a481b9036e014c05644638842118a983c5db260d4c4e40c884aa3771a8c050844590fe205c22248818ace46ec44053118d6a1754336438f871e0e5c01a530f8d420cf411382bd05294c3602b80b0a61721343e38256a613211c4385065846e4112752d0651d4a09f483f53078c921832982c7250baa43ba981c2270bf14ba634a92e8a603126c36f4f758b9e43ba731c6d90e9d39767ba8e63086639727bac435086e3dd2977c57725dd4bfe25885caa5ef027404d8047012e00b400d86a925ed4bf616989729e731a9479c52fb8d561d2a4b7c6a312dd4be62f186cf0d194bbe35692eea5ef118c23084b107414bd6390872aa5e715c476a52f19dc2065c71f52ef813a025c25b8460a5db1c848f24ee5844e4b5276ac09d013216542aa4e7781363b5473b819703323b9273bced5012e026c72181951ced25be04e809b0d2e1a844b75165881e14fa393c72722c94bae014801b0265266e46c852913354ba62e88263081e19c2973c74903714b96065802902954b8e328872c8c4f189c38d52e189224b7e43f87650dbd21ce439887e9f1b21fc42485f09dab025c04d80991cd23e340cd8ed4a5bb217433752db910a1caa4b9c73906724b02371c87f0eca1b8a4b7c973008e25ba96cc09d01324b1279cc09d01363ce296bc6970d3a269a96ac5d10be54b4e39c92c0a5a31fac3f048e18a4e2382967c5990b894b362668460a597027404c84dd0aad39c60cd81951ce14b263b2887ea58f211443187090be54b1626e85a10ab14b0e1568217048d4b0634b82631126473c193421d843a087c38d52bf8e36087c19a52b981260a643c352b3841e091a90fc47106c20ef490f8416a5630da41d1864907390a1e1b28286a55311d41b0861d07794a9630e83baa54704448db52a1885210bc2b99184a53f02542398840a527057c0a2528f8b6216327f8c5b10b723fc2945c1d706660622943c10303a20372942c10303a60372941c48d07a14a06152927f842209ba93dc031026549e634c9194a4e717e4872d0e50e5549be19e8352877f0efc01a525380da494a935c4dd203d49962e885f6a4c301741d7525fa466037404c8334a4b710d42198e48a4a30cf416090faa4831b84767c76511151ebe92082db24a249040e881ff03ee15e419a80990302498c3d74e7f9cfe0ed2761d2b502ca057c76186691d9d49660af8e38a4af1a3435484268f5f0d142cc874f0b86143c24187aea4a307440ff81f70af2026c2cc874f0b860ecc928925380e2143a928c1d103fe48cc2cc850f249b12343a74305820a03dc72742fd85fa1c1c182524985f60b6c920c1d1069a483c06381fe82e7071c0888172a0eb0aa41a64d6787d201ea01cc0e10072359c2df84c7032641d2919c09b055e0372913d147221a48663548686a40f15d40dd520582460cc42d087e6a40304340888e3aa3e7115484e51eb8b32142a8ebc1230fcd46de03291b6a3a3071c0b992030281473602e8034a37f179438d51bd81b60324123801f011146d60ea811d02a546c624583d0a227121488951a583ae0ccc157834ca32f0ccc88a42d181f202b2164c2d1018e0b228cac5cf0be5464e4278842a30b13742a9512f822e0622891c6a50e95444e1b683cca14f211c42d43a58d561bfa1cdc39b00420e92852c87f0eca1b9284ec0fb0159424e38b8612a0e706148bc50718ca61832837c2db05ed41b60c281baa0d312f42e5505790fe217433850558e2a183c306805d06d20e72826c5dd0d0941262b984210aa140b62ba901ea0531e9c44c501f830a154a807c5e10069110624e869b08813ff62f085df00693fee359874e9ff315c43a54ff78aee4a327efc1e10b893c1e2af8f069faf1b3436580dd1f86130c2e34fcd8d9a03727e2d1e906a53f0e0fa81f301b93f0616083549f731a9c3a54faf856e1b627cbc4830b853e1e3a584490b853e1624885c28f4b473c3d24f838ab61d2a7aac48109860372794c5d10ce13c4624486d89e0f13542a24f0180ce202c8e3918f100e003411e4efb812e03dc06e48798ae6155a42ac62310aa21e2777c0570155359e0828d669d970edc916807c8927122c0e685010926152c0fa85ac9d6b074c08292369d67019427e88a12286051a755c5e30d093aa62bc81bc9cff48b403d4e1387c20f9c8404dfd85520eaa6e1c11d24c5167e2cf8d5989ba154226bc1d5023a0622249c54b0f650a3607f827f80a2444a0f7c1d50295044e30483a2821f13742b885910aa1011e3538046808306240c681250aa10006000810f00824184089827f20ae057c6fe4113a0ae135c6fe4041821e010406f811301d203b407081ef1fee39fc24981651ddd07be0f7828d23063a823e7c1cf03fd0a360f781651e2107be0f7918302be47f473041efa56a07bc95f4041821e044c82a804102ce3e5a020d0550226010408780011ab2) (q (ReplayFast.packedGroup 6 0x174434985f2a31b176c30740438086463299fc7150a1937de99f8df6a6bf008c00c90f702654d76048918ca6af1d54266525d8b9e17c278ec0711e393e5671e81c31c7139f6013801924b939b67368f95033239f2736c19b032a39b29a3c07100da3cdc0ab8eeca68b15cc6b7533d84a222b299dc4210d0914ce45885310a66235a981c02700321ab4355839ea547071c9514d6f81a2008c87b818a9adb35b46c38d69032e36126b6cd6d1ade06646db4d6d833606546b64ecb802a001c76552098d424c0a09bc139026e46826dac027003218141d04239a4121dac11c8840916322c49a288ac91634d5c99d82531b6a0fa49ad849100e201ac99e934702be22f49ac88b0a6b70c74997534781a2030c0ff80d300da3cc4167915b26954cf62dc816711914cee9ab8db509220344061807100da01ac398831d03fe4cf46d78da307ba16e499d934726b3193c203533da6ae36d406880c300d607fc9ac88c90b72372c18e88b12696193c99e535981a2030c0ff93571b6a1244069807100d61cc40ac815d1b0e0bc46e2934b049e101c32b82cf1b914d5e6da849101a2030c038806f00da01ac0ff934b080e195c9ab93591b4e05746e3535980de01b40af81671e594d5e06180d3059e03440ff806f1172232446a85b905863f3a9aac2c306b14d3627b8f3ca69301c4037806b1be2401e8038255206d3756038806f00d60f741f48df09b6b034406181ff0e5a1cc40698db5117222b46ea934d22b6195432782cf11aa233446782c30d321b94437884524f20944464806f1f9e354c2db833d10c5375645688b911921cb4069806f00d637542928df5117a0eac8ad8deb058623526eac31d269136d606880c303fe1cc4037806d268a36d40af816502ce3af479682f104a23caa6dac0d300de01b40358dd502ba058c6d38db31b060bc46d2824f1b6a0eac6d44dd581a601bc036806b1b8e374c6d181591b0e0bc46e2824f1baa0eac6e453539b1205646d2535184a6059477c534f9b5205646c74dd780de01b40358dd71b4e05947604dd780de01ac0af81591b152516037806d00d6375c0af8f3c8a3b4d3c28e89770a66251228ec51d0a42253a9a7c8c9117a146c4605349a692193c9a5d34b269b232429288bca69714b4294894ea69322c49a28529268f241c11b8990a68b14a44785337920e264411b88f0916322b499b88b0a68705746d5479584821e540a3534181aa030c26686ad098d4cfe1278e0ca67b01ac6ea533b929e22f40f4891ea67301c403786c90c814cde11b88ce934326846ea53358aea1d2a998c06f00d637b481982552005404e12982512025424e84982f2a65f01bc03682d906354b06038806f256f176c31f4fdf80e201ac708825320f13f6688e801f04893b563b8880907be0ed4004807a9a6f0a6c8c547538ea608f2688d16906a533fe38a8719044133ee1ae83d907692006102838b854608f2070c0e108e614f41af8437082220448ea880100fa089c1c54cbf8942309695b881e979744e41e64b7d891a0f32577c5e30d19269631892b293433fa41298fd8933f0d9c21349898a961f9a4c3d177048925f629e817a9273071c0888146921b137c3f7c3750e351c162a6910c887715cc20c859e833f1c74390897d2416166415b819f0e0a1fbc48d8b7d069610ec2958bf48fdf25f4390871d2416067c2cc870506860adc4868347087614ac5ce47058d66156c2bb85790ae21c141a18bcb151e2e2c5d38bb9067e4cba382c6b318422ff460890d50d9e4cbc612419f8642067c382857921a91c164be819f066e24e490582b70b3217140e8843b0a5630e221dc5c324a6436a0cfc32112fa482c15b85990e3a1c844c48cfb17960d2c4d289a1133e34dc368819f197e2baa0cfc97d24160adc38e89a513421c8467d8bcb0696267c69b86d101ba262468889870b321c1c382870102da0ca43f787f10f4e20dc3a385450d1e102c0cf8ed51fbe337a0cfc71d133e26842bb8cdf0876067c0f0852b0b92436c65949a592fa1c8438e920b19f62f2c1a58989130e0c8415b85990e0e1c1438086d50d9e34544d289a719fe2bbc0b683290fde1fc43d388370e8e1514960857719c610ec0cf81e10a56172486d8cb6a583102c347920b056e26944d380dd0b323b546718fdf8972171c77d91269dab10ec7ef819e99ff482c15b86d50d9e26944d38599197f15e47e18cbf0b8d33ee3838701130e4b02675c1050b8932fe06e8fc301f630160dc8ea9022e1f9a4c4c32112fa482c2cc8571259613744c4918497972f2c3678bce930f0c844be920b0b321c74390855b130e25f476a84dd0b3246149058989821e12244c44bb1891219f41ba84289313482c15b8599259e142c9298fc309ad261e2af82b7177234444c3898906961b542b6856b01ba2b7499a8cc892fb1c7438f8721176225ec4be8cfb266233ac2ca874f06920d2c1a186b30daa1b3c6288c0501ba33fc19b8cbf0ada15ac99b4cbf8ae21c7c99c8695197e12e42e153398e0e1c04381874711261fc442b83290cda05a42058554a6631c7438f8cfb0e422ec438387050e0231441a4834b0686301419b93310afe1d3499c85e326764cf4347874711261fc441783270a7e0974205868ca67b178c38387051d561a1c205825d0a7e457c193533b8ab615849468cbea673301467f855f12e5) (ReplayFast.packedGroup 6 0x41421bdc071210239f4845423581a6030c16340a98116010c06180710032064c0cd823501523ab211ac3e90a3d028e2b984608117022c0e1806d00e207147be81c11e4e147c02181610252028c88485bb1b2a35ec0de88a8814701b403883d501aa030c2639341099a3dfc9a287548117147c021816100760f5406a80d1018601c40118d97098e1334218808b08a61bcc2bd8573089a062c73688a30eee0dec11a877b01463ac437a8e9904a6236a11ac16101d200ec038806d00c2475403c926d046a3dfc37a8f5a846b1e4c086889d046a1d5a3bbc0d301a201c40368ea71ee23eec93a80a28de710c403887550de6058401d8eb12116028c8f8926c88a7035406183d526821ddc263408b81aa030c1ea84cd098e147c038804300de022c74584530eaa4142045c06d00e201bc7a6810d01aa030c263843102c203a401d80a301161dea6d7cdb500e24d246ccc251202d365e28f80431b2e1eb46cc91d502c203a401d807100de01b46d78f4d021a022a6d7c16124da389c06980c300e212dc2288f189b33147c021816102523aa46ca88a89b2f16bc28f804302c203a40f68d9580e2010c28f8d95033605841ea8d97089e0f9c7534d9780da01c472f91091d5e494c8134d958326030c00c80a88a3f010c28a851e8147066c07180a28a3f01ac03883d501a2030c01380190a4a13b470b839d1b2a147c9128d968a3f01ac038806d1b5e056406880230a3e23044648dc10a1e16440c54d9587aa009c00c807100d613b470b839d0af6365a28fc06b00e201b46d781591b9e0654454451b8a36147c6c9c8b113311bc637891109af71154713408582b6021403c434f869e20223aec609046112963ae84a48a3b098c86740438a3a0f540138019008615dc2bc839d00460064099807100d635ec6ca83e71e2535ee1f083d91b25010e78d80428a3b010c6bd857f24a60f542e1851c9af735ec1f08d7b07aa01c40378d9907ce3bfc8234d99808636646bd8f091e360f5406a80c300e201b40308e1d1d923d6c1f380eb04a60a6c7b88f7f089e1d54178910b09923d1479b8447007a059c0e28f7900f24a7c3b54e1d9b3235ec1ea80711c3a3bfc7094e1d9af6094c021857f24a638727b3c0eb04a60a6c42091b70ed6001403c4f099af6366403880430afe494c037806d07c23d9c8208fdf1c3b13d44764d7b9b320f546bd8eff1e1135ee3aa83d501aa034c061807100d6006401284c920ce38143a586a908aa09c470e8d7aa0cf030c1ea80d5099201ac1ec8eff1c0601ac0698019004a1d2c354845504e235e470ed2691c39409e27a88c09b3336640214f1d87ce42ba6ccc57f1b32171478dc3d50afe494c28e4d9981a6034406181ff0b861bcc16640439b320f840214d9b8412462a021c0431b3201c40368d9b1ade0fa484f8f7b05e2057c99e90269c6f0a7c8e44d9b9b320f9c29b8d9b0b760f540388e37215e3bfe3a5844f81aa030c227930309911e8612887a09c6f366429b8d9b0b761d546cc83e70a6e366c2dd83d501a6030c0388e371dfe3c661658e129dff01c406180d50992034c012874b0d5211541388ea704fa419a71bc0c307aa035426485371b32366c2dd844f0e95384647e82c111cd36d615c82532691366e1ea80d5018601c41f383e9215a430c85f8e371b69366602183d500e201ac6cd8e111c4a0f8c6cc8e169c2301ac1ea83dd07b2386c6ccc027003236626eac027003215dc1ce4d9b8a6e3754038806d00d616fc6cd8e111b56372c2cc93669b3714dc6ea8d9b01860f5406a84c91dfe0f5406180d509924c0c8844eff9dfe3c26038806b1c5338a41ec8e1e9dff16ec3aa4e3187b23812713c0192139366e29b80431baa389c17884b70b7e16ec6cd910900d601c406980c3004a1aa422a82cb04e235ec70e8e049b370f5406980c300de01b403583d91bde36b46e68ddf1c3e08140e1874b1b361abc22a8e190cba0b2c6bc809508e2185c70180e31a6f093c69b4e27889e14dc8848dd49c3b09f41458dd892f725ec16089269bab0f54038806b1c4e0f741ec8e311c3a375471bc027003211341ce4dd580d601c471383d91c3a38dc1ee8e3107aa03540618db58eaa1d2c22784c89b3f034c06182ce9aff38ac21b8d7e9b37035406186ef089213226ccc3a1073a1abc9af4d97804e00641d09267073914de29988b10a6d35be038806f1baa413a3afc3e9204d08361f490c08087010c038806b1b2a08341f48f18841b01ac03880431b2a3c6c0368ec907aa3c746b7815f07ce3c4c10685151181083603580711b2a01b4764815f0b7e3bb42dd8027003216441ce875f08a23b6c0da820d1c9535be29980431e3a01ac0388d9500de3bfc1ea80d50186133437a8d6f1e11010e1f080429adf094c478475f81aa0344061802303163aa43aa9276841b065c454404380d6366c3af8d6f11621cb41ee83d9041a36640218d929adf14cc0358d9b0ebe01ac1ee83d91b3236746c9820d008614de46485371331010e03583d500c2009c00c859126ca440473e8db5073a361c6cb8d89086211446b7809508e235a40218d848ebf01ac6cd83d50a3a01ac0368d8326ca4d9c6c3420d80d601bc6c580d301860a8c14d8d9f23f6363a105c20d04161d7a9b3c15d09ee23029b2c5bf07ba36629b1c809238e4504403800b028114ce2d78532a6c3))) (q (ReplayFast.packedGroup 6 0x36ba3f7c3730fdd4e1628b852719dd4dde06d80c926ed336635086a319b14dde1639376a707184c307865307392b262b585650ada2b229c0c05501554dfe0f391eca6fb1a543498cdca6f703ec05553798bb61914307537788fa122437d537589ca061c2a9537388fa10a29b8c3850a354dbe34f851aa6db33942938cd0a6d7192c31d50578d2a415a170c2e1237d4da61b6848508514d9e01c894ea6cb1cd42e8869326bf44cc2f953578e6a1744349932ca50f031c0649286a68f079c0f18a5ea1134224555534583ce270a9a0c6990a35259e01c8966923f00e448f495d8072257299ed15f06594c9e06c814aa64304040445311896a0372981c4df00693ca63498f28a5ef215c43652a589de4a76414884aa52312241589286a51f05b4783528784ee00cc21752778a4e14ac65152758a4e14ac652526d87264c1a935c1d5023a062a934c34304892436486842ea4cb0de427741a1a052068292bc5cf0d323e32912c85910de1b7a82bc5d520ad47fe08382ce9fe314a47f851fba2521c6a8f8c03505d24746270871aa3931ff41a851bba53a0d528b9c5d51c5d43a6433885b0ce143761088612a193190c31e864f0795430e25885c2a17f0e4c30950bd8a4a144c64650578e6a415a85ad0a70be542b63488d34a13f14942938caea113079450c5081842e0ab413b506787e2190c32d5051818e031413b802f031141360f38c72a0831494293851319213fc6292851314493fbe39a86930ba2415a791cd3d0d3234ca779cf230b6216e47f884ed1de53c8e79190b50b663fba791c4ed1e4616cc7784cbf81da32fa602c5791809409e2b791ba81c300f4070411380ba044a76ac0ed1da9407e236928e9d67072c759501988de43723b0c0ed0ec136be3498dae8ef70cec3bd47cf82061f3a78ec3e11e3925f60e4897ca00f1a4c99044638ae6118a7efc47925493eee15492869eff04448e84f7d8d5a4a423ddc0f10f753dee23a90c8914301a4450489f82c2227a77fc5751dfd0c2610c830891470174451476d88d21db2106c1d904193de615591fe9ee315dc97b4f4d8d2649927a2c69126213cde2ba926a83df04740f74f2781fe226a78dc6a72099236e0ec88da8f53014c3d44f19855a43a2784cecb1e1202b2789c42b085200cc1b9901f04e93c2600f802104e2036c21447538c3a1d4a77fc1850aa93b763a481850aa61c6419a4ecb818e0324138803308513b267648de304a64062764c24f04a2381a75bc20f04893abe11386a123293ab6153824a84b3089c3508259232a21143e04ea780620e82184c30904913a6e10782489d331eac0f54e8b8d3217c273ec5dd0d4e183a72fd2570d0d389e38c831a9c3b466403d43b986ba0ee26eac48905621a0436c47539d961d4a6e0c4dd0b4214226dac5a123092b1e2af8ac69b5f0e149324d999b3236bc34d869919b136be6cc8d310d3e338a6ccc6910d2a1a4c66d4ac78ada15ac5634d97936a14ac4e348c391b2145c4614d9594da0e145204d7b8bb618ea6b7c0ff059d34de1c28383163d26261c28ce092f74c2437048db824a2622454c04d2231228e304889d842208c23d8c1d9225d1dee2b191728ef3179c01a477786ca408a3b6c35f086610423afc62d16f9133e10b84ce8ebb401c1298d988deb04748ed46f38d5217a420f86848de3144c28b8c6481cf0f8c21e80e708d6146467d91c7103e14a42504537812204440e391a08a6702348be80c900420f2a28fc69f0be1146e38e85cf264e1caa227c5270a2e25da1c5c69f21cd018646485271162235a021c61d071500e601c804307c201b403583d507ba0f646d98dad089e018429b44618af606f2226c2551e790dee35790e08457081469b420d8a9a062a0fcc2fb234906c63f986c08153139c38d408b80e201b446080858b32143a021c0430072056427b806d00e2230428785250b322322030cdd50e9500ee0e584fd028100e6042851f07aa01c40138019015207e401c83e921121134845403987aa07e404280430a3e00ec0388027003211840ab803900c206c46b7825324da1db43d88e7d0ebe08141d085ef0455018603883d501aa030c045820d06f63a6a01cc46102ae03ac1ea80d501a2030c038806f00c214cc1068eb10de2414485e829b24da1dac3b687790072146c86146f1804e0064223839c8a670f5403885331cfa1d7c14583e91d5914ce0138019089b0e7422780d50186113488593568a37072c94f446180e20f540368019004a0fa47bd8f7f0362397c145875d1e8906c606a80c3003206c476e4235a0de0d320fcc51f00e23c74042851f00e207e411a445385820cf41ac41f9815201c470984530b7e494c0fc86ef0a2a25ea229c3d5268207e61ea80d501a2030c3a5910b098e15ec0fc40a98152034c378837b87aa01c4106844f1e3902a603883d501aa02a41bd8eb704190dee06983ab07aa01c40138019073a08d61f483e7215502a63a580d1018615ec912408b841a114478e408580e2021404582351fc5022e021851f010a01c4094806f1faa094c9a388ac810b147c038806d011602a411a808503860fa47bd40858a3e010c0b080e9007601c4037806d06f6413c7bd9089021a49b4129876b010a46bc2d7851b11210dee28f804302c203a401d83d500e201bc1f2853303da1eb48ea80791b5e0dec93690471cfa) (q (ReplayFast.packedGroup 6 0x511a477c7350d2e4e82387cf4f0e1d23463b287fa918b157c26a82f70c2604a4932470fa73e231468394130e1e3184a258b5e8e1f311416d90dd25f606ac17b88c51a0e060482a93fd273e23444c193f321f21c3c6858517288633a2468c2db25f643740d582f7030205a4971941305b641549fe88d119aa25b49f990f90a2e510c65e48d1a83220dc44c833d28663192462c8c5188a23444c2870f11dd23464628c45273e1cdc46891f50d464db28fad39f188a231439b88d123ea149c63851f58e6e4e7c2938971867a4edc5b848d18e1e23e4468897112661a8c9cc48c58d2e1cd4622939f2812231462288ef91de194c29289298a4e3272477c5250a4e32744c591f4918b1c3c46288ef273224a2a04c73505b6311497d90dd03560bdc1118169273e5024971944f0a4e3122a27c33d10c6224c3e0882f283a15fc99283430a4e2cfc6708ba9057a431a387c65105b643740c093fd23ea1c3aa04c2db188a43740b4939f0e6a506441b88990a4a4b8c19e94090ca647d4293893aa813149c61d50dd8d5643743299408a89b1acc637c57f0e9d31169cf8c4518de42346718d07285a513ca19c52f142d50be26f90f8a11b14bc5324c6f8a4e31166228d07273e4234637942f0e5931be6838ce3273e31bc5a78d0918aa0afca27508d9a0e338c9cf8d2b24a23192637cd07273e4fe4671944d18de30fca19944e98df103c671944d059250b4a278c6f07aa126c262908c98df4f5c6184c45988a31bca1cc52914b131be39a8c4519c64e7c599939f19c6514424e852928822852622d39f28721cdc6718b6f0e6e338c637849d16772cec6229399147d31be39b8ce30a52510450e4b6f98de29dc9cc8b6ea8af14a45215455820a07fc06c84caa87314a4a2a939f2872290c510849d0e6e338ca20c2c1288150e69cf93f927ae0b2467184c528a6515ca1c8a10a8af1494a2b82c1141d42462079090a8af103c24e908ca8ab4e7c39b8ce328aa31cca258b72a8ab4f5c29485251461514e323872c92c300e44b04ecf9d9e1b92371c2c1067a1b8a599cb33146e4e6461e545196ae296c9cc8c58a89f0cf487d544d98c62d84a25c33d276d4e6619e81e9272f4e5c3a351f585b64ff482a93f30d564e6483891f50c1d5126243842aa3eb06048fa5447857e1b92a22c2bf0dc1510e26f871aa8830cf4852543f858221caa17c65118c20cf4a175439867a50e2a1ec82f0a8150ee28a852d148d4156098822f05ed1c3e97d86ab0356415417b871b0bbe43e22a1c40f21be150c387857f271950e639a886310de50e424e90d0a8730b0486886e1093e1ad463e543785821b82a1ac3970c2121b6427886ca8670afc59a542fa82633446938b5f057e50baa18c56b19a150be32a90a50936328aa16c2c1057e2c52a15c4870851437619a82af21b9508e2ed9422a0e31aac83853998ca61aaca04939905ce0ba41c754298d9612bc37b5427856a0912a12c5db0c21508e1e3863aa6f31aac9bc54218d561852a0fc1e906b1507626a887aa83706dc0dd80f70159506626a90dea1bb43741389417803e00cc1ce4d078e6e1cd46835409a812453430754158bb61c6aa09c6970d4633429f9c5e10bbe4fca9ffc5a11e6d252601c8948994f329c9ff54118a4e14ac2978a28a81f451c2844ca78a5214b4653540d857e0a42a05cbc50a4a2e7aa04c7170bc24f0aa03c5650abe342aa02c2bd06a1500e2958b94a80315942af8c54a7ff299c2928a32a7f70b0485252cd812e027406080cf259922f601c88bca08341049fd85170a56321a9fec09900564f0a9fdcca70a2a33d29fcc42b10bf121c42f53f78baa1ad433753f5a7c607440db53f3a7d600d49f8c18127854fbe06485aca7db160468153eb85ce0ba401a47d181321f429f4c5e104414f9e50f8a1d1e8a286a9f2c1ff03714c9e8a3842b264e14429f1c1b7037603dc0ff53e18e6e1cd468b53df8e6e1cd45db53dd81b616b29edc893105e437a9ecc36708514f5e32a872c99c71a5c67153d5893a126464d53cf8d2e4f3a9e9c6970d463392399c6470e654e6630693990c2949b624683ca8fb31abc936435585821f643fc8295013e06f40f08354a7a31acc37053cf8d3a34f2671c69d0d46338a698c69d0d4234c29e6c14b0a214f2e15e8b5ea7934f242b0855d19a94f26685856719954f1e2f3871aa78b4f14685856315cd4f162ae856915bd4f0e19a82af04e14f06553855d15514efe1139364a77b31942b48ab2a7770af45ad53b9a7722b442b38ae6a77315bc2b48cd4a76f0af487d50dda1ba09c23b1c7630e554ed634990e5263d4ece3508862a76313542698cec95b315b456c53af907a202a9bbd377085543762f090dca75b157c2b28d0695b3157c2b28ad8a757211c3fc53a980ba0e829d3c16904ba0cd29d2c22721cd4e8e2938c92a7430cf444c539f8abe15ac2b28cc2a72315dc9c8539d897a1bf276ec7491dba3c4c42fc4890e9d0a3e1c2856b10b6217c42388191b5e0a3c22151518dfa19042f39150a737173c38e90e6a01f18543078399201d47e68fc86fea7331c5c8a653978ffa47ba2a7c54f0e354e5625b85c6a727192c3975391896e170a9c7c4b30c9a1bda996c6b326594c4e22193130bed4e363a786b30cd94e2e38e872aa71301540585387870a1a5444c887d1fde206442384430506) (ReplayFast.packedGroup 6 0x47244264cc3805e4fc265eccc30702324a627c33d21f6494415e8b60988b029c2304b3b89161d3a267c1851e8e133a430c4dd030a39ba42dc84724f1133e96e8b3b0ad60d0c174818503660b6c1a283352786133c0128033043e3114430885b1471311642d8ba090c3061416d914d066a4f0c10f8033004a133c1a2834305d206cc42d8c45166a32f42d2874d044e04ec8648f3d046e333a42dc575030a0cd412e83470d2633dc44b925f014a06e40f0810510b63ca47da840b0d6611748648379189e3b2a42dc69310b6218442387fd24de3b9458a4b3ba5ba1cd4349887d104a15d43a5818503661c3c16d834527fa0cd49e193f51a2a0d1c12e8025025213447f784ef08163c241bc8eff22b61ac42548b3aa5bb06cc96e9311867a285a96ec1b3067a146462652bf8e86089c96a930905110ba68da814f005e0ba49e1529d88161172915c40f270d451618e9392a1bb016492350b585861b82144c5d10dc209ec14490b51f69434619e941e9f83218c3fb8fc09a631a5c6984fb58ba219ba7a3c4dd1cdf0b6c68ad2bf278533a639a9133263d331e3ee884c91df48ac37248d1867a0b04868838d91a20d421aad3090dc906ce1c688ef06aa06cc87b86ad0d1e15946638ce90a4a28c4686d399165933a639b87351a29331e1aa8ce90e6a331a674c1b321ee1a3c477856524a12dbe11b825891df0d54737482b81fa06f2371c87f0ba24b721c6cf4706ab1b8c0d990f70d5a1a3c2bd83430e1e0b6c1a293fd21ba20ac0b4818102fa052c164856519d21cb4327887b1f6a092c36c874f066615fc45884a901ba23bc0528379071a0e541f683fb021200d48a281a319fe088c5b783550e6e507441b93a086ab343468a85f9067a211c1aa4b6f8a522872415d0dd05b606cc2bd93c3066a45349fa8347004a00bc019821d227604a48fe84d109ce159443d923316de02941bc81b903c213bc41587fd0a5249bc50e50dda7fe33a27d1c5d50e4a1ad4311c2370c4523be0be80990af612a4477925e9ecb16b47314cf78b4a10642aa46e38aca1b8a627c3530fee211498f4b3b8af616942a480dd11df029422e487b8b520f0c28746e3868a0b6c9fe8735036643dc34783430e1e2cec0c2818102fa052c371887b11dd2cce24385ac91df43dc356868f0a26313c9288cf690f705a439a872d166613547d184a91f6a3d941f6850f0afe21ec41b88ee9f6b451c48685a90a1d3e8e46688f5273224ba7b2c57b1f6a11743a780a50b5222c406e46e386862cec0be8181029606140b4834505b64ff40d990f70d5a1a3c7b28fa30e9e1b8c86e4f7f89121fbc21744a989524c42371c6b302d21cd47bf85810a5216c452786e314254a567839265a65619b27dac57b08ba02947da807125293dfe26a87351efd47d601984e69f4706cc87b868f0d5a0b6c9fe8345167605a40c2817d068606040a58f650e6a15fc7d190dd8a2614a45224fb58af611743bf84009f4713547bfc87b106e22642948513067a284a7b2c72d0c9e3dfc39a857b0afe16a4458890d01ba029425a845d06f24c7c4218849105e21fca0e8529067a285259dc34505b64ff40d990f70d5a1a3c2bd870f27860cd49fa8347004a08740948f6527fe2cec289852914912cee2bd8b3b0e9e15548ba8dd4967713442bd85a50a92037405284b508ba0de459d4f6585b64f0c19a821d09a2453489d81b30af64fd48fe8129006600941a3834521ee1ab4387854318ae1cb43278f651eff1d3c28783c30db13d962d48b6f06f213bc41488ef8a5223ba62bc2db21ee1a3c2bd854327860cd49fa8347004a00cc0948b3b06f22dbc06484a9078647642004b6f8af610bc91980a5096a117259dcb3b09dd06ce0d98c5716de331c3878b510e6a2ccc7a3d3ff1fe12dbe5b781b3198d3c4e0c293f496df06cc78985650e6a1c3c5a88b6f070a4c7c424833d10fd2dbe2b287350a4a2dba789c1b31cdf149466cc529141d331e2928529145d1116207873711263fbc9d3844498af06cc3878b510aba1cdc2928529139e512c5074b6f94464e6458f4b518d2e33620d9c70f22b606ca59dc82710924c7a599c565166523be4778a188a874f0c19a802f0a8520d63d583d28a8700cc273821c888b20bc42b854283671ac43a585750ab636640d9883528721cdc5b7849d0e6e11124c3d29d0bf120d66638737167506ce16d86b10e9606cc0d582f7044615d42ad8835130d2cce5998a54930f14a452a898714292cce5a8939918ad20d639684d50e6a0b6c358874b036606ac17b822302d2156c6cc864f1666437c2078833106a211c42e8daf0a524f9c9288a6c966714a451d8a11130f0cf49b241b38d621d2c2ba855b05b60d0c0c983212786453419a8347005e00cc10e82f7029644a40d984f127f236644c3873716662dbc59d849d088b14a4535844514392cce1648b330a5228ec50889d1067a4efa599c40f0a522ccc7bf8fb51f460a2c7374b339e8e39841458f5c930f36644c387352871261ea288b33093a14a452a8a15088b0e1419e8444930b0ad44c3470f85b61c3c0c2914d227626142ba83431b6a3c249eb831e9e1350ec643851914513b2e1648c63170a285c6268c5f285a04ec35a8f6499d314a42898a4c988b15d42aa8f131e123b2c06c93e4930b149c38781850aea36d47f885290a264f5c5284983893a))))) (q (q (q (ReplayFast.packedGroup 6 0x14ac2938c309c0340cc8098e00a863016c1ce82d906d5046608c811b0e35507e06480d903fd5076323863ea833074c0db54138fce06d2a04c5750aa14ff660b9065160d4f9e08f850ca7b713942a9527d893e4f5463b51dfa3be14b428a8a12a457145c2978a12948b145c2978a44a3bf283c86fc51918593d1e00c802700d601c41d184009923138c214417d868605f2526c5170a5e2932528ca510a5a14646484cf794f61464681454398a61464510417d8ea234c42a1817c998714ac2978a2e8a8706cc2bc82db27fa0d1c7a387290a8633dc6614f478b321df41a292531db9330e62b8cc31dcb14ac28b8c8c99871cd429585170abe323c9288c2c98af14ac28b8c848a870b6c1a381b30af212c42e185cb0b3607d493e854292c30e0c674483389aa157c9894543a7864f9c19a42898512293428a8a2e851314b428c8c8c82fb0b6c9fe81b3068e05f42cc834524a64f6a0bec1b30af21d2c16d8cf718ae34c42a185cb0b8a11542bf81b9037a05a4094817d28124f8426a855f0a8220cc41b8825113213bc1c1833d187505f666181b31a620a240be871b12c248ac4ae873524a1150e16d8cc319ee150c0be81a3004a00648ef4a51946614545284c57836612c416d93fd0af21df42e581e119863b9462b8d010a3229e2772c2db068e0d148ba871b27b6009401385ec98af1cd46988ee505b633dca04873518ad3b9616d8cc319ee0a2486f854298af157c62b851914423b9453d4c579a06314c62b8fc0998733dc66193fd03663d1c2a1540999da146452e47cd8a1a1f3428453f3985a2e0409d8a0ea7e306142ab53e7804a48ca9edc5791dba4f2e2e185cb0b363f0a9ddc365079d4ede2e8866ca74f12f420353a189a62d029c9c3c708094e1e358874a989713542698c4aa4df0e14937536d8b324c92993c599264d4d662ca902c9e6f164479b532b8dce482a4bdc22712f54c9e2bc85c503ea1eba989d43d11254c466638294a5bb4afc0d952d5863e0bca95fc5790e9525262af856b19950a2667b81b319864ff42a18f470e3605f4012802700d601c42f682890abe252294ed19124f149f60d18ecaa4df0e0c64151c9870a47224b0c025004e01ac03885ed05122582915c025004e01ac03885ed0512247a8e4c38318ed3f5e2bc8fd70e9d437e38d81b321ee1a3c3a8817d004a009c03580710bda0a244b09251123d0a262589358834b1ad4144417d82fa33dc9fe81b3068a437c17b91310462008402e81a510be10ba86fcedd0af2068c2e54f4782fa139c013836b06e60d140d2c5791dba11740d280a5263a166c06e4edd897212ac06e4cf783664ff42bc81850b2a4f0c1a38eff0e960d140128edd22a633dc06e4f43a656437a5dac55f17693cf6a2493269a2b1cd42b093da9a131c6c3bcc5e50ef1341e9e380349a0b174434993a498af0cf46294c4f8c9a3cf2387c7d70fed0a0626f91be83670a040d98c4f0e1e14bc52f4c4f8a4e06ce140870f03660e56690852914dd0a061ca8d0505021a849ff8d0728660cf462793ad279643ea627c33d06861a8468a8c4f0ea24e7c9db8b4f18ae2cd2627cd090abe313a68ac33d0d420b0487d855f176a1c843b1497185821d8a1cac2811a0a4ffc0d98c651a521a4ca038d071e8e49443a88d2a85030a04682428f8d924c9437c875b0ded0a062938280850b16a43a7428183661a849ff93e10aca0a3c140833d10c633a49b287f7070a089c937925103d20a145b94281a7fe4f842b28c5b05020e54144c6a10512218c449936510de215c37082791f690e563508525187624ec16d8cc327fa1acc35a8c6d078e2c7411382bf25aa210c4268845105e1f1c43782570dca08cc248849d0c86312438a85e70bca15ec68a803502d2029c1ca929d1e0d0a3e4b88c70850b1d4452142818ba21a8462d8c730ea23124207838518ae0a3c338828105090a26144886f108a216496a82811f6934167a181b31fde34127a1c52703663d0a7a3cd291a1631947a38cd49fdf14bc28b8a469a0b34145334f47867a315a378c6f118a53d0e2948f298a262942772c33d1f813b2e18f82f49a0b14bc28c8cf499e30c7c89d4cef870a0e0c6404cbd870a0e0c63c4861909a1f1c86342e9a4fa210a0d9c2e903661c3c62e8d1d10c234149dd833d0d2e1cd42af90fa90c30ba40d9870f10c233bc28c8a5e888b01dc12d42e9888a06cc630833d0d4232f43a88cd128620e145af8227057a0ba468390fa85d30d0c5e08a6305b61c3c0c2857510c245349fa8d1519e20ba409884e302760e8c7a14cbd888a06cc63083430d42349c65e8d07275a494265ecc611a4e0b045e08a6305b60614430914d19e20ba409d82c916be089c7a04c578e6a48aa267c7851076162a222cc57099e06cc16d939f0d261cd4765915b197a3b9443f84451092401c63c4ee5a6220cf42968c30997b1a4c62a8cbd067a33a2765d39f0ba21a4c7658ee5067a30fc58a840f070a089c1478f29050b0a149894f3d878e190262bc57b112e133c0d98ecb18ae3b962af86930e6a3b949b2822724a22c52772d365044e2d824bdc693058625ec96a4c578366133c2bd88971d964c443a2833d18c62c54a1692bf0d661d3c2bf822709aa2c5434992d51086213441787c70a82096c0b4807718ae30c2765c69318aa342419e82c11cde4b541138b4e9cdf) (ReplayFast.packedGroup 6 0x121c21352db8e32142a960c5e30c794a662128550a4e713842865225a44a19b291bd12d281d38062d08e00a2bf457c2a0523196522cac35a8b2ca143187485050979a66422e34f8ce4839b07340c4503f8d5a0b2281bc0f324613c4e280821c8f07018c3c14ddda2ee09226c9c631050d2666a419114821b072c27a810c932f11dc67d499388d613dc67d4991820201ac0ef9236931f03f42e5496d81360ab406e494f88e20d841da421f84e609bc10f8684925b0474106491783964a620b0c16102b63b12483c5dd0d0d23c636386f891931b1c34348a781d601f2440c77100f51f168a08140889f1a6c4404439859e3772201c5751e250e2e2e7838a8607124420042c5a266147a114d1930c4904de47881370452266401c915b129d0aee16982fe845308a44c88039129e04dc15d8653131e173c38e86a127490aee11489910e3a4b6c09b88590072253c114899101a6030c038806f003224b41638f7d067a0af44b680ad212e40f48458d610d463a7435986c70c32218c21c8992845304dc01c894f044b193499c4137845204dc3968998826f0aec4838039129e08a44cb8d93131e1a643e286b300e201ac390872b11161d9437086df0922100c1bc88c924e604dc11242bb8452245c038806f26b6113c31f4229922e00e44a7864f133214bc46442258572088c1279348826f265c3e286b30d321c84395888b0eca1b7c37082c5110a216401c89170c2e229c235813706ba0edc8e3881f0d9e12844c98433263d04de15d82c50e421cac44187df110a211434c92730be20894114824f0e22174c09b83029b27245c6c9864926cd364e960891692ef176c038806f2839245e6c9899713221f14359871d0e56222c3b2892d05861a7437047c580de01c43e286430c8200e44a7864f089f2664038806d267e113a3e2c997125a0b0c4c887c5266e22c44cc871d0e5622343fe8343122e0cdc1a847c59b2626444cb80c301a60b3c037892d058640fc35a899300e240dc30d806d1e92425c06a80270e52196c330872b09ee3c6c2ee86a7111625dc3e292530b42095c2138223217d425e038806f212e422c30e903ca6c718e4a2350c38aee430a9a8c6a5292d4bfe2bb92fea63f1a4c9db53058aea4fc27dac6931f694a463409290a57b1a4c98f44638d52118a908c571293146ce2ba93da8473019c11c413780ca04da8d6c73526093b5603291b29cff076c9084bcf853e4af25dbc06526c5117e128935088bb117c3a4845c975f18748d68042974b0f9401f807a97131ee43b88079000e08f25bdc15b1daa0f7c8a088910026001473f4afb81224a8a546c56110f9242e02d914f0265242648489f3151a17242cc94b6921327cc4848ba509622e6ca658909174a15dc54692ce9213242ca64890924162bec5cd852d13e524265d789f316f62424a5a4b7ba9762eba57dc4bf097a1664a624909897a53248ba8faf179e1a6c3a785950b3a2edc9ef8561121253344f949099216242486d8afb17120b0c5bd90faa99b482c5cd94cb8a422ebaa64c59b298f120c3a74ecf9d9e1caaa62c2b707661b64a61c3c70a1d530616190faa97f4c9436486450eb61be2a5ec05b073952e60e882b70b863e5e08291dc951b3e5ca5e8a8c9f2f52fc3a782b72972242c4848f971f8552f6a5f81d12972064ca5e81f6a97f1664a5f8bae96f70cdc1a28b7aa97f14644f954bd820a170aa5dcb9b0a4227ca7e2cfc50e553f363658fcca97315dc5d28579151a15c49ef85bd0ab607845c4833f297204b45e7869b23d952e62de92ab13e652e4297852d17a22e6c396864f22b61b62a5cd20b296f14645d754b58a462f42a59d4b31a7a1a6c67254b38d221a5467354b180a245f2a57c05700b606d2a56c68729573c6432153e58132025c9f254a982924cfaa53c2e323a1529607a80ac92d7157c2b5896a82ab05840aa8da8a81715942b58c78a807500ca0554a3839a1f9aa50c1d103694e0e2f09382a8bf08bca2f5495837a06e40979494a93f0b648df549d84c60a42a4dc5170a5630b2a4cc591230910e621c866ca92f1b143435495813200d2a49c09901360cd2a48c5650ad633529c1c6ab27054f9606080cb27c951fe04e947ea91f030406682c6a7b7060c9ed42a5854a09caa46c4dd0e35521e06d9486a9170a94137548983aa0532a09c2df2825521e06482c6a90b084413a548385b60bd2263c4c70df552060eb87e6a8ff0d9c01a547d8a4e14ac5f6547b885a177c1b38612a707007c0199382a8f305040058840821b04340a054778a4e280a1b9c373084d51d618d947383b60532a30c7150c25500ea01853128c150bea3291d1285d51c619e9404a8df0acc123546d89160f32a35cc7104c62f92a34c4fd2545519e2b28972a8cb0b6438d54098aea13940c194092856155aa04c5752812154c21481832271518e0bf8552a8c32e542938b9ea8bf43e4a289002a0270b8c38d5003825e0bd26f6c8570cdd37766f68ddd2026400aa2ec31b28b7048438d5459825e00d2a28c2dd05be00d2171c2e328a1380626e94089bdb37b4700545185ca00d2a27c481098d512601c88e8a88f0ad41234f6780ce3d9aa0cd41927c550f617c82f705b20c7a6f6c255049e37b2915c9cb0a6a2c1a2a1d22b0a85385670a907f04a64112a1dc4e105ca1c6aa19d433287330ec2928c64a867)) (q (ReplayFast.packedGroup 6 0x39a4207816d1231245639b8739122914fe207869524ca14fa9c7c6ad271d547e141827d1df15476067802d0d92482c37b84bd07954bc6131905695df027404d8aeea4531c5c31d4ded94a6098c6f687d49f1f1a749284f8984c61da2770d1cf219d3b6e7738e7903323e3a768d2f11da139ce7398f8903323b8273ac097013206d406580c103fe15e43e84e6d8ad20cec39c81e7237535de0cc8e749aeb39b476d4d719aea48a46b882791aed48a613e82831bb545e606680cb069937e618e872e83db065c0f649a7813602648bc48a1914248a44be491b934e098c48d4d759aea37641458df8a9f3178ca7c500f8d5e403aa8dc6af0c1952ee01884e310f252ec2a855198aca2b9a9e0c55f0ada2a5a62acc55181215a454b4c558ac6157454c4593a78215a42b18c54883310642c98550aa2f026c04e8046aa2b16843a75513870a4af2a88c6990dc1543e533849d1485543618a8a60a3d347a49c55191a32217c2228c4511ddd3e362e78f8caa171a4c67455099f9a482a7e2c7211f89541e2d4812caa0b149c2978a60a11b149c84655038a5e2922a7dc4c10dfd03d607d80f5080d529e31e8643078e198a311c7250c4550162f190958d9e1a1a848c2c329390c568488a5f13ae0c5484a8227142e0cf4a0287f70e96156c963549d8e720cdc87d5269a7ce1f32858c55909ae1442682c263198f4d84663886a9197089c9b047b1823200d21c0c8790f62154218ad0952122297c18a86a914c60e041bc88cb140606cc4de83410ada33a2465c38106f20c543548a632122297c19c92bd1196299450b942d1cdd294e19c949c8703424452f88cb14ca0e0453383150d52298c84a852b1452275c11382bf1a0a4d8438f884d108a291c3e3886f078e096c03983030dc90e0618a86a914c6232c532909114be1cb432789d71452089c15f9361109a21143e3886f04b60fa44658a65212a1b9218ac8cb14ca424452f8a39070a42c49348a29098a0e6ca53849b216e53ec398838114c6294c18a862d0e9d0e064eb8a5f0bc61c6c11382eb070154062d0900aa4d353ec85883c7062a298c2f186cf2a010c56858909114be28e41c28749257a210c42b8a530e9e144493481db00621794a2183150295294e2bf85a105d2294aa80c3c7271b1c6c812c64322ee4092934c6651472424452f86b30daa4c7c214840f14a616842a850b1a122297c51c8385212a1c54a7d84df09ba294c85894a724d2298c2e8840f257a0ba4421857f10ae4e32934c3c70d9e4d6c321868d042e0acc9348f18a163424452f88cb14ca53ec26e8a5309be1c5451c838522ea28a4262839b0936275c8588a630d9e402c28082270c861cc48d48380a1631994207842d216153ee7848fef22ea299aa7cc6cf0c754096159831304890e0651c8a65145213141c0849b204952fe02980b09197424452f88cb026e52fca7c828f0d5a0e1451c54bf93ae52fc2f18a632122297c95e884d0ffa51c450b54bfa97e457453354bfa97e53ec3528a630d92424452f864d0c760f1c523871f1a0a275aa7dc13711960a3c32694bea9f3193432594a6a12b42443508a5ea12353e4848872d14cd424684887d9297d424684a8a6713ae04dc465903d14ca53ec51c869b29f2540450b831f05920cf46b0856b23ca1c7c8488a46aa0353e409b88cb207a53eca7fc2c920fd53f616e82f2a12b4f5ca7d8a39026e232c81e8a651452126c26294f905924252a7dc137119640f453282bf13ad53e63248647294f52fc5335091826e232c81e8a650586299c2ed94a70d4e1abc1648a6314720b64a21948d085a424452954a7826e232c81e8a650bb6463411194a70d661b3c53186910dc221c43e18257046618fc1e394bf8a5628a2a53d18d0bb6183402e863d1af6090c1b294a5a94e00d281ec6c90c8a1aaca5f86f6a0171b3c3a7435586aa17e277fc4211dfd37de367863c9bcf402c6fb8de6a017402c12982512039402e805825520791d6e3ad874e8097012ca5254f780aa4272174c55f09aa17441c2851f081e0ba28b2c4d922c9153e2a78334a6a3178c9a854f58d5e185224bc4b7092d53ce3628eaaa9e3026c1588f969ccf066c0ca8e66a9df33f428c8a749f63024c0488fb08ea711e43a954ed856209da15dc725046e0aeaa75c47f07a11da63b490cea04340847c9d07f049e4112675cceb0b8539ee2b688629cd739ac0cc81951cf539ae735819b1f253b6e76d8e4aa9cf539c72054e99db2065c7754edb9dda065c76d54e79da6065c77154e59c9239047258479040a0d741ec8bae9d1f094c74754cd807a5332a71c03d00f54d0e0b39342a9c3059c0ae8da8a9bf059c0ae8da4a9bb094c5c454dba2ee091aa6cc21d04dd535e243899ea9ab085c3178246a9a7162c085853b0315534610e9114a99f18ac38d54cd84aa01e2a65c36108e20eda6d0c16702ba3682a64c0c501b213229ecc47d27b153161698328a97707640c4416183ba05420aac16102aa363aa5bca43198204ec5d442ad842e0ab412254b59d6e013c063911ca93303fc15382cea9130474a44549781fa07faa0ec48506da0f4aa07cf01076e4fc6007801523152a9655281e903ce26e2552ca1303ca2a922ebc3dd0bad241e3538906a7bf15c42ca8552a7b704540a753b7856a092a9d2c1db02a14d9e23484a2a6b71d3c9a4c5a1266f) (q (ReplayFast.packedGroup 6 0x48cc1ce8e4d0a9a4a1c3f3868322c10e761ce833311b6122c0ef83f924651ee6332827687f30194199809b02ba467c0c9928b20a2469400e80310bc6404a1cec065222651b47268031251605740c9919e80a313c408083f900a2392c23f87b9073a185c88192031ca51ee603587b92282050490080992486075c9198e3f01ba390c15487c584f239121cec801248638fa028c4f107f20a8c30e84790f8a4aa449c83bd1c9a39241ad844700a20e723e2c809101645048c781410023004411e43f987aa0fcc1fc8e4b1c920d7423c8939175e202400887c4aab355641fe8e52aab30404044804f1c7e093c73b8e44a8f3207c40d879328f1555e1fa8631237a0f32aaac01b013a03047268e5301120ff472783f52912392aaa9c06b01fe0372910c29b053e39149108e42aaa31eac87f554fa04655361f88e52a39b0dac8e655499c8e0c4471c548987ba03c40348469012a5524722929f2912207c40381c51ca2549caa5c6dd2a755526aa48e51051a496c72480ff01e211a488e801d0bae207c8e3894f132613c471c81dd02995526146925b01e211a42da84a1103e471caa65489a38e253c27895490386070471c94891c75552694f8069012a11a40788841103603c423485d724b653561fd94b0a53f0a5c14c829b053a390c72094d51ca948d61278205053611ac03480f3091e12247288e4d012a48d471e81c5100e471c1ee954ca46b0254235806907ba48d440591c7231e201c11d81cb03920bec71c8dc31c7546d61ee80691c8a03cc12a803d00fa1dac40191a32a92390414d8205132208ec72a82fb091e12247288e4d253e253c0e581c909e238e48da8e3aaa930f7472280f304aa00f403e877510461dac40195490c2e552aaa6c4f3129d552e72292c32a85552623380f3242a39342448e550dba044e08984a6aa8f11bc72a4219841e086417b481588ee2054728511faa8a390414d80fd00d209fc724835d247e447c0468e3f006e0ff4102824f1c9e11ac07989930a6e202c71d918f04760bec13c91a51c855516aa08e55056a18bc123801f223d55067b48e4501fa447407e827f1c92219423c806b009e38fcaa08e41011a0f541fe8cfb1c9e471c36e80f3103e128c2538f1f0b6239440e9848712da550e13c8e42aa83093c49c861d1016463c400553f9c9e54f61fe808ca46b253c432c4f109ee38e40e792348fff03b403e45858632390407987ff103621948e3847907be129c089861722f509ee1888e4682270f7c23c8889242a0eec13d8e4d0b0a044c7284eb79d6e38faa9cc2ad1d270c3472346bb86c20d7c7258e4907de3a4a166c32f01920abc8a682cd0cca1b4436d86bb1ca9366e0498d9aa7b30bec909ce43206f469471d5019812602547218e4d08fa48ca3b7c76f1ca5208612782531ca638fc6b483190ede393a18cc2a30c3a11e407986dd132235a491f8e3d2a4e0f7440f8821238e20f41db83bb0d7a0d6c1b0827b09e619947268e51090e0c64214499181e60a8c12983df0ea524b622393d8902b11c42358e4d1c9e02744c846718a9a451a2c3c29b00ce462c3c38203041220f472186bd232e4454332832f2785110e37a8e46841b43dc106431983c2070c0e08e391c761184496411388d60c6443287ff238e206c1db903706b600541ae84310226392218cc29d0dba11ac36041139ca60a7436e846b29ae50ac2a686651c76044c0e38e3f1c720c64720861d049e1af42c3823c86330a74235831902f109ee007829d0dba03cc23580690f12484c41187f3094e09ec35f436384aa38fa13dc56706c20d741b18d410d2a110c40a881710ae21fc13d8670900b076c0a5801d07ba0f847278d691d0a394a0bcc1bf2a7a38f493180310216047c08e953902a238ec72284f1039239448a587af1c961d3406380c901fa0c141ee8e55069a35a436e85990b420c840fd819327ea15ec2138e4d129e201440591c70f3a20f440f81790d7e103c80c553d838207bc71d553b8e9a3952a9cc1ef1c7606fc0e081511c7a040c3d7520380423a1249cc61d06ba11e41de41739272480c0b9553787da1d7a98ac6ad2629303e39a8c0e994f5044653501b9f9616e480d49bd937a149c4e3553585e645c4a99c059026554c62948c1caa5f149c62e4f338a0245da6e5cdcb02be3cca75ec15f02ca059c75e4e579cae0a0c13c8e5a9caf395c13e8f40a8c715d4a314c0f8e6e1ce46074f17a4b63c5a78fd52f1e3e10dc727552f887a10cc726552d94f24d9e2948d28984b03b46129366aa57056c0a24989931234baa94c1c309ee0512a93c46b0b720f7425355258b3604b2906c46f2419548e02e83a2aa4310cc9b386692a3b20744078412a6cf10cc9b3520d81da0fa4253920d00f54b0636292c0a5a746dc5db80130769470675682ad26a13c3e0eb83349d1f17048e04d819d3a3a3c6c04f039e063c3c0f481e514f93c3e58a81e315053c0e4eb89cd03ce26b26cecf0f1b3a094c781526582460622903c5190a5a2ada82dc9b50a2a26e254ac33f066e2a52749c051011139de07f808c9a2b1a5468a49358d56176c364951d0c750fae1f5860c92570cdc16992d2924b098c82d49198e721cd448c491b812e026490349118672098c160876891c7025c04c81b511c6246c73b48dd91ba24d44958925122239a6131809d012e026c04c80a11d26) (ReplayFast.packedGroup 6 0x5074278858aa41b39242dc8e5307ea534c6b48e55007e059c36e920ca9a70f542dc81e104321244246807105720fd431682871ad204247248167174a1dd441192052547027405f5205843212447268f1f08d21282793c48d00260aacaa9801b1e4e394a07fc8651c7a01ac009919f1c8a03fcab38e52a33f13d40ae8067012a071423685b90432004c14d919f0f124a8c8db8193107e534c71d51dd89e214ec2c546cb856e219471e806b002603fcaaa82cf0d960372881c3fd020e0232866c2ab23b93a16127876f1c7d2ede074816700f51db635983a71bfa1902170cbb70769054e080808c80a301440108e531d0a01fe0108f271c8a4a7c4328e3d01de0db4726809506ca39241b780310026393c22e8f1f08d216e41f184a1127e207440d880f10821db40e181c10a7638e471d807f0a0e054c170948080a351b40288afba9323902028c48b0796141c71c850109e251b400980511c9e433410c8e530c5a44fc72a82a315f6481471d50cd80a2393c23790cc80a3122c1e5850700a2433672a875f1ca501464328e3d1c72070caac80509fb3219470ec15d1c7906fe5d28e488027004c72781bf03a238f40ed81d703be38e49008e5102ba13d40a08799107e407a10cc0ed01e208624cbce49050e394a009c0131ca500ee23b8fd91c95004e0098d6907fa031404640138026390403381bf1ca607440ed81d703be55a471e8e391c76480472880e9012200ec70e8e4b1fb2265c8a0889109e237f43bb8e451c920a6c129803f2355265e72981df1ca255a40ed8e3903ae48040e88e3d01d200ec70e8e4b1fb238ec04880131c82019c0df89970f093f6623d84731caa3f6472649978026390406b829b132d38760eb8e3b0122077c72881db1c7255a472980131c8206fc06b847709fa3d9c4cb403b87aa0fdc1f88e491c9600fc70e803a9fb30db43af4e2389ea39424cbc3ab1c891da619b8768922f178c340863c8c7709dc21783211c4509fe07780eb043338f44328d688027004c13d954080270864aa28012843338e44328e3d1ca60574aa082fb122e395471c80c501ae0864725827f0c2e091c00f8033219a022210cc0d704320d763188246802738e400981bf01ae35a4ab4863b01d20d7494991410ee2020403c83e1007a394c72589a51c7d245e4cb95388f8b390c3e28e3e8c77074471e435d9ad2004c06b956909ea13dc7288e4b03b2074c71d8e3d1ca603a44d2954523ee00f471f4013818a035c31d80131fb20d74aa4463b86ba38e406280d72ad235a488e801f04f609121aec63b06ba35a4ab480128c77031406b8245003e18ec88e95691ad118ee06b82450066004c31d95571ca518ee06b824b2206392c06b8245003e03140098089055a390c049821b049606fc72a8479054218ec1ea88651c7a0ff472784f701e24b4a1aed55d0c2e394c31786311caa392c13fc0c504fe392417d953f08f20d741eb83b71012075c0ef91412402245c728555d818a035c123801f223954a623c8e54a19b219471e827f2aae0ff47248e4b1c9e54a48a189928027035c00980759d26092a009c01303b638e2009ce530c5e39543188e4b08f235a403a801303be394203acd69018a035c122820f1c7e09541638e448027392c27e8e550c2e06fc17d81450f322034aae83bd00ea003c0098ed505424332a9cc0d72206091a1dcc3b91c91265e10b8e43041e38fc13c8e532a7239121a7c4f3069e265aab4d25902ce073c71e555d89fa0eeaaa2c2fb2a83035c10c8244aa7303146ab54e585f60912a4cc6311ca5447e27b8e38a1db12341e950d38542395414c8e452206434a866d5391c851d5e1568e42840f040c24a41dd90ca38f407883a707aa0fec72494e503ba549c36d86dd293239120eec04906ba03c42358069103e208c8e3899319f60edc71c84f109e6185c72892c303ba390c049820705421d5c3c4810b2aba054a432ce532ad2392caa08e5510ca3de47224865aa823954432847708d6394472783fd0dd643b2432c0fd04fe3924aa28e412a82395494f886519f6447c4058e39231e433417d923f2ad638faab4c3f52ad155b63d583ccaad7081411d824f1c8a3de4729556981fa0232ab3c2b70ebe123401680dc8f2b002c0068794aacb0acc1578e411c860c64ab1c2791c7d558672a80db018e11bc23c847b08ea393c7258e511c9a0f241e395610bc64d4472f8591099955862d09146aabf44fc729555d83865522a95c74d1ca1538e08f945aa1a703fc6b481031c7a041c72780c721a63904a71955d048d46668cc952aa9c703fc6b481071c9e040c71e90d31c82031ca718e4b2abe091aa71c1031c7a03fc6b4815b0386024c03181071c9e037c1ef8b7b09fa538c728876b10820a84a9d555f81be03fc6b481071c9e040c71e90d31c8200cc0ad81c301920f341e983d509e23ccca718e510b721dac41c858caabb11a4235846d1c9a392c7288f332839434e049829f04a2434caadc46d08de4a2ea9d8e50a50f056c901c14b1c71370e0e581c9038a38e471d8dc31c7946d68da8d68a2c33a4c12691038c5e394a3d0d54d1c9d0e762378e4e86270ccc46d807103be122c91980df055e0e7472280ff250235a471f815b062639043d0905185f60d32189c2ad25860c4c5d7c6370e35200672391a91c7d0fe61fa8e52873b0ccc46d848b03be)))) (q (q (ReplayFast.packedGroup 6 0x47c05c810b006200bc3a6871b1ca207240bc8e4d08e614f43c287870f12469c41d918f102625f42c7832109e20e7c13b8e4320a2470a1cfc6650bc6105c87683611c9503ae0148023002603a406e80df04f63904033811d1c760244090811f017200c472980eb1c9644fc1ea83ed07e20fd47248e4f1ad200fc1298e451f7638f40e08bb7099e1dac72888410e9a551a075c0290046004c07480dd01be09ec7208067023a38ec04880b9021600c40758e550c3a208423c8e452aa63eec0838d691c7a393c0e08e470f0a1e1c3b09009234e20f4726832102f614ec3618665085d03ae0758e43023e048401790cb04e103ae018811d023e048407480290046004c06e827b1c82394c31384bb01be019c71d80910172042c38d874d1ca207243c28789234e20ec40980eb1c9a05e633e855281d707246a083610a7a25f420b841102ea0c8c192866b0cce15bc27d858e81d309ec7208067023a38ec048811f0172042c0148d410192119c07481791c8603ac1cf8e4b0d7639541d9848f0912393c7288e4d039214f41ee83610f0a201c3c491a7238e204c4be81752286253c20b841106460c9430c861f09f11aee4108e451c8e0cd4804439f81d609ec72080e902f2390c10484670192019c08e8e3b012202e4085848b090a12347288e4d1caa072429e86690f12495440983211ef61aec6b482531c8e402472240eb84f6390407481791c86047471d812101d6392c2458485091a39442ac8e4d1caa072429e8669073e2d52075c0eb1c9e09ec72080e902f2390c104846700ce047471d80910172042c6a0876d1caa123c2448e511c9a072429e83dd06c21e1440387892316469c8e388130c32187c4be8175129e105c2088323064a13e627c866724451db61048467023a38ec05c80430c3a1ef46cd880d0392450c7288361090e3932075c0e902f2390c23380c904f6390408e8e3b017200a423f83b30902392c72a8e510c3a07246cd40e984f6390408e8e3b024208643dc8e4f1caa11fc240847d1c9639442ac8e4d0c3a14f441c8b531ad203ac0748e451c7a0f843b68c97095a1f3a5a9ce3b0432393c23e8e4d0902394429e847f1caa219471e80ef1c8a2d4c881864096a7390410c8e4f08fe392c30e8b5290732084722879f9bfa394a0bcc46701721e7c0bc8e468f3f119c064827b1c82019c08e8e3b012202e43c28787100e1e248d3918f107a471c409879f1caa20e4242847d1c96393c30e9143002a010c4108e4522ee199435e86db059d45de0178270a287119c1ee83b69073047471d80910172119c13d8e4100ce1e148d3878910261e7c72a8807238e0324085801d005e39341cf8277064225f4728848b0902392c727861d06c248541db8d6907aa02221cfce4d1caa119c04880b900ce1e244098807238e1e1c41e86651e360e7c29e8e51091612047258e4f0c3a0d8435e83b70936104a1cfc4670062007420b841506c20d7c2188e4b1c920e7c1f68e528f3f119c085802f091a123c2448e4b1ca2393429e897d06c21e7a2a9c42f085215cc2a944bb8976394423b84731c96393487688390e3512ee8bb8e4b08d6393c25d84711c9912ee8a184bb0d8e50aa8bbc50721d9450e36c90238cfa1c6a3dcc0230052004c06f821901ba120c72747a3823e047423d847908ea39447258e4d2296507231ac11f023a00c401180290026119c23d846f08f210a47288e4f1c9612a48a5902284f709ec31a479f882e0c843dc4635805e091205cc0b9052e00bc1228e930171162e0a39143129d0a7e31a871a81730a5c0178e41053e390c1388e4105463954a958e41053e390c1518e550d0239343329221066638ec190829b1c8a004c0148297241a554c6b480231f7638f48bb8e4f017a02e408580310b6a14f44be879f0f464754409883f082e162c004836109e2392c93683d5176d4886720829f1c8600bc88a520d9c820a8c72a829f1c860a5c01786d104e145de1518e550026120c91050cb8cfe1c6a67dc83b0b1d20e6244867d2541207605c8179861e05e2221c3d50b6211b410c8823107e1284218910d0a76110c2c54589890a265c2c48d688887072c0e48e39088638ea2c4c5b108da08645d2876b0eea20e441190cb0862443429d85889037004c0a644cf80c601c42d8846d0432004c403884123aa206c5d290cb240a4964218809d06da1214886853b099e13c41e9881d02a218a400e84e52025207603185b10432004c26784f50787053471c421b903a3ccc728821b0b62395410b8e430066007c1e183cd1b260f547248cfb244e13748bb4cfb88de12447268f1f240a19a41af951c8787395472180c9090a0f0c726868d0cd233ec0448d6899f716c41f4920b1945207601983d3283a43b41e784670916393472a8e51103a390410b8e430cd2394c1fa83ed1ad2392492d85b106be5474865481d891639442338e5307aa0fd41f68d691c92496c2d8835f007e432c65f881d04a2203c71f8413042219a4721499387e2408a453c46f08f211d47278e4b1c9a027444a47bb84a6229a2ebc5b5038a392c235834e86070274009848706060aa4aa94161907e2034724821900261eec725846b2a4e264c67d85d70dba38e427884f3086239547288bb1029a0584172945a8f770f542dc8219241a394423681c50f76128436e8e5308623954886862d0a76) (q (ReplayFast.packedGroup 6 0x2e413f80b50c2e01446b482531b36390c08e814305f600c400e8023005200bc009834d234a47c471d83cb012209ea103c0b904fe02d4001861700a235a41298d9b1c86047417d8e551ca6081c2c38091206d081e00186291caa00c400e8023005200bc36e8e4f132613848f894d082870aa41578e451c8609fc1298d9a81135264001405187f2050c0748031003a014404480c90796138428540b581d238e405a8d691fb202d46b48467000600c401180290026081c06e9233056e558472a90ff0739081e1fc810100a2393c2368e50828703a47ec8e38816b03a40a192590169050e0018e530c6218b47208e5504a611bc722879f1c9d02d60a180b50176119c001861701d238e405c810b006202041ea83cb09e205048a08b8915f5050e0a1955b1c9d05e6236928a828700c4233810b017603a471c876b235e0504278954d0795047e9198e42800700c408f83cd0f4200c408f83cd07aa03a471c80230052124410c81431ca205e46b49259000602ec0e181c71c7a38ec7dd8e451ca60fb47248ba50eea208caa584a308621c1478f41bf807e086461284a31c9a10c438240038062047c1e980e902f235a492c821909e238e408581410006450423787711caa2e9472495371ca505e6018811f0975050e10c8031023e0f340748e39039611b400183f91ad1000e018811f079a0f541e984f101d238e405c810b028605048db9141000622020a1c0e924b1047e0748e390172042c233848b090a11fc7288e4d1c9e072c04a8219023e46dc1038e38823f03a471c848b1c4504760748e390172042c08e84670916121423f8e511c9a393c0e58095043213d48e9411d803a047c08e8e4f02864c846b4414382f2391413f8031023e0f3430b83cb01d202e492c81432282537457d4179823a393c018811f079a0f2c0118029002605e40838895219a4874ab0411d8062047c1e68617079603a471c80b9043206fc72883111ad208fc0a1925907d239143cb9141023a463c3b88e4100f6001c120431190ca3874028423f8062047c1e580e90172050c3cb914124b2463c1f48771062208ac72041bf843200c408f83cd0c2e0f2c27084f101d238e405c810b039611b48e980910f2a38ec7208123175d047e074811f22821dc411f8d69037e390408e8e452a9a393c92c831184fe2e947248d931ca50476017801302f20a9c08e41bf847e35a408f91410ee21e5c8c783d5017208ac0df8e45016a05e211fc11f0f32208c1ea886507e60fbc71e8e4f1c9216e490281611c8a05e47939546837f03a472983f107da49640df8e4e836306c403e422b84a61eec0d8c0070475047e0748e39045602ec0e181c702f238f471d8e4510ca048c0928d69023e3904129814303621e820a1c0e91c72042c2789259028506c60bc8e45017200c41e986171aba08fc72a87bd0dba06c208fc2b3023d08ae0748e39021604fc103cfd924b235a20bcc2a901d238e405c810b0062008c014801301ba554c06f81031ad238f40ad81c3027e3b548a0809100061dc471d807b024604941d9411f8052008c00980dd01d238e401781cb0386071c7288e3d1c76124c0918baf048d04764538e550c72091a074c0e9023a3954158801d0556394c08f8121005e1e2c3e2411d81d204741548e44823b0474720802f023e04847298e470622533c124411d81d2031c00e811d04a620846b48e4b1136394a08ec27f040e03a406d811d1c76024401881791ca211ec2088d69082e392c115861709770fe41e6422b882e392c13f80c7045638fc1fc9242882f09fc30e822b1c7e0c643b78e4e8823081c033811d1c76024405c8807238e1e1c8c780130822392c30e80432336005417d83bd09e20542208c207023a38ec04880b901d2036c090811f00620e7c1d9c3d52abd0e7e90d87830c2e00fc4cb4179806205e423784791c9e392c283954e82f3019c13f820701d2047471d80910242047c05c80310f0e463c0bc427b87aa486a0bcc0db055e390c104804302f2392a103c0e901b6031c08e8e3b0242047c05c8031004600a405981c90382394471e80bf10ca3eec1598e551ad23914720825302f2392c075c3e10ea503a608e8e3b0242047c01880e9073e392c07581c91ca205e6283841081d700a4011801301d203741d98e3d060a05e472a82071c8a1b7423780eb01be09ec720811d1c76024420b858687670e7c72583b31c9a05e472a827b006212ec23d846f0f4618d47288e4f0bc6141c4c98df68977047471d81c1082e0ecc72681791caa03ac0148023002603a406e80df04f6390403380910172042c018802f0f0a1e1c8d3883d1b361b0c72186650c75105e1cf8e4b07663934074811d1c76024408f80b90062185ca0e83cd1ca6452c1ea828707e20fd47288e491c9e133c6b4439f82f2395407580290046004c07480dd01be09ec720811d1c7602e430e8479073d0ece0bc8e5501d600a4011801301d2037406f827b1c82047471d80b908ea0ecc725861d073f105c71e81c1073d105e06f8865060a0f743a98d68876703a4090811f00620ecc208c3d30e3618a472943b382f2395423a80290046004c07480dd01be09ec7208067023a38ec048811f017213c48a58e51039214f467d8784873f02448cd940f05f620120bcc0eb0052008c00980e901ba037c13d8e4100ce047471d80910242) (ReplayFast.packedGroup 6 0x1f403a8e4104a638f408e8167139e0fc41fb8e4b1c921d347288023038a16cc1a74075818e18bc03a40b58906394c00980b91ca6391c0288e45016a54f46b4829b00ce01f471e827f0906004c0b3811d01d20fdc724803f056e22b406e81430132070471d41438906004c06e9019002a46aa074c483002623aca248306816b120c00980b51c82094c7428d6880fb120c0098865020a35a403e82530173390405ac2b50c5e4ca203ec10504fe1bac24180b900fa390c3b580e91c820ad405a407d90ca35a42418003023a020403e9259006e00fc01e92631c9238fc18583f70c120eba08ec3e707c23924725862d050d03a600991a31c6e185c15b86d90cca2f3a05cc8651ad2041437584830026026c15894f1092a01c401c8e391c96496427b8081245a253c7268dd50d02185c49683b8816b004c037862f12da4acc059d5631c8502261b2953680a30aac0838e530dd60b2a021c2a7016500ee3f38e3a804711dc72583f100750056001802b003600b404e8e4d1ca611c4725862d07e22f2a001c0310006392c00a8e3b02460494011846708f211dc2388e551ca239342a69023085d008e0118e55011254aa011c0891ca2010c08e8143002a38ec0018e4b01d238e400e802300a239149258e4f016a38f45bd91491ad102d602180891ca2008c0288e450052521c94240518006392c05a8e410c3a02247288043023a050c0748e390172008c014882100a2070c71e88651d6a35a44c88e4e8087050c05a8e410006392c02182b71caa187415482af1c8a390c41095651c6e393c3de880d255224e472691011c91010e02180151c760224728854d1c9a14ec0a180b51c82000c725861d243e19a41578e428287000c72580e9223d047601180290026037c10c80dd0902393a044c02f0112390415994e50112390415980e91c72072c0018e4b09fa005471d8125024602e4085811d23a6024c04a8e431c9a0ccc84086830e350476017811d0c2e091a044cc6f011239140748e390396000c72584fd002a38ec05c810b00260aac3dc814323a605ec17d8e3d02060d340c081f68287005471d8031005e024c04a8e43028639320bdc0891c8a0aac3dc80e91c72072c0018e4b09fa02e408591b702b61b2c6b4408981d238e40e580031c9613f405c810b04fe02246b488651c7a081c72a817b02ba46da0bdc02f012602547218e4d02f61a04a76420784fe03a471c81cb0006392c27e80b90c3a2084028417b802a0ccc71d408984fe03a471c81cb0006392c27e80151c7602e4018802f04a6014430e8e550112024c04a8e431c9a0ac40a1c4890d0209dc0c3842e811303a471c80b90396000c72584fd021649648db40519e024fc41de401580a2005472a80e91c7202440018e4b0172008c014801305561ee404480dd2aa6040c0838d691c7a393c0ad846b28d254aa044c0151caa03a471c81c70122000c72580650172119c244848f09061e247268e511c9e20340444051802a39540748e39038e02440018e4b00ca02e4722827f02861e2440680510912123c2418e4d1ca2393c044c36109fa0f741da40519c8a09fc0748e39038e02e4048806502861e2441f87810f96022417d8051002a39543a68e5102f6390c05a8e410412000c72580e91c7213f40e380b90062004c2c7853b0a7a39342178665247a09a20bdc0031c9603a471c80151caa39143a68e5109fa09fc0e380b9012201940a18789107e00c42c7853b0a7a3934340842e8287005472a80031c9611dca9540899c8a014405a8e410006392c0748e39004600a4009808908ce11ac40a80dd060a35a44478e3c8113391413f808880a30054021c2b71ca9005605a8e4101d238e40e380910006392c05c861d08f200540218e45082e050c6b44043855200560018e4b016a390430e80e91c72042c01180290026081c00a80df04320374727848108fa3944726923d114100560018e4b08f202d4720861d01d238e40e3809100ca02e43c38789231e2034028817b1c8a208420b80431ad2005400383bd027646aa0bdc0e91c7202d472080031c9611e40e380b9012201943c4880d0f0e20f43c0879d040e1874085803100260d3419086c10d8605ec36d86650a7635bc6b482cf23fe0324727842f242a3932028c00300a2392a103c0031c9611e405a8e410c3a03a40b48e39038e024403280b90216350417d82e5024e134408e87870f123b548e9919b231e203427f882104820054102820b076e1efc222411d8006392c0748e390216008c014801301be086406e8e4f090211f47288eb31c9902d601782b301673a4c122405188f20142044c0031c9601460748e390122071c08580b909ee474a001c0511ad2000c30b811d05f603a471c80b90062008c01480891c8202d405981cb0386071c09c8e511c7a38ec2458123024a46947dd8e431c8a0824129823d23461dac1d98080816b03a471c811d011239040288d69016a000c30b82fb00ca02e4018801d004600a40098143040e391444a8e4f069a08649f5823f04a2394c71f86290c5a1c6c72a81251c7602443c3883d0d8619948a6423f806200a4011801d01d238e408e80b90006185c05a80511ad2050c17d8013040e39141a693eb112a393c10c80651b36390c8d28e3b024e0244270918b24361e1c10283d5107a38fc16683ca840f000c1038633091a))) (q (ReplayFast.packedGroup 6 0x1d4720829b00fe35a4129827f002602fc72180b51c9200fc1f2811f0f0502d605f8e43002a03ac7258071041a01d4720829b00fe35a413f806300260d9405a8807023f02547268485246502d605f8e4301d6392c0388013246602d40118e4f002a03ac725807f1ad2083403a8e4104a609fc24684851caa393436e8095023e0f3c30b8586823f13c410680751c820a6c13f807f1ad2018c00a80eb1c96121472680950f1220fc0118e4f0916086a05fc0231c9e00540758e4b041a01d4720829b00fe35a4129827f00c6024c6cd92b9100e185c41e91d5007639241b280b522262df47268e550cd21b7435f40b580fe35a410680751c820f540a0403b807e0f943ff4023804603ac725847f00e201fc6b4820d00ea3904129827f002602d49198e430076185c8828e49007e02fc40891d50f6e01e408e91c2817f04e40758e4b08fe00ec30b83cd06b653ac05f8e4d1caa004c03880b52466390c3348e53002a104c21884c91c5a1bbc08f8e51038a442c71e411f8a0e16fc7ca403b817e393472a80eb1c9611fc0098071027202d49198e430cd201d47208209002a083414d807f1ad2094c0018e370f6a1ef43e5880f0fe609a435e83210db6132421884150a7605bc01d40b581d6392c23f801500e2083403a8e41053601fc6b4825304fe004c05a8d9b023d02d610680751c820a6c13f80bf1c9a025403f8d69002a03ac725847f04a60e7c7298617016904e60758180817f03ac725847f00e201fc6b4820d00ea390412980132466390c72983f12226185c0bd8e371c92468c01f876b07ce1eea00ac0eb1c9604e47278015017e395423a8e4d2a9a444a09cc1391ca203ac725807108de11a472a92a31c9902fe00980eb1c9601c400a8e5508ea39348dc846724665584aa6879a802b04e472880eb1c9601c400a80be827303ac7258071002611b423d84731c9e395472682b72371047617d8003002604e490140eb823a393c07581b180463952075c07f1ad2083403a8e410536094c13f80ea823b0e9c10680751c820a6c03f8d6904a609fc0098991023a0f7c2358e550362390c04d82b101ba01b471c820b114a018c42088070f063c843b587b7000e020409d823a836301d4720807f1ad2083412989911caa0e9c08e82b70362082c71c9117013238ec0e4952a8417072ca9541b180ea3904104809308d601fc6b483df041a0a6c129827f00c6000c0098841100e3c843b587b709e2020411d813b07850606aa68e4a80eb0acc03a417b84164d4449640b385d6473203ac06f041a01fc6b480130166393c8dc8e4d02f6392c03a8255100105ee0598e4f00de004c23f80dd005a394c31883f103d501d60598e4f00de083403f8d69002605ec728848112da037472180231caa19a40c083d500ea38fc9598aef11f5060603f8d6907c223aa0bdc07f1ad20f8423880950166393c106827f00fe35a40118e55053a06043ac87830c2e00f49598e3e8227086472340b39ca6083403f8d6902f6392c23580b30c2e18bc72a829d0dba044c0d882551c7e161436041b180fe35a40d88037007e00f47248e3f0c12491a089c6dd08d601fc6b483df04fe1dac3ba88031046044a059c20d0166091a0bdc63102f618c4009848d2651086e80f8e50843320740e58e38841b1e34722420b87ee111c26441b187be1ffa07fd2871c7901fe72981531c9e077471c820d1caa06c472583f50c5a1d7c889803300fe39349b18e5101fe39020d8c20b1c8a4a7c0a98e4f0432219471e81dd1c72003e23581c302ba0f7427b81b1001e4b4a106c20b1c8a4a7c0a98e4f0432219471e81dd1c72070c032846f0dba0834725815d2a4e13dca3c41b182ba0f740d8420d82a6393c359820b1c8a4a7c4328e3d03ba38e40e183f5041a024c0488e431c760c4c3a7420d87ea077471c820d06223942106c1531c9e086423781dd1c7201941058e45253e219471e81c30f1220fc723820d1c820fd436e85b5094a10c410d8e4d0f364774886421b841639140a98e4f03ba38e4432919f1c7908361fa86312aae46f4184837128860f42105ce77051a39240a98e4f10ca38f41fa8e4b0bae522472883031c99054e1fe8152840f000c40d41dd9c8e000c8ed41b1838613dc170411d9c960324720811d1c7e081c72a89911ad2394c0ee808c823b0a6c034821908ce0c6472a8489091e3934728809506c20f7408e8807238e13cc1da411d8006004c0e281cb1c7a38e443284f31ad2253c405880d231e1dd408e81b0840f0ae491a91b48167083c10b80b28303370c0e5954882f7086c1ae416182c2122c722817b07a63ccca37417b87d20864019835b06ca0db47248e4d08d24b0ca238e431caa1b74a9041619d263ab20a1c00324b2476c723414184a60a6c13f8003002647543db80810456496408ec2fb029503a61b2827f094e394c36e95371ca902e6724803f07d2124412980732a96309472680b90812444a05cc77510461dac8d783e904a6000c2429113283a0a1c2788e4902c2110c71e8e510a0e140471c92592a9602e494981412492480438d87050ce219dc10640b98176071c0df8e3a816b0f841f38e4b1c9211fc143407d8bba184a03ac29d04fe1d4c720806f00260a7413c87531c8625b472040518c5a0a1c3af86d90cb20dc43538612804702d40808d6900a2391472984831c8e) (q (ReplayFast.packedGroup 6 0xd32103c2630075081608d930283f30b64a4f8d0683bb0cec814877a8393045c0c541c580a64dea0dfc0f700a602aa0d8c7ab079d068627284e321f1060693e93d5199105ee2cb946282f31aa499d4161806609bc13a82b10de5056e2108fa8828b192c1474143828605146e482511f9d051612a824f1b8d050e7e58dc504a63f220a0c02f003a08c209cc04f22f9047e98885f2823b3ff430841138d5a438207fc6930dc503ae098906e81d30e1428f40bf8bb61924a1a40bd83c60d4c3fe856f0e8d02ee11386a1057a17cc42687fd0f8e47bc0b3825a81730f1c95b40b7871a1b8205ac56d1571024e29780928013002474e8e8704f23a52049c5190a5233d203fc07f1e52299a048c1d9166502060408ec702ca36aa040c15f02b2364203fc5271fdd01e606b824680c7350c0d040438d32173c36f93090be100fe9a18dca80771a449fb4023803a04bca0d401583c60b047f28feb0cd23f6a009c56d2a31004639b8832801b1a7435a85d51bd9002e6df8fa704a23e82004c00920be0a0c80e4009851609f4808400783ae5282002c05728fd000e00382fb001239040ee8e3900060054002917f1c7e434c3ab400580fe0014001800b0029001e03f800500060054003800b9c8a042414e81b0800f0024720800303ba38e400a80071c86434c71f820f0085001e0048e41000e077471c807f1ad2001471e815b002a037c10b91971c7647dc01e8e3f23522662004c00900060a6c1648e448013000c1518e55053639143768e52800f000c0038e4105360a8c7228e551ca61bb41644007800602f40034005800600540818e450532390c14e8e55053645847204003802a000c00480052ab60c12004c0131c8a01fc6b4825300123902002c00300fe004c00a8109001a393471e800b1c96077471c8d6900463904002876b235e468caa6879b222613c430b80111121003623a84732515001671e80231c82077471c807f1ad2056c00980150212391400680030016392c06f8079007655340028e49220a1ddc30b84f129ba45044484023801a00540638eb700263914aa1800d0006002c7259499049900260098e45000601fc6b4800906c5004e0018015018e004c08388a702f2393a006c0030016392c05d81dd1c72005406f80c900fe35a417d800d1c82008c23784691caa39341b6803f020638f40ad8e530c5a54dc1e98e4909e246645d2403f80060bec0068e410176077471c801501be01fc6b48e4504a649643b9402383ba38e400a807f1ad2393c18281071c7a223c722400d85f6002c72580bb03ba38e400a80df00fe35a40048e3f001a393c18281071c7a39140ad94cd0ed646bc0a284f1230e394a006c00b1c9601fc6b4846d08de394472a863902c1002e23c8477251500261078015018e091c72989a50c5e54a472540079d26077471c801501be031c03f8d690496460471f82551c8a394c08381030c62393c71e8e4b223e2dea001c0031c82005406380131c8e0c348d48234800701fc6b480031c7e081400a80df001200343b591a304760bec003800b1c8a09e4721823d03ba38e401191a50472071c71d4007800638fc1028009001a1dac8d1823b002a037c03f8d6900c604740038840801b000c71f807f1ad200f400481dd002a037c92c80788007077403f8d6924b2000a003c093012200347218e3b03f208ea001c00b1c8a00240ee8e39002a01fc6b48023000e072c0e18e511c7a0c1401f87751046000c72589912a75000e00a81dd1c72070c71e8305039639440e38e3b0012030c060807f1ad2000c2498081016a3924aa581be816b01741b2916c810300540ee8e39038638f4182807f07d235a201fc01503ba38e40e18e3d060a037c03f92bb1ad1001e0058e450012077471c801501be032403f8d6900c6210440391ab1ece1dac3db800709e2020411e83d5075a185c1e88e4a8047077471c801501be01fc6b48093012202dc7218e3b03f21dca005c00903ba38e400a80df00fe35a40818e3d03861dcc17d800b01260244909400b83ba38e400a81031c7a070c0838e4f01be01fc6b4806310821dac011400983ba38e400a80df019201fc6b4806304a609447228e531c7e041c0818e4f1c7a056c0e1800b1082201c3b591c7174a00fc7248009000a3b548db823709e2222472583651d71002e0ee8e39002a040c71e81c300fe35a40ad809301224f64005403f802a037c03f8d671ad100ee03f8d69007e005406f807f1ad2000c009803b00f20c1407f4075841e4732005c015020e393c0ee8e3901be01fc6b480930016390c09f88a3228239243b88ba480470fa40b38080802b03ac7258015016a008c24581131ca1008e03f8d69017e49640758e4b00fe35a410680751c82094c05a80bf1c72004c03892331c8602e4011876b2346470c09e89d2817f02e410340238172008c72780eb1c9601fc6b4820d00ea3904129827f0076020472483d506ca0f2a05cc0231c9e03ac725807100fe35a410680751c82094c13f80132466390c05c86171c6e468c3b58143257502e605a80231c9e03ac725807f1ad2083403a8e4104a609fc05f8e390396394492c83e90102394c14380b8817f13c40118e4f002a03ac72580751c82083413f807f1ad2141c728814307d216c42c481411c9a207c25080e924b502d60118e4f002a03ac7258071041a) (ReplayFast.packedGroup 6 0x195c31a46378226248a136c71901e209b419a462f8e2e1c6431f898524511526342868b05625362243c79b1e3511e6092941a87773e8c18bc86d0dc10bbe34d930085cb0d1437b86f90e9e0d1c91c42e3a57a429c98f429f853e3b420ccc2e30332065c77842e380060654740429f9ce6066c0ca8e64853b1f742794241836a06cc3f3407580ea04e2107d49b0a2a314a0eec549090e0dca0e1c2bd010d024ea2194a480ff024c03f413f86760772085c71b01e31394271803480eb46a403a40e39cba09040788e6080eb013c88e80c72566040403a80e30c5e18e41ff40e381c6013c88e80c725661e5c92340f1887a3e02071d4b5009e447406392b30182083c035863707820b8c3c382f480eb0fec03a408f8a2e149c5a1406980ca01a47ad408796e60b0458e4075a30201d48d4917080eb0fbc043808f00ea04d414e815d01c6430427b81171f8e046c3bf8ebb032e143409789b881c70a7408b810b011e01d40e194b505f60fbc1ea813f0f261eb40788fbf0b72038c3bf8eb081e3042c0e182fb027e1e6440680f1022e083c23582e50c2e0a7a172d2c31f6211e214fc4f707750a76027911d041e01ac06082ee80eb52d4035829d10d2045418b80c100e90a761788f6c811f0fbc8f38ff5010e3ffc235804f041e01ac92794b5223a1dfc7f482fb0182031c06f8e832566023c177810b05ca045408b811b1e763e6c14f84f7038e400414e91d285df0bbc8e64775a3fe036c3ba46cb8d361b2a322c57109ba1644322850a83a7172c0e985c28a7f15842ea86b50a7d1e96a5c85c48f47036421347a189861bea3cfccf31a56144c68143ad875a35d2302c605159e15a466947978c9235ea01ec03d04a232fa3cac1d7066249923c5c0c501b21332333c66722491e1e035804d0f611e1626e850a8f0742a485090448f0315b42b58ad08ef71dec4fb851713d51dee28c852f17651ddea8f80028eeb041c26647738e3201c4286476f867a1a8415e8227023d1db638b863c8ed71a8434b8d328ec31a6c44947598afe43d221fc57f1f0a10fa155c2ab06a51d5e0f3816d0dc51d4e84382ba8e27344415d4705a98a1bd696882ba8b67063c0c6926b024a00c406c83cd0a2107760b68739002216cc0ee46e38fd2531236fc5290a4a26d21b2c3650a6e0f32365c49d0dc91b06326828e8d7f1b3c75546bd83c247b235dc599259e19f60e892ac8cef3af40b1867182ba360a335c385183d049e38b87150292049a333d46d267d19162e281cf0c3d0fae1f883ea8c7715b40b684d522be531231ac071080e247a319d10d06e61432314c2b31c4d187e67581f70b8918662b4937e8c2330742b48a9e8c0b159c2b78ae48baf49948ab81888b6b15b42b28aa88b4b2cdc34c8b3c8b47168c63c85291445168e292852d1471165e2c8939089af13742d08db509ae142a2c7c58f14da1a4c53b458f8d321a44535458994761a64520446588ca318457181e314c5161e5328a1f03ce27122c2cd2b209a2bca2abcbb10aa1154e07e846c8a9b1b1ca8a45378b52493227fc6cf1cbd09a613485568247048c0c740e38382038a27ec69d286d0dc62f1837089f741740d9400f81e2003a27cc6451269107620e94ba89e71a5c52944cf8ac2459225dc1d321e11206017848082fb17bc0be42198d560862253c64b258110662b88418892f1ab424b44a58bc637da086c1590219128e35288c8837f06b40df44a18d4e40aa0eac6a529e506460ea819088a303ec2284495a0ce198a249c2e528b9123e0328536890b1bd473f4481803a50220d2c73503490a3e99c828e86bb0d7452844418ace110223ec0f71ddd11ee34a90ee8123153404841ed80b245b2071c0e303d911e6124824705f60a5c76a44778c861972239c5770b9511b623683e107ba0f6470d446d88da0f9c1f18e2488db42ac1f48e1688cf15dc35784b10726116a232c46503ca07a45574465a68a2872231c5a11b6a1bd498d4447858646ea222c379204d110e8e794c4882f1aac32994fa825b169409644158fb60a52209c3c708011046204923b080d0fe675793ab23dd0fce121822087cb0b4c39343df8ac605b498943d3a4821caa1e1c5cf0c450efe19f94c0877b0cfc43e43b98b9e1a7c1dbd13326310ece19b91e4875f15dc9ca43a18b2a1d3a1cfc69d28190e7667584c90b850e361cd83a100ae449a1c0c5a328c50dfe1a080a10ade438c14a43718d9e3c64346436d872641c21b1c42107021394099805b00a6118a1aec52b0a5e145c512435b9fe23c2211fc23f1cae39621a7c10303fd0c6628681150f990c4e136822086230c6c15994da86171aac3074309863a0ec2183c6050cb90c160b6833b03c61dec3d294c48607103c7a1866c85c305b4a6242cd8b9e03a2165c2d9285d0ad63599514855745a417f407d8d4e01f2153c5a109ba412214dc5cf0e461c4a14cc69312c10a3631793b6850f166c141c6d50e9d09fe1c994f484fb142c2848149077d09ee19e8339152509a60c4818f03b21542126ce1b086a3862120ce5d1ee508e669b8239166d08fe04f8e571e7e0a2c7a9423d8f560f2a00fc01f005e04ca11dc2b31a8905de0638176847334dc1bf8b26846b04c409787788457016c1d7421b88ca15cc217845c8433194c307421785660d32106cd8d1b1e09e46c4420b80b201540dd4209818e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d9418082ff0dc21b9409e82a308de1e2459187f3046e1b0a3b1c0190e6e1d8c64e8c2f0e6a32644a685810e1a1c0439f86c70d4a05145918343068e325c5c980dd046e1e8417f82b9210d1d8e00c8737185e1cd464c894d0b021c0439f879119361b1c352834701ba1e8415c87628f231cdc61787010e7e25c233bc5e9266d19be1618b228c3b1a9447840718ae201c22c5c6a922cd160639c8bd50e7227ec2c0852917d9160639c873717d60e8439a8bf30d8e2fd4359873f05820d4429dc7fb0eca13f224ad46325590f4e3a786b3064e1c443374333a94606f2190c6ad0401093632e872c844b165451441a38b2a30c20c9c73721e505d618682ac82e70ccc0c6414d803204c4a2c41478c8e08e2088c1150299034ea71814c81a3178ca55868c818709346bc40718b2a1712037c58100db0cec1ef406b867618ea030cefd1b1e094477c403f857e0f4a013c12b1d810066030849501a6009c3d68f0b00321ee41298255128900660698027092a1eb4785806f00da01ac00c8da90073369c1278da48033034c01380d10f5a19dc78580c303ee06b4030806f00d600646f58d730516251200cc0d3004e125406887ad0cee3c2c06181f7035a068c0c980190c3a00fc038806b044a093c7028dbd09ee00e417d8237063e193c3d78978807304440e3806b00e2381424a8039028e05cc2c587910f320c84764879d101a05d47ef853b1c1e4a446b8422581a6009c24a87ad1e16089403582bd1bb519de030849501a601b40358dd70f6e3c2c33b824f26a51ede0b2815f04a23afa3d6c02700c200fc069806d05e23c2c3d686770f0705940af8ec48cef01b4035934e804f018401f806d00d6009c17886770f6d009e0138061092a01bc036806b058f050ca70816702ba537c09bc24f1b4d009e01380190c3a034c6cf83ab0ca61e0c834402780c214a409b4019a696018424a822501a6030c036806b058e0af4a708019004b37240af8f308033006424a8225007e0af406180d3058e0344035802503ee009c17881ad0f7235c413886a7257d1ee6030849502be01bc0368f410f6309447a44019892a089415e80c301a60b1c030803900da01ac00c8025046225541138ddb02be3d02013c0d10186009c0fb40d59ae2057c11f40278f6215e406180d3058e018406a806d00d6009c00c8025287a25dc95f92fb0d5e1a9c056842904e21b644ae8ec31ae11ec62bc861d0c0e1d2a30ec061092a00fc06980c300de01ac1638de705e2367430e87ad892a0af411247979342066c6c0461d80da01ac70681571ec50186030861d119a22f424a822501a6030c037806b003200941638231067a0af41138de70cae193c46a88cf1cde49e23c1c5771e8d018624a88d7044a0184460871f0ee71cac31cc88d0ffa51c2030c7ad00c1187645e93d711ae1ec401f88bd044a125430e88d5058601c403593d7063e0d0c45a833d0d3a1ce487d88d10ad6124445f8393080118de35a84fc8a6b1a849cd4495807218dc29a87830ee601c4037806d11ee1e5c3dc86390f7623b4929933f0e9a12523ddc783007218dc47b87b90a4622b23dcc9010f2f193c4744639807218dc3c1877300e201bc03686390f2e23b4929933f0e9a190a3cbc97924a61664a82477391ee192447446398c721dcc3cb88f88ee718dc29188ce8c731c7ca24807100d610041bc93b511e914d631b80390ee64ce4396895b119e268c31c85348ee723dc32694488c6f1e0c31b877312011ede036806b1d7a1ed66d181591b0d1dcea2487b50cae23d42e788fd0d32034c06182cf115a0894038806d00d60cf4708877329c223bc3fb8491108a10041bc8e8a8f6b18dc01c878311d2195448047838c6e1cb44804773844a01b403582c129c2114a31cc07100d64e9a29ac535026d18de29788ac8c6b196c6f3461d80e201ac32993a6889b1c74226451f8586431a226c6910d6a0f4a21cc73715190e2e3fc82c58f86431a045c69f0b9e0b12040c337298900fe01f873111ae00fc29381370a2e022a01fc03f07161cc406880c300e201b403581ff03ee15e40408129034614bc28c897f0ee6484492982f3131612ec111855f09aa10043a583790c161a3c277898713390206036806b010100fe036806b007d0e2e39889670a5e22f2112c91f071624c421c893b0e3a089449b88e701a6030c167844d00e201bc34e82bf20f240cc30e83d288731134398438b8716089422680d3018601bc03588e7059e38521c5c38b044a24dc226864f0c9224ec4978699265e240c39090e70ba21e5c499438b844a113406980c300de01ac111843911cd08961c58931044a247a1c5c38b089a034c068913b07620d321c5c2230a3e0e2c49181130f610e2e48f86350ca624bc28f871d071518d6226863500e201bc3c146358c6a240c226932e8c6b247c22680c300de006401288e720ca08dc3298d5704624cc228fc635123d113648f844d126e147c31ad15b1275147e3d8891f089a24dc112893100d612f431a8653125e173c31c893b0e3a01c4200837921ca147c31b444d91ce1ed4493844d0a2e24ea3dac44d1276494c2cc87b18a4e04da226c8b1089a249c3d6c59924a5113648f91751262034c36d80c3059e01bc036806b063a240c45c813b046e3d246eb82f1089a369a3cbc07100de1e4e2f186cf0c8518e648f84bd00d6) (ReplayFast.packedGroup 6 0x14bc51646c387362fbc5f58bf7070a145c3ce852717d20b945f683730da2482a150c2a10e921cec36147b98f6e1a6409a94c08f6f0cdc61547ad826a3e32361c24d05421d24361873b8bc61b3c35f910d27191b0e150855b026a1b0c6418be7190231ec63e871d0d321c368f2870186762ad42bc87008d870a8432c855b073604d4386840b221a1eec1c28fbd0d862fac3db8c9a8d871ee41c286c302da1cec3d647bb8302156c64a8bef195e13543dd8517032632242bf85088f7732bc19d8abd0af21602386c65907361c341c28fbd0f42326c3dccbf5197605b456185270af232923d0c3850ab604d43d08beb0f6f327464b92570a4e0cec649857915711e861c28fbd05ca1e740b687a08f5b2afc2bc84c51942127485b47a1870a1cec65a8abf0af2149c650473b8ab604d43b194330af22a82386c1810ab604d45f78323995e32a438e85810af22af419d91e485430a84886832310be109c1ba870d04991c9ea1f944d03251c3638d86cf20490c8e150840b064631dc6418be7190231ec34c833909aa157c29381930d0319ec63c857f0da20e7233dc52718f210fe28b920b18e90c8e150910d0646198ca7c4323854244341cd81350cb210fc5f58c951936327464b91c90ad6145c7de9257190a149c1918c9320d61a04905443f8cf619640c0839b026a135421f8bf5197632cc6568cef0e3a173c7de906b064a464221fc4d50cf6158432c818108160e6c09a8791070a3ef483586c30646113c39d8ca11132064c40c843e8d872fdc3ce85170a122fa233dc67b0e950a86a6892f9049a534497c8135054231dc6418be7190231f434e855f0e19186e38e91e485434be41cd81350e4e060432c87910cca04d426a838520d60b947de90b3081a1e74192874d0d1a42ec2e685e905424644a3690af0c361b0ca65479d97ee149c28b8bed0b322fa23c8c01912b232bc28b85271912327c3c4c5990f4a482a1d9c69907651d8e19b92568e7704d492b472797d6325464d8c97239215ac19c92568e1b1c7419c91e48d874ebc36147018a4e31e22c0c527193d0b9685c90b30a7a3ef20d1d1cf0ec1060634d869f195904f62ba8019030a0b94816813104d904d639a8181186e04f42c0870d0e021cfc1a18b9b0346328c0d98ac103ce0d4c3fc87e3060242f409a83168347006439a818112be04f42ca8571034519be1618e6e830304f40c086c70a9a0e841ad44878e5a402c32e44778ae207ba197d26f195d0bfe00c80f1253200d2172d06f030a3bfc155c20b283508ce38d82258032358a0f7c0190b2a4bcc0d1c7a5074106062c08347068604f416d8181044a068c83781390466137418b951503de432c19a4233941e4fcc0a88d3f02ca351a0d1c2250466283c09e85810302162c6158b0f18720d0c5c083450e1a47f41789323062e30b49f987271a7e35243f282550eca352c6a686cb0756444461881a30b9108ce11282330e6230ea119c729044a16041a18b8103020b6c09e870d0e022c3c39588830fbe0bfc1198237055630d2112c1810b020b6c09e82250e520b9436785e307421c6c26e904085cb08942c083430e52198418f8d64844b06042c082db068604f438687010e7e08945cf8cbb165e0b0c1a887f90fc60bfc1198237196a0aae36785e3094a1c6c321866309ba121a112c181027a162c1128b2d0556514c65682c919de0af41cd8d5a85572cb42c08343173a1c343808cb3046e0bfc3f187f928e1089609e81810b02162c1a1870d0e021cfc15589e7139e288c16183510ff21fec3f1876505fe1b2c11b8225201628b2155c13d0b02162c1a1873b0e7e0b9416183510ff21fec3f1876505560cbc5ca93d107410cbe09e870d0e020bfc1808727046e04d418b8c871916165480543178b421e12155c73f05860d443fd87650ff21f8c2c08343027a1c3438086cb03d22e3c1558727046e31d4a808c7c85cb04f42c58b1f058216041a18af5027a1c34380873f06a21fe43fd87e30eca0c0439386cb026a2c8459284dd23d506062c08343027a1cd4386873f186e2e6c65b81812a2a323459582c306a21fe43f18727145d060639a8cb7186e1acc39a873b0e7e2cac16180b6827b0c5c3fc8737027a324c617873f06a6079c55c8737027a324c49480190e6e16041a18b93068a1cd464c818119361a94172894d0ca205143a88c951646092c64b839b239208dc6aa431780321cdc39a8c990302326c352894d0b021c3438088870fc61cac64e814506862c8c64b916317250b9600c87370e6a32640c08c9b0d4a0c5c4a682e50b010606337872d0e6e30bc1608737027a324c617873f06a2160436d873b0ff61d9437281810e020d0c5c9870d0ff21f8c17f82330fee1f5c39a8c99065e17742f1865c865f1cdc09e8c2f062e1d3c2c0873519321aa41a386db0d0a1a1c42f825d065e16b4435874b0e36088c225850100fa11da337c737185e1c0439f897119390c5e39b8c2f0e6a32642c086b30d9e1b1c64b8c9b06860c5a09ec7370e6a32642c08345027a166c82c453b8a76114a09ec7370ec6326c09e87370e6a32643678c970d6616041a18737185e0c5e5c98b2305471cec38482c3062e188a09ec0190e6e1d8c64d894d24161d3c2ce80dd01be1cdc2c0834317263214617866f0e6e30bc4a589470e6a1c34380873b0e7e0d443fc87fb0fc6)) (q (ReplayFast.packedGroup 6 0x315a072c13501ca15b487b8ab881cb1c741d9406d802e0934036869919761aa434c90e124e901b600b824d01a21aa407281d500da157c26a82d5186a1b3c191943285ab157c26a82d5194e0c8e00c86f30d5215dc7b8874f06920d2c2bf8edd0326102c1c6845a85ab157c09a887f0eca1acc3678cb30dc20b0c594406d8d5203440ea82d5197630ec19184d5026a1d3c87b857f00da2b12191c1350abe21fc3b286b30dc20b0c59742d58abe04d430d40e58abe1354354813501ca07543a387f105aa0c8c61d8c350d9e526c9059432864704d4867825d25da501465a42d597321afc367840b18de064a072c55f09aa04d42e780e505a61c9487781d5866e0cec87b8aa081cb2e7c2938b950a2e15dc35d8b9081a32fdc00c891328fa145c2bb8be90e1a16643d24017802e03440728c7717ce31ec61584d50abe043463f869305aa07548a28c7c83ab1a4c2af81d485af3abc11382bd053b0a7442642d598562f9c5c782d522ba31f216ac33704cf0b4c8d6410d8d8e1a943a7810d02d5075619b813510fa211c8ca822306110436157821f06e65342072c01701a203940ea810d04ce30bc19b8c99070a15aca854267870a1a7c2b582e5186e099c8ae8cb084cf0cdc3d6410d821a2faa0eac6c70e9e077c0b580ff855e45bc1a640e5992a2fbc61984d5066e039499280ff0afe43d465540e597de30cc19b8c9509aa15ac65480e5195617540ea87590e9d07562078695066e04d499640e59952325436380e50e463224905816f945614a464f40e58d8e1d3c2bf81df09aa45bc072416b9f5219dc25140e597de30cc19b8135172e0d3416982af02d61734251401781a203946158c7717ce320c00b86c90cf503fe36481d4802f320c19b84d50abe31ec4a0893f026a31f42e7871d02de31fc34993652a1622644498f750cf603fc024837d106e213c16b82d50d66145c00b85450c4220344a7416f92861b1c352865f0c3a05bc37b416b90ce05ac3f6840b064e09747d441718e4a219a0a3c6b3028d039607280d102e2325464e91c9185e15ac19b8517190a099ca858c9884cf1b1c90593a282e30394068817104ce0c8c992857f05d232e42938ca326da3b92191c385064630ec61b943329360a841714323866e0e1434f85610a8204d47c68cb085c7103c171426781a21b1c13381d58bc6075488683732719099e0b880d10d8e099c61d8517185a149c9058c3084cf034407283370d8e0e1434f8561026a21f4423925d196a149c28b8ca12416322a0b8c56101ca034409a8caf1866135419b817119561a542078d1521ea15fc9928ca90e3a17548e2905682e31b1c0a3ccaf213e051a0b7c0190eb5051e28b8c9f24163222072c0d117de2fac5fb80e5021b0b945f940e58d8e1c32068c0d11b3204340728c7717ce31fc6158c7b190205bc19b855f2a161cb43dc814682df04d419b855f190221fc3b28c7d0d6a160437040e581a213d4072816f239232642b5950b066e30ba0b7c0e505ca15840688d9909ea32dc0b78171186d099635892be82e304d4a608b2a82df0cdc61b40e581a2366427a8cab0672325420784d50ac232b44ab8953026a1d8443f8d1521ea473c42b88170eca05b40b781710afe3d1455e874f19521acc1e983230cda099c1328c9f0bb2113c2c184410d960e1c07291a089eb2fcc5f782e517d504360688d99021a31dc6418be7190231ec61584f50f6e04d42af887f0eca54442c0c2c3163d03fe2e881350cf643bc359832501fd13d6359867a881b32dc172c40f070a13d2086c0d1021a0b94206856b1b3204d419c887f10fa21244438385257a03a465c87030e55150620784f585c65134174440d995632bc6198c9509aa0cdc68a90f502da15fc55e8581064700644ac874f050e0adc9998fc32992132407d8c0485cb2fcc5f78beb17ee103c1c282e303231acc386410d9b3206441268385021a326c65b8cbb081e145c1718c8f24ea0a86359920a821b15ac1c2813505421d8c0868c2e854332c461a833719d1043609a8763186e103c086424d995e14bc515419197e62fbc5f58bf517e2103c1c2810d8d6a0b8a068c0d1021a093480585e311b607648eb871a821b1b0c0688169026a043463b8c8317ce320463d869903221c0441985270afe145c63c8c750af216ca0c8cc810d3204d419c88330a4e1a02086c0d10542060432c819102d20e6c19183851eee0b941c28c9b1966043492e42e583220e142b5816905ca0494a40410d909620a4421882f0ad61354783854109de103427a81cb021a1e6441f858d203e16bc26290b685cb04d41728c97196a30d419b88330a2e15fc2858c8a85cb04d492e8763108630ec617882f0a2e13542a082e518590c8e15083230f210b962bf850a854306045f78bf726e22fc2068c2a10e2a1c6417283730f3a402c367837125f2034488a87ab1e26122c864479d849a0b9239dc02f23e90b9617286c38cc61b0a386d47d0a2e482c5f446c3a9f21294886837085cb04d41728c7719062f9c6408c7b18fa1c742af86990e1a00644a185270cf631e428b87a50b3231d2172c2a10cb21b0c38a839b0e761d24191838506e61e843428c9b0e9a0b921b9c37303ba4162191c56b030204d4191473b8ad60a8432c81810d861e441c28339026a1cec7c68cb28e7704d439d925718691cee09a8763196a) (q (ReplayFast.packedGroup 6 0x110c90586b3002e16641a1839d02fa05c46408cef1586326c28d833f1966402c65b840f26ad05c6221920b068604d42978171067e4bb44f3417195122ad43908385276a4d040b88ac0873b110c09a8abd18f62e5c19f818125d907c60f88579194d07c60f88ca687133b742e381e11f8907c600b838901a207c21c4c35d043f482c2cc877d09060e720f8c01906ba166490581ef92b21e920bec69f0d3232020bdc33d06822a820a2cc3b065e32e4562833f2a1503fe00c93ca81a341740be406d8abe15ac63b401782f6034400b81ef0ae601b426e85a10a9a4c941ef854080db005c0f785730ab607c4036817b090e0e2406880ff08ea005c03680d1071205ec24381f103de156c2b880ff0a2605120f7c17b002e135c0f8806d02f6121c0688017071204b410f81ef073e051424a86ad083a0f2c22d8513185a323459082d71915116e364864b08b61904186872e892b005c03680d1071205ec24381f1043e07bc1cf81450a2611d663a8c8d071b0e14a854145803230c44a88ca3071a1ab40a28ca105ae2c921efc1d7031213942eb429d8b2a4f7c6488554843f00640f8806d02f6034400b83890d4a3ce4193815b028a1a841cf8487026a11d20f8c06d02f6121c0688017026a30cc55e8477193e087c2b98c7b03e232242a68cab0d2a186207fc6c70e9e169c2a380ff1f51087e0bd801703e2135c64441f1802e11dc2898c9e82f703441c480170aea01b40bd821f0ab21d440bd83df0aea0a7426e85a12a2a38049928495176207c498d429d8a2630b463a8c8d053a2c822acc019002e01b4068838902f615d410f83df0aca0ce409a86a51e7215340ad81450d4211d643e884708ea3abc11c925c87bf30c427a8ca3164a00644a882d7053a328463c86ad02890a7611382bd053a36ba10fc1351866327c2b2912319561a5c5939399145505ee00c8575025a165497983271fae4aac1c381d702f64ccc1ef855509c64dca0adc6ad0d8e10840ad82af043d15062a085588b031e6c3214541a6d2370227ac5752245121e19b833b154111d665085131915113e34f869318fd110e2b6856b15690e1e00c834b1fad0c9e36383a081cb05a46da40d1870e03941c380d1073e0c9c1e9ccd918610e7e2b68565157503461c380d101cb32b461c8ca50d4228c42b281351a190346072838700da0ce400b81350d3a0f4c0688c310aca1d1c3ee833921ee1aa45878c37044e098c1cf40d1802e01b4072838707a603441938565190e0a9ca8a8ca30d6625ec59240d180da0e241c3869d0672034439844418b9e1c8c94e40d181a2159416083510ff21f8c18e8a2907ca2e521e9c69d067204d464f85651126473c42b8513191216841538cab04c60f4a1c3c0e5070e005a1a9c30f27490106020855481cb005c07284770325039600b80e508ee502a072c01701ca16542d0835a81cb039434c801700da0e2423b81350e9e1acc19c88630fee121c96f838d093a16e41a98c2a871b32f4a858ca281cb01b400b8c33026a31ec2b58337030232b4431886f08ee327c07286ca8713005c23b8ca6870f15cc0f7406d802e11dc2204017871a0e1c1c4801700da1ab4220833922de116c2218c2f1572324c64b8b231726079c3894443826a13540b78443186a2e045878aa10b9e0b4c392823722b2513442a44438886113a22dc01922f20512227cca117321d5c55f444389aa04d42e7844302da113c5ca852913cd113e16987251c5e5312221c13514fe2a2416987250ece0aea220cbed0a5227ea1efc67d075d0ece38b82dd222a128a1c6c0170ea201b21c4cca7070f01b4089801686fb178ca5640b58abe02d2194c6a9212905c63678abe828f491ca3a406d80da005c0b8814686471aa435f4171867204d40b88c9b185e0b048b78b931f12326435490f7157215b47c742d5853a4d820b8c339026a13542af832305aa30e48b78b9d05a624ac65b86a921ee2b0c0b6863b298a15fc3f6900b1966173c0b842d585aa1a642af8339026a224c8e782e105aa157c26a8329067204d434c8893239e0b4c550943f0e4e25cc86786b308162b0412e86a90d110ca616a82d30abe43dc354832912e630da194c55f064f04d47c742d58d32157c26a8339026a21fc44988490eca473c16a816d07be15fc3a786b30dc20ca4195871104f217ca16ad16f0abe0ce434c813510c61fdc43f87db09aa10c45c08905151250fc160872721ee1acc23a86a90e9e2e6c2bf82632a161ae422982d510650c8e2af8135195a3e3c6194193994a14a4518414797de2fac5fa8bd50d32157c068c13524a102ee0b6844280db01b40688c95185e32642e88a2701762c8a068c01700da03440a3855f086204d419c819312ca32ec61d8cb90d32542c43f88630e8e0e243ed87f70fe250fc160826308a60cac35b86b926ba0a4a0c9c19303ab14bc507419380da03440a3855f026a0cdc0c98cb70d2647940cf92748327034419b806d028e157c26a81350d320644359874f0afe07540c942d585260e249ae41d58d66157c34c87470fe2075433483270e0e47920ead27724163b920c8c1350d3250fa0a3c55f195a30cc6558147026a0cdc348887f0eca1b84072c2c3164d0346036813517d62fd45fb8bd517e6157c348833d032250fa036c0170d520934068806d1936327461780e5192e1b3c2938c932416) (ReplayFast.packedGroup 6 0x130406e45558282139a272c4e309ca10a40e685548f23008493d47898e9216ec37b47798abe1594604476f8e921be23b3c7150a0a18fa3adc47f04791d660a884088eaf045c0c746c38e721b0a1bfc6a306fd1c9e34d84388e2315e405e870d8b8a16740a841f981e207e2249c49328e91c1e2b2856d15c11c06102871a8de7137c2a046df822e04ca361c33927651afe2bb94c88b031604755454584c6151210ec21d04e91af60f380638142018a35cc17706991ade4308eae8be317c499246818b5a4ab233dc6c70e9e077c1a682af02d519de13190e88a8b103c26c816d267a1512339c48b0479196642188571f69191673788ca8c470d1c2ca861e8be3077c9ee834c8bb3032406c81f68b5316a406e4437a9be371221ac4370bb210d42198e9e8bb3426421e8ea08187030c6bf8433087a35f221bcea3214610dc84d42838b520a0a199c3330375175e70086732a2903ee36880fa8b671f4406e81d5245e02f22d3c40d0179163613186b500764bdc27e40a38922028a191c4210645160e36790ea87a7098c3b44007800e4ab2136c339067a2f5207dc55903aa037407d8ea882df160c3a740ff803e0bda07cc18b0392050483740bd8af203fa05ac0f9015d01b62e780a10edd005e05a83d3017a005c03680b504da13ec8ae858d02dd168e1138eaf057a21822c6c58d0a521b7c4e78a2d03ce0fe22c6cca1164a2aec51481e307f109b605a940b017a01b48ae816f0b460e1434f81350b1a14a41368a2c8b1b04d4650826d867a3e3200cc01904d9042e00c810a81e30064078458380321e92049c019012507b600c81ec823b006408e41a180320682102c0190409156600c93328a8f00643bc45418032342211ac019046909f600c827c83f300640fc40058032001228dc019239902ce00c80b289df006480944d780323ff2254c0192079125600c8f96890f00647e64475803251fa22dc0192929113e00c945e85970064165444380323f5a21fc01928a1103600c8edc873f0064254439d8032403a1c7c019071d0e2600c9316865f0064919424d8032497a0fac0191f7507be00c8efa83ab00647e1419d80323d520c9c0192471064600c90f882f7006487e40dd803203720a8c01921b500d600c8034828b006486b40bd994e02d60368017016a30cc0a2920b03aa044c32286c7017a30aa0a2d1df016b00640bd801700da02d40a29525068a0b6c4d38347022603741cd84430d42130c0a8859924164db41a185c90c8a1acc3638f7f1df603f40c88193163e31f45c785cf0c4621444228eae83270e14061819d0b9e4974421884f0326279c31189ce832704ac0c9419d992e0b946584193870a4974425815f1052038c277814b09a2455a0c8cab503222ae20a8c0192a4a269c1a2834701ba130c089844305b608f40c981511916289455b8c750b9e04ac0f1833f070a17c442587a710520674277816909a213549ef8c8482a30064a9289a7068a0d1c06e84c305b608f40c981130686092c0a883890a320e144f389cf145a08dc7a584f7208d064e364864b26d637e48a8417b802e01b405a814502262c9c5158c7b0a323224905936d0686191435986c719522e5c64a8cab0baa103c34a86230cda05c642c8850828b0d142bc872d0eaa269c07f40b582e201b400b8113049a02d40a28a3314460e1428b8a2526da4dbc5164145849a01b40a2817b0d3e113c64186c7087d05ee221813511321e9c414852f065e2b1409581e309de067426884d502d24f7c64e4145867e14bc56240b58032269c2bc834706ba4b3c0fa950880db01b405a83d2817b30dc1728c2e816b01b46198921141e02d405e8385185615dc1ef90de817b02f4413884924122c3a05ecaa1025615b428c84ef185a13543228c2e816b005c0ea91de80db02d40c980bd0d3201b405a839f02f605120c0c1e708a505ee09a833f10c61fdc0bd8a29139e079c9aa417b867e04d40f7414580da02d436f8aba817b05bc05ac06d028a005c05a8963146202f42bb83df02eb146464740bd94620b6c6568c810a32323c3228c9b02ea103205ac06d030202f42bb90e10d5205ec1ce856d016a2b041d086b312f629fa1efc0190f110e7634c813510c61fdca208453092207c60f085ca817b01b40c08699026a110c05e8ab514460cfc0f7c1e323d902f60368443028a005c16d81810d3204d41c2817b10fa211c0f881ef0c8a05d4a8580bd158106461728ac083032af451581910d1e06048708c7a83230cfc09a8e7b0fee2c9c161833f03c60d62036c145002e01b427d82db03660d6c9ff8175827a1cc4396865d20161b3c2f193370e361a3428081750c8504f62f4944280db0cf400b819101a24afc358813d00da0e7209ec9a70b2a04f21cec01701a2075495f868f026a21f442381f1070a31d41c4c519144507c60f7851924122c820f7d209139d064600b819103ab0d0c993419199121464515417d8ae636d20a2cca700320d742cc920b028a15dc0be89210f4905f600c81450aee005c1ae8347068a166490581f1026a05ec0be8969197632bc5628edd0d3215b435e85c682fb00642bb86b3002e0d0c0be819112c61e920c8c0190aee06442b688df07122a220bec0190aee07ba0a2c14502e3075461d414583e2110c1ae920b026a05c465d8caf065e2b140a2833f0d9e495c65a417188ee)))) (q (q (ReplayFast.packedGroup 6 0x25b61e5846c8cd3378c6f486691bb125a66fd8e210cd238624b3ce351c5619a46ff49659e3a38a24b0c23d0916170a1bbc377087d25768d892830e9d256e59f840f16b1256615f8957844e0b524aac56d0abe2b7a035cae9183e2f240358d0e92a70414265494f85e60bd402c911891d3089c5b846dd9ede3dac36e8f56892f38048898dc0870f16641c343af892e10bc89685d9075d19b63368c3d0ac62a8a469c34b0ae20d0c2ca83a100821224214829d00620622463c55f150113be8df854709dd22ce297894e87034ffc1c048918aca15b4571485583ce3f12393c56b0aca334234ac64911d119b62b78561154d188e2938597867a2242295c4d70e3513a60b6808089030b7c4174375890203c4982810b06ea00d2246c3351e1e07221cec48d03220e72233c46709d214bc4f944e988ce1c842978a1d0e56221c2748cc30a4e298c29589c3067e234c2cc83df08ee15dc52c8fc5147e078439385c9097a29da295c4670a5e149c53184e911a624e2274ca4d08cf1ca4274852f13ca1dec458862313e2165c4d78855067e19b429589e711621ca43bd86910d2a20e423389e88cdb22cc39a91e510fe1c0c42e920b07be11dc359857713da19b420789e88c4714bc27488b10e521dec4f288b30c4626bc42a833f2a160e144f488bb8aee0f7a311c52f09d2165e45887290ef622cc49c44678ca6165c23344e98e6a1ca4390852f09d222ec19e872b110a1fac34b851d23ca156c2b6855f137a26c431189ba917713a429789b30ada1a5c49187210e6a4792274c52f0e6a22ec2748953067a1a5c976855f0af21aec2bc8f37118e0f7a4a9c7210e5622143f581b30a3a51da274c8bb0e421cac44287eb0a5e1cd4394835d11e21a5c28e92ed123e13a43de85170abe15ac5228a35030a1abc1c982db229a0c7c84944e98e421cd434b88f125da13a49da48bb8a5e22ea4a8c65304fd0b8e1c282e2929f149c50b48bb8e52150c45d85271272285a4a5cd5d0a21251e0f18932928b298424e8a3c92830f243e64803845a4b523dfc2371fa112de2bb84b70b3219f440145738f7e04ca072c57301c924fe90588c109061764401493b86722f5a49cc57907bd24de1ef80cf118116a62d585a8926b2e6431b8b9c919f15b44674933956207a45724927924e4d1c8448c5c91b74bcc46d47c58bb61f12382c3370e090d961b293ba873b12341ce49318c92508a05cc649017105ce0eb8172925f1a6492e4321896e0c8240bc57520d90da61b4912889f313e4254441d8ae6107225dc105097512060188480891b177c40b43638ae60d8a08fc6a1023d01462468050925b0b64a9a49298d224892181c69506051ee63dc94ee889f113c4334927955626fc0f48ae086770cec19f83371361248e1a089b2867726cc19d89f892430cf419c8be0923f145c29789fe8f2b1c643ca93de920b0dac1d1c05b0745029e1b594bc80bf029c02f49038aca2f0a480d2cb09ba150247ec56d0abe2a2a47dc565177923e62e5807e91ef4eb4131877891eb15945da424d868e0d14126438f85e20e3ca1244798e921c6c08c847891e31ca419e854291d723ac54d833f17b923b60d9882891d70cdc19d8aaa91d302e4a13942291cf13548d648db8b2a0a1c3a786d70ab10516019836f0289235e2b18bb891ab00c421448398a5e27d205fc22f017d20de41c856f106d233e2b589b6919b145c2978a4e9163149c45848bf8a4e22fa465c527178523262b2856d15c923067d7920a917f145c5d547ad867a1eb245ed4e71cce35dc7c548b98baa103c33b436d8e721cd4584421b8d5612cc13f839306da3df48e585df043522d62b28c5c87030e042d092ac8e3f1c7438f48b18a5e27ba456c71705ba0b7c453c38f20e122962b2856b1999228e2978a1a91430cf41a08aaa91370d0419e8a7c91330d0419e8aac912b149c5df47a78a5e1e9a448c33917b5223e2b2856b174122262b28bc091070e0426e91b32799220601884df0f9921b6102831890d31c64934486785e60be4098843e90cb053417b486183be076c28748558ada26ba425c2f305ea0504a9940ff85ba03fa33bc2d30ced21060f391ee8e3f1c7c3908bac90670284419483f8ade28f22abc5710aad20f6520843914b520ee41d8acf0ac22b7241dc56f0ac6332241ccadb0ac22b2a41bc563198920ce0958002905f52040bf8595255920a619e833917c5209e27081909047016c09948218ada1594541481f85a6151240ec595074215c40788f110aa1206e2ec85c88aaf1c542ca85570741012ea4b804b0379206684e92e6875343b41d4874e902f0e44a8d4815920e011c409c6d1084d204608c8132901f015402c81bc901b166c0b7480b94fa2c040b68b12900f0c34110480590022ec4a8a48038b32171a400c5a11ab11ffe3518c4689431a5c53b4467872612c423384a1228e0ffa3f9c5171695045e08b914c8fdb1c5c38a8311022a51ca3f4c1490f951f962b28b608fbb031c06d84ca87df0324208407587de01d495b47cf8a4e145c62647cb8322177c16547c58bbe199a3dfd15502311ef628b95028f7726fc0508a3a8f7314bc28b8a4a8f6f01d420247ad86722f7a3d3c52714bd1e9634a840f02da4a5213dc34104f51e86019802104610e0626e83808f3b15942b58b348f330d2c1a484ae89830c3417a44af895e) (q (ReplayFast.packedGroup 6 0x34cc69a8d2f15c600ea5e7d1211cc524ae6348d33183e24ac5e44ae395c634ca4c6c98d179126a666e8d33183e2ba45e48d0f103e33e22a2caed19fa344c2a28ce0931b34cc28e8c1e92eb1cdc39c8bd8923b1a2c34286d324fd0c9e0fd832691cb26a4472891d12ea39a44c64367902a0d9c023481397623b84449470b8e6e1ce43858a8911322fe2343c68710261a2a441d36911052f2e5218a75141a0e143b14bc18e2a482c2cc867f090a142a510ca210a523192546c017079a25921f1c017098a0f341f147b78f6e07a46928a8d1a5527ce49091ec8f6f29ec3db8a7491ab39aca7480029173165433e429b85a61fc414d46bd8af223e42e2909d0b3a27ca336ca93171a31b46248be51896316c6388725117117de2fb8f4d0b9e34e2272d4eb12c90c9e35e8a20853b1ce430c41cd864e01c42ca85710bb2139414e855111aa07321a0c34115662e346248c5317ca19b462d881f18e1299e5788aed034a2ba235ed3b91486271c35e8a6680c707ec9dc834100c520ee69e8ce717a6340c579883b1a32207c6144bb98a523482386c70d11f109ce0bb827301a9188631089f78e721cd46134621924252449e9874710fe3f043f8884903d2188469095131a5122866398c69114231b24c5c98b283126ae5068a7b13ee28844888a78802b033406788e511b224f44d489ab0db20052419c46d10652e5e4608599172d2ede62d8bb5827e31925d8c33f066e2a7a5d6c4d51131018e5598c491652018a5d5c4e123b52e960eb818c8f474454157834d00661e8a4bfc6a30d3a339a08ac035040a045428541579a8a1d3a0aac1551dce37240ab8f30893312644bf4b9b8eee3bda054c36b01512e6638c854906ce1e5421394d7172f03649564b93981e2d449cf86231723541455787a6971312f43be4adda6564afa4d2d47522aa124a202c405134923362f691fa8f7b1ca448f8a4d0f7a150c68288cc84fb11dc03f8ca70b42137496c827c951f089401a87ef0d0a1a2c369826e903b4bcc40e477b8ada157c56e4041869616541d0857106923c4402045238a461dea46bc8d7151d2e1e11d900a9703225456c91e496fb1cdc39c818123d2303254bc7390a2f145c2938c0283031ce439b8a8317b22a5c0c08c08912b1c74390889490731cdc39c85271811076e2d0831703b64ab2291c7370e7228042918c008ef72df43bd92ed10711dee233872910fe47943b2871d0e421dec2cc920b20161acc27e8b8696fb1ca42ad86bb0a862c4c3bd872112e123c613d85790d7623c25bdc56518292d562b28c1a957f15945ed42ff8b2a15c455f82fe96a71b3c2f1920b23f514be2978a18966706a40044b2f8d3a1a846334ab995722ca40f48ae696574df484541c9a786298c0e44b2994422ae45594a6381ae09c478748a1834a31c244cc385254a03a243ac72b23ca221443a88a114c62262593c33d287d2c8e537851919f12c864d080c302ae038a195c74721f61fc41958be49627233467b4b09847e055c6b84afb9a6a3e3c6344aad955a29ea572c1d303ee172a571c263183d18863108bfe95c31eac89c883495b70ccc05680c50fcd248619c833d17c920a62af8d188c4331245d4851d19c917a62e78621232617ca20fc82912421ad43d641618bd2058420f4abd957a541249dc33d12750f8e1f190b707ba42ba1f1c3e307b24302562d1e51d9e4352158c6a9211e0ac434248bfa5da22fa560c07d0d4e11d42a44abf8ae24dd2100c4b10d52080255ec7a70d424a6a1a0c341067a2aca55cc1e503c6319255bc69b0d323372557c5cf26bd2ab65e9813b1a0516262c4869b0d3e29b2555cad117fe2ea4665830518912a2e16d843f02c22a2a491c33d12452aa69b092791a712a9e2fc9195070a337a550c83508010a16368828495372f14573863b1a152a4e39b873918252a3693c8d20946728cc51c4a8b8e2e107c21f4a898e6e1ce46054a838e6e1ce46084a819a7a4d9469a4a7f97a62bcc68c863b185129de2b6855f1375107e20f908e94c7211493c47b7a4f229ba31fc3c106d61edc31f459f94ea14a469244238846167a52cc3c50bc6397a529c49d2149294634e86a10d46336a522ca7b0a5234aa51fc69d0d4234d251cc69d0d4229b2519c69d0d4214a468f4a2b8f561432514c031128127ee19c8341153d0f9e4fd83e707d242124fdce0907c6380a4f9c7e725cd27b6097813105da14aa3e6d10d00621f324e1cf3d006210b2419c833158926f64cb8016934b259400b4833990620cc51948bd917a35b24d1c95b16e1209e38d9443104d120e9058483118126762968d968f2f1e5c6ce46f3845a176c37943db9aea35b41ed8e6b000626740cb8ed88de74744379803493433c7c78b8f14933b3bac1ed8eec933336241278d8a932f265c1f383e31c65265e70f83e9216d264602d8ea70265262e3a486128fdb176c3f649878af60e6a4c2c13b047d25fe5188a23093a28a245ec29f04a222f224cc49914ca126c51c4435886a339224cc499093e29024bec97d1bea0f9c825497d87d20f8c6f7437d8d9e0df24afc79b0c5a3c6a158c2b104dd1a1e3438689013a08924a6c2371179250e02d88109227442c90b41ed80b244c438d81ed0bbe08c246fc95f1286244c46f8e69129925a67098e3112d125ee34e8a7692f32bc4613863b1a2d25de35783912125) (ReplayFast.packedGroup 6 0x1c641d98e7d00fa2b041cb8660807702d43ca803b103e4e2405a82eb04460b7c3ca818f0e2e0ecc353891d0e96156c0cb855b0e3e0a9438f8304903f02d440f87950075207e38b86a7173201f23f9c2bd1cd91bc623386f082774f3c1b683d318da31cc09d8c7087a7004c54883d28f471a743518b3c8dff119c5e88c7115ae2bc20c0c71f030102d605a807e882b294413d8414816b02d437ac31f10951516160907e8077119c3c089f727a609ec47283410ac61bd4544803b10761aac37f93770a8900ee15e803b10fd065e54987a3059225fc40f82bd03363a5c7d9819713e51e8e59f808706fe2a1a182c40b04f61cac44288310f46241c359830523ca00fc54143058d3a1a8c6648acf251e2ff2152c55b04f61cac4458765060a241c35987f309fa1a7415243058e5622143eb855b04f609743f9869d10d60a964ba91e4816b0dec18f8ecb025252fc4d48a7f0d563fe423389110682158c9bb8305057a2b7c75682a5154e098c05a8a9e954f3a44553906095bf41ec74b8aa7881e21d253fd4bf025211dc164846713ee09ec48883411076158c1618e9710ea15847c749a98bba0c7c76582f300b22042463c27b15b229fc463498998462a7c5ff806d17c9231e38f8a9723c917de4248207844e081c2fb487595be0284665485d93f620dc4d44859846e103c0508e8c8fb7429c97442938ada231a103ceaf131104ee15f86b50dc221bc438885910a6081c7d18b7e80771d9401d86e104c61ad4611403b8fb62174149803b0275158e4fd8562856717744a1807c84970acc125479f8cb63a6c1118a5127122b2443a86f115d21ce443f884918061e7c5538d3490eb2b24528871f1aca21d25d8cc0118522f4c1698bb0980330246368be5180231c2604d3cf00260b0c548819a8f3f25fc56482c303360b243cf481f903e2aca602cc1116e529f61608a7c8fa72ecc233892b0de2301460e87d31a5130160f3851307f233f2047c08f18072d8c2898b4c97f31ba47d448a789ae229a5d9cab307a70af41e94705978a34943828c1c86db119c1b68b71163a004c34b8812973f2d8c58e8a87161a021c7364aed88ce2e346368c731f4631c2548c46713ee4f3c4f983bf0b09207e5f28c4918e60afc39c837e8f3f1e7c4bf82c3103e079c477849d0a26330240fcbc51a4a302466a47d39a4a0b5c690478d8d5a1b1c37b865f09661beca4387d30b5a1d3a37bc6c70c3a1bdc083c1070f19158e5ac8a870ac6207a10dd0410d56194ca14821a87a72a7c54883d315e12a265448c26903f2d645b88a87169a2bfc586881f167d2a265448bd095af2a24613463b96b22a1c57f863b1619151656b8e9b0a892b5e355938328f609242a246f595262b7c5688ad7153e2bb45488af109aa103c3918c028a8b0af405a8b9f05a62a2428e86f50a892e7e5cf851517652a2668b8c051a7102d66118b7f18262ffc6138237081e028481c80b51d191bfe35584bd0ca61bfc8fc94290fa6554c208481396e22bfc5868263102511065498c5b18d22c745c68c6d18a62f9463984d9044e110253fc6a12709105638f8ac7027f1cac8f288850e6e1c2439c8a89108a03a45fc406f80de346453f93ed1a5501be09f869d00dd04fe56c8c2b05861a7409f819ba93a2a7a09fc69d15262b6413d813f10fe3f040cd841498572d8c5438b0d010e309634e8e6c98232dc45b68b0d010e0032037ca9318b62acc6298be518ca312c0374181959209ec395888d0ffa06048f2869d0f3d2aae5558c26981734646398b731a7630a45e98c0515e5302611b80a11d1130160b6870497772d645dd8d131826345c11b82632061300e2ea8676827702846704027846e04ec0134c01857e0032343c2250d0d252e905859912952fde206845c97e7103c7f64befa422075c9074939819624e2555c90915e213a468b48eb93ee301c28a82c1002e2fbc8dd4305984e242453c8af1060a345a05dc8eb017524465558a4287cb309c4848a7907ca3402414c8290abe2eec609891118b52fc63a387fd06ba150c67b845317df12c40f0847297d708ec31e4be9970e12925f3c52918c52f8634e8b26976f26fc53483ad14912aa639b8739140124fe2bb893e95033c8c34990ac8f6f1dac43e8a81108e2aa45db42e1924228fc43e884705c2248451f87b6976f307c6978d330582003245cc57b0b2a22e42e249119222345a5d8cc291a56519c69e48cd8f22007c466498d952631a460f8d2f1792263469993b10e4a0b4c8b9413f827e2ec45db8be4827f2a4c009813f0e8d2ede0098bb715652ed660e852517ed02a6054861285c331a4636927918e504fe3f88ae917c204fc5da82e097c32b5c2898ae6827f0b8409f816d01022f12170cced0a26342a14dca931a76340c6148d3517a60b84269829a85c32bcc6148bd305c234625efc34b01b92f7651f827b1526255452283950b3e216e42d887c97b33fdc5cb46e9a3120abc5eb46cd8bb205dc73146bb8aee1aea240d20b0b32541c36686e922f2156217ac57905ea1204a0d47b790fe21243db89f295c733746998d2f15c6415a385c7090e1515162a28c2297af1b1c0ab4ae9980e144c60e476198462bb468982e117991106169844081772a4c66e8c1f1a6a2ba45e48d0f01761d825eac9f716a2224c43f885710922f542fb898924f234f46d78ce697ab))) (q (ReplayFast.packedGroup 6 0x2e948c482c9057e0eca14ec19f03460a7416183d313f600ec5f78955279e27dc87d42a58d7600ea14ec563034700440cf803b0d9e482c498890704ba068ca199403176a0b0c3b4419f802200ec23385e30d9e482c5c38643294e02e44838f1b04ba04ec153819f2866500c161872125ea1da44468c550ffa0d4439f8743067e2a54562849f1531067e23386cf170e02e4905819f161e14c458a419f8d9e482c498890704ba067c57c853115e9067e390872b110a1fac8678b070a622c0a09dc3c90d9e4d6a01fc69b0b49004601d8011172e119c09d401184f600fc0cf80111a762f4c6148b7318e616143894011833e00fc13d803b03461a7415282a7278a02d454982bf053a2f945598c5b02da00442d890a4853b00fc0cf81a300760a9415382bf278a1a7414e819a854b067c01f81a30d3a09ec9dc82a517ca3194624873905ab0afc52942a5807e067c0d182c300761a749dc819b03b60a7605a8a9303ce27ca0d1cb63161a2a1c0438c251639067e01f827b0076067c0d1829d054e2a0c19682a510fa235c16a8592865b00ec14e82a7007e067c0d1827b073231ac5978b8b18b22ac45f1938b02da0b4c44287eb10620cb4783825d0816011a1ccc8cb05ab1c843b9429d807e067c0d1827b0c0a0a7415287f910fa1ce460d8be310822a72152c8872716348c6108aeb0fe631aa14ec03f033e068c14e86a3174d0a7639082d4834709ec58d8b6115fa2154542419f8076076c01f827b16fa1a745c0403f80762fbc01f8c0b00762fbc5498955174a482c9db86b30592067c14e8bd9057e068c5938be5171a2acc62d823702da3e9214eca9305273e3c58e419f97b225fa01fc03b17de09ec14e873905260a94248803f0ef6067c5ec8a5123c900fe14e873924161acc5f7827b0d3a00fc96f42a58b3219f42e4429380760a7439c8bef04f60a4c3bd819f054a2f648f282d58e5622343fe94710ffd0a965f7877b0e7209ec58d8b5715fa2a140b680810d761fc43d18746852700ec14e873924161acc5f7827b0d3a0a4c01f82a3857e21ca149c03b0d3a0a7439c85990cfa482c3598bef04f60a4c151857725c2171a151c03b0d4e17742cc92ad018a19f490586d10b9213241f58860853b0a746108b0b17c618e49c5429d97de4f0490586b304f61a7414e873712ea303458282a316ed0a7643e8887053a4bd45ba82bd10e50a765938b0084d32c3454f8c1d0c2230a45f281e7088d083e57f8a87163a13a45ac41798e4204fa01fc29311fa1dec390803e811f09bc93f80fe80d7241c78d8649055a245a01dc03b011e4c9436486e922f2077c11d935109520d34154806b0be20db4820864d271e1dbc37e863d0c821db49b495510e2a379c0a0826880d74c940ef834d05521ba49a8846722f212a42bf86c904f61654035863b02f2083c14dc64d2739083e00b820f044e0af416a8515180d05e64bc8908811f00ec1cc8517011e0a941b6408f873200ec28b827b0bc61b3c5c38be90c861bc432483c107da0f1451f826b02f2023c14d8c2915e631cc14e8d2a85370b2415f829b0e72356c3358bfe853728fc009827b10fe2bec4249209070a0a6a135c5e309fe445413594d9005e139a28bc27b08ce178c3678b8717d2145c0bc8ac90dc62a5c45f46f192be198a371c5e30d1e294432485808a2f33cc047869d15b2145c84887ce873300ec23b83988ac7119c9e789f7150e2c742b6881287330b241cc846723122e9420a854512aa27dc15f8f8f076515166148af31a7a31cc68c826302da0af47d543b395662f9463883b318b50e662f186cf170e2fa41cc86430c92257a23ac5d1084b089c9af441b98e20afc492441585922dc45868a87010e2d641d9c26302da3eaa1ccd00b0b3a1b3c1d085e317d62e1c1a686630c860abc1e08a5885c72cfc5ac8b6905c62dc2181c5d502da0c0a1cbc5d10baa2d920b8cf4502e23e8a1c8c4d52741099e2338b4d09a6099a0d1c9fb19c2068c69d426788ce2dc45b68aff04ce2c321a0c2491d3653f2182cbcd01162ea2158c4d509a62b4a0d1c1a30ec10a6e6248b3f077e2b42045c385011502d605a8c1c843707ec7818f9a832f079c371418183ce2ca205acc651a162d8c573816d0e0901be34f85a4807700ec0c0846700de0db400987d280df01bc08980b505be1e540c781810076119c3b582dd04ea01bc13d87191bba0b2432d844117760a6c4aa8a67058223ac0b68fb6830301bc13d803b016a0b7438b83b302c20ac4210841b222a397c359818115b2231c5498a3f08822c9c14d41819fee01be01d806f0302119c9dc87d306d90606037827b007602d438c8ddd07660b2432d831f03021e7c8108c0283030c7c528865b04f61c7c5648d6523c901be01d80b50f2a01bc233885d0682158c37f82bd044e0b544c4406f816a1e5413d803b07660b2432d831f00de11042a2829a80df00ec05a83b30f2a105201dc0b5007601bc111822f06f6065c233821b0301065ea8b8a8a80df1abc16f82dd0e2e1c64307861307320e441c98475087e44e4330809901964bbc43c8680807702d401d8197044601bc182904122f222b2182c46703032ec4602406f832e088c01d827b016a0b7c38b83b32a2e1a9c48e8191084a06040374197807602d438b8197060a0864820430586da119c152c3d30de1065e16f82dd0e2e) (q (ReplayFast.packedGroup 6 0xcc18f8c0f0682288403f950708560e3405d83371292218c3f08161060a0aec2cf416197920aec697411da6fa425a05dc33712922db457f8b3f16b22dc41cb872505a6135423d40338022022c95f848100664c94364859d069a0aa414d835c806702d4037846700660474015809b0036025c972898111b2243ca478231130900ce037801108ce0c7c0458751016a26349e980bb068200cc3d082752a4a081c113842b108640341c687df04c60f9208ec06f0022119c18f808b0ea202d42a1898d27a602ec1a092bf10ce10b4a918141071a0474098835d0f721af425e82d7035a10d208ec57905ea015419940b580220c7c045806f08ce1aac95f899b089e00cc0188021114e329a045c06f181e119c04580b5023a0584a038a81135624844958179030231c423a8b1c830307a44f941799a5211d45b14161802201bc04580b5023a070c23388291502303c4908bf0823b00442bd831f0fb20dec35792cd023902d6008808b00de119c18f80b502c2266c653807f0302219ca4282c9148a05e45f2841b163906061e3888082f318844d5416180de02d41328010816b0044045806f08ce0c7c05a899b023b113c03f817b145102d6008806f08ce52cc60792bf038602d409781311242252443187f71626150c35e81e108a5022e0378467181e0c7c1a0811d1502022ca038161063e196c1648f9305c105865b68aff161a2c745ac8b7105a60cdc473408b81160c7c08e801100de119c32d8a81257e2f649d2903f088224847b6907f1052099c1618aac8117047403784671502303c0b093c914420e540458a4517960b0ca4e953082c30474008806f04c90476008806f08ce303c18f8829279e26ac490811d0af60dec9f2844f10c625dc4288223180a2bb44f981e91a5634946948fa3178904760378011063e119c49089ab279e20a41a08c0f017604740e1899b10c605ec428821d13862bb41c689f303d20c9208ec07f002201bc95f80b5025e04c423393cf0cda20a460789f303c21af205ac31f002250f411782f480df004403787510cf501be05a831f002201bc2f186cf170e04743218aef0792113a037c011016a070c18f806f1526266ca03818102f20584170822310cd05e632d940715260c7c5108395148a022c16194fe81172db45868b3f066e022a037c31f00220d0405a81c300de060432d88b120ca5412037c31f00220d0405a81c30302196c037857b27ca05844338223112a2af2037d39f007e22c44598179066e09a201fc06f007e2d9a0c0c011016a0c7c2ee951702f61a9c22781810f9a15220e1c939241d02d600880b5224615e403f40b5816a178c3678b87094a190c37883c1078a09aa05ac0b500fd06060b0844e816b0c7c00892bf0d1e1a9c32d82c9016a11040e1907e816b23c4291403b8d82131a008c03b03b600ec00880b526da1b240c0938f194d060601d8011016a4db48bc84a9264a16ac1a682af26a2119c1ca89fb181e15fc595832d03022a6a05ac01100760dc4233829d096e07ec05a81e70303119c4aa831f174a1ba41b681811765079e18f8be5141a2a7c15b81e70256092400f8ee8853b0dc423389fb181e0c7c008803b174a541c215839903f602d415293d306da0a745d9439986e200ec00895070856119c18f920b0b32483c9db80c5071a119c5d286e927a602bc05d86ff04c641847d68e9120c614f443a438d97fe308c5868b7f1826309c11b840f20850dc600886a517ae1b1c08682a9055e241c30e86fb0966197a196c9fb17ca2a7c30c8c1c84531c9411b82291d5d0c965e28d2519aa342c6948237081e098c817418183f606047c88fdd02da0c944b98d16856f2f946118b0d16fe2a7c0f387be854b2f945ff8a9f1826309c0f38bf2853b07ec0c08f9102da186462d42698a4e4ff2107c2a70025068e5b1852913c1067e8468a448337515c66a417d8746548c17b413b8bc61b3c1b894a681cb30742948a0c817f337c34f8d2c817727dc5b68aff161a2dc45ac89a30e4a175426a8676802713742d09515056e1b6429b84892161004601d80110026435405d80bf023a119c4fb8a8115e631cc30c86bb1a5502fe05d801321aa00ec05f8bd318522bcc63986bb1a56065c0b4816d02fa346205fc03b002202ec3ec801308ce1b3c90592748177004c008803b017e31cc23380bb023902fe00990d5002200ec05f811d08ce27dc5408d3d18522bcc6738d350ba21864695920b17de1acc3d28d18817f004c86a8011007602ec23389f729662bcc05f86191a5502fe009803b002202ec2338b7324162fbc5d282c921d6151205dc5db0d9e2e1c78d813b0c85004e008803b033e27ec05f811d13ee02ec5408013163a31c463486bb277a11d2009c0bb033e02fc01d8011023a2a044fb89fb054a09a400987470fe2066c57f820f01ca020205dc03b002202fc08e819f13f602ec5598c7118d231242b7838c817702fc0cf8ab70076004408e89f713f602ec9dc82690346066e16183bf0335068e9dc89fb0e8e1fc40ed820e823b178c3678b87294d02ee55b89fb24162fbc35986cf0f02303c05d88630e8e224c43787f110ae2aac98f90b512b502fe008803b053a02fc3ec86bb286502fe0cf81a3053a2acc49e89f7002200ec624832d18ca1274a1c86950c9202fc017822d088a0472196c19f053a2c740d1803b17de) (ReplayFast.packedGroup 6 0xd720b0c6ed0385010603a804102c2016409988110236176c9384273873e101a0b0c07f02c209f402080750f22004416c857708ee44a438d8baf06ba18ac25888f923ce101a0b0c07f00220b2413d82d900ea010413e816106964384088868f0a860d745898477058212c460790fb08e629dc8c191e704e505863c883632252058213ec01104fa0ade18683b083bb178c0ee871a84fb00440208075003e0b6488a827d00fe234c15d427d83ba0582020c07500220b64020805905e204cc4a7811b06210106008827d00ea0adc03f82d90082438435788cc856f09f435482b684fb01d4008801f05aa007417f827d05750bfe03a82d50236534408c94bf0592177432d800885ab01d4a5f82c9003e0b5432d82f5a22a002216ac0750266016c3c882af00fe11dc15d41a983524a9a157d517032201f2149c02b005a17b203ac011068601d20c9c7d9194d01d603a807e82b700a401684e680eb11dc03a815b06f60bfa054c6af055e183a03ac075015201fa0bdc6c9264a18f4321864d0ce5034e0c9829a8153056c23b82fe80eb01fc008827b02f6056c05481dd0e2a0b6423b834b069213e45d28c0f01a60b24671943d0446150c1ae8b130582192431f84e7005205441498781082a0b5403a89c706fe290a16ac35d0c924c1c2048749247e1c3203ac64900ea53849cb4293949a247c131905e815302a403f41dba54e013c0ed40a982b6004416c847701520bd417b40a9802205ec0ad82d7015211dc607827b158e1ee4526871d0d2e4792054c01105b2056c38a847705aa02a411793892a4a20d41a4817b06960b5c47280dd09860c1420b924f05250c1600882d903fa45f441943038d56194c94b40a98d5602a43098219229d0b5623b815b05aa0bfea1e82f58f42155216bc34b08ee1c541b9868b0d1a1d243a6861e85ab056c23b817b008e0aee6078ac70a863e3c58942478d9a1722023c373008d077680581dd25f108065088a1d1366286c50a830313f10606a8b818083d71c5416c84930c52091a0d5cce119ca2cfc62482d717fd056e00881ab0576056c16c871b0bc64f1c8df943d00fe11dc1a58349050e10bc118801b00aa01745fb415b857606ac00882d90e3650f489887a1046217b4027805500ba07ac0ad814483d70c8410081ea82b7056c3c642bb80fe0aec143801106920d2c16c91bf035650f4a9193c70462006c02780dd05aa130c170864d08110b864b6801685ab00440d582bb287a0b6438d85e316a209ec23b8c0f04461734358874b0ab61ef49af8b22857701fc0d5801105b21c6c23b943d22621e8411895230bda013c086865b254e07aa135c36b02f9084606293ee835706ac03f41db827206a688e80c9020206a20d5c01105b21c6ca0a801105b2177ca1e85ff0c0608bc0d592a706b906ae09c911d019212fc0d4c83507fd064ea478f0b0326172a0bdc011068650f41089114822f1d340b7406b89f61312008c01103b60b6c08b92d504d60cd40d481ab063e04bc03593ff134e07b438a84df02f60aec0d99123050a0b2427f865b1d490aee0088117134e01ac13581db05b60cd40d583de854b1404200429d8a02190a0f5c661002e25940f589bc83b7004416d811703b60cd208bc06b00220c7c16d89a72276520c02c8211040a227438d81ed0bba045a0c3c75d1be2093c70240f193be12744e8406b80220b6c4d3806b030e4b540c28575066a084c105810b01e24d64982868309f60dd2133c2c90c69061e0c3801105b61bd20e1c6eb0212121a0d0c6c70c3a1bec257865e830f004416d89a700d6099c0d0822f038645340c3852a8527194c25784108387099c008822f045a01ac4d382ff00fd05e615e82bf18e505c666e8d0f081e34ca0b0c5e30d9e129489e8642828b196c14e406b8022070c03582db25aa269c3d0826b029a44a4898406b8022070c03592fb0d5615e415292dc80d7070c7a7801105b6070c96a905502f246044d3826b025e053426b816100d61c6c0d981450c0e4afa0b0c07f00220b6c0e192d504d60bc41a384db059241540bc9181134e4afc35386070c16119c9f093c3129206a41a2829302e2385415e917d223a3d5c0a880c9155a1b640b0429385262dca035c5dd0d4e1b3c035858085230cf4148870f28e10ade870807e855f42fc33042a58dee194c820429da54e4102135c011063e520a134c65926c1099e6788010840f4f0c53187b282e3119c636817118e5079e16d83351e1e03e20b8cc71171a05c46248c71081e316a0edc31f290644ec02c86de8387004418f913b05b6520c246821100b222740e485dd1021058636e82bf296e41dc74b843d20f900ce1648e15180900460198011070205820c1d1311aa105860088161006622e403f40238aea060c01141818da61b4406e417985ba200a0b0c011006605840c084f502f106060c08011006615d43a581610d62175c03f41818022058401985750e961a9c0bcc07f1c021684441416188ee00ca08ec7db040d02ee9e48d1919960b5468540b59a4234d466e849d057e0ce4852408b97fe304c60f82e5184d01be9e48b6d161a2cfc4d192f116e100ee4bf8b3f16c6021c529403380220c7c037846701161d44019899b016a4c942f882830b560d3406382a903fe00ec98a87e723ae400a01dc6c9007502d6037801108ce022c3a880b5023a))))) (q (q (q (ReplayFast.packedGroup 6 0x17ec03141dd8022004c95f86ab0d4e0b6417b812f069204c48c482f3061a4fa440e8f4f03aa1af20e6c64d098d067e5a885f710fd063e4b286eb08d905862f1832903b9046ea0a927080a3026c03140158d4e0052020c4d702150056a8b8a8e802700441a1801100260054020805121ba004415b801480a3176c408822f056d010600a801105b2130200ac041002600549b686c9189e329a00ac01500a20504a9980150082004c0288075290a050400882230236073403a8d3104f6063c6078ad910fe21243b281610d66529c2e685f30f4e0e520b0cad9181e034c20a94451489046e0288041002601d400a94850282004416482d905020d2c9058599050e062449684850236187c287938902fa0f1c3168139002e265c4ce8e8f11aa1e5c11c40518082004c05c8ca700220b6400a8013008208bc37995170bb6204406580c103ee238c96b8919282a137490586b306f625ac59388dc802b004c02080150d92313c020936d194d0056a1e804100220b6400a948d0b420ec48fe9124802b01442e687150082004c00a8075181e50f43ab801f04ea34c4008827b02c22b6465383c7248a52a4454813300b61004248819f072a109420a419fa11a4fec45941618022004c02082d9129612141d84051a87a00444088053009a006c0098041002a529c36a86d70d66519403a8c0f003e09d469882c904f601440fd8ad917be042424892df033d014600986d700220b24020859907622eac28783c700a2002208ec29d28c901d62f186cf294d018e04b8008802b010400882d90026505427080b90bb650f409989430036184c3a483df194d004e009917b002650f400f946e8027004416c801500c6005400f879100ea0044009804105b204742b985ed0036013402d805328ca52340b083af04010586a8381fb02c22a343cc840882c30d2c32f81610f320a943a7420180820044009834b0692541c00a8075023a15cc00d80dd00b6013426182010eb226f2100c04124161acc009801106960d24a83801500ea04742b9801b01ba130c16c801f0f2217b4a32948d09a2014c02d804d04ee197c0b086ed171210040f0855b0a0a2d44607827b23da0354100411d802a1e4400880410026541c08e8951079a0ec4134830b284252a441142698f221aac133861323fa199a133c5fd1285047600a879100ea01040088013069644bca838429023a4bec962857c823b00441a4801f04ee010490585990762121408e91250615047635587910ca61d7c48594610a2101d6008804100260d241a580151e721a94363854d2416007c1598ad903420ae4a45827b0946173403a839515261a8421281a280eb1e9c459813f0d425274113922a8027005400882d90026018e178894f0635004e1648015008201d400980630cb6007c2b9827500a60022031c075002a010408e8267194e09fc031426780ea303c020811d15b200543ab801f04ea1e440fd82c904f6198403180a907261c5491b821b048e4f3c20a8a450b3e0afc0a183b308ca4b2431b4247a11a1a740d5421b8efe054c22e4063981e2b643ab801f04ea1e440fd82c904f604a4a5f842d19c606ac20a832700c6066c05d82bd26ce2ae42078fe48357186ca82411d8b32120c123407585920054159801f00ea0d8c08e40758022010400a82b3003e01d432d82c90eae06ac133877f05e906ae51981fb05923c0c10d8b9f1fd2202c160908c823b196ca5f82f480eb0b6409e834b0b32046c23b8285222a187c1d884270e922f0434540158022010400a943d0446073403a811d035604fc3b58395181e2b6413d8aaf0b3d06ae0088041039a047456c834924fe088c13d84a30b9a04fc1ca8a930d424d7a09fc7a70a6a541208ec7a1002201040e6834924fe088ca83834b05b2482c2cc811b0d661b1c7bf861f22e212149c48b512a46156c28783a7079a12f42e481e103ee03f409f82e304d206ac5908a5d14f20474506426999ba2c84537413f981e2d4413d91ed114614bc38e85e880eb0104008801506960734a1e822f00ea0304a4781f7223a04fc4cd809711c2329c29386530f2e23ca09fd517005a541c16c920b0b32044c18185c903fa0f3446f86eb12c9022e171808b2a5a089c1318268811f541438e813e802b004413d8041059250f411180150cb60734047811b14662f7456c87a7211a541445982c10b9e35849af411b869616642bb861e811f004402081cd011e046a0e6c31703870c3c8b8411b9592294413d8bdd10722e42047c599069245c4047830f0a16143c16b853711810056a1e8011059201040e680750386026c04e80c10196545c48c81f7127e005456c811a839b0c5c96c87e8838750f4008827b008201d406080cb019e25aca8b891912de23740fb88c10386238c43f87652a0a149c31b89948387004447280758f9601d4165411ba11a3e3c45940d3a11a2c9c4594075824e0d2c0c6404180220d0c03a80110082016417881331022046c3f69270808301fc03a80410f220044a92834b03864de408983a3039a1d2436493250692034c1ae41cd8d924c943a591090f121bec326905305c1070e008804100ea0b6408981cd0386043446641c380220b6403a879100820d2c08981cd22521c6ca9283490d56070c099802901ba130c1ae827d0ca6185213ec5fd03fa0e94829841083871aac02d86150ca6) (ReplayFast.packedGroup 6 0x5405480790182523c88e804b1c2a22bc29488f28097266c32994108053002401481410026012c2ba855b005200440048015011e02a41a4822305b21e840c1817d09ce0d2ca8380bb016a022c0668a8c8117197c257808a816b1dfca4b82408117197c20085010e9e1acc09f808b124202d2065cc0f033e02d60b88ae2809700a400880130012005404780a905b21d2c15580510f4205fc096818302fa012c2a584dd0e9e20d4373840480530044004808f069202d4014834b019650ec0a495070bfe180c06e80e50272493c20b40e58f8a033625784088197004c0088009002a023c054807e816b004c04792fb0aea00240088015015202d406580ba816b0044004808f002608b416c9055114e1f2c1ae40a986924acc16c857906964bec3d08141030602a409882f1046226940158386815315e43e882ab00a2152c22140938fce4f8a047c093002a023c00482230152156c09f892117a902a60478015270d024e047801504ca004a047c0150012088c008801305b2415404980a9025e0bc403c80c1019a033c88e92b30db2132c18d94750e9e140c283871b0bfe101ca08803280f30bc411682d90f9607b4a3a8079011d02a60088009012600546718013044602d43a4855b0aea303c07a802901ca50ec09381490bfe05a40d38349224a1d342d480fb020202a4490808721f651ac19540a999c602a40d540fb821a0b24043815514ea283453d800d14f103960088013012602d42ba874901ea03ec018801500120b6482a834901ca045c2ff81a906b9045e004801105b2004c82a871b0c1a049433081b50efe02b4a7b80c9154103ee009801100120b6482a80150c12180c0fe871b287604941a480e5036a1dfc05694f707dd03d600880150696004c004822d05b2415405d84d70f96146c570860d0cc20d2407282410efe53dc20040e5a83e2f3a05dc097018207fc12040b580260044004822d05b241541558041024a1c6c300874a815323b449d8597083e12748624093801208b4009801105b2415400a8579257e0d2c300871b08f201041788937011f04440f5404180a21f44020401580220d0c00480130022005404783490ea2448c3528f390d8e15d41a5874f03424a040b5408f80264174009808f0262004400480150cb600ec16c8905015200243d0927109ba024a054c0110026002400a808f05b224141788131025e196c01d87a1113a08c49239271012600ac18d82850d0e0d2c1a49481222e14141f180f5080a525c973408f8026417404740938012004416c81db2081023e0098011001200ec00a865b05b21e840a0808f0aea246c155817d02fe012c0a2948d084608941f1880f03fe0414204408f8022004c004801514a2050401d822305b201443a4855b011e173409f89211526068c9af80b501c9023e38d837312390146155833300aa2b6a00ac03b05b2415411685dd2a2e0054085871b006204bc092911506964f8c2bd881480770b642bc92bf1fee1a9c0a0803b02620bc4118924700560f7ca3a403b869615e43e882ab290216541d086d301f50026008834300260024028803b0ea2023c054809302f201bca4889f71242067c1ca406f924201ba049c01105b20024047801300a2462417b813105e6266c03f8807012502a6009875100220b6417b8131025e02a44cd84d6811f014401d80130ea2002405d8117011e05e62ba880500fd023e5a8939f0c46023a08bc01300220b6417b805123120024098812f05e61c6c08b857509c64f944038034822f004c01d875100a202ec5a88009181e4e7c08640bb80a2004401d80130ea2002416c82f7026204bc35592fb266a156c60780a909ae25bc08640a98d560864a18861280770144004801300220b6417b82c90076196c05480bb0e2a08742ba807f0b422ccc8c240bb8152004400482d90175021e0bc80868153014401d8009181e34c40548921280e0e544508a450b3e1edc0d288e88153303c086908d116654149d682c1089900ee008800900260b6417b82f3007615d49f289ed09ba01fa01dc0110012014400982d905ee04c40978c0f0076135c4cd93e525ae156c086403b80a2303c00480a919c64e7c08689210b3e29149cf8ce300760afc43190a510de543c37086b526cd043631181aa80a3004c0288751224615d408640518026004416c800900a20bdc09781310aea4f9411280bba91a01fa028c051001202ec4908a3f280e2a4c1ca887d108e167c75781a28177002431188b32a0a423438e897080a3004416c80090d4e1774054939f00a22484549897f148a066c01d80bb08722094462405180121774054939f0c4620e412340098026004416c857903ba0024891811725e6523c14980510e362b740ad41178026004400483490696110c0ce80bc80130774008834b00264afc16c82f702620bcc164865b00a2045c8c486b106920c3420680090b2a20742ac8cff0831002600992bf03ba004416c82f706960b2432d8051022e1ac40978349081a46243f3915301ba166c98e81ad0011045e2bc92bf05b20bdc098812f05e6089410083df022d08061d0810b21b2201a08bc2d905ee04bc09882250e3615e4946873b222a0dcc08b868c83bb004c95f85790d561a9c49b801100264afc35391890d560b242bc82d905ee04c41798349061a4fa440e8201101a0772100c15b0e36)) (q (ReplayFast.packedGroup 6 0xa2408c8a2d14621ad45f041198232055628a8a4e82330b0c85240af811a11b423989cf136a02bc45e40a7863e1cb42fe815505da016c05381191e9e04ca0aac31f06a605520c6c187202d06164e7817f8a2a274a0add1df1d7a481c0f187b482ab1cb4328830702b60d6c95f860920de11dc5d2824b12ba05540bb817b06f6505c137836682f704fc1a64155a96211cc986815482f3273429d89de82e32cb429d8b0e82b71cb4304906f29621944183824b12ba0d6c23b92bf174a11440b5815582aa056c45e905a82d712ec2e0816e82ab0b240aa91df1d7a35b41608ac30a2a2b520adc9cf13a6276c1d689ac8293531c092410d821a4e249fc802713ce273c5168a23144e26d442c8a2e804f2c845c78b1f156a31f40138c74828f07940f18c30828b27244e689cb135a065c4eb413f81b2167409240ad8af24a34056413b857a0b045b3412d93be0b044e64127936e047451141259f5e1d3a08ec8d51aea0f5c08dc1991f3206647388ede822f23541ec8d748223254c200410d8aae1e5408540fb938a0f6c51840f9a36250741e7836f0aa103d66af90a481d71b3c3c9921920164be41e4934881cb1a7415140b9848602e2069c5650abe2d3a067c56518c503362b28b14819745eca3a400380061ddc1458f04817f0e144e840bb8e721cd450440b98e2a1c6424940b58aca3182054c5ef0bea17e42e78699017d0296350842480eb0b9c03a40338e2a00ca049c6c72415023e24e88ee8117136429f40878d9e482a03fc83f138101e62e7822880eb17ac189406f85b221a2031d16f001101462bc85b2809703e40c640418e721d8a00cc2db01d6061400c823280774654566403386e61a12015c75d030e3782014c5672149005627093e70e35004e394800880231c5c2ef85e110c900260088343002a004c015857b27ca0054009802b0ea200442bd800905b200a41408041006604c411a814d12021504121803b04461f2c17894a700ea0c6c35986d50dae303c698834b2902445c282876721ee029433192e7073e479c200837900962484a0391350729012e6988c0f0f4e034c84688b311ee331c9d6403b80220024121801300561d4400a8cff0b06064ca5340338052010400882d9002600ac2bd801522e201e4a4685a1061e4492016c4a10d2225ea015c0130056008c01480130aea002400882d9120252342d0813103864492015c0150012004c01980c1019e523c9f2874900561b240e6876e805700cc014801b002a00ac004802d046200ec4988ca6807700cc48a8015133625bc9cf86b301a500b601980c1019e0054265801105b2004c01493e50e92006c88e8009005a012c0be803a809750542ed861325624632019c0090026004416c80290502010401993250d92012c11a814d04860472025c0090052010401986c9264a541c00882d90502004c8b8943d00a20c3c1868749023a313c1478715227e1432020c0110012004c16c801d025e138408d943c80670054008800905b200a41408013273e00cc11a814d0486012c528804100ea529c60786b310c621bc06980870dc22912025c24305b20a040c880b907e650c4157918880670054008800905b200a41408013273e45c4a1e82230f9629441419481084e04ec6078033061a529c2e6854700aa06d40f0804123da4d7ca978bb9143101063118920806700240148011002650f43e582d905025204a9186d7006601540da81d1092a013c00a80090077104c6534033801200a400882d922e200542a08bab0e9a530c653402980fe00560088343002a0024143801106920d2c00980290066050401d80990fce103446d403b8af2082c8a9823100560372019c01100264afc004801500521aa48c4903f0ea20a1c1a4834b0af20b6417982f7025e04c401d94810066454c06e80630cc612c43be403ba5e6151c10040338022004c1a582d905ee044409792bf0012005401486a9231240fc14383492902454c8ec80dd012e03544614029a57e15e4014803b0f420504358932526da16542739481041649c2014c287257e15e416c82f305ee04c448280290d624c94364936d061a05ec2f382350bca025c060948f08b6476414d85bf05c100a61a485e30d9e058438d920b07421cec13740158012004c95f857900220b6482a85db09f20dec23c8029045a182c3038041002a1c04060911d2726087a00ad415050e0d2400a402980264afc353801123120dec16c90550012176c23c941505e60bdc1f980290c920e3ca1292f306d20c3405c40298026004416c92bf0012176c1bd905508f2505427c8287069215e410f801588ee52040ad81d5103202f2004c0110686022c004806f05e2004c098812f009600a42bd801105b2491c9389475069613743f380150efe525c0dc40158022012c004801300de04c493882f105b204bc9239475063614141a4834b011600a43a8857b27ca005432d8223006609cca08408b801201bc1788013026204bc02580290af61d4400a801105b224dc0a3406f80de00440098029009615ec00a800905b21e840a0818300fe137403cc34b012501be008802900260d2c2bd87d10692169a025c0291e9e004a014c0290026004416c804b0012023c1a492b305e204bca3a8131002a02a4111927109ba4e7c5c98921019601ba025c0110012023c1a492b300520bc40098131025e) (q (ReplayFast.packedGroup 6 0x35407d80a714ee2aa402a802680bf134c44c40559ae208fc27b875c804f293c1df8a1280230c7c0089453063e017c17592610e5a0c7c008864b00be0bac09c8027005a39d406c801700aa11b4058806a81b3192c09c801700aa11b405884c50f1615ec87b8455255a12ec0de40b1a57e15e40b58ea9101e47ca02fc0d9004e00b417b82df20de017c4c3839b0e961164199847706b5017e1ad801100be18b4318879b063e192c013802d05ee0b7c045906f1cea15e400b8477050e20bc19983cb036e3da407b802102d60e24056897d07ce02c4296812c8163093c12986690511017e18f80110c96009c01682f70e2e1c640458e750162005c23684c500be43dc22483768163009c01682f705be022c8378e750af2005c236882f02d606da016c31f0e5a00b41ad40558c5a2cec11e4033857a0afc628402d863e0044323803305d6009c1a98477005a2e941a3804a805b0a1c11e84770c8e005c09c915d02821e849d484e708da189c93884910e9e015425d811702b600b2023c2bd052100ce18f872d06b6011c16f82dd0e2e004418f8647004e41bc8ae80330efe0234299917d2962054c0b880c7018a032407e80210e92156c2b88245031243241be86b3002e303c08e91df240e2f844e24033804e41bc058828d006502c6023802705be053c38c831f0022191c837915d22f2005c23b812329a203fc058849102d6056c8ef88d102a902c683780b10aee11cc0e986b881630b24143801707361ac423682e107ce1d2c31680210e9e02c42de815b030a22f48ef82c1138903fe97c879b0f25011e01382f6806708ec3a7402d82122712013c31f0e5a0c7c008915d004e4c8c1768647045600cc016863108da011c262878b09f6085a023d323045611b4156812f257e03fc8ae81610d6100b6019864706b608ac0979323257e15e4016804701ff12ac25c8455049a03e641792e703e612ec956409b8af24a3404d918902de077c1a285a6808f4c8c1158579005a1d6c95f915d0f261ac2016c96108d9009e016831f0e5a0d6c18f801105da0bc49ed80270c8e08ac3c8915d264604a40238477068a0d1c143912916a60374170871b0c4e124425c85cd0e9e15fc6cc91df051214b439a88cf014e0cfc08c89d113aa0ba44ec40a7919e0ac44db8899137d011e18f80110067191c00b402786b6191c11580ff22ba4c8c00b80330aee4a343a58d31059209ec13a80270922115423b8c0f01aa03ec53b811923bd009e23680270f361172019c22b0f224c8c14382e1299208242644011802200b64d39178803b139c0c1401181f2007418f81010ea200441cd82eb027204fc01980a7005a011c37593350225040600e82eb002249841ad801d05d604e407c8011002e00b40c0401d827e03e4008801d0ea2022c1cd8101032653ac0c789650eaa15d4089c74f0422513a080c01101f2007418f87510736022c09f80478af24afc3a8802d05be0b6c176872d0eaa011c236402d80661bbc053401d827e03e4008819120de044c1ad808d020203f4299877f296245f400e80c503120084190802d0b9215c499b8bf9023a0a249038bb7024e0b944dd411382260d6a0c9c95d08d9044e09f831f01f200440c9811307361cb40c086ef08d906060c9846d031e06020c9d1b107a253ac40d419186b603e409f801113221e441e7932305da2594019818f0dde0606884874e82eb19fc2f64171811a054c4c74149869e035c888408ba6461dfc046808b20de0bdc06280fd0aea504a09fc011002d04de3f78426821b15b44d640f98022197406cc72d063d029e272803280ef016c1768f4f03f9011e8d883d1079e03e42e180d900422b6c9f14033836211b2016c5c30b962b948d88552804f460c23994be80230c7c1a9824b0e5a1944053802705da0bc403e80331e9e0044309871b0e920d6c26882c902624c8c4ae847702de4fe439d857f0b3600b4248816b213a132402380c704e21b6416491df051225a403b82bd01f500b60b7857f08ee0b24991895d017a11b42e58345005a06fc085d18901a900ce1ad80a7004e0bc403e82ed063e1cb4328847700661e44894871b0bf644240a440fb939a23444ef40778a4201dc5988b4716962d0429f8b4880ef050c03b815d29be04dca704047a64600b407d8143008d03ee0b3815d29be53841458d6a80670c7c4ae80272646029c236837b05e201f423b872d0ca204fc1768353003e0b240e49189297e4ab42bf80d50059009e053831f0e5a009c0198607257e0d6a019cf4f0e5a194403e80110c261d24019835a81171dfc415808c80670bdc16f906f12ba11dc0bd948102de0ccc06d81b70afe1dfc3c781e108da09b4023802d23be0a240198174808f48c40b84033a6aa1fdc3fc87fb1062214c3b289351f4631f464b84cf191500b65178a2d144a289c518808b1445009e053831f06a600b4175835b005a08bc116872d0bfe1c6c303874b021604e4328824b12ba43849c48047068e081c3d9837300661acc0c080270922442c0ad80fb11a2477a084c8d11365009e164846d0212009c0f08a0f0a7628c2023c02d045e08b409c872d0ca2092c4ae8047027e4ab42dd846d0219011e88a8046805b1cb4328807d20de00b41ad40af818e03141a6402d84f6092c4ae847702f62e9460780c702ee02340ad8a77015e12440c2802d23be) (ReplayFast.packedGroup 6 0x108405186e4819704043a880468173018c0b040af80c615945df4059a7563aba023c00902aa1e7415e939f02021d140238223044e2294184888f06a21fdc3f5818f0d4e4cd2023c1550f3a0af4080804703661c9c0a884f30faa473c0c7916f111d011e0aa879d057a4e7c080855b0e821d1401193e500b2223c1a880470fee09743eb87eb052a027c8398151010205a40dc80af029d016618e82d9076245c402c80b904661374065418f82aa04040d987270a3a05420c6c2bf044e1ada0c4d30b1d5d061e2b28d1c830b15945af41818aca2c1a0bcc1010366159460c41718aca349a0b7c56516f102e618e82d909de07e448080b882c70a9c21d85a1024905862b28b8482b7159457c41558aca15ac61f41518aca15ac5fd414f83a207fa080cac90ab6040493387068203208456482270202232415f87451f061aa444893611cde16d2080cac90ab6225a073c1010b0d00b62e185790b9245bc3968731005a039c0a5c5090a1e138493141478012036e06d872c81cf039c3af87310062137c28581cf0f92052a0a2cb090007000c5cd413f827e0f841ee8dd2827f3fcc1f48dce823b1a74a2240a181420022087c579021e16447c340a192c6005c08e8bf505b6028432387330bb60c74008944323a2209c1ce808d297a5092050c73119662cb418e8011173a092c11b811d17ea28c461c8b2d068a0d1c00b896305920af42948ca507be0dec2bc8c811586078c0508fcf1d1217640f7411da2de2e7461c8b2d057a0cdc3a9811d196504ee0918127863a0042091c73100110476a298016822f04ec63382bf162d044e07b938082172c5c0f48b5a811704e40454109828e2aea080c93303ca251c63140fb93e22864502851d14d503ae4e28a0b1cda287a046c0090e5a41bc00482f905ee0b7c8ed810102121c5c38c86170c9e192c3238011002e01bc14183170a1647ac3af8631290216ac05880af065e07fc04684cd01d6489c02f950d02163114a57849907ce044407d410b8b1e303c19d810b028616e423289270b0e16dc4b380f50ba209549af410b867627544e5814502da26b2084d179087d040616f8719001204044a080108203193c1e0862e81e3140489f40e98d32216a073c62d2505036e328801681af0cc48eb40a78e7644c204dc09b014e035c127818709ee369a06bcde109ee3692053c75d04aa094c9a6407182ca117c0af8ec080bf3af402f815902c6368a02fcebd0ce2361a02ac0110cae195432782ed27b6009ca49805500e6414c8ec877f07fa0fd41fd91e7018e017c05e84fb01b6025c05389eb14962dbc524405f809a479c3bf807302521e4400f86df10220cd42e685ed0cf21a0c3a5821b0ab6017c03880d701b704244eb80f101f5035e02f8071012e248c06d80a78a2654344f78b6f14bd017e06b80a71246039c4ec89d300be2742073ca5101b6134c07380e91432226450840e985860efc39b8d5b146e0e1452a40e794da226452040db9492284c51a80331cde03a206bc0970a322cc45a283911131025e28c803300d701ac7ad8f5f1cb6039c7ac406b82ba01aa02ac2ed004e524c9ed82f10022195c32a864f04960d141a380f900aa0b2406b84fb120a04042008491012e03ec088809b149e234450940d781f2015406d80d703f6050c2c380d901360b0c2898a1681b703e402a81fb012d01560a880bd080224142bb8054812f0b1c0844055803e1e444828943251a17b2013c0db004e4f6c17882ed0022015404b80d70caa025c3278657059203e412581170af64a3469881110136042c0894117859203e42c481010286042c04d8111857e0af450f410b949e291c50989ff0b6e4242080d41f0201025e32786570592092c04b81098a32042207cc7ab0751025e32b86550c9e0b1c0d781ad283e20d4080928d0215015601393db05e20bb400886550c9e4afc2bc84770d1e044404b8aa900aa276c4ec89cd139627244e989d50e46173c19b84d305a64a2202ac12f105e15e495f813100aa4bfc40c85ca8137063427b8f410f6236a202ad2bf049604bc0f081ad01f21004482809b207e0154089ca4b14920fe450940978022193c17680270af2044423b813127b60bc432a81170226025c0d6871125fe031c056c0ad023314645988b4516920b945a04113a57e04bc08941178022193c17680270af20444097882f257e092c09893db05e2195408b92ff25ce0b441634117a57e04bc0d6811381f21004482809b207e0352088c3ed0f56264c07f41098a522d0a080c905022103fe20085c3091620d2013c02701b747648f1820880d73f9c73c8fe101ce3f8a013c0110c9e1e441d4801f04924f6c17882ed0cae195401380ff080237f4084806b01af275c28989d280d707ec3c883a9003e050c06c806b0bda09d4408805300a901ae0fd814301b2007c080806b02261d3c06b80db0fba0d8c2d641098f22007c08b85ed0211045e080911501a901ae35981fb003e1b4c1d5810100d6050c06c811384de0152084c2751022014c06a4101838a1ea494640ff83f61e441d4801f049224144a185ed251a1aa422b844b0162445406a86890d6601ac0a1805501b32a9452340b1a0ea0aa406282ce80d73c0c0bc40278022193c3c883a9003e09249ed82f105da04a432b865508ee44a438d85cd0bda3fdc4828401092207146fe911514a2)))) (q (q (ReplayFast.packedGroup 6 0x2aa42af80a48053002405f89b10ad2033c50580290176282434880431126213c292801922ea4f5c5038a05002603a47d182230612278a021c0bf067500a605f833b00121cb40048029140a19540654029819e282c00486990196193c503801301a2010c5548029058627e2021c0cf14161274289838513fe0ad402140d18012032c009864f140e27f4068858b155103462e780bf136215a405240cf819e002205fc009017e033e8ad80ca817f033c50580db01a202fc4fe89f90d3a0cf41608029092e2aa205fc0bf20ba2822068ca0b019e281c05f8a0900124f5c50280131d5e0afc422886f0d96034206dc51313fd034682e89fc817f033c05f8a06819f00248ba80cb8a4a006205fc0cb1402157400480bf019e4b8c50540cf8012032c500855d017e4f5c00c85d5093e1ad4494840f1e9e27f205fca05017e0b944fe40cb8c2e199400485750a2627fc40085a110be04948ad84630e5e194400989f9008a281205fc1a50ea2282a057c7310b32482c18e80f10059025634880ae810f285c4f7823714be016615e82270311011602c9470804727bc50b82c30db608dc164869d1aa60034a2540198012006406d80a08033283c00c8a2f0046156c7dc801680471a740098135289500660118019002d008e00981470142047443b87fd28e2283a00cc1470142002435a94531459004e065801313c2025418489c9010e033c0318023008a276434c810f139a00644ee87350e8e06cc3f8851d13950066065905d003102560438019008a2764065810f04464d948414087801a008e0678063004600244e68019008a276406580d11396277434c90e108ee462481f89d5025a157c131858d010e417c4ed864f0145008e7fb8019819e018c4e88009003227742b5810f008a276434c873510fa211c05f900724ae028c8ba89da8033274402289d9019e018c34c80cb021e273409680190af215ac23b89d50e6e047a00cc0cf025a274403189cd008a276434c80cb13ae159c091949d1396025439b89d50046100c1788018812b159c04a40cf8012033c086856b13a104363a880ca819f032c067857922b601144ec912313ba1744349813b021a225c4e8410d8146043c02283b713b1033e4eb813b01961d444e88567021a276c8a280ce8277032c39b873513aa13d44ee410d808a27644e8810f0772456c05140cf9392275c065875113a2159c0b489dd03664bf44e540cb80120434051916f019e1b6c45789c90a4a275c065817e821b456c067c10d13ae033c004917500c6043478181fb139a275c4d6810f008a276428989d302761cdc39c873513aa272c4ee816305b604f405f817d1a9d04ee34c8e7b0fee114a086c9cd00c604344d6804513b21a6423b89d50e6e0ef4423801313c2043c04380a322ea276c16689d10aee04b408f4087808a2764087847713aa1cdc1c1851505323e344e989dd010e276a022c045021f0cf44e64045808a043c9eb813a821f01140668063021e1a740c3410f82c215ac086855f13a2043c4ea418782c24f5c05180cd00c622bc0c3849b117627420c3c161019a018c23b920b13aa1acc39b92de82c301144eb93d7019f1494051406380c605845b04063801223fc0318afd13be032c28c8b4a8197482c398872d1176166406580cf0059061623f87f48303535410d417988ee520206bc1d701ad00664d3801882e31cf4385416f89be28aa069c69b1305032e8ad8b3d27ae2d9c17d872d0e6245d45b585cf13be034c5ab856102de2d8499380cb150905be8ad81618a52277a069c4770b420e043c28dc116c207ec8fe83ed07e23bca051c0d30146273a069c0090e6200240b0872d0b32482c069802c82c3049c0044029893a00a20adc69d01e904b6088812c82ab018c0b08c1500263074583815b22b605520b0c15500264f5c60e415b82c2056a0aac15517d905a632586a50d8a129c8e086f882c3165ca298c1500122f6c60d82c3001a39bc0b08c1b1d160e0c8ba8bec82c31a6438490fa82b7306c5bc818d182d05562968a0282a322f404d89b8829f173c11b862509ee0bf208fc747214a1ff424881f106b104061e1919324b903c6076872d0e9e4ab42e286eb0d7d03b62df867c81a71cc42cc80cf819e476c09080310ebe1422067c50f25b618b474c40cda5c60022065c12b175902e6078874e816b1cb400440af8d6a0b0c1dd40a38a522c9204fcdb91f3a094c7cf4095939a3e3c4ef4081812a11a4219910e808f11fc1f8913e808b004c4f0400d801a0114023810128020204067400d8146027c1318045001a1da415e87e5008e1ab4051800d013e098c3b482bd02024cd4069409f808a027c0238101275a02040b840a3808a040404f81b3008e1de45aa80818d5a4cd2022c101013e06cc0238745008a2afc0bc82c103023d3c3228b7a808b027c0238101008a02d47a780cd12b222d2022c00d013e0b4c02381010e821d14160876906a2098c130825f0fee1fe43fd88450fae1fac3e187e30eca3d3c0408185030e089c987920904b623442f984fd008a03b423787030ba6123c180409f808e4174080400d808e040403188f509f605bc05c80cb12060b040ad809f11f6089c4ab800d11120c8c057409f82023d3c023400d8172018c06589030582040402388f509f605bc3a0874524f2173c0068845023e2224437809f0d52) (q (ReplayFast.packedGroup 6 0x11c0068923229a03ac05d90a510fe12443b284010dc203e42808ffa809307ec0a182c7124e11942db8923277d011e04c8009004e07ec00c872d002a193c9eb802d00be00340248347068a41bc025839f0f42058c02340498012248c354868f0e5a193c01680eb174a02ec852820f083a1244023c3a90801009e00c80090e5a005432793d722de00b487b857b09f6009c9fa804908c21dfc02f80130222011c043404983a207fc06380b2808f0024398903f22de1cb4327824b27ae118422a8401006a0bac0a080cf01f100d60a185b9203640ec1288e08804f0024398905d09f646242bd93e5005a43dc81f801922de1cb400a864f04964f5c1ea82f105da04bc098802702de033c18b887b006a24340928203044233fc0c085ab267e011c05983a708ba0a5c0d6804900c60b1c4fa8a6d00f229ca024c00d0092016c00981110052021c2dc833902b5016ea708da101de016c0b3815d1b59016e0e0816702ba36cc6d38db10b72019c04040498286004c02d80491e623cac13c8f2e8093057c6e98dc9086e37446db80f300920d7c234848e80b737340af8f34803300248b7872d002a193c125873107da006417882ed23fa016c04a8055063249cc99f81330af613ec82e93e523120884102409580121cc400c82ed002a4f5c4824019801245bc398872d002a193c00c80b129aa4e9404a805f03a2507c0ff80c701ee02d4059802d02924f5c066868102ae4cd4135867505d60352066c00922de1cb400a8019016253549d2809500be07440ff80c727ae02cc16d826a816b00b47b28817069902ce82e80a2812b02c4004916f00324e9400a872d07ee0fb4327824b27ae004c05980b514be29a452489f1143208dc04a8a6b20ba28ec24e8f5109ee413a05ac0b3002602c400c8379001245bc06680b513d6168c50940cd8d32004c004872d002a193c5308a1b058603344a28a3d06aa159c111949d20de00a2066c0090e5a005432790f709f61aa43d6800d2a1629c205ac0b300260de4004916f125e02d44f282c3017f0cf473740b581660de44978843109e1f7c391814f002502ce00980090e5a45bc00a864f27ae00b44fa8a1f14da168c53940b1801245bc00c93a50e5a00541f694d50c9e092c9eb802d03f6017c00980b3017e02c452789f5016a29ca05fca69149227c405ac2371e5a13dc7ea40b18162088c004872d29aa45bc00c93a503f6017c009801506f2193c34c85f9108621343ef884f0f8e02fc52589eb0a3e284a059c0090162088c39694d522de00649d281fb00be00541bc93d7005a039c49380d90d3217e442188450fbe213c43786990026002439680150c9e45bc05a85b90dca0b0c50d80b313c902d6009800922de02d205fc013001245bc28980b5aa1a27bc059c725029d02c6004872d29aa45bc00c93a503f6017c009801507da193c12580b10286026c06c40b1801245bc83780a1805a02c200cc01500121cb41f6806f00320bda03bc1fb00c6039c0a14019801200549eb872d07da01bc6e0801900ee00243988dc1068e269c05092730316084c05940a18282476a03bc009002a4f5c0a0807681170b0c3a9407d94d226fc4a689f080ef0024398872d002a0fb403793d704d600341118dc1003207ec8b794d506f2193c01691db00be4cfc0098aa900fa1d2c225833b044628e4088891d00ee021a03ec33b0d1e1aa4043811100ef03ac89b8893239e03ea00cc2f704d643dc2bd84fb08b205041994015801245bc398872d005a004400a80bf0cba02d403b802d002a002439680bf0cba3d3c26280a1003245bc3988011016a0e04045807d08da14dc06681250e2e0bb406b898a81730a04141862d01710286004916f0e62004400a872d005a19747a784c5016a02840e881ff018e028c03e807786ca01dc068c06f05ed028e004916f03660d32050c00922de1cc4008802d0e5a197405a824b0116032c17680770142033423680a281970024398805f05ee0b7c8ed40b580121cc439682f105d617fc73a8826802b032c294801481430024398802d05e247f499182c9058d005606880cb005a002439680bf0cba45bc12580b50e6207ec00a852d014232846188abb172a04ac04a823719463b8c178807c81a3032c2968108802b00b4004872d0cba45bc398801106ca0024398872d29aa17f4133805f002a476a065c00922de02fc12580b5005a034407380cb0045034600c802d00121cb405f865d22de092c05a81fb01a253541b28609027e1dd40a140d1805a002405f916f049602d439881fb0022034429b80cd079a0bac010917d0592050a068c019059204447f083d91fc5033629b956c8047008ca8640bf80121cb43238017017e149418a40bf80121cb432380d0816b004c29680a2805b002409180b5063a195c008802d017e004c06680d0805b195c2cc920b0dd600b205fc00902460c7405a864b0cae033405f801681a314b400b40cf8702520205fc52d0a4a021e0438a60814b1a6c89540938b32052a021c16502ce057c7868fe7233a3d7a014c029067a27e2014c043141600a40aa800922b600640668a0508ee28042af82991412024c05240438d3a010c00c802902aa11dc5008aa90abe21fc3b280bf13fa145417782a113fd02fe0148155116e22ec052c51513fd010e004802902aa004c8ba8a0727ae28142e784771402) (ReplayFast.packedGroup 6 0x9c0018145025a00ae276804a803f0024091831d001a11dc2d7802d0e52006401584f1264e166490592ab0d660bdc8fe801f0f224bac892850f0f0e04541ef88bb12860e9c31685370ebe443401b80530e924f5c36c83d507e21a2c2e4838902e607847bc80df14a200cc03180131136010c5888047016d00ce0198035022e0af40218b8300f2310a021c0e302be030a01ac04b0086030c7058da91c1200d40e5853b2235010e0af8f251ec2396c7a080e11eb900d60618e071c1636f429e8c3c8067294409689230a72012c4168d950ee202dc03d80c3142100ae0918009063a015417b402781aa004a012c02b013611c41b083b5006620244168539004701c49a740198012048c18e800d04960a348ba920b0021005601680a1068a35ba006c023001245bc00a93d70e6200b4164802504460bc40a091db004e006401a82bf001a011424e80d310de21c442287c324f2095c12d8237008627c2022c045142227a42d18a3a808b0afc0228c41031a2e0a022c1e921a20fe43fc82c51745003600c802d00121cb48b78731002a4f5c3278023004a088c178814123b6009c01a82bf14a20b240228a3d1886335c19e90d10fee00349634045857e159c24e80d310de21c43e1825b008629a450d833d258d010e0398049008500d601680090e5a00549eb864f0046009c00c8a51002600d458c8b3905820cf40f4808e806b004c0168009002a4f5c01180250446009c00c8a51006a011493c8b17166e042c19e808e808b213442287fd10de43443658b10806b004c0228019804e00248b78731002a4f5c012814123b60bc41118023005a294400c872d0c9e018c01a8c67171631ac50f823700f209641d3807308020126a2a805e806b0af401a8a6d1a5a2f1c1c590d0806b0cf415e803519be29cc2b390d1258e1fda01ac05907f208dc0f489f4804f00941118009002a4f5c016872d0c9e45bc01380351a3e348c5e185a318c500d6004872d002a4f5c32780250446009c15f80090e5a1cc400a93d70c9e008c01680250446009c8b7814123b60bc4164824b009200248b7802d009a317c19e8e6f00690136757884d0f8e095c11b80bf170901265de8a5f1a3608dc77e81591e9100d693c80a9070a333a013c02d00c650b45ad8b1516ba02fc93c4025804a008c004801527ae00b4164801922de1cb4327824b004e01240268035009614a46ca838514d227c450c8237067a354c052404d809e016c026803480b714a451d404f8a5228f2026c5291422168c4f440498046002439680150c9e4f5c8b7802d0092333459a8cd3174206346674049804e0094004801527ae00b439882c9003245bc396864f0496012402584ed070a2ef452f8d1b046e3bf46f591fd02be3d22025ce03206a094480a404996b62c545ae833d1cde0b32013c02d004d011e1608b10804b00b40128027825a01140248062804b0024398802723b2031c8b791e30e5a005432780c107ea0094051824b00aa22040a6807502ae1acc0948dc100464f5c0b891fd009a1dfc1fe802d14a20b2400c806b00520ce4006801310e636544fa8a6d020229ca013c009009a005439683f50efe0ff401180190c9e4f5c8b7802d20de001c13d8047004e4e9402540478efe01340038027001245bc9d2802d002a04b439683f50efe0ff4164801900b6011a003d06f001245bc0de81b5000e0bdc2ba81d923ad01360e894968097003452882c903f601ac01480770e7203d443f949d128a212450c82cd1421009e00a80090e5a0fd40684023801200549eb8731004647f48ed82df23c1008e0258013001200549eb8023005a003403980271472248c088806f0446013c026825b113a0c5c3e081e71552218a037c0090e62012c009802d022200549eb8a390e5a008c0c0916f004e0fd404e80250efe01cc327824b20de00a439c807701a201ba03bc0eb14c901be491800d03f6218c07287c10d66096c3a78227012201f2025c009005a008c164872d004e00541fa80190efe0ff40fd806b008e012c02dc02d0a3200ca026c0090e620054396818127ae45bc175804f223a031c0628231113a0854053854f0699012e004872d0e6245bc0138023002a0fd40c0809d003200943bf83fd03f600b403782f7249e011c03582bf00930af45f3404783f601ac03180458a5250b2012c04d003e21b402a4023804e07ec01180131e0600b40318049004a50b401ac5290025008e01381fb004600d402f802d022100d601182b900121cc401381fb22de1cb400a864f049600b417882c70221008e0048731004e07ec8b7872d002a193c12593d7005a011c011804505e21d2c2ad92eb00aa012403b82c7028600d4493849107e212d434c86e50a1e16a443783450d8600a2022c009004e07ec00c916f0e5a0054327824b005a017c02280e713ea29cc11b8ee309da3f4a022c0270046002400a93d703f6017c0068019005a0b2451c8923008a249c11392c710de16e437240459dce13b47f040238012009c0fd801527ae008c02f8a5f2a1a011450b402380121cc401381fb22de1cb400a864f049600b4178804900ee0b1c0114049805a0b22023c0090e62009c0fd916f0e5a0054327824b27ae40fc023808700be0bc416340478d520024398903f0d1e009c0fd801922de1cb400a864f04964f5c016804905e20bac3d0818300be))) (q (ReplayFast.packedGroup 6 0x211c19f82c31079007e50c82c314d9006e016800f000e0034004812300224f5c2c4801300060004111831d08ee005c00d9195143229544f88837067e1cdc86388630f81006e001800104460024091831d109a1f1c12b823713ca0cfc73740178b1229a450d8a5700fe28f419f8737070a44d200ac02d001e001c006800902461cb400893d70b12004c001800b0002088c00c831d0b32482c955850f0d660e9c1f885c91e16044c491812d002a005c39282370bd21eec744401793d227c403689e4802b29cc05b8a1a8023003c004800d02461cb418e802d002202bc32e89a70029003e005812300020bac004800d0e5a0c748ba801101720212003c009001a11dc0918001000e032406080150e5a0bc40058017005a197400f801b247e020c00785c88037002c091800105e2006c003800b024600041788009001a1cb402f80f7005a030400a847705d6032409b8017000609ac59082bd057e311a00fd24f03ea017a009c12300020bac004872d002618241b5952280371e0c9a740138002088c0068477005a004c53b89c5137622ac4db8737002a26fc1c28923226d004e005812300020bac1788009001a1cb423b8007019204dc00b80130efe03dc02f401782a6041402f4013800e030400a812300020bc4004872d0006002c111802d0026006c02f8b2103c2040c5678aa315960d5c1f386990fee005c422864f0075006e91f924f02720fd403540158246000417580090e5a0c749eb85ff104e0042009c0150586004c5514015959e004e4d0815901c5000e005812300020bc4004800d0e5a11dc00980070006017c0a98139010617249eb800f8b32029c118400b824600041758009001a1cb418e93a523b60484905802f00621c6c31384850bfe05d2001c00d0026001c08280f70002048c91f80c901820bac178822300121cb418e8477005a000c2cc920b1176024c31991250d660e9c044862d1642209c59b8af7167200fc39285e8800700340098007020a0004091923f00121cb41758477024e4f5c32780f90802029c00140078246000417582f100120034396831d08ee001c3a485790016049c9d280a727ae193c00180f9255e017c20081d11225002e00680070aee048c00082f100121cb418e802d0b321ebc2e48153030a017c284812123b5001e0918009001a0c7400387af259d001e0008009001a048c396874b0c0e0bac178831d08ee049c9d280a70c9e000c0028153095a017c0e880ed03ee0d1402840058b9648fc07f400380ba08c2000c009001a048c3968019063a00b400f871905da0b7c16d808d23b605e48f5812727ae00041fe877f29aa0fd400a8003000a030406380fd017a09ec0038097005201f40138227053d001e031801300d6045c023838511aa29f2002c12300120034396801f05da0b6c18e808d05be05e438c91db23d6049c00083fd0efe000c9eb871708ee447401080070b9617243a493370a9200ac0918009001a1cb4000877f003e0bb416d82df02f2001c38c831d23b647ac00a812707ea53541fe802d012e0012003c00902460c7400681d10cfa07dc2de81ba800b0024091831d001a1cb400f82df23b61c648f5812700020fd400a877f005a04b403482db0052447401b802100360bb4046817907fa000ca6a84770b92001c2ce859b266e0cec06e8027052e046c76d8d75001e11ac0718e5b26ba3c92000c00902460034396801f0e320c7416f91db23d6049c9eb82db05da0064016800101da12c41f880cb002600a42c481070066026c5278a1309d64242000c02d0592048c004800d0e5a007c38c831d05be476c8f5812707aa0b6c0bc82ed011a0b7400c85af005a0004002800b086243847fb911508b205ec14b80250026008c106815f256a3b3475f8ec108d200f2011c16502b213b46d6400b8012048c006872d003e1c6418e82df23b647ac09393d705da023416d8019005a002c1bc83ed006a026c01980230052293c5258a13149213ac0204023806601c40118159007100d60048123001a1cb400f871905be476c8f5812727ae002c000805705da11dc009805f01ee02b423e400b82460024006872d003e0b7c18e82ed011a1c648ed91eb024e000416d817908020ea4010800b0af2506a015c11900250096019802b006a009402280671d92093c6f28ddf1b4a03cc02140459bea37cc6d38def01e60194021c1c7010100d612a825309da4012019c061133209541298ef480170024091800d0e5a007c38c831d05be476c8f5812727ae0f5416d817905da023400c8477005a02ac07b80cb002600a419d8143004e002c019816d14b6295451b8a57142a19bc16640339da636141298ed68017002c0ca8024804f26cc4d789c501162702012c09f1b7a093c6dd400b913e13b40054005a83a0014200400182460024006872d003e1c6418e82df23b647ac09382db02f20bb4046847700060004a0e885f133e1002001c1230012003418e802d0aee11cc7fb81bb02ee05ea000c009001a048c396801f05ba0b6c38c82df23b647ac88a812707aa05e417680190b5e00b4394800307da00cc3328001004a009a019c009001a048c396801f05ba0b6c38c831d05be476c8f59115024e4f5c0bc82ed011a0064016817b0d62031c95592bf220e032c0a880268007048c004872d003e0b7c8ed82db05da0b7400c802d222a) (q (ReplayFast.packedGroup 2 0x72001c0090246003400893d7001e000417582f1063a11dc00193270af239d413580a7000a45ac0b58ea880070024091800d0e5a00449eb800f0006002c00082eb0446006418e8477005a004c0038589002a006c00b801f0b9e4654421884f004227945098a11046e1c941358625070a13dc7a54021a32a) (ReplayFast.packedGroup 0 0x4800d08ee048c00082eb001e00449eb800321863fdc0a087a10b32)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38979 : (runProg 6 (evenMask 217) (s38979,get4 s38979 0) p38979).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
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
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4174 := (m.poolC true [19, 52] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4489 := (m.poolC true [35, 49] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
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
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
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
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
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
  have Z5963 := (m.poolC false [3, 10] [60] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 36] [60] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 10] [60] 0 0 (by decide))
  have Z6179 := (m.poolC false [10, 17] [60] 0 0 (by decide))
  have Z6191 := (m.poolC false [10, 23] [60] 0 0 (by decide))
  have Z6227 := (m.poolC false [10, 51] [60] 0 0 (by decide))
  have Z6319 := (m.poolC false [15, 33] [60] 0 0 (by decide))
  have Z6379 := (m.poolC false [17, 36] [60] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 23] [60] 0 0 (by decide))
  have Z6419 := (m.poolC false [18, 33] [60] 0 0 (by decide))
  have Z6427 := (m.poolC false [18, 36] [60] 0 0 (by decide))
  have Z6471 := (m.poolC false [20, 36] [60] 0 0 (by decide))
  have Z6503 := (m.poolC false [23, 33] [60] 0 0 (by decide))
  have Z6511 := (m.poolC false [23, 36] [60] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6547 := (m.poolC false [27, 36] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6655 := (m.poolC false [36, 39] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h22 h28 h42 h44 h52 h64 h76 h84 h90 h94 h95 h96 h106 h108 h123 h127 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u86 := (R u22 Z1076 22)
  have u26 := (R u90 Z1288 90)
  have u31 := (R u95 Z1553 95)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u63 := (R u127 Z3211 127)
  have u58 := (R u62 (R u57 (R u42 Z2971 42) 57) 62)
  have u122 := (R u126 (R u121 (R u90 Z2998 90) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38979 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3635,(R Z7488 u52 52),(R u1 Z3 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R Z4818 u76 76),(R (R Z810 u76 76) u96 96),(R (R Z810 u76 76) u96 96)⟩,⟨(R Z1866 u108 108),Z5551,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2593,(R Z6829 u28 28),Z2593,Z2593⟩⟩,⟨⟨Z166,Z3854,Z7705,Z166⟩,⟨(R u22 Z1081 22),(R Z4913 u84 84),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u71 Z2012 71),Z5660,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2761,Z6941,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z367 71),(R Z4182 u84 84),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z5102 u84 84) u96 96),(R (R Z1364 u28 28) u31 31),(R (R Z1364 u28 28) u31 31)⟩,⟨Z2226,Z5812,Z2226,Z2226⟩,⟨(R u57 Z2938 57),Z7101,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨Z631,Z4616,Z631,Z631⟩,⟨Z1724,(R Z5431 u96 96),Z1724,Z1724⟩,⟨Z2402,(R Z6729 u52 52),Z2402,Z2402⟩,⟨Z3384,Z7278,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3694,(R (R Z7529 u28 28) u52 52),(R u65 Z23 65)⟩,⟨Z859,(R (R Z4836 u76 76) u96 96),Z859,Z859⟩,⟨Z1905,Z5578,Z1905,Z1905⟩,⟨(R Z2634 u52 52),Z6862,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u22 Z267 22),Z3881,(R (R Z7752 u28 28) u52 52),(R u22 Z267 22)⟩,⟨(R u7 Z1145 7),(R Z4979 u96 96),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2052,Z5688,Z2052,Z2052⟩,⟨(R u62 (R u22 Z2790 22) 62),(R Z6995 u28 28),(R u62 (R u22 Z2790 22) 62),(R u62 (R u22 Z2790 22) 62)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4424 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1447,(R Z5129 u84 84),Z1447,Z1447⟩,⟨(R u44 Z2251 44),Z5841,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨(R u57 Z3022 57),(R Z7161 u52 52),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z678,Z4700,Z678,Z678⟩,⟨(R Z1762 u106 106),Z5457,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u127 Z2439 127),Z6748,(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3446,Z7312,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R Z7590 u28 28),(R u1 Z40 1)⟩,⟨Z943,(R Z4856 u76 76),Z943,Z943⟩,⟨Z1948,(R Z5602 u96 96),Z1948,Z1948⟩,⟨(R Z2664 u123 123),Z6888,(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4014 u76 76),(R Z7825 u52 52),(R u71 Z318 71)⟩,⟨(R u22 Z1197 22),Z4998,(R u22 Z1197 22),(R u22 Z1197 22)⟩,⟨Z2075,Z5723,Z2075,Z2075⟩,⟨(R Z2850 u63 63),Z7040,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨Z515,Z4471,Z515,Z515⟩,⟨(R u62 (R u22 Z1520 22) 62),(R Z5157 u84 84),(R u62 (R u22 Z1520 22) 62),(R u62 (R u22 Z1520 22) 62)⟩,⟨Z2318,Z6031,Z2318,Z2318⟩,⟨(R u62 Z3191 62),Z7204,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4746 u76 76),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1794,Z5490,Z1794,Z1794⟩,⟨Z2495,Z6772,Z2495,Z2495⟩,⟨Z3509,Z7383,Z3509,Z3509⟩⟩⟩,⟨⟨⟨Z88,Z3809,(R Z7646 u28 28),Z88⟩,⟨(R u22 Z1028 22),(R Z4884 u76 76),(R u22 Z1028 22),(R u22 Z1028 22)⟩,⟨Z1974,(R Z5634 u96 96),Z1974,Z1974⟩,⟨(R Z2717 u84 84),Z6911,(R Z2717 u84 84),(R Z2717 u84 84)⟩⟩,⟨⟨(R u7 Z335 7),Z4096,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1274 121),Z5036,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2125 121),Z5745,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z2900 u52 52) u64 64),Z7068,(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨Z557,Z4502,Z557,Z557⟩,⟨(R u1 Z1672 1),(R Z5175 u84 84),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u62 Z2356 62),(R Z6527 u52 52),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3328,Z7245,Z3328,Z3328⟩⟩,⟨⟨Z758,(R (R Z4766 u76 76) u84 84),Z758,Z758⟩,⟨(R u44 Z1827 44),(R Z5517 u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u121 Z2542 121),Z6799,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3574,Z7436,Z3574,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3647,Z7495,(R u1 Z7 1)⟩,⟨(R u1 Z823 1),(R Z4822 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1870 u108 108),Z5559,(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2602,Z6834,Z2602,Z2602⟩⟩,⟨⟨(R Z190 u84 84),Z3861,Z7713,(R Z190 u84 84)⟩,⟨(R u22 Z1087 22),Z4954,(R u22 Z1087 22),(R u22 Z1087 22)⟩,⟨(R u71 Z2019 71),Z5674,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2769 u125 125),Z6960,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z386,Z4354,Z386,Z386⟩,⟨Z1369,(R Z5111 u84 84),Z1369,Z1369⟩,⟨(R (R Z2236 u108 108) u123 123),Z5820,(R (R Z2236 u108 108) u123 123),(R (R Z2236 u108 108) u123 123)⟩,⟨(R u57 Z2942 57),Z7121,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z646,Z4640,Z646,Z646⟩,⟨(R u42 Z1732 42),(R Z5439 u96 96),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R Z2422 u63 63),Z6734,(R Z2422 u63 63),(R Z2422 u63 63)⟩,⟨Z3390,Z7293,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3713,Z7552,(R u65 Z28 65)⟩,⟨Z880,(R Z4842 u76 76),Z880,Z880⟩,⟨Z1920,Z5584,Z1920,Z1920⟩,⟨Z2642,(R Z6867 u52 52),Z2642,Z2642⟩⟩,⟨⟨(R Z294 u86 86),(R Z3974 u76 76),(R (R Z7768 u28 28) u52 52),(R Z294 u86 86)⟩,⟨(R u95 (R u71 Z1163 71) 95),(R Z4984 u96 96),(R u95 (R u71 Z1163 71) 95),(R u95 (R u71 Z1163 71) 95)⟩,⟨Z2057,Z5693,Z2057,Z2057⟩,⟨(R u126 Z2806 126),Z7010,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z440,(R Z4438 u96 96),Z440,Z440⟩,⟨(R Z1470 u31 31),(R Z5133 u84 84),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z5848,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3071,Z7182,Z3071,Z3071⟩⟩,⟨⟨Z683,Z4716,Z683,Z683⟩,⟨Z1766,Z5462,Z1766,Z1766⟩,⟨(R u127 Z2444 127),Z6753,(R u127 Z2444 127),(R u127 Z2444 127)⟩,⟨Z3469,Z7326,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3780,Z7606,(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R Z4870 u76 76),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1953,(R Z5606 u96 96),Z1953,Z1953⟩,⟨Z2695,Z6893,Z2695,Z2695⟩⟩,⟨⟨(R u71 Z322 71),(R Z4022 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),Z5005,(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨Z2079,Z5729,Z2079,Z2079⟩,⟨(R u127 Z2856 127),Z7046,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z535,Z4482,Z535,Z535⟩,⟨(R u127 (R u95 Z1597 95) 127),(R Z5161 u84 84),(R u127 (R u95 Z1597 95) 127),(R u127 (R u95 Z1597 95) 127)⟩,⟨Z2332,Z6179,Z2332,Z2332⟩,⟨(R u126 Z3207 126),Z7216,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4753 u76 76) u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,Z5497,Z1805,Z1805⟩,⟨(R (R Z2505 u108 108) u128 128),Z6782,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3517,Z7398,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3824,Z7661,(R u7 (R u1 Z101 1) 7)⟩,⟨Z1049,(R Z4889 u76 76),Z1049,Z1049⟩,⟨(R u7 Z1981 7),(R Z5641 u96 96),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2735,Z6920,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z339 7),(R Z4142 u84 84),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u121 Z1280 121),Z5045,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u44 (R u42 Z2147 42) 44),Z5789,(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨Z2907,(R Z7072 u28 28),Z2907,Z2907⟩⟩,⟨⟨Z599,Z4508,Z599,Z599⟩,⟨(R u65 Z1694 65),(R Z5181 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u62 Z2364 62),Z6713,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3341,(R Z7251 u28 28),Z3341,Z3341⟩⟩,⟨⟨Z777,(R Z4802 u76 76),Z777,Z777⟩,⟨(R u44 Z1836 44),Z5523,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u121 Z2550 121),Z6805,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3589,(R Z7442 u52 52),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R Z7510 u52 52),(R u1 Z15 1)⟩,⟨(R u65 Z843 65),(R (R Z4827 u76 76) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1893,Z5563,Z1893,Z1893⟩,⟨(R Z2610 u122 122),(R Z6841 u28 28),(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3868,(R Z7721 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u22 Z1098 22),Z4964,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z2030,Z5678,Z2030,Z2030⟩,⟨(R u62 Z2774 62),(R Z6972 u28 28),(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4372 u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1375,(R (R Z5116 u84 84) u96 96),Z1375,Z1375⟩,⟨(R Z2241 u123 123),Z5829,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R u57 Z2946 57),(R Z7131 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z651,Z4654,Z651,Z651⟩,⟨Z1744,Z5445,Z1744,Z1744⟩,⟨Z2428,(R Z6738 u28 28),Z2428,Z2428⟩,⟨Z3424,(R Z7297 u28 28),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R Z7576 u52 52),(R u65 Z32 65)⟩,⟨(R (R Z913 u84 84) u86 86),(R Z4846 u76 76),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1924,(R Z5591 u96 96),Z1924,Z1924⟩,⟨Z2649,Z6875,Z2649,Z2649⟩⟩,⟨⟨(R Z298 u86 86),(R Z3990 u76 76),Z7803,(R Z298 u86 86)⟩,⟨(R u71 Z1171 71),(R Z4988 u96 96),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2067,Z5698,Z2067,Z2067⟩,⟨(R Z2821 u86 86),(R Z7020 u52 52),(R Z2821 u86 86),(R Z2821 u86 86)⟩⟩,⟨⟨(R u90 Z483 90),(R Z4450 u96 96),(R u90 Z483 90),(R u90 Z483 90)⟩,⟨(R u95 Z1485 95),(R Z5139 u84 84),(R u95 Z1485 95),(R u95 Z1485 95)⟩,⟨(R u44 Z2259 44),Z5857,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),Z7191,(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3120 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z693,(R Z4737 u76 76),Z693,Z693⟩,⟨Z1777,Z5478,Z1777,Z1777⟩,⟨(R u44 Z2459 44),Z6758,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3489,(R Z7341 u52 52),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3786,(R Z7616 u52 52),(R u65 Z65 65)⟩,⟨Z973,(R Z4874 u76 76),Z973,Z973⟩,⟨Z1963,(R Z5622 u96 96),Z1963,Z1963⟩,⟨Z2703,Z6898,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z327 71),(R Z4034 u76 76),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),Z5010,(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨Z2083,Z5734,Z2083,Z2083⟩,⟨(R u127 Z2865 127),Z7054,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨(R Z544 u76 76),Z4488,(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R (R (R Z1628 u28 28) u31 31) u64 64),(R Z5166 u84 84),(R (R (R Z1628 u28 28) u31 31) u64 64),(R (R (R Z1628 u28 28) u31 31) u64 64)⟩,⟨(R Z2342 u125 125),Z6379,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3317,Z7222,Z3317,Z3317⟩⟩,⟨⟨(R u95 (R u71 Z739 71) 95),(R (R Z4757 u76 76) u84 84),(R u95 (R u71 Z739 71) 95),(R u95 (R u71 Z739 71) 95)⟩,⟨Z1816,Z5504,Z1816,Z1816⟩,⟨(R u57 Z2512 57),Z6787,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3524,(R Z7413 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3828,Z7675,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z1072 u86 86),(R Z4894 u76 76),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u7 Z1990 7),(R Z5648 u96 96),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2744,Z6927,Z2744,Z2744⟩⟩,⟨⟨(R u7 Z343 7),(R Z4162 u84 84),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u90 Z1328 90),Z5052,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2189,Z5798,Z2189,Z2189⟩,⟨Z2917,Z7077,Z2917,Z2917⟩⟩,⟨⟨Z618,Z4538,Z618,Z618⟩,⟨(R u65 Z1701 65),(R Z5188 u84 84),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u126 Z2377 126),Z6717,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3355,Z7265,Z3355,Z3355⟩⟩,⟨⟨Z783,(R Z4807 u76 76),Z783,Z783⟩,⟨Z1850,Z5527,Z1850,Z1850⟩,⟨(R (R Z2581 u52 52) u58 58),Z6811,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3596,Z7465,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3677,Z7516,(R u65 Z19 65)⟩,⟨(R u65 Z851 65),(R (R Z4832 u76 76) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1899,Z5568,Z1899,Z1899⟩,⟨Z2629,Z6857,Z2629,Z2629⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3876,(R Z7742 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1132 7),Z4972,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2041,Z5683,Z2041,Z2041⟩,⟨(R u62 Z2783 62),Z6985,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u65 Z421 65),Z4408,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u95 Z1384 95),(R (R Z5122 u84 84) u96 96),(R u95 Z1384 95),(R u95 Z1384 95)⟩,⟨(R u44 (R u42 Z2246 42) 44),Z5835,(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u121 Z2963 121),Z7153,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z657,Z4666,Z657,Z657⟩,⟨Z1757,Z5449,Z1757,Z1757⟩,⟨(R u127 Z2433 127),Z6743,(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3430,Z7302,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3750,Z7582,(R u1 Z36 1)⟩,⟨Z935,(R Z4852 u76 76),Z935,Z935⟩,⟨Z1933,(R Z5595 u96 96),Z1933,Z1933⟩,⟨Z2658,Z6884,Z2658,Z2658⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z3998 u76 76) u96 96),(R Z7815 u52 52),(R u7 Z314 7)⟩,⟨Z1182,Z4994,Z1182,Z1182⟩,⟨Z2071,Z5703,Z2071,Z2071⟩,⟨Z2829,Z7026,Z2829,Z2829⟩⟩,⟨⟨Z499,(R Z4460 u96 96),Z499,Z499⟩,⟨(R u62 (R u22 Z1509 22) 62),(R Z5143 u84 84),(R u62 (R u22 Z1509 22) 62),(R u62 (R u22 Z1509 22) 62)⟩,⟨(R u44 Z2267 44),Z5864,(R u44 Z2267 44),(R u44 Z2267 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7196,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4742 u76 76),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨Z1789,Z5485,Z1789,Z1789⟩,⟨(R u44 Z2472 44),Z6765,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3503,(R Z7356 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3803,Z7622,(R u65 Z69 65)⟩,⟨(R (R Z994 u28 28) u52 52),(R Z4879 u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1969,(R Z5629 u96 96),Z1969,Z1969⟩,⟨Z2713,Z6905,Z2713,Z2713⟩⟩,⟨⟨(R u71 Z331 71),(R Z4044 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),Z5029,(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u57 Z2095 57),Z5739,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2874,Z7060,Z2874,Z2874⟩⟩,⟨⟨(R u44 Z550 44),Z4492,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1632 u28 28) u64 64),(R Z5170 u84 84),(R (R Z1632 u28 28) u64 64),(R (R Z1632 u28 28) u64 64)⟩,⟨(R Z2347 u125 125),Z6471,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3322,Z7240,Z3322,Z3322⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z4762 u76 76) u84 84),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1820 44),(R Z5513 u96 96),(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨(R u57 Z2524 57),Z6794,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3530,(R Z7421 u52 52),Z3530,Z3530⟩⟩⟩,⟨⟨⟨Z162,Z3833,(R Z7690 u28 28),Z162⟩,⟨(R u22 Z1077 22),(R Z4899 u76 76),(R u22 Z1077 22),(R u22 Z1077 22)⟩,⟨(R u7 Z1996 7),Z5656,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2752,Z6935,Z2752,Z2752⟩⟩,⟨⟨(R u71 Z363 71),(R Z4174 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R (R u90 Z1340 90) u94 94) u122 122),(R Z5095 u84 84),(R (R (R u90 Z1340 90) u94 94) u122 122),(R (R (R u90 Z1340 90) u94 94) u122 122)⟩,⟨Z2200,Z5805,Z2200,Z2200⟩,⟨(R Z2926 u128 128),Z7084,(R Z2926 u128 128),(R Z2926 u128 128)⟩⟩,⟨⟨Z624,Z4602,Z624,Z624⟩,⟨Z1712,Z5424,Z1712,Z1712⟩,⟨(R u126 Z2390 126),Z6723,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3373,Z7272,Z3373,Z3373⟩⟩,⟨⟨(R Z806 u76 76),(R (R Z4813 u76 76) u96 96),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1857,Z5534,Z1857,Z1857⟩,⟨(R (R Z2586 u52 52) u58 58),Z6818,(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩,⟨Z3616,Z7476,Z3616,Z3616⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3642,(R Z7491 u28 28),(R u1 Z4 1)⟩,⟨Z811,(R Z4819 u76 76),Z811,Z811⟩,⟨Z1867,Z5552,Z1867,Z1867⟩,⟨Z2596,Z6831,Z2596,Z2596⟩⟩,⟨⟨Z180,Z3858,Z7706,Z180⟩,⟨(R u22 Z1082 22),(R Z4914 u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u71 Z2013 71),Z5661,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2764,(R Z6944 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z368 71),(R Z4318 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R Z5103 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2228,Z5814,Z2228,Z2228⟩,⟨(R u57 Z2939 57),(R Z7105 u52 52),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z632,Z4622,Z632,Z632⟩,⟨(R u42 Z1726 42),(R Z5432 u96 96),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨Z2403,Z6731,Z2403,Z2403⟩,⟨Z3385,Z7280,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3696,Z7540,(R u65 Z25 65)⟩,⟨Z864,(R Z4838 u76 76),Z864,Z864⟩,⟨Z1911,Z5579,Z1911,Z1911⟩,⟨(R Z2635 u52 52),Z6863,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z269,Z3899,(R Z7754 u28 28),Z269⟩,⟨(R u7 Z1148 7),(R Z4980 u96 96),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2053,Z5689,Z2053,Z2053⟩,⟨(R u62 (R u22 Z2792 22) 62),(R Z6996 u28 28),(R u62 (R u22 Z2792 22) 62),(R u62 (R u22 Z2792 22) 62)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4426 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1455,(R Z5130 u84 84),Z1455,Z1455⟩,⟨(R u44 Z2252 44),Z5844,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u57 Z3032 57),Z7164,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z679,Z4702,Z679,Z679⟩,⟨(R Z1763 u106 106),Z5458,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2440,Z6749,Z2440,Z2440⟩,⟨Z3449,Z7314,Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3775,(R Z7591 u28 28),(R u1 Z41 1)⟩,⟨Z958,(R Z4857 u76 76),Z958,Z958⟩,⟨Z1949,(R Z5603 u96 96),Z1949,Z1949⟩,⟨(R Z2665 u123 123),Z6889,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4016 u76 76),(R Z7830 u52 52),(R u71 Z319 71)⟩,⟨Z1200,Z4999,Z1200,Z1200⟩,⟨Z2076,Z5725,Z2076,Z2076⟩,⟨(R Z2851 u63 63),Z7041,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z517,Z4472,Z517,Z517⟩,⟨(R u127 (R u95 Z1592 95) 127),(R Z5158 u84 84),(R u127 (R u95 Z1592 95) 127),(R u127 (R u95 Z1592 95) 127)⟩,⟨Z2319,Z6043,Z2319,Z2319⟩,⟨(R u62 Z3192 62),Z7207,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4747 u76 76),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1796,Z5491,Z1796,Z1796⟩,⟨(R (R Z2501 u108 108) u128 128),Z6773,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3510,(R Z7386 u52 52),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3818,(R Z7649 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u22 Z1032 22),(R Z4885 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨Z1975,(R Z5635 u96 96),Z1975,Z1975⟩,⟨(R Z2718 u84 84),Z6912,(R Z2718 u84 84),(R Z2718 u84 84)⟩⟩,⟨⟨(R u7 Z336 7),Z4112,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),Z5038,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2126 121),Z5747,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z2902 u64 64),Z7069,(R Z2902 u64 64),(R Z2902 u64 64)⟩⟩,⟨⟨(R u44 Z559 44),Z4504,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R u1 Z1675 1),(R Z5176 u84 84),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u62 Z2358 62),(R Z6547 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3333,(R Z7246 u52 52),Z3333,Z3333⟩⟩,⟨⟨Z770,(R Z4799 u76 76),Z770,Z770⟩,⟨(R u44 Z1829 44),(R Z5518 u96 96),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨(R u121 Z2544 121),Z6800,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3575,Z7437,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,(R Z7499 u52 52),(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z4823 u76 76),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1871,Z5560,Z1871,Z1871⟩,⟨Z2605,Z6836,Z2605,Z2605⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3862,(R Z7716 u52 52),(R (R Z191 u76 76) u84 84)⟩,⟨(R u22 Z1088 22),Z4958,(R u22 Z1088 22),(R u22 Z1088 22)⟩,⟨(R u71 Z2021 71),Z5675,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2770 u125 125),Z6964,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z387,Z4356,Z387,Z387⟩,⟨Z1370,(R Z5112 u84 84),Z1370,Z1370⟩,⟨(R (R Z2238 u108 108) u123 123),Z5821,(R (R Z2238 u108 108) u123 123),(R (R Z2238 u108 108) u123 123)⟩,⟨(R u57 Z2943 57),Z7122,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨Z647,Z4642,Z647,Z647⟩,⟨Z1735,(R Z5440 u96 96),Z1735,Z1735⟩,⟨Z2423,Z6735,Z2423,Z2423⟩,⟨Z3412,Z7294,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3715,Z7554,(R u65 Z29 65)⟩,⟨(R Z888 u26 26),(R Z4843 u76 76),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1921,(R Z5587 u96 96),Z1921,Z1921⟩,⟨Z2643,Z6869,Z2643,Z2643⟩⟩,⟨⟨Z295,(R Z3976 u76 76),Z7798,Z295⟩,⟨(R u71 Z1165 71),(R Z4985 u96 96),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2058,Z5694,Z2058,Z2058⟩,⟨(R u126 Z2809 126),Z7016,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u42 Z453 42),(R Z4440 u96 96),(R u42 Z453 42),(R u42 Z453 42)⟩,⟨(R Z1471 u31 31),(R Z5134 u84 84),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u44 (R u42 Z2256 42) 44),Z5850,(R u44 (R u42 Z2256 42) 44),(R u44 (R u42 Z2256 42) 44)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7188,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z685,Z4724,Z685,Z685⟩,⟨Z1771,Z5474,Z1771,Z1771⟩,⟨(R u127 Z2446 127),(R Z6754 u28 28),(R u127 Z2446 127),(R u127 Z2446 127)⟩,⟨Z3470,Z7332,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3782,Z7607,(R u65 Z62 65)⟩,⟨(R Z968 u84 84),(R Z4871 u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1955,(R Z5617 u96 96),Z1955,Z1955⟩,⟨Z2697,Z6894,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z324 71),(R Z4024 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u86 86),Z5006,(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨Z2080,Z5730,Z2080,Z2080⟩,⟨(R u127 Z2859 127),Z7047,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R Z540 u76 76),Z4483,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u127 (R u95 Z1598 95) 127),(R Z5162 u84 84),(R u127 (R u95 Z1598 95) 127),(R u127 (R u95 Z1598 95) 127)⟩,⟨Z2334,Z6191,Z2334,Z2334⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7219,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4754 u76 76) u84 84),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1813,Z5500,Z1813,Z1813⟩,⟨(R (R Z2506 u108 108) u128 128),(R Z6783 u28 28),(R (R Z2506 u108 108) u128 128),(R (R Z2506 u108 108) u128 128)⟩,⟨Z3519,Z7400,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3825,(R Z7665 u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1062,(R Z4890 u76 76),Z1062,Z1062⟩,⟨(R u7 Z1984 7),(R Z5644 u96 96),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2738,Z6924,Z2738,Z2738⟩⟩,⟨⟨(R u7 Z340 7),(R Z4144 u84 84),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u90 Z1316 90),Z5048,(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 (R u42 Z2149 42) 44),Z5793,(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z2910,Z7074,Z2910,Z2910⟩⟩,⟨⟨Z602,Z4524,Z602,Z602⟩,⟨(R u65 Z1695 65),(R Z5184 u84 84),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u62 (R u42 Z2365 42) 62),Z6714,(R u62 (R u42 Z2365 42) 62),(R u62 (R u42 Z2365 42) 62)⟩,⟨Z3351,(R Z7252 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z779,(R Z4804 u76 76),Z779,Z779⟩,⟨Z1845,Z5524,Z1845,Z1845⟩,⟨(R u121 Z2551 121),Z6807,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3591,Z7443,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3670,(R Z7512 u28 28),(R u1 Z16 1)⟩,⟨(R u65 Z845 65),(R (R Z4829 u76 76) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1894,Z5564,Z1894,Z1894⟩,⟨(R Z2611 u122 122),(R Z6842 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3873,Z7722,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u22 Z1100 22),(R Z4966 u96 96),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z2031,Z5680,Z2031,Z2031⟩,⟨(R u62 Z2777 62),Z6976,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z405 1),Z4376,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u95 Z1378 95),(R (R Z5119 u84 84) u96 96),(R u95 Z1378 95),(R u95 Z1378 95)⟩,⟨(R u44 (R u42 Z2243 42) 44),Z5830,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R (R u57 Z2948 57) u58 58),Z7145,(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨Z652,Z4658,Z652,Z652⟩,⟨Z1750,Z5446,Z1750,Z1750⟩,⟨Z2429,Z6740,Z2429,Z2429⟩,⟨Z3425,Z7299,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3737,(R Z7578 u28 28),(R u65 Z33 65)⟩,⟨Z917,(R Z4847 u76 76),Z917,Z917⟩,⟨Z1925,(R Z5592 u96 96),Z1925,Z1925⟩,⟨Z2651,(R Z6876 u52 52),Z2651,Z2651⟩⟩,⟨⟨(R u7 Z304 7),(R Z3992 u76 76),(R Z7806 u52 52),(R u7 Z304 7)⟩,⟨(R u95 (R u71 Z1172 71) 95),(R Z4989 u96 96),(R u95 (R u71 Z1172 71) 95),(R u95 (R u71 Z1172 71) 95)⟩,⟨Z2068,Z5699,Z2068,Z2068⟩,⟨Z2825,Z7022,Z2825,Z2825⟩⟩,⟨⟨(R (R Z488 u76 76) u106 106),(R Z4454 u96 96),(R (R Z488 u76 76) u106 106),(R (R Z488 u76 76) u106 106)⟩,⟨(R u95 Z1487 95),(R Z5140 u84 84),(R u95 Z1487 95),(R u95 Z1487 95)⟩,⟨(R u44 Z2260 44),Z5858,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R (R Z3121 u108 108) u122 122) u123 123),(R Z7192 u28 28),(R (R (R Z3121 u108 108) u122 122) u123 123),(R (R (R Z3121 u108 108) u122 122) u123 123)⟩⟩,⟨⟨Z696,(R (R Z4738 u76 76) u96 96),Z696,Z696⟩,⟨Z1779,Z5479,Z1779,Z1779⟩,⟨(R u44 Z2461 44),Z6759,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3498,(R Z7343 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3787,Z7618,(R u65 Z66 65)⟩,⟨Z976,(R Z4876 u76 76),Z976,Z976⟩,⟨Z1965,(R Z5623 u96 96),Z1965,Z1965⟩,⟨Z2704,(R Z6899 u52 52),Z2704,Z2704⟩⟩,⟨⟨(R u71 Z328 71),(R Z4036 u76 76),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),Z5021,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 (R u42 Z2086 42) 57),Z5735,(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R u127 Z2866 127),Z7055,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z545,Z4489,Z545,Z545⟩,⟨(R (R (R Z1629 u28 28) u31 31) u64 64),(R Z5167 u84 84),(R (R (R Z1629 u28 28) u31 31) u64 64),(R (R (R Z1629 u28 28) u31 31) u64 64)⟩,⟨(R Z2344 u125 125),Z6407,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4759 u76 76) u84 84),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1817,Z5506,Z1817,Z1817⟩,⟨(R u57 Z2515 57),Z6788,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3525,Z7415,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z141,Z3829,(R Z7676 u52 52),Z141⟩,⟨(R Z1073 u86 86),(R Z4895 u76 76),(R Z1073 u86 86),(R Z1073 u86 86)⟩,⟨(R u7 Z1992 7),(R Z5650 u96 96),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2748,Z6932,Z2748,Z2748⟩⟩,⟨⟨(R u7 Z344 7),(R Z4164 u84 84),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R (R u90 Z1336 90) u94 94) u122 122),Z5054,(R (R (R u90 Z1336 90) u94 94) u122 122),(R (R (R u90 Z1336 90) u94 94) u122 122)⟩,⟨(R u44 Z2194 44),Z5799,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z2920,Z7079,Z2920,Z2920⟩⟩,⟨⟨Z620,Z4540,Z620,Z620⟩,⟨(R u65 Z1703 65),(R Z5190 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2382 126),Z6718,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3357,Z7266,Z3357,Z3357⟩⟩,⟨⟨Z788,(R Z4809 u76 76),Z788,Z788⟩,⟨Z1851,Z5528,Z1851,Z1851⟩,⟨(R (R Z2582 u52 52) u58 58),Z6812,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3613,Z7469,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3689,Z7517,(R u65 Z20 65)⟩,⟨(R u65 Z853 65),(R (R Z4833 u76 76) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1900,Z5569,Z1900,Z1900⟩,⟨Z2630,Z6858,Z2630,Z2630⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3877,(R Z7743 u28 28),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1135 7),Z4973,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2042,Z5684,Z2042,Z2042⟩,⟨(R u62 Z2786 62),Z6986,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u65 Z422 65),Z4412,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1391 u123 123),(R (R Z5124 u84 84) u96 96),(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R u44 Z2247 44),Z5838,(R u44 Z2247 44),(R u44 Z2247 44)⟩,⟨(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),Z7155,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125),(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨Z663,Z4668,Z663,Z663⟩,⟨(R Z1759 u106 106),Z5450,(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u127 Z2435 127),Z6745,(R u127 Z2435 127),(R u127 Z2435 127)⟩,⟨Z3441,(R Z7305 u52 52),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3754,Z7583,(R u1 Z37 1)⟩,⟨Z938,(R Z4853 u76 76),Z938,Z938⟩,⟨Z1934,(R Z5596 u96 96),Z1934,Z1934⟩,⟨(R Z2660 u123 123),Z6885,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4000 u76 76) u96 96),(R Z7817 u52 52),(R u7 Z315 7)⟩,⟨Z1189,Z4995,Z1189,Z1189⟩,⟨Z2072,Z5705,Z2072,Z2072⟩,⟨(R Z2847 u63 63),(R Z7029 u52 52),(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨Z503,(R Z4462 u96 96),Z503,Z503⟩,⟨(R u62 Z1510 62),(R Z5144 u84 84),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2295,Z5866,Z2295,Z2295⟩,⟨(R u62 Z3181 62),(R Z7200 u52 52),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨(R Z703 u94 94),(R Z4743 u76 76),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1790,Z5486,Z1790,Z1790⟩,⟨Z2482,Z6766,Z2482,Z2482⟩,⟨Z3505,Z7370,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3805,(R Z7633 u28 28),(R u65 Z70 65)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z4880 u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1971,(R Z5630 u96 96),Z1971,Z1971⟩,⟨(R Z2714 u84 84),Z6906,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4050 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u121 (R u90 Z1268 90) 121),Z5030,(R u121 (R u90 Z1268 90) 121),(R u121 (R u90 Z1268 90) 121)⟩,⟨(R u57 Z2100 57),Z5740,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z2878,Z7061,Z2878,Z2878⟩⟩,⟨⟨Z551,Z4494,Z551,Z551⟩,⟨Z1659,(R Z5172 u84 84),Z1659,Z1659⟩,⟨Z2348,Z6503,Z2348,Z2348⟩,⟨Z3323,Z7241,Z3323,Z3323⟩⟩,⟨⟨(R u95 (R u71 Z748 71) 95),(R (R Z4763 u76 76) u84 84),(R u95 (R u71 Z748 71) 95),(R u95 (R u71 Z748 71) 95)⟩,⟨Z1822,(R Z5514 u96 96),Z1822,Z1822⟩,⟨(R u121 Z2535 121),Z6795,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3531,Z7423,Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z163,Z3837,(R Z7691 u28 28),Z163⟩,⟨(R u22 Z1078 22),(R Z4901 u76 76),(R u22 Z1078 22),(R u22 Z1078 22)⟩,⟨(R u7 Z1997 7),Z5657,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2755,Z6938,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z364 71),(R Z4176 u84 84),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1341,(R Z5098 u84 84),Z1341,Z1341⟩,⟨Z2206,Z5808,Z2206,Z2206⟩,⟨(R Z2928 u128 128),Z7089,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨Z625,Z4610,Z625,Z625⟩,⟨(R u42 Z1714 42),Z5427,(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨(R u126 Z2394 126),Z6724,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3375,Z7273,Z3375,Z3375⟩⟩,⟨⟨(R (R Z807 u76 76) u96 96),(R Z4814 u76 76),(R (R Z807 u76 76) u96 96),(R (R Z807 u76 76) u96 96)⟩,⟨Z1860,Z5535,Z1860,Z1860⟩,⟨Z2587,Z6821,Z2587,Z2587⟩,⟨Z3617,(R Z7477 u52 52),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,Z7493,(R u1 Z5 1)⟩,⟨(R u1 Z814 1),(R Z4820 u76 76),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1868 u108 108),Z5556,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨Z2598,Z6832,Z2598,Z2598⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3859,Z7707,(R (R Z188 u76 76) u84 84)⟩,⟨(R u22 Z1084 22),(R Z4918 u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u71 Z2016 71),Z5672,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2766 u125 125),Z6953,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z4321,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R (R Z1366 u28 28) u31 31),(R Z5107 u84 84),(R (R Z1366 u28 28) u31 31),(R (R Z1366 u28 28) u31 31)⟩,⟨Z2230,Z5817,Z2230,Z2230⟩,⟨(R u57 Z2940 57),Z7107,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z635,Z4634,Z635,Z635⟩,⟨(R u42 Z1729 42),(R Z5436 u96 96),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨Z2408,Z6732,Z2408,Z2408⟩,⟨Z3386,(R Z7281 u52 52),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3710,Z7541,(R u65 Z26 65)⟩,⟨Z868,(R Z4840 u76 76),Z868,Z868⟩,⟨Z1914,Z5581,Z1914,Z1914⟩,⟨(R Z2637 u52 52),Z6864,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z288,(R Z3903 u84 84),(R (R Z7757 u28 28) u52 52),Z288⟩,⟨(R u71 Z1158 71),(R Z4982 u96 96),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2054,Z5690,Z2054,Z2054⟩,⟨(R u126 Z2800 126),(R (R Z6999 u28 28) u52 52),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4428 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1464,(R Z5131 u84 84),Z1464,Z1464⟩,⟨(R u44 (R u42 Z2253 42) 44),Z5845,(R u44 (R u42 Z2253 42) 44),(R u44 (R u42 Z2253 42) 44)⟩,⟨(R u57 Z3033 57),Z7177,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z680,Z4710,Z680,Z680⟩,⟨(R Z1764 u106 106),Z5460,(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u127 Z2441 127),Z6750,(R u127 Z2441 127),(R u127 Z2441 127)⟩,⟨Z3451,Z7321,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3776,(R (R Z7595 u28 28) u52 52),(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z4868 u76 76),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1950,(R Z5604 u96 96),Z1950,Z1950⟩,⟨Z2693,Z6890,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z320 71),(R Z4018 u76 76),(R Z7848 u52 52),(R u71 Z320 71)⟩,⟨Z1201,Z5000,Z1201,Z1201⟩,⟨Z2077,Z5726,Z2077,Z2077⟩,⟨Z2852,Z7042,Z2852,Z2852⟩⟩,⟨⟨Z518,Z4478,Z518,Z518⟩,⟨(R u127 (R u95 Z1594 95) 127),(R Z5159 u84 84),(R u127 (R u95 Z1594 95) 127),(R u127 (R u95 Z1594 95) 127)⟩,⟨Z2320,Z6079,Z2320,Z2320⟩,⟨(R u62 Z3193 62),Z7208,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4748 u76 76),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,Z5492,Z1797,Z1797⟩,⟨(R (R Z2503 u108 108) u128 128),Z6779,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨Z3512,Z7387,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3821,(R (R Z7650 u28 28) u52 52),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1038,(R Z4886 u76 76),Z1038,Z1038⟩,⟨Z1976,(R Z5636 u96 96),Z1976,Z1976⟩,⟨Z2719,Z6918,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z337 7),Z4116,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),Z5039,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2128 121),Z5748,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z2904 u52 52) u64 64),Z7070,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u44 Z561 44),Z4505,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R u65 Z1689 65),(R Z5178 u84 84),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u62 (R u42 Z2360 42) 62),(R (R Z6563 u28 28) u52 52),(R u62 (R u42 Z2360 42) 62),(R u62 (R u42 Z2360 42) 62)⟩,⟨Z3335,Z7247,Z3335,Z3335⟩⟩,⟨⟨Z771,(R (R Z4800 u76 76) u96 96),Z771,Z771⟩,⟨Z1831,(R Z5519 u96 96),Z1831,Z1831⟩,⟨(R u121 Z2547 121),Z6801,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3577,Z7438,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3651,(R Z7502 u28 28),(R u1 Z13 1)⟩,⟨(R u1 Z827 1),(R Z4824 u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1873,Z5561,Z1873,Z1873⟩,⟨(R Z2607 u122 122),(R Z6837 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3864,Z7718,(R (R Z192 u76 76) u84 84)⟩,⟨(R u22 Z1092 22),Z4962,(R u22 Z1092 22),(R u22 Z1092 22)⟩,⟨(R u71 Z2022 71),Z5676,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2771 u125 125),Z6965,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4360,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u95 Z1372 95),(R Z5113 u84 84),(R u95 Z1372 95),(R u95 Z1372 95)⟩,⟨(R (R Z2239 u108 108) u123 123),Z5824,(R (R Z2239 u108 108) u123 123),(R (R Z2239 u108 108) u123 123)⟩,⟨(R u57 Z2944 57),Z7123,(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨Z649,Z4644,Z649,Z649⟩,⟨Z1739,(R Z5441 u96 96),Z1739,Z1739⟩,⟨(R Z2426 u63 63),Z6736,(R Z2426 u63 63),(R Z2426 u63 63)⟩,⟨Z3413,Z7295,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3729,Z7556,(R u65 Z30 65)⟩,⟨(R u90 Z899 90),(R Z4844 u76 76),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1922,(R Z5589 u96 96),Z1922,Z1922⟩,⟨Z2645,Z6871,Z2645,Z2645⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z3978 u76 76) u84 84),Z7800,(R Z296 u86 86)⟩,⟨(R u71 Z1167 71),(R Z4986 u96 96),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2061,Z5695,Z2061,Z2061⟩,⟨(R u126 Z2812 126),Z7017,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4442 u96 96),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1472,(R Z5135 u84 84),Z1472,Z1472⟩,⟨(R u44 (R u42 Z2257 42) 44),Z5854,(R u44 (R u42 Z2257 42) 44),(R u44 (R u42 Z2257 42) 44)⟩,⟨(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),Z7189,(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128),(R (R (R (R Z3118 u108 108) u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z689,(R (R Z4733 u76 76) u84 84),Z689,Z689⟩,⟨Z1773,Z5476,Z1773,Z1773⟩,⟨Z2449,Z6756,Z2449,Z2449⟩,⟨Z3471,(R Z7333 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3783,Z7612,(R u65 Z63 65)⟩,⟨Z969,(R Z4872 u76 76),Z969,Z969⟩,⟨Z1961,(R Z5618 u96 96),Z1961,Z1961⟩,⟨Z2698,Z6895,Z2698,Z2698⟩⟩,⟨⟨(R u71 Z325 71),(R Z4026 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1232 u86 86) u96 96),Z5007,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,⟨Z2081,Z5732,Z2081,Z2081⟩,⟨(R u127 Z2860 127),Z7048,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R Z541 u76 76),Z4484,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R (R u95 Z1600 95) u96 96),(R Z5163 u84 84),(R (R u95 Z1600 95) u96 96),(R (R u95 Z1600 95) u96 96)⟩,⟨Z2336,(R Z6227 u52 52),Z2336,Z2336⟩,⟨(R u127 (R u95 Z3257 95) 127),Z7220,(R u127 (R u95 Z3257 95) 127),(R u127 (R u95 Z3257 95) 127)⟩⟩,⟨⟨(R u71 Z733 71),(R (R (R Z4755 u76 76) u84 84) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1814,Z5501,Z1814,Z1814⟩,⟨Z2507,Z6785,Z2507,Z2507⟩,⟨Z3521,Z7405,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3826,Z7667,(R u71 (R u65 Z125 65) 71)⟩,⟨Z1067,(R Z4891 u76 76),Z1067,Z1067⟩,⟨(R u7 Z1986 7),(R Z5645 u96 96),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2740,Z6925,Z2740,Z2740⟩⟩,⟨⟨(R u7 Z341 7),(R Z4154 u84 84),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1317 90),Z5049,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R u42 Z2151 42) 44),Z5794,(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z2911,Z7075,Z2911,Z2911⟩⟩,⟨⟨Z609,Z4526,Z609,Z609⟩,⟨(R u65 Z1698 65),(R Z5185 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u62 (R u42 Z2367 42) 62),Z6715,(R u62 (R u42 Z2367 42) 62),(R u62 (R u42 Z2367 42) 62)⟩,⟨Z3352,(R (R Z7255 u28 28) u52 52),Z3352,Z3352⟩⟩,⟨⟨Z780,(R Z4805 u76 76),Z780,Z780⟩,⟨Z1847,Z5525,Z1847,Z1847⟩,⟨Z2556,(R Z6808 u28 28),Z2556,Z2556⟩,⟨Z3593,(R Z7447 u28 28),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3671,Z7514,(R u1 Z17 1)⟩,⟨(R u65 Z847 65),(R (R Z4830 u76 76) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1895,Z5566,Z1895,Z1895⟩,⟨(R Z2612 u122 122),(R (R Z6846 u28 28) u52 52),(R Z2612 u122 122),(R Z2612 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3874,(R Z7725 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u22 Z1102 22),Z4967,(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2032,Z5681,Z2032,Z2032⟩,⟨(R u62 Z2780 62),(R Z6980 u52 52),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4392,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u95 Z1379 95),(R (R Z5120 u84 84) u96 96),(R u95 Z1379 95),(R u95 Z1379 95)⟩,⟨(R u44 (R u42 Z2244 42) 44),Z5832,(R u44 (R u42 Z2244 42) 44),(R u44 (R u42 Z2244 42) 44)⟩,⟨(R u121 Z2961 121),Z7146,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z653,Z4660,Z653,Z653⟩,⟨Z1751,Z5447,Z1751,Z1751⟩,⟨(R u127 Z2430 127),Z6741,(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3427,Z7300,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,Z7580,(R u65 Z34 65)⟩,⟨Z919,(R Z4850 u76 76),Z919,Z919⟩,⟨Z1928,(R Z5593 u96 96),Z1928,Z1928⟩,⟨Z2652,Z6877,Z2652,Z2652⟩⟩,⟨⟨(R u7 Z306 7),(R Z3994 u76 76),Z7809,(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),Z4991,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2069,Z5700,Z2069,Z2069⟩,⟨Z2826,Z7024,Z2826,Z2826⟩⟩,⟨⟨Z493,(R Z4456 u96 96),Z493,Z493⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5141 u84 84),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u44 Z2261 44),Z5860,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7194,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4739 u76 76),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1787,Z5481,Z1787,Z1787⟩,⟨Z2463,(R Z6762 u52 52),Z2463,Z2463⟩,⟨Z3500,Z7347,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3789,Z7620,(R u65 Z67 65)⟩,⟨Z982,(R Z4877 u76 76),Z982,Z982⟩,⟨Z1966,(R Z5625 u96 96),Z1966,Z1966⟩,⟨Z2706,Z6900,Z2706,Z2706⟩⟩,⟨⟨(R u71 Z329 71),(R Z4038 u76 76),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1253 57),Z5026,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u57 (R u42 Z2089 42) 57),Z5736,(R u57 (R u42 Z2089 42) 57),(R u57 (R u42 Z2089 42) 57)⟩,⟨(R u127 Z2868 127),Z7056,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z547,Z4490,Z547,Z547⟩,⟨(R (R Z1630 u31 31) u64 64),(R Z5168 u84 84),(R (R Z1630 u31 31) u64 64),(R (R Z1630 u31 31) u64 64)⟩,⟨(R Z2345 u125 125),Z6419,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3319,Z7232,Z3319,Z3319⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4760 u76 76) u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1818,(R Z5509 u96 96),Z1818,Z1818⟩,⟨(R u57 Z2518 57),(R Z6791 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3527,Z7416,Z3527,Z3527⟩⟩⟩,⟨⟨⟨Z160,Z3830,Z7677,Z160⟩,⟨(R Z1074 u86 86),(R Z4896 u76 76),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u7 Z1993 7),Z5654,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2749,Z6933,Z2749,Z2749⟩⟩,⟨⟨(R u71 Z361 71),(R Z4166 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R (R u90 Z1337 90) u94 94) u122 122),(R Z5090 u84 84),(R (R (R u90 Z1337 90) u94 94) u122 122),(R (R (R u90 Z1337 90) u94 94) u122 122)⟩,⟨(R u44 Z2196 44),Z5800,(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z2923,Z7082,Z2923,Z2923⟩⟩,⟨⟨Z621,Z4548,Z621,Z621⟩,⟨(R u65 Z1704 65),(R Z5418 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2384 126),Z6719,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3359,Z7267,Z3359,Z3359⟩⟩,⟨⟨Z799,(R Z4810 u76 76),Z799,Z799⟩,⟨Z1854,Z5529,Z1854,Z1854⟩,⟨(R (R Z2584 u52 52) u58 58),Z6813,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3614,(R Z7472 u52 52),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3690,(R Z7520 u52 52),(R u65 Z21 65)⟩,⟨(R u65 Z854 65),(R (R Z4834 u76 76) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1902,Z5570,Z1902,Z1902⟩,⟨Z2632,Z6860,Z2632,Z2632⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3878,(R Z7748 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1139 7),Z4976,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2044,Z5685,Z2044,Z2044⟩,⟨(R u62 (R u22 Z2787 22) 62),(R Z6990 u52 52),(R u62 (R u22 Z2787 22) 62),(R u62 (R u22 Z2787 22) 62)⟩⟩,⟨⟨(R u65 Z424 65),Z4416,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u90 Z1424 90),(R (R Z5125 u84 84) u96 96),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u44 Z2249 44),Z5839,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u57 Z3020 57),(R Z7156 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z675,Z4686,Z675,Z675⟩,⟨(R Z1760 u106 106),Z5451,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u127 Z2437 127),(R Z6746 u52 52),(R u127 Z2437 127),(R u127 Z2437 127)⟩,⟨Z3443,Z7307,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R Z7586 u52 52),(R u1 Z38 1)⟩,⟨Z940,(R Z4854 u76 76),Z940,Z940⟩,⟨Z1937,(R Z5600 u96 96),Z1937,Z1937⟩,⟨(R Z2661 u123 123),Z6886,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4002 u76 76),(R Z7821 u52 52),(R u7 Z316 7)⟩,⟨(R u22 Z1193 22),Z4996,(R u22 Z1193 22),(R u22 Z1193 22)⟩,⟨Z2073,Z5718,Z2073,Z2073⟩,⟨Z2848,Z7038,Z2848,Z2848⟩⟩,⟨⟨Z512,(R Z4464 u96 96),Z512,Z512⟩,⟨(R u62 (R u22 Z1515 22) 62),(R Z5145 u84 84),(R u62 (R u22 Z1515 22) 62),(R u62 (R u22 Z1515 22) 62)⟩,⟨Z2310,Z5869,Z2310,Z2310⟩,⟨(R u62 Z3182 62),Z7202,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨(R Z704 u94 94),(R Z4744 u76 76),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1791,Z5488,Z1791,Z1791⟩,⟨Z2484,Z6768,Z2484,Z2484⟩,⟨Z3506,(R Z7375 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3806,Z7637,(R u65 Z71 65)⟩,⟨Z1023,(R Z4881 u76 76),Z1023,Z1023⟩,⟨Z1972,(R Z5632 u96 96),Z1972,Z1972⟩,⟨(R Z2715 u84 84),Z6909,(R Z2715 u84 84),(R Z2715 u84 84)⟩⟩,⟨⟨(R u71 Z333 71),(R Z4072 u96 96),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1270 90) 121),Z5033,(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u121 Z2121 121),Z5741,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z2888,Z7062,Z2888,Z2888⟩⟩,⟨⟨(R u44 Z553 44),Z4498,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R u1 Z1663 1),(R Z5173 u84 84),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u62 Z2351 62),Z6511,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3326,Z7242,Z3326,Z3326⟩⟩,⟨⟨(R u71 Z749 71),(R (R Z4764 u76 76) u84 84),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1823 44),(R Z5515 u96 96),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u121 Z2538 121),(R Z6796 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3534,(R Z7424 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z164,Z3839,(R Z7692 u28 28),Z164⟩,⟨(R u22 Z1079 22),(R (R Z4908 u84 84) u96 96),(R u22 Z1079 22),(R u22 Z1079 22)⟩,⟨(R u71 Z2007 71),Z5658,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2757,Z6939,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z365 71),(R Z4178 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1362 u28 28) u31 31),(R Z5099 u84 84),(R (R Z1362 u28 28) u31 31),(R (R Z1362 u28 28) u31 31)⟩,⟨Z2207,Z5809,Z2207,Z2207⟩,⟨(R Z2929 u128 128),Z7096,(R Z2929 u128 128),(R Z2929 u128 128)⟩⟩,⟨⟨Z628,Z4612,Z628,Z628⟩,⟨(R u42 Z1720 42),Z5428,(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨(R Z2396 u106 106),Z6725,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3376,Z7275,Z3376,Z3376⟩⟩,⟨⟨(R Z808 u96 96),(R Z4815 u76 76),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1863,Z5539,Z1863,Z1863⟩,⟨Z2589,Z6823,Z2589,Z2589⟩,⟨Z3619,Z7478,Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,Z7494,(R u1 Z6 1)⟩,⟨(R u1 Z817 1),(R Z4821 u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1869 u108 108),Z5557,(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2599,Z6833,Z2599,Z2599⟩⟩,⟨⟨(R Z189 u76 76),Z3860,Z7712,(R Z189 u76 76)⟩,⟨(R u22 Z1086 22),(R Z4919 u84 84),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u71 Z2018 71),Z5673,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2767 u125 125),(R Z6957 u52 52),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4342,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u95 Z1368 95),(R Z5108 u84 84),(R u95 Z1368 95),(R u95 Z1368 95)⟩,⟨Z2233,Z5819,Z2233,Z2233⟩,⟨(R u57 Z2941 57),Z7112,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z644,Z4638,Z644,Z644⟩,⟨(R u42 Z1730 42),(R Z5438 u96 96),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨Z2412,Z6733,Z2412,Z2412⟩,⟨Z3388,Z7282,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3712,Z7547,(R u65 Z27 65)⟩,⟨(R u22 Z877 22),(R Z4841 u76 76),(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1919,Z5582,Z1919,Z1919⟩,⟨Z2640,Z6866,Z2640,Z2640⟩⟩,⟨⟨Z291,Z3947,(R Z7758 u28 28),Z291⟩,⟨(R u71 Z1161 71),(R Z4983 u96 96),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2055,Z5691,Z2055,Z2055⟩,⟨(R u126 Z2803 126),Z7009,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z436,(R Z4434 u96 96),Z436,Z436⟩,⟨(R Z1469 u31 31),(R Z5132 u84 84),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z5847,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨(R u57 Z3034 57),Z7181,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z682,Z4712,Z682,Z682⟩,⟨Z1765,Z5461,Z1765,Z1765⟩,⟨(R u127 Z2443 127),Z6751,(R u127 Z2443 127),(R u127 Z2443 127)⟩,⟨Z3456,Z7324,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3778,Z7605,(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z4869 u76 76),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1951,(R Z5605 u96 96),Z1951,Z1951⟩,⟨Z2694,(R Z6891 u28 28),Z2694,Z2694⟩⟩,⟨⟨(R u71 Z321 71),(R Z4020 u76 76),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),Z5004,(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨Z2078,Z5728,Z2078,Z2078⟩,⟨(R u127 Z2853 127),(R Z7043 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z519,Z4481,Z519,Z519⟩,⟨(R u127 (R u95 Z1595 95) 127),(R Z5160 u84 84),(R u127 (R u95 Z1595 95) 127),(R u127 (R u95 Z1595 95) 127)⟩,⟨Z2323,Z6103,Z2323,Z2323⟩,⟨(R (R u62 (R Z3194 u58 58) 62) u64 64),Z7209,(R (R u62 (R Z3194 u58 58) 62) u64 64),(R (R u62 (R Z3194 u58 58) 62) u64 64)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4749 u76 76),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1799,Z5496,Z1799,Z1799⟩,⟨(R Z2504 u128 128),Z6780,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3515,(R Z7390 u52 52),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3823,Z7660,(R u7 (R u1 Z100 1) 7)⟩,⟨Z1041,(R Z4887 u76 76),Z1041,Z1041⟩,⟨Z1977,(R Z5640 u96 96),Z1977,Z1977⟩,⟨Z2729,Z6919,Z2729,Z2729⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4138 u84 84) u96 96),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1279 121),Z5040,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2131 u106 106),Z5750,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2905,Z7071,Z2905,Z2905⟩⟩,⟨⟨(R u44 Z564 44),Z4506,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R u65 Z1692 65),(R Z5180 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u62 Z2362 62),Z6655,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3339,(R Z7250 u28 28),Z3339,Z3339⟩⟩,⟨⟨Z774,(R Z4801 u76 76),Z774,Z774⟩,⟨(R u44 Z1833 44),Z5521,(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨(R u121 Z2548 121),(R Z6804 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3579,Z7439,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3663,Z7506,(R u1 Z14 1)⟩,⟨(R u65 Z840 65),(R (R Z4826 u76 76) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1879,Z5562,Z1879,Z1879⟩,⟨(R Z2608 u122 122),Z6838,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3866,Z7720,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u22 Z1093 22),Z4963,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u71 Z2023 71),Z5677,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2772,(R Z6969 u52 52),Z2772,Z2772⟩⟩,⟨⟨(R u1 Z392 1),Z4364,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u95 Z1373 95),(R (R Z5115 u84 84) u96 96),(R u95 Z1373 95),(R u95 Z1373 95)⟩,⟨(R (R Z2240 u108 108) u123 123),Z5826,(R (R Z2240 u108 108) u123 123),(R (R Z2240 u108 108) u123 123)⟩,⟨(R u57 Z2945 57),(R Z7126 u52 52),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z650,Z4650,Z650,Z650⟩,⟨Z1741,Z5443,Z1741,Z1741⟩,⟨(R Z2427 u63 63),Z6737,(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3422,Z7296,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3733,Z7572,(R u65 Z31 65)⟩,⟨(R u90 Z910 90),(R Z4845 u76 76),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1923,(R Z5590 u96 96),Z1923,Z1923⟩,⟨Z2646,Z6873,Z2646,Z2646⟩⟩,⟨⟨(R Z297 u86 86),(R (R Z3980 u76 76) u84 84),(R Z7801 u52 52),(R Z297 u86 86)⟩,⟨(R u95 (R u71 Z1169 71) 95),(R Z4987 u96 96),(R u95 (R u71 Z1169 71) 95),(R u95 (R u71 Z1169 71) 95)⟩,⟨Z2062,Z5696,Z2062,Z2062⟩,⟨(R u126 Z2815 126),Z7019,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u90 Z472 90),(R Z4446 u96 96),(R u90 Z472 90),(R u90 Z472 90)⟩,⟨(R u95 Z1484 95),(R Z5136 u84 84),(R u95 Z1484 95),(R u95 Z1484 95)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z5855,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨(R (R (R Z3119 u122 122) u123 123) u128 128),Z7190,(R (R (R Z3119 u122 122) u123 123) u128 128),(R (R (R Z3119 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z691,(R Z4736 u76 76),Z691,Z691⟩,⟨Z1776,Z5477,Z1776,Z1776⟩,⟨Z2454,Z6757,Z2454,Z2454⟩,⟨Z3472,Z7337,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3784,Z7613,(R u65 Z64 65)⟩,⟨Z971,(R Z4873 u76 76),Z971,Z971⟩,⟨Z1962,(R Z5619 u96 96),Z1962,Z1962⟩,⟨Z2700,Z6896,Z2700,Z2700⟩⟩,⟨⟨(R u71 Z326 71),(R Z4030 u76 76),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1233 u84 84) u96 96),Z5009,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2082,Z5733,Z2082,Z2082⟩,⟨(R u127 Z2862 127),Z7052,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z543 u76 76),Z4486,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨Z1620,(R Z5165 u84 84),Z1620,Z1620⟩,⟨Z2339,Z6319,Z2339,Z2339⟩,⟨(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),Z7221,(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u123 123) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4756 u76 76) u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1815,Z5503,Z1815,Z1815⟩,⟨(R u57 Z2509 57),Z6786,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3522,Z7412,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3827,Z7673,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1070 u86 86),(R Z4892 u76 76),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u7 Z1987 7),(R Z5647 u96 96),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2741,Z6926,Z2741,Z2741⟩⟩,⟨⟨(R u7 Z342 7),(R Z4158 u84 84),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u90 Z1322 90),Z5051,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R (R u42 Z2161 42) u58 58),Z5796,(R (R u42 Z2161 42) u58 58),(R (R u42 Z2161 42) u58 58)⟩,⟨Z2916,Z7076,Z2916,Z2916⟩⟩,⟨⟨Z615,Z4532,Z615,Z615⟩,⟨(R u65 Z1700 65),(R Z5187 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u62 Z2368 62),Z6716,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3353,(R Z7256 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z782,(R Z4806 u76 76),Z782,Z782⟩,⟨Z1848,Z5526,Z1848,Z1848⟩,⟨Z2560,Z6810,Z2560,Z2560⟩,⟨Z3595,Z7463,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3675,Z7515,(R u1 Z18 1)⟩,⟨(R u65 Z849 65),(R (R Z4831 u76 76) u96 96),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1897,Z5567,Z1897,Z1897⟩,⟨Z2613,Z6856,Z2613,Z2613⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3875,(R Z7732 u52 52),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1129,Z4971,Z1129,Z1129⟩,⟨Z2035,Z5682,Z2035,Z2035⟩,⟨(R u62 (R u22 Z2781 22) 62),(R Z6982 u28 28),(R u62 (R u22 Z2781 22) 62),(R u62 (R u22 Z2781 22) 62)⟩⟩,⟨⟨(R u65 Z418 65),Z4394,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1381,(R (R Z5121 u84 84) u96 96),Z1381,Z1381⟩,⟨(R u44 (R u42 Z2245 42) 44),Z5833,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u121 Z2962 121),Z7147,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z654,Z4662,Z654,Z654⟩,⟨Z1754,Z5448,Z1754,Z1754⟩,⟨Z2431,Z6742,Z2431,Z2431⟩,⟨Z3428,Z7301,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3739,Z7581,Z35⟩,⟨Z926,(R Z4851 u76 76),Z926,Z926⟩,⟨Z1931,(R Z5594 u96 96),Z1931,Z1931⟩,⟨Z2655,(R Z6881 u52 52),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z308 7),(R Z3996 u76 76),(R Z7810 u52 52),(R u7 Z308 7)⟩,⟨(R u95 (R u71 Z1175 71) 95),Z4993,(R u95 (R u71 Z1175 71) 95),(R u95 (R u71 Z1175 71) 95)⟩,⟨Z2070,Z5702,Z2070,Z2070⟩,⟨Z2828,(R Z7025 u52 52),Z2828,Z2828⟩⟩,⟨⟨Z496,(R Z4458 u96 96),Z496,Z496⟩,⟨(R u62 Z1504 62),(R Z5142 u84 84),(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨(R u44 Z2262 44),Z5863,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7195,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4740 u76 76),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1788,Z5484,Z1788,Z1788⟩,⟨(R u44 Z2467 44),Z6764,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3501,(R Z7351 u52 52),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3801,(R Z7621 u52 52),(R u65 Z68 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z4878 u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1968,(R Z5626 u96 96),Z1968,Z1968⟩,⟨Z2709,Z6903,Z2709,Z2709⟩⟩,⟨⟨(R u71 Z330 71),(R Z4042 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1254 57),Z5027,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 (R u42 Z2091 42) 57),Z5738,(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u127 Z2869 127),Z7057,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z548,Z4491,Z548,Z548⟩,⟨(R (R (R Z1631 u28 28) u31 31) u64 64),(R Z5169 u84 84),(R (R (R Z1631 u28 28) u31 31) u64 64),(R (R (R Z1631 u28 28) u31 31) u64 64)⟩,⟨(R Z2346 u125 125),Z6427,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3321,(R Z7238 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R u95 (R u71 Z745 71) 95),(R (R Z4761 u76 76) u84 84),(R u95 (R u71 Z745 71) 95),(R u95 (R u71 Z745 71) 95)⟩,⟨Z1819,(R Z5510 u96 96),Z1819,Z1819⟩,⟨(R u57 Z2521 57),Z6793,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3528,Z7417,Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z161,Z3832,(R Z7689 u28 28),Z161⟩,⟨Z1075,(R Z4898 u76 76),Z1075,Z1075⟩,⟨(R u7 Z1995 7),Z5655,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2751,Z6934,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z362 71),(R Z4170 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R (R u90 Z1339 90) u94 94) u122 122),(R Z5091 u84 84),(R (R (R u90 Z1339 90) u94 94) u122 122),(R (R (R u90 Z1339 90) u94 94) u122 122)⟩,⟨(R u44 Z2198 44),Z5804,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R Z2925 u128 128),Z7083,(R Z2925 u128 128),(R Z2925 u128 128)⟩⟩,⟨⟨Z623,Z4594,Z623,Z623⟩,⟨Z1706,Z5423,Z1706,Z1706⟩,⟨(R u126 Z2388 126),Z6720,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3372,(R Z7270 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R (R Z805 u76 76) u96 96),(R Z4811 u76 76),(R (R Z805 u76 76) u96 96),(R (R Z805 u76 76) u96 96)⟩,⟨Z1856,Z5530,Z1856,Z1856⟩,⟨(R Z2585 u58 58),(R Z6816 u52 52),(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3615,Z7474,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7525 u28 28),(R u65 Z22 65)⟩,⟨(R u65 Z856 65),(R (R Z4835 u76 76) u96 96),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1903,Z5575,Z1903,Z1903⟩,⟨Z2633,(R Z6861 u52 52),Z2633,Z2633⟩⟩,⟨⟨Z247,Z3879,(R Z7749 u28 28),Z247⟩,⟨(R u7 Z1141 7),Z4977,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2047,Z5687,Z2047,Z2047⟩,⟨(R u62 Z2789 62),(R Z6993 u28 28),(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4422 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u96 96),(R Z5127 u84 84),(R (R (R Z1445 u76 76) u84 84) u96 96),(R (R (R Z1445 u76 76) u84 84) u96 96)⟩,⟨(R u44 Z2250 44),Z5840,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨(R u57 Z3021 57),Z7158,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z676,Z4698,Z676,Z676⟩,⟨Z1761,Z5452,Z1761,Z1761⟩,⟨Z2438,Z6747,Z2438,Z2438⟩,⟨Z3445,Z7309,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3757,Z7587,(R u1 Z39 1)⟩,⟨Z942,(R Z4855 u76 76),Z942,Z942⟩,⟨Z1945,(R Z5601 u96 96),Z1945,Z1945⟩,⟨(R Z2663 u123 123),Z6887,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4006 u76 76),Z7824,(R u7 Z317 7)⟩,⟨(R u22 Z1195 22),Z4997,(R u22 Z1195 22),(R u22 Z1195 22)⟩,⟨Z2074,Z5722,Z2074,Z2074⟩,⟨(R Z2849 u63 63),Z7039,(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨Z514,Z4469,Z514,Z514⟩,⟨(R u62 Z1516 62),(R Z5146 u84 84),(R u62 Z1516 62),(R u62 Z1516 62)⟩,⟨Z2316,Z5963,Z2316,Z2316⟩,⟨(R u62 Z3183 62),Z7203,(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z705,(R Z4745 u76 76),Z705,Z705⟩,⟨Z1793,Z5489,Z1793,Z1793⟩,⟨Z2489,Z6771,Z2489,Z2489⟩,⟨Z3508,(R Z7381 u52 52),Z3508,Z3508⟩⟩⟩,⟨⟨⟨Z87,Z3808,(R Z7641 u52 52),Z87⟩,⟨(R u22 Z1025 22),(R Z4883 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1973,(R Z5633 u96 96),Z1973,Z1973⟩,⟨(R Z2716 u84 84),Z6910,(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨Z334,Z4076,Z334,Z334⟩,⟨(R u121 (R u90 Z1271 90) 121),Z5034,(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u121 Z2123 121),Z5744,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z2899 u52 52) u64 64),Z7063,(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u44 Z555 44),Z4500,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R u1 Z1666 1),(R Z5174 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u62 (R u42 Z2354 42) 62),Z6515,(R u62 (R u42 Z2354 42) 62),(R u62 (R u42 Z2354 42) 62)⟩,⟨Z3327,Z7243,Z3327,Z3327⟩⟩,⟨⟨(R u95 (R u71 Z751 71) 95),(R (R Z4765 u76 76) u84 84),(R u95 (R u71 Z751 71) 95),(R u95 (R u71 Z751 71) 95)⟩,⟨Z1825,(R Z5516 u96 96),Z1825,Z1825⟩,⟨(R u121 Z2541 121),Z6798,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3572,Z7428,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z165,Z3841,(R (R Z7695 u28 28) u52 52),Z165⟩,⟨(R u22 Z1080 22),(R Z4909 u84 84),(R u22 Z1080 22),(R u22 Z1080 22)⟩,⟨(R u71 Z2010 71),Z5659,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2758,Z6940,Z2758,Z2758⟩⟩,⟨⟨(R u71 Z366 71),(R Z4180 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R Z1363 u28 28) u31 31),(R Z5100 u84 84),(R (R Z1363 u28 28) u31 31),(R (R Z1363 u28 28) u31 31)⟩,⟨Z2209,Z5811,Z2209,Z2209⟩,⟨(R Z2930 u128 128),Z7100,(R Z2930 u128 128),(R Z2930 u128 128)⟩⟩,⟨⟨Z629,Z4614,Z629,Z629⟩,⟨(R u42 Z1723 42),Z5429,(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨Z2401,Z6726,Z2401,Z2401⟩,⟨Z3382,(R Z7276 u52 52),Z3382,Z3382⟩⟩,⟨⟨(R (R Z809 u76 76) u96 96),(R Z4817 u76 76),(R (R Z809 u76 76) u96 96),(R (R Z809 u76 76) u96 96)⟩,⟨(R Z1865 u108 108),Z5540,(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2590,Z6824,Z2590,Z2590⟩,⟨Z3620,(R Z7481 u52 52),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38979 ok38979)
