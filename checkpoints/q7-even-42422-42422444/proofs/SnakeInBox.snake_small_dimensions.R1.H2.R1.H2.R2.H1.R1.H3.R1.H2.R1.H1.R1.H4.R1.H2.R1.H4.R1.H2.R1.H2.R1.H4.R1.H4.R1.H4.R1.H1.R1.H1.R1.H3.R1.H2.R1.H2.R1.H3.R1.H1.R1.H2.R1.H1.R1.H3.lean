import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s27915 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1105978) (lf 155653) (lf 155653)) (node (lf 99517413499013) (lf 1008905281033994292) (lf 99517413499013) (lf 99517413499013)) (node (lf 127556839309448) (lf 136354475212896) (lf 127556839309448) (lf 127556839309448)) (node (lf 2007269) (lf 828750301761896460) (lf 2007269) (lf 2007269))) (node (node (lf 95118293049477) (lf 1117019160485757030) (lf 95118293049477) (lf 95118293049477)) (node (lf 103915460010125) (lf 1116992771602710582) (lf 103915460010125) (lf 103915460010125)) (node (lf 14295916693) (lf 1130534358420930582) (lf 14295916693) (lf 14295916693)) (node (lf 3178765) (lf 855785094605422618) (lf 3178765) (lf 3178765))) (node (node (lf 7822230220957683957892) (lf 112160655638556) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 9076626847213796245654) (lf 8043735284817523802176) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 134701986136112) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195211) (lf 1071957878195994672) (lf 3195211) (lf 3195211))) (node (node (lf 6936696433977169445004) (lf 8412724198492798189612) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 141300197630113) (lf 1035940072937799756) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108013067185963174) (lf 6051252706886319079432) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3539327))) (node (node (node (lf 1204363) (lf 105562176995392) (lf 1204363) (lf 1204363)) (node (lf 11208532105) (lf 1035927976698921014) (lf 11208532105) (lf 11208532105)) (node (lf 5167996941) (lf 1130484879457419272) (lf 5167996941) (lf 5167996941)) (node (lf 16712130743) (lf 8781343814799604269076) (lf 16712130743) (lf 16712130743))) (node (node (lf 927828394321723526) (lf 774704906270769180) (lf 927828394321723526) (lf 927828394321723526)) (node (lf 1450033) (lf 1035940071326974010) (lf 1450033) (lf 1450033)) (node (lf 14430134423) (lf 1130496975696117792) (lf 14430134423) (lf 14430134423)) (node (lf 3244315) (lf 792721500045443104) (lf 3244315) (lf 3244315))) (node (node (lf 12416376981) (lf 8486511165991677591580) (lf 12416376981) (lf 12416376981)) (node (lf 16711622837) (lf 1026926275271098432) (lf 16711622837) (lf 16711622837)) (node (lf 1843297) (lf 134706147819630) (lf 1843297) (lf 1843297)) (node (lf 3359063) (lf 1071978769453793374) (lf 3359063) (lf 3359063))) (node (node (lf 8191210140627843104918) (lf 7896026217641687826484) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235375299) (lf 125358553464916) (lf 15235375299) (lf 15235375299)) (node (lf 15638241481) (lf 8191102041038283653128) (lf 15638241481) (lf 15638241481)) (lf 85771235967004))) (node (node (node (lf 4630683653) (lf 112159515033676) (lf 4630683653) (lf 4630683653)) (node (lf 15637880969) (lf 109963377180726) (lf 15637880969) (lf 15637880969)) (node (lf 16040845519) (lf 137997836664840) (lf 16040845519) (lf 16040845519)) (node (lf 2056413) (lf 882786895523250196) (lf 2056413) (lf 2056413))) (node (node (lf 12013707411) (lf 7822239228152575868956) (lf 12013707411) (lf 12013707411)) (node (lf 12148170899) (lf 1117010363385823290) (lf 12148170899) (lf 12148170899)) (node (lf 1843401) (lf 1103509463061299236) (lf 1843401) (lf 1843401)) (node (lf 3260711) (lf 8781505953182282924068) (lf 3260711) (lf 3260711))) (node (node (lf 50031738724379) (lf 7527082324569524437036) (lf 50031738724379) (lf 50031738724379)) (node (lf 864795044384964764) (lf 117661166649416) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15504007363) (lf 1103509466953613406) (lf 15504007363) (lf 15504007363)) (lf 3506533)) (node (node (lf 15101075617) (lf 7379562419573154644020) (lf 15101075617) (lf 15101075617)) (node (lf 125907840344261) (lf 8412724221582542372950) (lf 125907840344261) (lf 125907840344261)) (node (lf 69826438324327) (lf 855758700689211400) (lf 69826438324327) (lf 69826438324327)) (lf 954862086109429812))) (node (node (node (lf 145140366778372) (lf 1008926172358901850) (lf 145140366778372) (lf 145140366778372)) (node (lf 11476942986) (lf 981884782781349942) (lf 11476942986) (lf 11476942986)) (node (lf 14295916739) (lf 1103509461450686476) (lf 14295916739) (lf 14295916739)) (node (lf 3162371) (lf 1044936278686892054) (lf 3162371) (lf 3162371))) (node (node (lf 10537312403) (lf 7527136358968959959068) (lf 10537312403) (lf 10537312403)) (node (lf 1499191) (lf 8456585274) (lf 1499191) (lf 1499191)) (node (lf 9224371956933029675162) (lf 1130534359494672422) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3350935) (lf 8191237165519779430438) (lf 3350935) (lf 3350935))) (node (node (lf 18143888187405) (lf 8265006130714777223212) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819284126) (lf 954875279644983372) (lf 12819284126) (lf 12819284126)) (node (lf 1099004218327990436) (lf 666607516339306504) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3252619)) (node (node (lf 55528894341157) (lf 8265060178308352278580) (lf 55528894341157) (lf 55528894341157)) (node (lf 1468220762355195970) (lf 9150593986731289870426) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 2056437) (lf 5903624713299868942348) (lf 2056437) (lf 2056437)) (lf 963870384875814966)))) (node (node (node (node (lf 548883) (lf 9060728890) (lf 548883) (lf 548883)) (node (lf 8412526040113556504708) (lf 1026919679543509044) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1486246156249423938) (lf 15301689444) (lf 1486246156249423938) (lf 1486246156249423938)) (node (lf 8523817079) (lf 828755799320117260) (lf 8523817079) (lf 8523817079))) (node (node (lf 6346382602072256233604) (lf 9329164394) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 846771849111306380) (lf 981890277923356730) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14295802005) (lf 1130496975293464602) (lf 14295802005) (lf 14295802005)) (node (lf 3326221) (lf 8191210137324945391642) (lf 3326221) (lf 3326221))) (node (node (lf 152837887811602) (lf 8265096193911231774748) (lf 152837887811602) (lf 152837887811602)) (node (lf 12416639157) (lf 9150539929242110165056) (lf 12416639157) (lf 12416639157)) (node (lf 1576329145255452758) (lf 1103509463866605616) (lf 1576329145255452758) (lf 1576329145255452758)) (node (lf 3178833) (lf 999903583229689918) (lf 3178833) (lf 3178833))) (node (node (lf 8117414155484147122316) (lf 125355869110316) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 9445602264933595480224) (lf 13691240524) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 66527500755045) (lf 7010483398720960593928) (lf 66527500755045) (lf 66527500755045)) (lf 864776899690758172))) (node (node (node (lf 1597587) (lf 954873081494143048) (lf 1597587) (lf 1597587)) (node (lf 15637815463) (lf 7379562420672666271798) (lf 15637815463) (lf 15637815463)) (node (lf 5167947789) (lf 1130493675550572552) (lf 5167947789) (lf 5167947789)) (node (lf 1117028512710705334) (lf 738671707447132180) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 10805715081) (lf 7379508363183486566428) (lf 10805715081) (lf 10805715081)) (node (lf 106114751766673) (lf 112158642372666) (lf 106114751766673) (lf 106114751766673)) (node (lf 1108007568553951382) (lf 1103503965234642976) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3490077) (lf 1044936279357980704) (lf 3490077) (lf 3490077))) (node (node (lf 1319063) (lf 8486529180390187106332) (lf 1319063) (lf 1319063)) (node (lf 2039993) (lf 126456722931776) (lf 2039993) (lf 2039993)) (node (lf 17248821471) (lf 1130525565012131902) (lf 17248821471) (lf 17248821471)) (node (lf 3359067) (lf 1044939574134489150) (lf 3359067) (lf 3359067))) (node (node (lf 158336117121052) (lf 100067638165556) (lf 158336117121052) (lf 158336117121052)) (node (lf 55530505183301) (lf 14227947604) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960491) (lf 765686708141637640) (lf 7449960491) (lf 7449960491)) (lf 85770967695388))) (node (node (node (lf 10000375941) (lf 112159246762060) (lf 10000375941) (lf 10000375941)) (node (lf 1044936279761125512) (lf 8412634131997808754742) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 22549200968) (lf 1130525561388253192) (lf 22549200968) (lf 22549200968)) (node (lf 2105533) (lf 828750302432985110) (lf 2105533) (lf 2105533))) (node (node (lf 12013756563) (lf 9150404801462079504412) (lf 12013756563) (lf 12013756563)) (node (lf 1482805) (lf 14630469690) (lf 1482805) (lf 1482805)) (node (lf 1794139) (lf 1130500274633703462) (lf 1794139) (lf 1794139)) (node (lf 3424565) (lf 828759099599880230) (lf 3424565) (lf 3424565))) (node (node (lf 120407194837147) (lf 98967589650476) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956091) (lf 981894678385999944) (lf 69823350956091) (lf 69823350956091)) (node (lf 6778806309) (lf 5682227753418909384712) (lf 6778806309) (lf 6778806309)) (lf 3178857)) (node (node (lf 2885984291) (lf 8043645206227906461748) (lf 2885984291) (lf 2885984291)) (node (lf 117111747289221) (lf 125358687682646) (lf 117111747289221) (lf 117111747289221)) (node (lf 16040902862) (lf 7453367386077380771848) (lf 16040902862) (lf 16040902862)) (lf 1008905281906409524))) (node (node (node (lf 1122437) (lf 119855828156506) (lf 1122437) (lf 1122437)) (node (lf 3288703019) (lf 1026920777712959542) (lf 3288703019) (lf 3288703019)) (node (lf 14430134419) (lf 1103478675661520916) (lf 14430134419) (lf 14430134419)) (node (lf 3260675) (lf 999881586957139990) (lf 3260675) (lf 3260675))) (node (node (lf 117108525670547) (lf 8486367050803601473564) (lf 117108525670547) (lf 117108525670547)) (node (lf 11437512784544503578646) (lf 7527172407557188288576) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 15101305051) (lf 1130507971483648042) (lf 15101305051) (lf 15101305051)) (node (lf 3506497) (lf 8560289140584953397286) (lf 3506497) (lf 3506497))) (node (node (lf 1279039888305586188) (lf 864785694911365164) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 175926223028256) (lf 8265123241897275113548) (lf 175926223028256) (lf 175926223028256)) (node (lf 61029942616135) (lf 6493929528659879837704) (lf 61029942616135) (lf 61029942616135)) (lf 3449251)) (node (node (lf 10773348927599370608644) (lf 918833288486420532) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1646665) (lf 14630600794) (lf 1646665) (lf 1646665)) (node (lf 2056439) (lf 6493920523659648335884) (lf 2056439) (lf 2056439)) (lf 1035927979182309430)))) (node (node (node (node (lf 1138821) (lf 963875882433953856) (lf 1138821) (lf 1138821)) (node (lf 6912663591) (lf 12080627764) (lf 6912663591) (lf 6912663591)) (node (lf 120410282221763) (lf 15301853284) (lf 120410282221763) (lf 120410282221763)) (node (lf 8523800679) (lf 1044936278015803404) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187975) (lf 1138814) (lf 1187975) (lf 1187975)) (node (lf 516145) (lf 1116998268757737530) (lf 516145) (lf 516145)) (node (lf 52232641470487) (lf 137999044624410) (lf 52232641470487) (lf 52232641470487)) (node (lf 3162391) (lf 1044919782925189146) (lf 3162391) (lf 3162391))) (node (node (lf 12282159251) (lf 954848891365916700) (lf 12282159251) (lf 12282159251)) (node (lf 12953526455) (lf 963875881829974080) (lf 12953526455) (lf 12953526455)) (node (lf 122610245099727) (lf 138001461477438) (lf 122610245099727) (lf 122610245099727)) (node (lf 3342673) (lf 1044942878038360132) (lf 3342673) (lf 3342673))) (node (node (lf 12819112095) (lf 11543593004) (lf 12819112095) (lf 12819112095)) (node (lf 4765294659) (lf 8265123246295321624660) (lf 4765294659) (lf 4765294659)) (node (lf 1621353597059760200) (lf 828752500516749320) (lf 1621353597059760200) (lf 1621353597059760200)) (lf 954848891969896476))) (node (node (node (lf 872488965) (lf 1008916277022687304) (lf 872488965) (lf 872488965)) (node (lf 12416589989) (lf 8043645207327418089526) (lf 12416589989) (lf 12416589989)) (node (lf 121509793849485) (lf 1103478674856214536) (lf 121509793849485) (lf 121509793849485)) (node (lf 25233924214) (lf 765693305211404308) (lf 25233924214) (lf 25233924214))) (node (node (lf 1204243) (lf 8264952078723155656732) (lf 1204243) (lf 1204243)) (node (lf 3691421747) (lf 14227767354) (lf 3691421747) (lf 3691421747)) (node (lf 1843415) (lf 1130496975964553252) (lf 1843415) (lf 1843415)) (node (lf 3277089) (lf 828753601907441700) (lf 3277089) (lf 3277089))) (node (node (lf 1220745) (lf 1026906485403975708) (lf 1220745) (lf 1220745)) (node (lf 1414164371814563866) (lf 105561572851776) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6913040483) (lf 134705073340486) (lf 6913040483) (lf 6913040483)) (node (lf 3539291) (lf 8560199085085080240196) (lf 3539291) (lf 3539291))) (node (node (lf 12953329823) (lf 918833285130829876) (lf 12953329823) (lf 12953329823)) (node (lf 97926681079912863791333380) (lf 14228111444) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 61030076604459) (lf 855785093397463048) (lf 61030076604459) (lf 61030076604459)) (lf 918828891312324652))) (node (node (node (lf 13221666949) (lf 116557293273172) (lf 13221666949) (lf 13221666949)) (node (lf 3959791659) (lf 116560447045686) (lf 3959791659) (lf 3959791659)) (node (lf 5839167571) (lf 1130488178260787212) (lf 5839167571) (lf 5839167571)) (node (lf 1153058959936684220) (lf 738672806958759958) (lf 1153058959936684220) (lf 1153058959936684220))) (node (node (lf 29139004465171) (lf 954848888547131420) (lf 29139004465171) (lf 29139004465171)) (node (lf 1387137825643986964) (lf 1117015860944044090) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1558297154224275482) (lf 1130507971215212582) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3408183) (lf 909828290939273254) (lf 3408183) (lf 3408183))) (node (node (lf 8043492070650799079562) (lf 100067101294636) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4228341815) (lf 125357748158536) (lf 4228341815) (lf 4228341815)) (node (lf 57731139018789) (lf 828739306377019400) (lf 57731139018789) (lf 57731139018789)) (lf 3342697)) (node (node (lf 11208532131) (lf 864790091615698996) (lf 11208532131) (lf 11208532131)) (node (lf 7822338331541218279556) (lf 1035945570495938646) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 974947) (lf 999873890375745544) (lf 974947) (lf 974947)) (lf 12080734260))) (node (node (node (lf 1269899) (lf 1117015861950873696) (lf 1269899) (lf 1269899)) (node (lf 3020201997) (lf 126456051843126) (lf 3020201997) (lf 3020201997)) (node (lf 1744981) (lf 1130488178931875862) (lf 1744981) (lf 1744981)) (node (lf 3547567) (lf 7010483408616565243930) (lf 3547567) (lf 3547567))) (node (node (lf 14295474325) (lf 864776898818342940) (lf 14295474325) (lf 14295474325)) (node (lf 135802505339063) (lf 7822338327135587500096) (lf 135802505339063) (lf 135802505339063)) (node (lf 15101305045) (lf 1130525563669954602) (lf 15101305045) (lf 15101305045)) (node (lf 3227973) (lf 1071957877793341482) (lf 3227973) (lf 3227973))) (node (node (lf 86322065875085) (lf 9150503889449974857772) (lf 86322065875085) (lf 86322065875085)) (node (lf 106115691421857) (lf 1008918473831350348) (lf 106115691421857) (lf 106115691421857)) (node (lf 61029808136231) (lf 8559964864919107715080) (lf 61029808136231) (lf 61029808136231)) (lf 3187075)) (node (node (lf 125905692565667) (lf 954862085505450036) (lf 125905692565667) (lf 125905692565667)) (node (lf 4899528713) (lf 1117012562812010586) (lf 4899528713) (lf 4899528713)) (node (lf 2056419) (lf 7453151215494289850380) (lf 2056419) (lf 2056419)) (lf 1116992772475125814)))) (node (node (node (node (lf 1138823) (lf 12886007872) (lf 1138823) (lf 1138823)) (node (lf 15503646887) (lf 954863182198292534) (lf 15503646887) (lf 15503646887)) (node (lf 981896882577490058) (lf 1117019159881777254) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 7986798647) (lf 999876089399001100) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695883) (lf 8412490002516081475612) (lf 1695883) (lf 1695883)) (node (lf 909355) (lf 963882476215304250) (lf 909355) (lf 909355)) (node (lf 12618104422856248672326) (lf 1130531060154433562) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3293463) (lf 747685503771656224) (lf 3293463) (lf 3293463))) (node (node (lf 118209782210711) (lf 8486484144393913319452) (lf 118209782210711) (lf 118209782210711)) (node (lf 12953526453) (lf 981890280339488832) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708973726) (lf 138002266783818) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3424597) (lf 127555697705030) (lf 3424597) (lf 3424597))) (node (node (lf 14966579355) (lf 11543756844) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 123159530176596) (lf 13624713411) (lf 13624713411)) (node (lf 15638257893) (lf 7010510420318724866056) (lf 15638257893) (lf 15638257893)) (lf 1008892087498440732))) (node (node (node (lf 1409392645) (lf 13422911560) (lf 1409392645) (lf 1409392645)) (node (lf 15637717129) (lf 864791191127326774) (lf 15637717129) (lf 15637717129)) (node (lf 990904631520952460) (lf 1103486371437723656) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16712016057) (lf 101165002440724) (lf 16712016057) (lf 16712016057))) (node (node (lf 5570224147) (lf 9150395794262824747036) (lf 5570224147) (lf 5570224147)) (node (lf 3959873587) (lf 1008923970718318650) (lf 3959873587) (lf 3959873587)) (node (lf 1843413) (lf 138001058660388) (lf 1843413) (lf 1843413)) (node (lf 3260709) (lf 101166076182564) (lf 3260709) (lf 3260709))) (node (node (lf 1515657) (lf 85770363551772) (lf 1515657) (lf 1515657)) (node (lf 12953559197) (lf 8265096218100487585864) (lf 12953559197) (lf 12953559197)) (node (lf 7181459491) (lf 1103503968053215306) (lf 7181459491) (lf 7181459491)) (lf 3408225)) (node (node (lf 15100813469) (lf 1026919677798334516) (lf 15100813469) (lf 15100813469)) (node (lf 117111747289283) (lf 981902373625217110) (lf 117111747289283) (lf 117111747289283)) (node (lf 827469) (lf 999900281473581064) (lf 827469) (lf 827469)) (lf 819754097288069172))) (node (node (node (lf 1237127) (lf 117656804737110) (lf 1237127) (lf 1237127)) (node (lf 94569476931722) (lf 117659958689846) (lf 94569476931722) (lf 94569476931722)) (node (lf 6107619411) (lf 138001058463756) (lf 6107619411) (lf 6107619411)) (node (lf 17249018081) (lf 792716002487304214) (lf 17249018081) (lf 17249018081))) (node (node (lf 46732801187861) (lf 10469457948) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 125352782102586) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610245066907) (lf 1130514568285077542) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391803) (lf 7231979452087373643814) (lf 3391803) (lf 3391803))) (node (node (lf 1286173) (lf 94565114003500) (lf 1286173) (lf 1286173)) (node (lf 105565935550622) (lf 136352864600136) (lf 105565935550622) (lf 105565935550622)) (node (lf 128108474179749) (lf 6124985639985762959368) (lf 128108474179749) (lf 128108474179749)) (lf 3391859)) (node (node (lf 15235113123) (lf 8043681235024925491252) (lf 15235113123) (lf 15235113123)) (node (lf 8412670172896167501956) (lf 1117010363788755030) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 811059) (lf 8560289124092278980616) (lf 811059) (lf 811059)) (lf 100064886734902))) (node (node (node (lf 1206988891270258692) (lf 125353386295396) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 95119232770189) (lf 1116992771199942710) (lf 95119232770189) (lf 95119232770189)) (node (lf 1531270608053633044) (lf 1130500273559961622) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3227913) (lf 747682205236772890) (lf 3227913) (lf 3227913))) (node (node (lf 99516339626117) (lf 7896125283639350624284) (lf 99516339626117) (lf 99516339626117)) (node (lf 135802505322663) (lf 8486421113790339317824) (lf 135802505322663) (lf 135802505322663)) (node (lf 14832803997) (lf 134702523875376) (lf 14832803997) (lf 14832803997)) (node (lf 3227975) (lf 882806693846089776) (lf 3227975) (lf 3227975))) (node (node (lf 121506572230797) (lf 116559775957036) (lf 121506572230797) (lf 121506572230797)) (node (lf 141300197744817) (lf 125358016593996) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407277777063) (lf 7010456377123196321800) (lf 131407277777063) (lf 131407277777063)) (lf 3383707)) (node (node (lf 15369347237) (lf 981883683269722164) (lf 15369347237) (lf 15369347237)) (node (lf 7047028745) (lf 1026943868799320160) (lf 7047028745) (lf 7047028745)) (node (lf 1859763) (lf 828744804203675660) (lf 1859763) (lf 1859763)) (lf 116557292929082))))) (node (node (node (node (node (lf 286725) (lf 1138746) (lf 286725) (lf 286725)) (node (lf 125906229502117) (lf 1026919678201331764) (lf 125906229502117) (lf 125906229502117)) (node (lf 1663051) (lf 15033417824) (lf 1663051) (lf 1663051)) (node (lf 2007253) (lf 7010483400919983849484) (lf 2007253) (lf 2007253))) (node (node (lf 112710479093893) (lf 1117019160754192486) (lf 112710479093893) (lf 112710479093893)) (node (lf 846773498580123812) (lf 900825483422728250) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 117112149942421) (lf 1130491477735243802) (lf 117112149942421) (lf 117112149942421)) (node (lf 3195149) (lf 101165405093914) (lf 3195149) (lf 3195149))) (node (node (lf 1237015) (lf 9150503880653881835548) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651826838) (lf 8412670166292385923136) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 69825498701911) (lf 138000521019440) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244363) (lf 8781505959779352690736) (lf 3244363) (lf 3244363))) (node (node (lf 8117288054694580748428) (lf 1008900881645305900) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7121298999747529801888) (lf 13691076684) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108016365787996326) (lf 6125039683181291503624) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 774704907143184412))) (node (node (node (lf 1335435) (lf 105562445430848) (lf 1335435) (lf 1335435)) (node (lf 15637733541) (lf 100062672142390) (lf 15637733541) (lf 15637733541)) (node (lf 5167996997) (lf 1130485978969063432) (lf 5167996997) (lf 5167996997)) (node (lf 16577781975) (lf 828750302298767380) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940489) (lf 6715425576528734748700) (lf 9731940489) (lf 9731940489)) (node (lf 4362477613) (lf 112157300195386) (lf 4362477613) (lf 4362477613)) (node (lf 16577716439) (lf 1103478676466827296) (lf 16577716439) (lf 16577716439)) (node (lf 3277083) (lf 855785095008075808) (lf 3277083) (lf 3277083))) (node (node (lf 1237141) (lf 1008892085552283676) (lf 1237141) (lf 1237141)) (node (lf 1581241) (lf 125357211287616) (lf 1581241) (lf 1581241)) (node (lf 6510338081) (lf 138004682702958) (lf 6510338081) (lf 6510338081)) (node (lf 3408215) (lf 1071984267011932264) (lf 3408215) (lf 3408215))) (node (node (lf 1318945) (lf 8043600170231632674868) (lf 1318945) (lf 1318945)) (node (lf 1017928978064244931) (lf 9150611997831264501844) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 16712016073) (lf 8560036922513145774088) (lf 16712016073) (lf 16712016073)) (lf 10470088732))) (node (node (node (lf 4630814725) (lf 13691314252) (lf 4630814725) (lf 4630814725)) (node (lf 828759099600830600) (lf 900819989488533558) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 130856783569098) (lf 1103492968507588616) (lf 130856783569098) (lf 130856783569098)) (node (lf 2056381) (lf 999880487445512212) (lf 2056381) (lf 2056381))) (node (node (lf 14161191059) (lf 8264961085922410414108) (lf 14161191059) (lf 14161191059)) (node (lf 12282388643) (lf 117656200593466) (lf 12282388643) (lf 12282388643)) (node (lf 2040033) (lf 1130534359360454692) (lf 2040033) (lf 2040033)) (node (lf 3309863) (lf 828755801064947750) (lf 3309863) (lf 3309863))) (node (node (lf 50031738707987) (lf 7822230229749414133804) (lf 50031738707987) (lf 50031738707987)) (node (lf 1564735) (lf 963880279876485192) (lf 1564735) (lf 1564735)) (node (lf 15504007331) (lf 1130534363252768862) (lf 15504007331) (lf 15504007331)) (lf 3539301)) (node (node (lf 8265006124671624773776) (lf 7527136372163099492404) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 125908377215173) (lf 123159664394326) (lf 125908377215173) (lf 125908377215173)) (node (lf 7449960551) (lf 8191210127429340741640) (lf 7449960551) (lf 7449960551)) (lf 954862086377865268))) (node (node (node (lf 145140366778372) (lf 14630838362) (lf 145140366778372) (lf 145140366778372)) (node (lf 1417261) (lf 8486511180285328752694) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 1130534357749841932) (lf 14295916691) (lf 14295916691)) (node (lf 3187075) (lf 1071957876451164182) (lf 3187075) (lf 3187075))) (node (node (lf 12147925139) (lf 7822284264148849655836) (lf 12147925139) (lf 12147925139)) (node (lf 30239992635415) (lf 16643981370) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029609626) (lf 1130500274902138922) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375425) (lf 909818389160575014) (lf 3375425) (lf 3375425))) (node (node (lf 1279039888305635348) (lf 8412580083304722071596) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 1581121) (lf 8043744298613848326220) (lf 1581121) (lf 1581121)) (node (lf 1099005867796758692) (lf 8559955857719852957704) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3375481)) (node (node (lf 10773132750418740527108) (lf 918833287144243252) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1468229558448218178) (lf 125358956118106) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 2007267) (lf 6051198665889813790732) (lf 2007267) (lf 2007267)) (lf 981884783653765174)))) (node (node (node (node (lf 548899) (lf 9329164346) (lf 548899) (lf 548899)) (node (lf 1368103) (lf 126455917625396) (lf 1368103) (lf 1368103)) (node (lf 1486246157188956235) (lf 1117018059967381604) (lf 1486246157188956235) (lf 1486246157188956235)) (node (lf 8121147495) (lf 828759097855049740) (lf 8121147495) (lf 8121147495))) (node (node (lf 7526974222789667537028) (lf 16644104312) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 846773498580074636) (lf 1026926274868150330) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 121510330671253) (lf 1130500273828397082) (lf 121510330671253) (lf 121510330671253)) (node (lf 3195157) (lf 8781505947684724785178) (lf 3195157) (lf 3195157))) (node (node (lf 1252047979033059346) (lf 8486457122796149047324) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12416639157) (lf 954868682575216704) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195735) (lf 1130531061630828592) (lf 123710025195735) (lf 123710025195735)) (node (lf 3211601) (lf 1044939579503476798) (lf 3211601) (lf 3211601))) (node (node (lf 8117414157133615890572) (lf 9150611975841031946284) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 9445602264933327044768) (lf 1117004866230616140) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 57731273498697) (lf 720650711867850760) (lf 57731273498697) (lf 57731273498697)) (lf 900805696441352220))) (node (node (node (lf 1597603) (lf 963880280480464968) (lf 1597603) (lf 1597603)) (node (lf 12416508041) (lf 7527136373262611120182) (lf 12416508041) (lf 12416508041)) (node (lf 630797) (lf 1103473177297993736) (lf 630797) (lf 630797)) (node (lf 2039929) (lf 828753600833699860) (lf 2039929) (lf 2039929))) (node (node (lf 11879456905) (lf 7527082315773431414812) (lf 11879456905) (lf 11879456905)) (node (lf 12953460881) (lf 1008922871206674490) (lf 12953460881) (lf 12953460881)) (node (lf 14430150857) (lf 1130525562998865952) (lf 14430150857) (lf 14430150857)) (node (lf 3178785) (lf 1071957877122252832) (lf 3178785) (lf 3178785))) (node (node (lf 1237129) (lf 1026906484061798428) (lf 1237129) (lf 1237129)) (node (lf 34638576050203) (lf 1035933475868033088) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101321377) (lf 1130531062570352702) (lf 15101321377) (lf 15101321377)) (node (lf 3391835) (lf 8781650082664010203198) (lf 3391835) (lf 3391835))) (node (node (lf 158336117375009) (lf 9150404814656219037748) (lf 158336117375009) (lf 158336117375009)) (node (lf 55531042054213) (lf 1117009263874359380) (lf 55531042054213) (lf 55531042054213)) (node (lf 7181459499) (lf 828759097586614280) (lf 7181459499) (lf 7181459499)) (lf 85771236130844))) (node (node (node (lf 11074117765) (lf 963886877550231636) (lf 11074117765) (lf 11074117765)) (node (lf 1044936280432230536) (lf 112162400469046) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 22549364812) (lf 1103509461182251016) (lf 22549364812) (lf 22549364812)) (node (lf 2007261) (lf 720658408449245206) (lf 2007261) (lf 2007261))) (node (node (lf 14161240211) (lf 819740902544556060) (lf 14161240211) (lf 14161240211)) (node (lf 29140480991253) (lf 1117012562409111610) (lf 29140480991253) (lf 29140480991253)) (node (lf 52232909905947) (lf 134702523793446) (lf 52232909905947) (lf 52232909905947)) (node (lf 3506485) (lf 855785095410728998) (lf 3506485) (lf 3506485))) (node (node (lf 120407060603027) (lf 810742499382820908) (lf 120407060603027) (lf 120407060603027)) (node (lf 4362592311) (lf 123158724870216) (lf 4362592311) (lf 4362592311)) (node (lf 55531981545509) (lf 5903588682303826657288) (lf 55531981545509) (lf 55531981545509)) (lf 3211625)) (node (node (lf 2886000675) (lf 8265006135112823734324) (lf 2886000675) (lf 2886000675)) (node (lf 125907840311429) (lf 1026938371241181270) (lf 125907840311429) (lf 125907840311429)) (node (lf 1958094) (lf 8191237149027105013768) (lf 1958094) (lf 1958094)) (lf 1026919680415924276))) (node (node (node (lf 1187977) (lf 119856096591962) (lf 1187977) (lf 1187977)) (node (lf 24741897609229) (lf 125356540198966) (lf 24741897609229) (lf 24741897609229)) (node (lf 14698569923) (lf 1130500273425743892) (lf 14698569923) (lf 14698569923)) (node (lf 3326211) (lf 1044917583901933590) (lf 3326211) (lf 3326211))) (node (node (lf 117110136283283) (lf 864776897476165660) (lf 117110136283283) (lf 117110136283283)) (node (lf 105015777091763) (lf 8043681241621995257920) (lf 105015777091763) (lf 105015777091763)) (node (lf 14832853205) (lf 1130511270018580522) (lf 14832853205) (lf 14832853205)) (node (lf 3522881) (lf 828759099868315690) (lf 3522881) (lf 3522881))) (node (node (lf 88521223397525) (lf 109962706092076) (lf 88521223397525) (lf 88521223397525)) (node (lf 175926222913568) (lf 119860458373196) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616103) (lf 828744803935240200) (lf 61029942616103) (lf 61029942616103)) (lf 3473785)) (node (node (lf 11611185315) (lf 8043735278220454035508) (lf 11611185315) (lf 11611185315)) (node (lf 4899528773) (lf 119855224012890) (lf 4899528773) (lf 4899528773)) (node (lf 2023651) (lf 828743704692031500) (lf 2023651) (lf 2023651)) (lf 100064887128118)))) (node (node (node (node (lf 1204357) (lf 981890281211904064) (lf 1204357) (lf 1204357)) (node (lf 1324114369164140578) (lf 1116991672091082804) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 8043708269824413548682) (lf 15435907174) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 8523800663) (lf 1071957875780075532) (lf 8523800663) (lf 8523800663))) (node (node (lf 1302673) (lf 136348502573176) (lf 1302673) (lf 1302673)) (node (lf 909361) (lf 13422362682) (lf 909361) (lf 909361)) (node (lf 47834326425623) (lf 1130514567479771162) (lf 47834326425623) (lf 47834326425623)) (node (lf 3211543) (lf 828752502127362080) (lf 3211543) (lf 3211543))) (node (node (lf 12282224791) (lf 8412679153700431380508) (lf 12282224791) (lf 12282224791)) (node (lf 136902151184567) (lf 8412697187890150195264) (lf 136902151184567) (lf 136902151184567)) (node (lf 122610245099679) (lf 134703329247300) (lf 122610245099679) (lf 122610245099679)) (node (lf 3277139) (lf 1071964475802632260) (lf 3277139) (lf 3277139))) (node (node (lf 14966595743) (lf 1116987273641803820) (lf 14966595743) (lf 14966595743)) (node (lf 5033730115) (lf 119860995244116) (lf 5033730115) (lf 5033730115)) (node (lf 1621361843598311496) (lf 6272640657369000624136) (lf 1621361843598311496) (lf 1621361843598311496)) (lf 954848892238331932))) (node (node (node (lf 1409359877) (lf 1026930675263766600) (lf 1409359877) (lf 1409359877)) (node (lf 11879620745) (lf 8265006136212335362102) (lf 11879620745) (lf 11879620745)) (node (lf 121509793800333) (lf 1130500272620437512) (lf 121509793800333) (lf 121509793800333)) (node (lf 25233924200) (lf 828759098391920660) (lf 25233924200) (lf 25233924200))) (node (node (lf 1543675923) (lf 8412526031313100505116) (lf 1543675923) (lf 1543675923)) (node (lf 3959857203) (lf 1117009263874179130) (lf 3959857203) (lf 3959857203)) (node (lf 16711868617) (lf 1103478676735262756) (lf 16711868617) (lf 16711868617)) (node (lf 3326241) (lf 828755800930730020) (lf 3326241) (lf 3326241))) (node (node (lf 1515669) (lf 126454307012636) (lf 1515669) (lf 1515669)) (node (lf 1414162721943142426) (lf 136352327729216) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 7181492323) (lf 138003608223814) (lf 7181492323) (lf 7181492323)) (node (lf 3318163) (lf 8560289157077627813956) (lf 3318163) (lf 3318163))) (node (node (lf 15100813471) (lf 954862082686664756) (lf 15100813471) (lf 15100813471)) (node (lf 97926681115943860034904068) (lf 1117009264277127252) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 876645) (lf 882806691161735176) (lf 876645) (lf 876645)) (lf 94567328989228))) (node (node (node (lf 13221798021) (lf 981902375571374166) (lf 13221798021) (lf 13221798021)) (node (lf 7181017131) (lf 9150539923744552026166) (lf 7181017131) (lf 7181017131)) (node (lf 6107603027) (lf 1130494775330652172) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640414) (lf 828753600967917590) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 46732801122323) (lf 981870486714007580) (lf 46732801122323) (lf 46732801122323)) (node (lf 169328347742228) (lf 1035953265466703930) (lf 169328347742228) (lf 169328347742228)) (node (lf 1558297154224209946) (lf 1130511269750145062) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3424567) (lf 999900283486847014) (lf 3424567) (lf 3424567))) (node (node (lf 981871590655615114) (lf 918828887084318764) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 69823216705591) (lf 9150611991234194735176) (lf 69823216705591) (lf 69823216705591)) (node (lf 6778560549) (lf 7231754255613330292744) (lf 6778560549) (lf 6778560549)) (lf 3285391)) (node (node (lf 11476967587) (lf 105565196386356) (lf 11476967587) (lf 11476967587)) (node (lf 8412634141899923931268) (lf 14362165334) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 974931) (lf 1044909887320539144) (lf 974931) (lf 974931)) (lf 1116991672695062580))) (node (node (node (lf 1400971) (lf 123154363039840) (lf 1400971) (lf 1400971)) (node (lf 97318390292645) (lf 9150620988537844842550) (lf 97318390292645) (lf 97318390292645)) (node (lf 46734814781461) (lf 1130494776001740822) (lf 46734814781461) (lf 46734814781461)) (node (lf 3383707) (lf 8781370839695903424538) (lf 3383707) (lf 3383707))) (node (node (lf 12147925125) (lf 8265042150715703230492) (lf 12147925125) (lf 12147925125)) (node (lf 101717107859607) (lf 7896125303430559924288) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101305037) (lf 1103509463463952426) (lf 15101305037) (lf 15101305037)) (node (lf 3342661) (lf 7231979454286396899370) (lf 3342661) (lf 3342661))) (node (node (lf 103914386186389) (lf 918828890439909420) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115691389105) (lf 123158993305676) (lf 106115691389105) (lf 106115691389105)) (node (lf 108203214782563847118798918) (lf 5903651732698609958920) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3219847)) (node (node (lf 125906229436579) (lf 117659824472116) (lf 125906229436579) (lf 125906229436579)) (node (lf 57729259986953) (lf 1026943867457142880) (lf 57729259986953) (lf 57729259986953)) (node (lf 2056403) (lf 8191020978444014092300) (lf 2056403) (lf 2056403)) (lf 100064618856502)))) (node (node (node (node (lf 1204359) (lf 12886040640) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 963870381587251254) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 981897982089117834) (lf 16643981418) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986667575) (lf 675621312663830548) (lf 7986667575) (lf 7986667575))) (node (node (lf 1302663) (lf 8486276978811053899804) (lf 1302663) (lf 1302663)) (node (lf 516135) (lf 981896874993221690) (lf 516135) (lf 516135)) (node (lf 12618104422856248672278) (lf 1130534358689366042) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3326231) (lf 8781397864592202580000) (lf 3326231) (lf 3326231))) (node (node (lf 7896026205551422750854) (lf 119857237147676) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12953526453) (lf 8412724209487914467392) (lf 12953526453) (lf 12953526453)) (node (lf 1008928926708908190) (lf 138003608961118) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473749) (lf 130854232637510) (lf 3473749) (lf 3473749))) (node (node (lf 12819095703) (lf 819754092120686644) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 9150593983432754987092) (lf 14161584323) (lf 14161584323)) (node (lf 16712016103) (lf 7231871349203642138632) (lf 16712016103) (lf 16712016103)) (lf 1026906486007955484))) (node (node (node (lf 2483134469) (lf 1117002667811340360) (lf 2483134469) (lf 2483134469)) (node (lf 12416589961) (lf 105565330604086) (lf 12416589961) (lf 12416589961)) (node (lf 120960037978252) (lf 1130507969201946632) (lf 120960037978252) (lf 120960037978252)) (node (lf 9445854497302812360888) (lf 1044936278552674324) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 5570256915) (lf 810733703289798684) (lf 5570256915) (lf 5570256915)) (node (lf 3691405347) (lf 1026938369496236090) (lf 3691405347) (lf 3691405347)) (node (lf 16711852233) (lf 1130507971080994852) (lf 16711852233) (lf 16711852233)) (node (lf 3309861) (lf 999900283352629284) (lf 3309861) (lf 3309861))) (node (node (lf 828750302433935496) (lf 136349911810076) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 12685058221) (lf 116561655005256) (lf 12685058221) (lf 12685058221)) (node (lf 15504023779) (lf 1130525565817438282) (lf 15504023779) (lf 15504023779)) (lf 3440993)) (node (node (lf 106113677893777) (lf 12080070708) (lf 106113677893777) (lf 106113677893777)) (node (lf 125907840311491) (lf 119861129461846) (lf 125907840311491) (lf 125907840311491)) (node (lf 827437) (lf 1044936277747367944) (lf 827437) (lf 827437)) (lf 819754097556504628))) (node (node (node (lf 1368199) (lf 14362402902) (lf 1368199) (lf 1368199)) (node (lf 94569476931722) (lf 9150548930943806783542) (lf 94569476931722) (lf 94569476931722)) (node (lf 5839151123) (lf 1130507969470382092) (lf 5839151123) (lf 5839151123)) (node (lf 17249018049) (lf 855785094336987158) (lf 17249018049) (lf 17249018049))) (node (node (lf 46732801122309) (lf 1116978477548388380) (lf 46732801122309) (lf 46732801122309)) (node (lf 9002839869819446395028) (lf 15435874362) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 122610245001371) (lf 1103503965637296166) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440955) (lf 8191210143922015158310) (lf 3440955) (lf 3440955))) (node (node (lf 18143888236565) (lf 11543199788) (lf 18143888236565) (lf 18143888236565)) (node (lf 12886466742) (lf 13422805064) (lf 12886466742) (lf 12886466742)) (node (lf 1099005867797004484) (lf 6493920521460625080328) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3424627)) (node (node (lf 8338730055520019054755) (lf 8265042163909842763828) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 47833655337027) (lf 8412724223781565628506) (lf 47833655337027) (lf 47833655337027)) (node (lf 679987) (lf 8781650052977196253192) (lf 679987) (lf 679987)) (lf 864791193341919286))) (node (node (node (lf 1207006483456303108) (lf 126453166194790) (lf 1207006483456303108) (lf 1207006483456303108)) (node (lf 103915460059277) (lf 100064014712886) (lf 103915460059277) (lf 103915460059277)) (node (lf 1531270608053633044) (lf 1130507970141470742) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3260681) (lf 828755800259641370) (lf 3260681) (lf 3260681))) (node (node (lf 117108525670533) (lf 8265060165114212745244) (lf 117108525670533) (lf 117108525670533)) (node (lf 7010591510958326464662) (lf 918839884214009920) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14832738461) (lf 138001058758704) (lf 14832738461) (lf 14832738461)) (node (lf 3260743) (lf 101166881488944) (lf 3260743) (lf 3260743))) (node (node (lf 88521223348365) (lf 954857687458938924) (lf 88521223348365) (lf 88521223348365)) (node (lf 141300197744801) (lf 9150611993433217990732) (lf 141300197744801) (lf 141300197744801)) (node (lf 1108016365787996386) (lf 7231817306008113594376) (lf 1108016365787996386) (lf 1108016365787996386)) (lf 3408255)) (node (node (lf 12148056197) (lf 8412724202890844700724) (lf 12148056197) (lf 12148056197)) (node (lf 15638012101) (lf 126458870415456) (lf 15638012101) (lf 15638012101)) (node (lf 1728691) (lf 828747003226963980) (lf 1728691) (lf 1728691)) (lf 117656804573242))))) (node (node (node (node (node (lf 548869) (lf 136348502523962) (lf 548869) (lf 548869)) (node (lf 125905692565637) (lf 125356405981236) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 1117015861346893920) (lf 58829979623499) (lf 58829979623499)) (node (lf 2007221) (lf 828752500785184780) (lf 2007221) (lf 2007221))) (node (node (lf 112711552835717) (lf 126452897923174) (lf 112711552835717) (lf 112711552835717)) (node (lf 792728653582860428) (lf 954868679756480570) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14832804037) (lf 1130493676758532122) (lf 14832804037) (lf 14832804037)) (node (lf 3244301) (lf 1044936278955327514) (lf 3244301) (lf 3244301))) (node (node (lf 47832446984211) (lf 918820094346887196) (lf 47832446984211) (lf 47832446984211)) (node (lf 9076653868811560468630) (lf 954868681233039424) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 69825364451415) (lf 1130514568956166192) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260747) (lf 1071953475719970864) (lf 3260747) (lf 3260747))) (node (node (lf 8117414157133615939732) (lf 123156845821996) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 9445602264933595545776) (lf 1117004865827848268) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1108016365720846502) (lf 6493974564656153624584) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 810733704162213916))) (node (node (node (lf 1597579) (lf 918844284206678088) (lf 1597579) (lf 1597579)) (node (lf 12416589991) (lf 12214288438) (lf 12416589991) (lf 12416589991)) (node (lf 5167996941) (lf 1130488177992351752) (lf 5167996941) (lf 5167996941)) (node (lf 16577781943) (lf 7010483405318030360596) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 810733698726395932) (lf 10805715085) (lf 10805715085)) (node (lf 12953460909) (lf 13690830906) (lf 12953460909) (lf 12953460909)) (node (lf 14967038103) (lf 1130507970812559392) (lf 14967038103) (lf 14967038103)) (node (lf 3391773) (lf 101165807747104) (lf 3391773) (lf 3391773))) (node (node (lf 10805764233) (lf 123155772080156) (lf 10805764233) (lf 10805764233)) (node (lf 16711688377) (lf 9150611986836148224064) (lf 16711688377) (lf 16711688377)) (node (lf 193520556818464) (lf 138001460543550) (lf 193520556818464) (lf 193520556818464)) (node (lf 3424599) (lf 882809985267433534) (lf 3424599) (lf 3424599))) (node (node (lf 53330676293661) (lf 8264961099116549947444) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 1026937271729553492) (lf 1613893) (lf 1613893)) (node (lf 1117020816129425608) (lf 8781397851398063046664) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 10470121500))) (node (node (node (lf 9463472261) (lf 13691347020) (lf 9463472261) (lf 9463472261)) (node (lf 1044936280432230564) (lf 7896125297933001785398) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 6510190665) (lf 1130514566271811592) (lf 6510190665) (lf 6510190665)) (node (lf 2105589) (lf 1044916484390305812) (lf 2105589) (lf 2105589))) (node (node (lf 10403111059) (lf 8412535038512355262492) (lf 10403111059) (lf 10403111059)) (node (lf 12282388627) (lf 1008926169741606970) (lf 12282388627) (lf 12282388627)) (node (lf 2040009) (lf 1130496976098770982) (lf 2040009) (lf 2040009)) (node (lf 3375413) (lf 765703200816054310) (lf 3375413) (lf 3375413))) (node (node (lf 1270046982634954770) (lf 8412526040109193527340) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 35738356244535) (lf 8265123239698251857992) (lf 35738356244535) (lf 35738356244535)) (node (lf 1035953273856082082) (lf 1103512766159634536) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3424615)) (node (node (lf 1335331) (lf 7822284277342989189172) (lf 1335331) (lf 1335331)) (node (lf 125907571875973) (lf 9150593984532266614870) (lf 125907571875973) (lf 125907571875973)) (node (lf 8523735147) (lf 8560145008904202862600) (lf 8523735147) (lf 8523735147)) (lf 963869285364187188))) (node (node (node (lf 145140366778372) (lf 14630871130) (lf 145140366778372) (lf 145140366778372)) (node (lf 26941055131685) (lf 123157516910646) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698602707) (lf 1103473178103300116) (lf 14698602707) (lf 14698602707)) (node (lf 3195139) (lf 855766397270605846) (lf 3195139) (lf 3195139))) (node (node (lf 14295408787) (lf 8043645193033766928412) (lf 14295408787) (lf 14295408787)) (node (lf 34638307581975) (lf 1032250) (lf 34638307581975) (lf 34638307581975)) (node (lf 9224362949183415074970) (lf 134702523826218) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3408193) (lf 999890383050162214) (lf 3408193) (lf 3408193))) (node (node (lf 1279039888305635340) (lf 864785693569187884) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 35738356162593) (lf 8412679180088710447180) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 5903633718300100444168) (lf 1892455) (lf 1892455)) (lf 3408249)) (node (node (lf 10773348923200854310916) (lf 112162266251316) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1468229559387750471) (lf 1026940570264436826) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 2007251) (lf 6124985642184786214924) (lf 2007251) (lf 2007251)) (lf 1008906381149601846)))) (node (node (node (node (lf 1161964990027153412) (lf 900825487650652224) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 3691307043) (lf 12080463924) (lf 3691307043) (lf 3691307043)) (node (lf 113813212455107) (lf 125352782151780) (lf 113813212455107) (lf 113813212455107)) (node (lf 8121147479) (lf 855785093665898508) (lf 8121147479) (lf 8121147479))) (node (node (lf 7527046280383705464964) (lf 16644137080) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 401451) (lf 1035933474257109050) (lf 401451) (lf 401451)) (node (lf 9003002017000365523092) (lf 138001058578458) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3227925) (lf 8560172040397571784730) (lf 3227925) (lf 3227925))) (node (node (lf 152837888065559) (lf 116558702215196) (lf 152837888065559) (lf 152837888065559)) (node (lf 136901614297269) (lf 963875880487796800) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025195727) (lf 1130534360165761072) (lf 123710025195727) (lf 123710025195727)) (node (lf 3244369) (lf 1071961177267748926) (lf 3244369) (lf 3244369))) (node (node (lf 10805829787) (lf 1026915281496997932) (lf 10805829787) (lf 10805829787)) (node (lf 9445602263833815416992) (lf 117661971955796) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 66527500755017) (lf 7453205256490795139080) (lf 66527500755017) (lf 66527500755017)) (lf 900805696709787676))) (node (node (node (lf 7158066364012550996100) (lf 981894678989979720) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15637880999) (lf 7822284278442500816950) (lf 15637880999) (lf 15637880999)) (node (lf 121509793849541) (lf 1130494775062216712) (lf 121509793849541) (lf 121509793849541)) (node (lf 206716307161192) (lf 747678906701889556) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 11879587985) (lf 7822230220953321111580) (lf 11879587985) (lf 11879587985)) (node (lf 105564995944592) (lf 1026937269984591930) (lf 105564995944592) (lf 105564995944592)) (node (lf 16711868629) (lf 1130534359092019232) (lf 16711868629) (lf 16711868629)) (node (lf 3211553) (lf 999887084515278880) (lf 3211553) (lf 3211553))) (node (node (lf 1515671) (lf 125354795368476) (lf 1515671) (lf 1515671)) (node (lf 1414164371814629418) (lf 12885770304) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1153045214564941984) (lf 1130534361105285182) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3440987) (lf 999906875724578884) (lf 3440987) (lf 3440987))) (node (node (lf 10805829789) (lf 819754096684089396) (lf 10805829789) (lf 10805829789)) (node (lf 55531042086981) (lf 116556689129556) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181262891) (lf 7231916385199915925512) (lf 7181262891) (lf 7181262891)) (lf 819749699509993516))) (node (node (node (lf 13221601413) (lf 14228185172) (lf 13221601413) (lf 13221601413)) (node (lf 1044936280432214152) (lf 918834387998048310) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 22549364808) (lf 1130534357481406472) (lf 22549364808) (lf 22549364808)) (node (lf 2007229) (lf 7453205264187376533526) (lf 2007229) (lf 2007229))) (node (node (lf 7748434236364146507923) (lf 864776894657544220) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 169328347856932) (lf 119855223881786) (lf 169328347856932) (lf 169328347856932)) (node (lf 52232909840411) (lf 138001058676774) (lf 52232909840411) (lf 52232909840411)) (node (lf 3522869) (lf 882806693175001126) (lf 3522869) (lf 3522869))) (node (node (lf 120407194820755) (lf 8264961094718503436332) (lf 120407194820755) (lf 120407194820755)) (node (lf 69823350956087) (lf 1008916276150272072) (lf 69823350956087) (lf 69823350956087)) (node (lf 7047258181) (lf 6124949611188743929864) (lf 7047258181) (lf 7047258181)) (lf 3228009)) (node (node (lf 3422871587) (lf 8412580087702768582708) (lf 3422871587) (lf 3422871587)) (node (lf 125908377182341) (lf 126458199326806) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040902862) (lf 8560172030501967134728) (lf 16040902862) (lf 16040902862)) (lf 1035926879402246196))) (node (node (node (lf 1646729) (lf 15033491552) (lf 1646729) (lf 1646729)) (node (lf 3020251173) (lf 9150611981338590085174) (lf 3020251173) (lf 3020251173)) (node (lf 14698569875) (lf 1130507970007253012) (lf 14698569875) (lf 14698569875)) (node (lf 3449251) (lf 8560289131788860375062) (lf 3449251) (lf 3449251))) (node (node (lf 10537312389) (lf 105563585773596) (lf 10537312389) (lf 10537312389)) (node (lf 105015777091751) (lf 109964048269376) (lf 105015777091751) (lf 105015777091751)) (node (lf 14832853197) (lf 138000118366250) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 792726997603581994) (lf 3547567) (lf 3547567))) (node (node (lf 88521223397517) (lf 8265060173910305767468) (lf 88521223397517) (lf 88521223397517)) (node (lf 106115691421881) (lf 981896877409255500) (lf 106115691421881) (lf 106115691421881)) (node (lf 57731273252903) (lf 675614715594063880) (lf 57731273252903) (lf 57731273252903)) (lf 3506553)) (node (node (lf 12148056227) (lf 8265096207105371308084) (lf 12148056227) (lf 12148056227)) (node (lf 40136939708425) (lf 136354072559706) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 7010429357724455305228) (lf 2023635) (lf 2023635)) (lf 12214919222)))) (node (node (node (node (lf 1335429) (lf 1035933476472012864) (lf 1335429) (lf 1335429)) (node (lf 12282290339) (lf 900819985864540214) (lf 12282290339) (lf 12282290339)) (node (lf 927853687049044106) (lf 136354877866086) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 8523800631) (lf 7231979437793722482700) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695889) (lf 7527046286976412385308) (lf 1695889) (lf 1695889)) (node (lf 352295) (lf 109959619084346) (lf 352295) (lf 352295)) (node (lf 52232641372183) (lf 1103503964831989786) (lf 52232641372183) (lf 52232641372183)) (node (lf 3227927) (lf 828753601639006240) (lf 3227927) (lf 3227927))) (node (node (lf 14429905047) (lf 117658213859356) (lf 14429905047) (lf 14429905047)) (node (lf 1515703) (lf 119859653066816) (lf 1515703) (lf 1515703)) (node (lf 1008928926708973774) (lf 16443179078) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3375445) (lf 111063023042630) (lf 3375445) (lf 3375445))) (node (node (lf 10671579287) (lf 94566456573996) (lf 10671579287) (lf 10671579287)) (node (lf 5033746499) (lf 9150566961834990714964) (lf 5033746499) (lf 5033746499)) (node (lf 136904835916005) (lf 6494001586253917896712) (lf 136904835916005) (lf 136904835916005)) (lf 963856091224653852))) (node (node (node (lf 2483101701) (lf 1035937874518523976) (lf 2483101701) (lf 2483101701)) (node (lf 15637815461) (lf 8412580088802280210486) (lf 15637815461) (lf 15637815461)) (node (lf 120960038027460) (lf 134702523547656) (lf 120960038027460) (lf 120960038027460)) (node (lf 16712130793) (lf 792714902975676436) (lf 16712130793) (lf 16712130793))) (node (node (lf 1812111379) (lf 8486313007608072929308) (lf 1812111379) (lf 1812111379)) (node (lf 3557187619) (lf 116556688949306) (lf 3557187619) (lf 3557187619)) (node (lf 1761481) (lf 1130500274499485732) (lf 1761481) (lf 1761481)) (node (lf 3195173) (lf 828759099465662500) (lf 3195173) (lf 3195173))) (node (node (lf 1319049) (lf 1035913684658733084) (lf 1319049) (lf 1319049)) (node (lf 12953559221) (lf 1116998269160849472) (lf 12953559221) (lf 12953559221)) (node (lf 6913024067) (lf 134705744511046) (lf 6913024067) (lf 6913024067)) (node (lf 3342687) (lf 1071967769371164742) (lf 3342687) (lf 3342687))) (node (node (lf 10805813393) (lf 981883680853540916) (lf 10805813393) (lf 10805813393)) (node (lf 112713432342723) (lf 8265123247394833252438) (lf 112713432342723) (lf 112713432342723)) (node (lf 876621) (lf 101164197134344) (lf 876621) (lf 876621)) (lf 11543830572))) (node (node (node (lf 7231862348606289805445) (lf 1008923973335646294) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 954863185017077814) (lf 58827831877675) (lf 58827831877675)) (node (lf 5704933443) (lf 1130496974353940492) (lf 5704933443) (lf 5704933443)) (node (lf 1720444884563640382) (lf 747680006213517334) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 29139004465157) (lf 1026906483658801180) (lf 29139004465157) (lf 29139004465157)) (node (lf 99517816152213) (lf 15301640250) (lf 99517816152213) (lf 99517816152213)) (node (lf 1558295504352788506) (lf 134701315047462) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3522871) (lf 1044936279760633894) (lf 3522871) (lf 3522871))) (node (node (lf 981870491076804746) (lf 954857684640153644) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 8523341883) (lf 126457259802696) (lf 8523341883) (lf 8523341883)) (node (lf 13134550210374361710628) (lf 630578719320277000) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3482023)) (node (node (lf 11476983971) (lf 9150449850652492824628) (lf 11476983971) (lf 11476983971)) (node (lf 8412670170696942895236) (lf 136353804124246) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 974899) (lf 1071931485487415304) (lf 974899) (lf 974899)) (lf 98965107228724))) (node (node (node (lf 1663115) (lf 15301927012) (lf 1663115) (lf 1663115)) (node (lf 103915728511147) (lf 1035927978309894198) (lf 103915728511147) (lf 103915728511147)) (node (lf 186922681647172) (lf 1130496975025029142) (lf 186922681647172) (lf 186922681647172)) (node (lf 3178761) (lf 828752501724708890) (lf 3178761) (lf 3178761))) (node (node (lf 14295408773) (lf 109961632350236) (lf 14295408773) (lf 14295408773)) (node (lf 105015642841239) (lf 8265060184905422045248) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101304989) (lf 1130531061228175402) (lf 15101304989) (lf 15101304989)) (node (lf 3162439) (lf 8781505956480817807402) (lf 3162439) (lf 3162439))) (node (node (lf 121506572230805) (lf 8412670155297269645356) (lf 121506572230805) (lf 121506572230805)) (node (lf 106115691389089) (lf 9150593979034708475980) (lf 106115691389089) (lf 106115691389089)) (node (lf 108203214782563847118798886) (lf 6125012661583527231496) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3416479)) (node (node (lf 12148121765) (lf 9150548929844295155764) (lf 12148121765) (lf 12148121765)) (node (lf 7047028805) (lf 125359358771296) (lf 7047028805) (lf 7047028805)) (node (lf 2056371) (lf 8559955859918876213260) (lf 2056371) (lf 2056371)) (lf 105562444922938)))) (node (node (node (node (lf 1335431) (lf 1116998269764829248) (lf 1335431) (lf 1335431)) (node (lf 11879637157) (lf 981884780365168694) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 1032298) (lf 1679437) (lf 1679437)) (node (lf 16712130791) (lf 828747003763834900) (lf 16712130791) (lf 16712130791))) (node (node (lf 1695879) (lf 774704904928591900) (lf 1695879) (lf 1695879)) (node (lf 909351) (lf 1008918473160097850) (lf 909351) (lf 909351)) (node (lf 12618104419007622332438) (lf 1103473178908606496) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3162395) (lf 828755800662294560) (lf 3162395) (lf 3162395))) (node (node (lf 10805764245) (lf 981870489130188828) (lf 10805764245) (lf 10805764245)) (node (lf 1515701) (lf 8486511185782886891584) (lf 1515701) (lf 1515701)) (node (lf 1008928926440472734) (lf 134705745166440) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3490133) (lf 1071967774337515594) (lf 3490133) (lf 3490133))) (node (node (lf 14966579351) (lf 7084369478396991160372) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 1008922873220038740) (lf 15235326147) (lf 15235326147)) (node (lf 15638257865) (lf 747672309632122888) (lf 15638257865) (lf 15638257865)) (lf 1026906486276390940))) (node (node (node (lf 4630618117) (lf 109960223506504) (lf 4630618117) (lf 4630618117)) (node (lf 15637881009) (lf 9150449851752004452406) (lf 15637881009) (lf 15637881009)) (node (lf 14966972619) (lf 1103489669972656136) (lf 14966972619) (lf 14966972619)) (node (lf 2056411) (lf 1071957876316946452) (lf 2056411) (lf 2056411))) (node (node (lf 10134659219) (lf 819740897981153308) (lf 10134659219) (lf 10134659219)) (node (lf 12282405043) (lf 117654858416186) (lf 12282405043) (lf 12282405043)) (node (lf 1745097) (lf 1103503965503078436) (lf 1745097) (lf 1745097)) (node (lf 3326245) (lf 1071957877390688292) (lf 3326245) (lf 3326245))) (node (node (lf 1269787) (lf 10470015004) (lf 1269787) (lf 1269787)) (node (lf 12685058205) (lf 8043744296414825070664) (lf 12685058205) (lf 12685058205)) (node (lf 15369789635) (lf 1103509465611436106) (lf 15369789635) (lf 15369789635)) (lf 3490145)) (node (node (lf 123708011454621) (lf 1116991671687921716) (lf 123708011454621) (lf 123708011454621)) (node (lf 125908377182403) (lf 9150566962934502342742) (lf 125908377182403) (lf 125908377182403)) (node (lf 630829) (lf 1071957875511640072) (lf 630829) (lf 630829)) (lf 864790093830291508))) (node (node (node (lf 1122313) (lf 1117010364392734806) (lf 1122313) (lf 1122313)) (node (lf 11544125578) (lf 963870384271835190) (lf 11544125578) (lf 11544125578)) (node (lf 102157552558725185994768402) (lf 1103503963892465676) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 17248821441) (lf 101165136658454) (lf 17248821441) (lf 17248821441))) (node (node (lf 10182836931262867980292) (lf 85770363158556) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 9002857884217955877012) (lf 126452293746746) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 120410684874907) (lf 1130525563401519142) (lf 120410684874907) (lf 120410684874907)) (node (lf 3506491) (lf 8781505954281794551846) (lf 3506491) (lf 3506491))) (node (node (lf 18143888236557) (lf 7527136367765052981292) (lf 18143888236557) (lf 18143888236557)) (node (lf 12886466718) (lf 116561923440716) (lf 12886466718) (lf 12886466718)) (node (lf 1099005867797004452) (lf 828743704423596040) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3473779)) (node (node (lf 1351717) (lf 109963242962996) (lf 1351717) (lf 1351717)) (node (lf 56630687899719) (lf 1008926170412744794) (lf 56630687899719) (lf 56630687899719)) (node (lf 1666396739890462770) (lf 5534689831825006821388) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 900819990092513334))) (node (node (node (lf 1207006484530044932) (lf 15436144742) (lf 1207006484530044932) (lf 1207006484530044932)) (node (lf 97318390243469) (lf 136351656640566) (lf 97318390243469) (lf 97318390243469)) (node (lf 186922681532436) (lf 1130514567211335702) (lf 186922681532436) (lf 186922681532436)) (node (lf 3293449) (lf 7453250302382673575962) (lf 3293449) (lf 3293449))) (node (node (lf 117110136348821) (lf 8486421093999130017820) (lf 117110136348821) (lf 117110136348821)) (node (lf 9076653869361651925158) (lf 112163071557696) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 1103486374122078256) (lf 1826911) (lf 1826911)) (node (lf 3342663) (lf 999900284157935664) (lf 3342663) (lf 3342663))) (node (node (lf 103914654638221) (lf 117659287601196) (lf 103914654638221) (lf 103914654638221)) (node (lf 106115557105825) (lf 1026932873683042380) (lf 106115557105825) (lf 106115557105825)) (node (lf 9076870068535266394278) (lf 693629114103578632) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3441023)) (node (node (lf 15369412773) (lf 123157382692916) (lf 15369412773) (lf 15369412773)) (node (lf 13490495625) (lf 1035951068054077536) (lf 13490495625) (lf 13490495625)) (node (lf 9224480056518695862450) (lf 7010456379322219577356) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 123154362794042))))) (node (node (node (node (node (lf 286739) (lf 136348770959418) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 9150611980239078457396) (lf 125906229436549) (lf 125906229436549)) (node (lf 1486237360156401730) (lf 126459138850916) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 2023543) (lf 828753600296828940) (lf 2023543) (lf 2023543))) (node (node (lf 112711552966797) (lf 1138794) (lf 112711552966797) (lf 112711552966797)) (node (lf 846773498580123788) (lf 963875879145439290) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 14832803989) (lf 1130494776270176282) (lf 14832803989) (lf 14832803989)) (node (lf 3260685) (lf 1071957876719599642) (lf 3260685) (lf 3260685))) (node (node (lf 152835740327954) (lf 8043735265026314502172) (lf 152835740327954) (lf 152835740327954)) (node (lf 106115288719541) (lf 116561118134336) (lf 106115288719541) (lf 106115288719541)) (node (lf 1576312652513886294) (lf 1130525564072607792) (lf 1576312652513886294) (lf 1576312652513886294)) (node (lf 3342667) (lf 104465953243198) (lf 3342667) (lf 3342667))) (node (node (lf 8117414157133615939724) (lf 1008900882987483180) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9445602264933595545760) (lf 136353133035596) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1908841) (lf 828750301493461000) (lf 1908841) (lf 1908841)) (lf 819740903416971292))) (node (node (node (lf 1335443) (lf 954873081225707592) (lf 1335443) (lf 1335443)) (node (lf 11879637129) (lf 1116992771199549494) (lf 11879637129) (lf 11879637129)) (node (lf 630853) (lf 1103472077786349576) (lf 630853) (lf 630853)) (node (lf 16577650871) (lf 720657308937617428) (lf 16577650871) (lf 16577650871))) (node (node (lf 11879456909) (lf 7084360458003596869660) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 1117004865827602490) (lf 11879686289) (lf 11879686289)) (node (lf 16577650839) (lf 1130514567882424352) (lf 16577650839) (lf 16577650839)) (node (lf 3440925) (lf 909828290536620064) (lf 3440925) (lf 3440925))) (node (node (lf 12416458903) (lf 1008892086894460956) (lf 12416458903) (lf 12416458903)) (node (lf 16711688377) (lf 1026926276613275712) (lf 16711688377) (lf 16711688377)) (node (lf 15101321437) (lf 1130514569895690302) (lf 15101321437) (lf 15101321437)) (node (lf 3490135) (lf 999903577189695550) (lf 3490135) (lf 3490135))) (node (node (lf 158333969637404) (lf 819754095341912116) (lf 158333969637404) (lf 158333969637404)) (node (lf 46734412161093) (lf 126458065109076) (lf 46734412161093) (lf 46734412161093)) (node (lf 7449960523) (lf 828755799051681800) (lf 7449960523) (lf 7449960523)) (lf 1116978478555529244))) (node (node (node (lf 13221568645) (lf 1117004866834595916) (lf 13221568645) (lf 13221568645)) (node (lf 1044931881714614408) (lf 8043699250522946633782) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 184724396539976) (lf 1103503963624030216) (lf 184724396539976) (lf 184724396539976)) (node (lf 2105565) (lf 828747003898052630) (lf 2105565) (lf 2105565))) (node (node (lf 12013723795) (lf 100066027552796) (lf 12013723795) (lf 12013723795)) (node (lf 819754100241744018) (lf 119853881704506) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 1117015867253227720) (lf 1103478676869480486) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 3391797) (lf 8781415882289246978086) (lf 3391797) (lf 3391797))) (node (node (lf 1270064574820999186) (lf 810742498040643628) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 4362592315) (lf 119860189937736) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 5460866824533992112136) (lf 1876069) (lf 1876069)) (lf 3457383)) (node (node (lf 2617548835) (lf 7896071253637961613364) (lf 2617548835) (lf 2617548835)) (node (lf 125908377247941) (lf 8486529212276024311894) (lf 125908377247941) (lf 125908377247941)) (node (lf 1958118) (lf 882780298453483528) (lf 1958118) (lf 1958118)) (lf 981883684142137396))) (node (node (node (lf 17717329929) (lf 1117012563415990362) (lf 17717329929) (lf 17717329929)) (node (lf 26941055131661) (lf 9150593966940080570422) (lf 26941055131661) (lf 26941055131661)) (node (lf 14430134467) (lf 1130494775867523092) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 882787995034877974) (lf 3227907) (lf 3227907))) (node (node (lf 99516339626131) (lf 8412580074508629049372) (lf 99516339626131) (lf 99516339626131)) (node (lf 11437512784544503578662) (lf 136347898544186) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9224371956382669815962) (lf 138001058709546) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440961) (lf 8781559997477323096102) (lf 3440961) (lf 3440961))) (node (node (lf 1279038238836817932) (lf 105564659515436) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 117661435084876) (lf 175926223028272) (lf 175926223028272)) (node (lf 57731273482311) (lf 6124994647185017716744) (lf 57731273482311) (lf 57731273482311)) (lf 3424633)) (node (node (lf 10773348927598900822020) (lf 9150503893848021368884) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 1468229559387742274) (lf 126458467762266) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 2007219) (lf 6272559594774731063308) (lf 2007219) (lf 2007219)) (lf 1035927978913873974)))) (node (node (node (node (lf 1106053) (lf 954868683179196480) (lf 1106053) (lf 1106053)) (node (lf 56628540137507) (lf 136351522422836) (lf 56628540137507) (lf 56628540137507)) (node (lf 120410416455883) (lf 136354743648356) (lf 120410416455883) (lf 120410416455883)) (node (lf 8121147447) (lf 101164465569804) (lf 8121147447) (lf 8121147447))) (node (node (lf 1187979) (lf 1106046) (lf 1187979) (lf 1187979)) (node (lf 401447) (lf 105560230330426) (lf 401447) (lf 401447)) (node (lf 1761367) (lf 1130507970409906202) (lf 1761367) (lf 1761367)) (node (lf 3277077) (lf 999883785980395546) (lf 3277077) (lf 3277077))) (node (node (lf 1252047979033059346) (lf 9150539909450900865052) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12953526455) (lf 117660629778496) (lf 12953526455) (lf 12953526455)) (node (lf 123710025195679) (lf 134702926594110) (lf 123710025195679) (lf 123710025195679)) (node (lf 3260753) (lf 107764488126532) (lf 3260753) (lf 3260753))) (node (node (lf 10805829783) (lf 126455380754476) (lf 10805829783) (lf 10805829783)) (node (lf 1597507) (lf 9150548947436481200212) (lf 1597507) (lf 1597507)) (node (lf 66527500738633) (lf 8560009900915381501960) (lf 66527500738633) (lf 66527500738633)) (lf 918820094950866972))) (node (node (node (lf 1089541) (lf 1008916276754251848) (lf 1089541) (lf 1089541)) (node (lf 15637733513) (lf 7896071254737473241142) (lf 15637733513) (lf 15637733513)) (node (lf 112713566560397) (lf 1130496974085505032) (lf 112713566560397) (lf 112713566560397)) (node (lf 206716307161192) (lf 8191102047635353419796) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 792721505079361672) (lf 8043591149838238384156) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 1466419) (lf 116555346772026) (lf 1466419) (lf 1466419)) (node (lf 1761493) (lf 1130494776941264932) (lf 1761493) (lf 1761493)) (node (lf 3244321) (lf 1044923081460072480) (lf 3244321) (lf 3244321))) (node (node (lf 1319061) (lf 9150611967044938924060) (lf 1319061) (lf 1319061)) (node (lf 1414164371814629402) (lf 1116998268758081600) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1859683) (lf 138002265882694) (lf 1859683) (lf 1859683)) (node (lf 3490139) (lf 1044942872669372484) (lf 3490139) (lf 3490139))) (node (node (lf 123705863954589) (lf 864790088797077556) (lf 123705863954589) (lf 123705863954589)) (node (lf 97926090784102505085681668) (lf 136353669906516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 61030076801067) (lf 792708305905909768) (lf 61030076801067) (lf 61030076801067)) (lf 864785695783780396))) (node (node (node (lf 11074183301) (lf 1117009264881107028) (lf 11074183301) (lf 11074183301)) (node (lf 1400875) (lf 8265096208204882935862) (lf 1400875) (lf 1400875)) (node (lf 1728595) (lf 1130485979237498892) (lf 1728595) (lf 1728595)) (node (lf 1810621) (lf 8781370837496880168982) (lf 1810621) (lf 1810621))) (node (node (lf 1220629) (lf 918820090991296540) (lf 1220629) (lf 1220629)) (node (lf 169328347856916) (lf 15033172026) (lf 169328347856916) (lf 169328347856916)) (node (lf 1558297154224275530) (lf 1103486373450989606) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3359031) (lf 101166210400294) (lf 3359031) (lf 3359031))) (node (node (lf 711654513434574986) (lf 819749697295401004) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 8523358271) (lf 8486529204579442917448) (lf 8523358271) (lf 8523358271)) (node (lf 7047258149) (lf 6493884492663606050824) (lf 7047258149) (lf 7047258149)) (lf 3309929)) (node (node (lf 6644097059) (lf 8486367063997741006900) (lf 6644097059) (lf 6644097059)) (node (lf 8412670172896167502018) (lf 9150621006130030886998) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040902862) (lf 909801896486158344) (lf 16040902862) (lf 16040902862)) (lf 12080701492))) (node (node (node (lf 1155211) (lf 15033524320) (lf 1155211) (lf 1155211)) (node (lf 26941055082509) (lf 1026920779055136822) (lf 26941055082509) (lf 26941055082509)) (node (lf 8043744303020015894674) (lf 134700107087892) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3514795) (lf 828750302701420570) (lf 3514795) (lf 3514795))) (node (node (lf 12147990677) (lf 9150449837458353291292) (lf 12147990677) (lf 12147990677)) (node (lf 105015777091735) (lf 900825487046672448) (lf 105015777091735) (lf 105015777091735)) (node (lf 14832853149) (lf 1130514568553513002) (lf 14832853149) (lf 14832853149)) (node (lf 3195205) (lf 101166478835754) (lf 3195205) (lf 3195205))) (node (node (lf 103914654638235) (lf 112161729380396) (lf 103914654638235) (lf 103914654638235)) (node (lf 106115691421873) (lf 8412724216084984234060) (lf 106115691421873) (lf 106115691421873)) (node (lf 56631493189671) (lf 8191029983444245594120) (lf 56631493189671) (lf 56631493189671)) (lf 3539321)) (node (node (lf 15369281699) (lf 116560312827956) (lf 15369281699) (lf 15369281699)) (node (lf 7047028807) (lf 14630764634) (lf 7047028807) (lf 7047028807)) (node (lf 2023603) (lf 666609715362562060) (lf 2023603) (lf 2023603)) (lf 1116992772206690358)))) (node (node (node (node (lf 1597573) (lf 105562176831552) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 918834384642457654) (lf 15503515811) (lf 15503515811)) (node (lf 981897982156300426) (lf 15436071014) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 7986798679) (lf 8781505939988143390732) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302667) (lf 8264916049926136627228) (lf 1302667) (lf 1302667)) (node (lf 516139) (lf 954875276826345530) (lf 516139) (lf 516139)) (node (lf 65426780905495) (lf 1130525562596212762) (lf 65426780905495) (lf 65426780905495)) (node (lf 3277079) (lf 7010510433512864399392) (lf 3277079) (lf 3277079))) (node (node (lf 118209782145171) (lf 8265123215508996046876) (lf 118209782145171) (lf 118209782145171)) (node (lf 16711622839) (lf 9150566950839874437184) (lf 16711622839) (lf 16711622839)) (node (lf 8265145767599913156766) (lf 16845832262) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3391829) (lf 122058139484230) (lf 3391829) (lf 3391829))) (node (node (lf 12819095707) (lf 136350985551916) (lf 12819095707) (lf 12819095707)) (node (lf 5570617411) (lf 981901275455766612) (lf 5570617411) (lf 5570617411)) (node (lf 128108608659657) (lf 828753600028393480) (lf 128108608659657) (lf 128108608659657)) (lf 981870490002604060))) (node (node (node (lf 4630585349) (lf 13422878792) (lf 4630585349) (lf 4630585349)) (node (lf 12416491657) (lf 8486367065097252634678) (lf 12416491657) (lf 12416491657)) (node (lf 120960038027404) (lf 138001058430984) (lf 120960038027404) (lf 120960038027404)) (node (lf 17249018089) (lf 882806691967041556) (lf 17249018089) (lf 17249018089))) (node (node (lf 1812127763) (lf 98966515908636) (lf 1812127763) (lf 1812127763)) (node (lf 3557187603) (lf 981902372551442490) (lf 3557187603) (lf 3557187603)) (node (lf 2040023) (lf 134702523777060) (lf 2040023) (lf 2040023)) (node (lf 3227941) (lf 855785095276511268) (lf 3227941) (lf 3227941))) (node (node (lf 1515681) (lf 10469851164) (lf 1515681) (lf 1515681)) (node (lf 12953559213) (lf 112163608428616) (lf 12953559213) (lf 12953559213)) (node (lf 6913024035) (lf 138004682096710) (lf 6913024035) (lf 6913024035)) (node (lf 3375457) (lf 1044957166320730182) (lf 3375457) (lf 3375457))) (node (node (lf 12953329821) (lf 1008905279020417076) (lf 12953329821) (lf 12953329821)) (node (lf 125907571876035) (lf 8412697199984778100822) (lf 125907571876035) (lf 125907571876035)) (node (lf 876589) (lf 909828288926007304) (lf 876589) (lf 876589)) (lf 11543863340))) (node (node (node (lf 1122439) (lf 1035945571099918422) (lf 1122439) (lf 1122439)) (node (lf 7181131819) (lf 8265105215404137693238) (lf 7181131819) (lf 7181131819)) (node (lf 5704933395) (lf 1130500272888872972) (lf 5704933395) (lf 5704933395)) (node (lf 1720444884563509310) (lf 8191102048734865047574) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 46731190509573) (lf 85769020981276) (lf 46731190509573) (lf 46731190509573)) (node (lf 9002857885867424759972) (lf 1117018059967332410) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122610379350171) (lf 137999849930790) (lf 122610379350171) (lf 122610379350171)) (node (lf 3359035) (lf 1071957877524906022) (lf 3359035) (lf 3359035))) (node (node (lf 981871590588432522) (lf 981879282807029804) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691372703) (lf 13422641224) (lf 106115691372703) (lf 106115691372703)) (node (lf 128108474425541) (lf 8559919828922833928200) (lf 128108474425541) (lf 128108474425541)) (lf 3359091)) (node (node (lf 12013887651) (lf 864790092957876276) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 14362329174) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 811091) (lf 8560199052099731406856) (lf 811091) (lf 811091)) (lf 100064618299446))) (node (node (node (lf 1155085) (lf 15301959780) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 12214681654) (lf 97318390292621) (lf 97318390292621)) (node (lf 186922681647124) (lf 1103478675795738646) (lf 186922681647124) (lf 186922681647124)) (node (lf 3211529) (lf 828753601236353050) (lf 3211529) (lf 3211529))) (node (node (lf 14295670933) (lf 900805695837372444) (lf 14295670933) (lf 14295670933)) (node (lf 105015642742935) (lf 8412634137495366893632) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 1130534359763107882) (lf 14832804045) (lf 14832804045)) (node (lf 3211591) (lf 1071950177185087530) (lf 3211591) (lf 3211591))) (node (node (lf 103914386186381) (lf 954857686116761644) (lf 103914386186381) (lf 103914386186381)) (node (lf 106115691323553) (lf 1008918475173527628) (lf 106115691323553) (lf 106115691323553)) (node (lf 108203214755541699262988326) (lf 828747002958528520) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3359103)) (node (node (lf 11611185285) (lf 119858847760436) (lf 11611185285) (lf 11611185285)) (node (lf 4899512329) (lf 9150612004428334268512) (lf 4899512329) (lf 4899512329)) (node (lf 1859795) (lf 8781316788803793485836) (lf 1859795) (lf 1859795)) (lf 109960223064122)))) (node (node (node (node (lf 1597575) (lf 1116998270033264704) (lf 1597575) (lf 1597575)) (node (lf 12416508069) (lf 1026920777309962294) (lf 12416508069) (lf 12416508069)) (node (lf 5167996997) (lf 16644030584) (lf 5167996997) (lf 5167996997)) (node (lf 16712130775) (lf 7010456383720266088468) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695903) (lf 94568469331996) (lf 1695903) (lf 1695903)) (node (lf 909375) (lf 1026932871938015290) (lf 909375) (lf 909375)) (node (lf 14967038163) (lf 1130494776672829472) (lf 14967038163) (lf 14967038163)) (node (lf 3195163) (lf 828759099197227040) (lf 3195163) (lf 3195163))) (node (node (lf 10134659209) (lf 8412724189696705167388) (lf 10134659209) (lf 10134659209)) (node (lf 16711622837) (lf 123158187999296) (lf 16711622837) (lf 16711622837)) (node (lf 1004422578034032798) (lf 138004280049768) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3539285) (lf 1044957171689521246) (lf 3539285) (lf 3539285))) (node (node (lf 14966841503) (lf 7822239241346715402292) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1026937270387376212) (lf 14161633475) (lf 14161633475)) (node (lf 16712016101) (lf 7453232278088559411208) (lf 16712016101) (lf 16712016101)) (lf 85770967531548))) (node (node (node (lf 2483200005) (lf 1026932874287022156) (lf 2483200005) (lf 2483200005)) (node (lf 15637815433) (lf 8265042165009354391606) (lf 15637815433) (lf 15637815433)) (node (lf 16040714443) (lf 134699301781512) (lf 16040714443) (lf 16040714443)) (node (lf 2105595) (lf 8781505944386189901844) (lf 2105595) (lf 2105595))) (node (node (lf 10403094675) (lf 7084369465202851627036) (lf 10403094675) (lf 10403094675)) (node (lf 12148170915) (lf 14362001466) (lf 12148170915) (lf 12148170915)) (node (lf 2040021) (lf 1130525563267301412) (lf 2040021) (lf 2040021)) (node (lf 3162407) (lf 7231979450987862016036) (lf 3162407) (lf 3162407))) (node (node (lf 50029725442067) (lf 1116978477951549468) (lf 50029725442067) (lf 50029725442067)) (node (lf 12684992669) (lf 8265105225299742343240) (lf 12684992669) (lf 12684992669)) (node (lf 15369789603) (lf 1130534361910591562) (lf 15369789603) (lf 15369789603)) (lf 3514795)) (node (node (lf 15100813457) (lf 98964502691892) (lf 15100813457) (lf 15100813457)) (node (lf 117111747322053) (lf 981902374967394390) (lf 117111747322053) (lf 117111747322053)) (node (lf 1957999) (lf 7231979435594699227144) (lf 1957999) (lf 1957999)) (lf 900818890580885556))) (node (node (node (lf 17716813828) (lf 117656804900950) (lf 17716813828) (lf 17716813828)) (node (lf 94569476931722) (lf 119858981978166) (lf 94569476931722) (lf 94569476931722)) (node (lf 14698586323) (lf 1130525561656688652) (lf 14698586323) (lf 14698586323)) (node (lf 141303889002688) (lf 999900282413105174) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 10182981046450943836164) (lf 7379562406379015110684) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 9002857885867424645268) (lf 868410) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 9224371956933029675210) (lf 1103509463195516966) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3522875) (lf 882796791127900198) (lf 3522875) (lf 3522875))) (node (node (lf 15944730714125) (lf 7822284272944942678060) (lf 15944730714125) (lf 15944730714125)) (node (lf 105565935550622) (lf 9150539935839179931724) (lf 105565935550622) (lf 105565935550622)) (node (lf 9003056068993060733092) (lf 7231790284410349322248) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3506547)) (node (node (lf 55528894275619) (lf 7896125296833490157620) (lf 55528894275619) (lf 55528894275619)) (node (lf 56630687883331) (lf 123159932829786) (lf 56630687883331) (lf 56630687883331)) (node (lf 2023669) (lf 5682263784414951669772) (lf 2023669) (lf 2023669)) (lf 954863185621057590))) (node (node (node (lf 112711552868493) (lf 15436177510) (lf 112711552868493) (lf 112711552868493)) (node (lf 103915728511117) (lf 12214845494) (lf 103915728511117) (lf 103915728511117)) (node (lf 14295916741) (lf 1130525562327777302) (lf 14295916741) (lf 14295916741)) (node (lf 3326217) (lf 792718201510559770) (lf 3326217) (lf 3326217))) (node (node (lf 117110136283269) (lf 918820093004709916) (lf 117110136283269) (lf 117110136283269)) (node (lf 9076653869361651925142) (lf 9150503900445091135552) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 1130507971886301232) (lf 53332690034775) (lf 53332690034775)) (node (lf 3162443) (lf 1044936280431722544) (lf 3162443) (lf 3162443))) (node (node (lf 121506840682637) (lf 119858310889516) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115288670369) (lf 126457528238156) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071984270166999206) (lf 8559982879317617229832) (lf 1071984270166999206) (lf 1071984270166999206)) (lf 3506559)) (node (node (lf 15369281669) (lf 9150593965840568942644) (lf 15369281669) (lf 15369281669)) (node (lf 15638012041) (lf 15033253984) (lf 15638012041) (lf 15638012041)) (node (lf 2040053) (lf 8781343810401557757964) (lf 2040053) (lf 2040053)) (lf 126453166161978))))))
set_option maxRecDepth 524288 in
private def p27915 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17842f8821d045215740a98b2f03c23022606c6130a06195a4d3d02904a3269c647826304a12cbe15982cc84a32c841288ce8964301c412e4a79832e0d824e8c9a7191e40a464649a7a0ba094482b86d70ef21d8c3628263134e29e41a489d120c201c412e8ce694f309441a18c0d1fb641824e8c5e10be229e4187831706122cc459789d10c1218bc166858703ba15745904a798bc217c453d8a3920a60c941668a7903ba0784304862f14d2161c2ae49a784a20d0c2fa85e9134d415e2fa85e920ae0d0c12883330572269e15990611fb630341a49063134e087c82983051471269e7ed80710c86178431e85f50bd218fc17f8a39134e0e1c16c818d017e055a831c5f50bd2418c8298f7305fe269a831c6430bc217d44e88a3906120b5a830c2631fc2322282fc03700c52c86187830913a20784590505d86a6307282dc18d1a85416636686ed0ede18c2606c5e10bea17c42f48a7b05fe0c1410f822d0aba16ec606505784a20cc27edc1951fb54156038863d20a931b6038863d006200cc62d8c6d20ab02fc0b88154a0a70c3c18c89a682a7190c320863d00e2065c8218153202a40d41ae905300ee062c7fc8cfaa0a7410c32185e10bea414c1b982d91419414e0cb86430c7e315c6a19035071940560cb8fdb0bea17a41509017206a0d8480a8300a0a30ae41a9832e9fb302947ec47778ef21ddc7dd468b8d161dcc33b504f991216c46494f5b9eb63092826c4410b9540fe7f0903f208a412e1469049851e3312823c5650b8d411615090170c8618fc7e8838d03220d8480ac2190b8d3f8e6788ced202a3f8a7e8c35b04323f42177c19b05de0d8245ac0a31169410e05f8feea07f40fc81a9041813e172a81fc2a1202d3e3e1598f8ea07b00c402f503b8d5e40e63b08678a06702c405b9032a02f198c14990169f1f0b347c7832ea06f1de436b503586ba0c3c1b050339fde321a818c09f06c140a61919028a05f0b34816cfb70c5d40ae019805e9f733ee43175029862a0d6a813c5f50bd206441ba830106c1409666c85711a5d408e3b98682a043012c044411f823e22d280fc1bd071922d603780450111226e44d88b503c224a208fc6430c82049408f8184a03b1d8437c501b872a12541f35019804e098280bc6631fbe401e14e8cc89fb701c47ed4fdf8cc60a6480390011fc23f7c3315015816202dc7f78c88a027017c0008106a0231d8434a500f9eda041a806c29919cd3f66037817b1fb1402e3b88690a00f01bc804866305323f7a7f1c495021d3f7e1498ce28d471d4c35146638c863f7c331806f1fc6343480382832013075413050079a1a400c69150058aca0f9a355cffb0d55400e1b98ffd85da0d6a686cce10cc63f7c7fe8d0d04ee0a5467b4fe9854a0d727f1c6631fbe09e413e8cf7051a343235fcfe90d7d350e0b68ff69a7f1dc435f46638cc6025c69f46639fbe4004321866319ee0a2414a821d19c134fe7ef90011fc60d72631c7730d3d198e6318fdf20023fe465682630c7a09cc1308cc3004e00ac01d8fef1936057403c86810cc61a74801835d013e067c0cd841b1a86320469f80b7099a051a801cfdf1fc64006321828705163ffe03981d304c13ff61478ce09ff71dc437a4ff983220ddc1ae4fdf9fbe348a7fbc63d1fe301c40a94fdf9fc233dc7f88d0d06e60d6c1768fde9feb198c7f9c67500bd0dd60c8837506b93fc67f0828d19ed3fbe0cb8fd49fdb017c7f5c6911fd31dc433a4fe78d5a3f963b9868a9fc70dcc6914fe180e609727efc29519c13da603a8f689fb718f47ed4fdd80e23f6e06281569fb301240444fd79e9a18b27eac63d1fa701c40ab4f518c123d427e8c5cf0dab027c1ae46718ce21b527e7c2cf1f1f3e3c36b4fcd88ee3f2e38e86310cdf19bc3b64fc98c123eec339c6730eed3f1e19785db09a13f1608a83009f870e9421d4fc18c1616343164fbf8282058a7dec71d056619bc36582ce9f77182432b4f879f0e1b5a7dcc2cf1f6f1d94363c7750d8d3ed63b286309f5f18147d7466d8ece19b437383668ce719cc3b186309f67114423b4fb18c2e0f7424c4faf857a0b627d6c19f06b93eae3bb86730d8a0b3a7d4c5db059d3e9e30486309f4b06942924fa38ce61b8a7d0c52508a21cec7cfc71908ed3e76374866f0e7a14927cdc45309a13e6630a86569f2f0da417486e30d9f1de43674f95834a0da27c9c45909a11b2636483690cda1b9a7c8c7771f1f1de43624f8d85620b3a7c5c4ed0ca11d6e3ad85dc8e331da438c4f898e2a1ca63bc87289f0f1de43b14f858cda1b4c1744f838bba1cb43b4875a9f0312647bfc7150e431de43904f7d8ed21b227bdc4f7078e10d27bcc7670ed21cea2adc6010ab53dde30a834d05cd3dd622884749ee7181418c833505ad3dc619b86509edf1bec7b6c7530d2d3dae04c809d00593da621e841a9ecf11040504f65818611ba7b1c4f3086d3d860c985169ebf13cc21d4f5d8122026c0e14f5b988a133462445198c0a07f42b145158a32027c28a4f59840e07cc0164f5789f60cfc3284f5589f6194212cc1d504b13d4e27986509ea318bc7a7c6551e9b1d8c7a5c7790eed3d2630686309e8f183c3184f4588c2118c0164f439e8616dc0fe8a0c9e8707e40fe89489e830ae41a2832c9e7f3cac79385711db53cf60ea821a9e7713fc79cc459099d) (q (ReplayFast.packedGroup 6 0xb841ad82e502b232c40d486af0ec219e46424cb183462654170835b05ca323c05b8103034218f42908515091e042434887710cea3216033869f87e2349234ac63d0d421a7c3b087730d2a1ab408481a918cf123c290851494c30d8c36182e106b6068c4ca86430c8233441a2834d199a2984590c133030929864ca8c8711ba056c0998c668d87265453086c1190e419c34887710cea1b0c67a8cae8d87024c04b805f005e00c462990210112332413c904a8d83265414786c119161b0c642825f052a3222361c995013e071c809829d0e66326c3618cd28d830a3c59090670d221dc433a86c1207a315a360d0670d2e1d4c36086910ee219d404f829500be0a7400180351962334e1098cc38aca173a658ccf704be330a530ca610c8619040d18995030e2c8659090670d221dc433a86970ea61b0404f805f051e0a5414e8003006a32d410990790aca173c67b4b21932a0a3c14a8c8b20f23222530c6430c82068c4ca818702b2027c04b863d190e02dc83386910d2a1dc43b086750d4205140a38a6119b2105c2178cd719a60fc482f4a61899a33740cf834719a1265604b863d0bea17a47ed8197033206345309083196226541828cd119ba327c7fa901b198a2c841308263004e05540ac905506ca4224664908720f21d4c629868700f141567fa81a720ae1ac483a875318ce1a1c82a807918a526568398197132a33a4839809f053e172c67b508f852e0a3467f4995832e027c14b8299132942362918495157132c65308199032e32c466e8d2920e6421614b8cf0996329840c68197012e18f46588cd1193e3fd480d8cc516420984131802702aa056484287730d0601e4629908ba0f20a4466450858d5a0d2c0d3501b94c2065c14b8cd09feb00c40198c5320aa319a67ac03500bd32c6658803519ea3fd437a5005853e33da658c197200a087c80d8cb0a00b41cc0cb8ce7200a406e14b8cbaa00b0b8404d81d10436088c04f85f10bd2172c2bd4cb1a0e6339c10f8cb099eb420c0cb82e120364014839809f012e18f414b8ce719de33b4116841b092a33d41c79084a00b027c04d80970c7a349c20d8d2500560e3c24a9005043542161f983e0a03741cc09e8153032e406c2d8829f19d1406e8399083032e027c84285cf20e6159480d8d25052e33b2842cd2d052e33da841ca61032e3f6c6398c7b20e60a5c63a50818a4611322bcc09f0af2173a530c1971fb6420c14d8a60a02719f434c9012995b172c6564a61a1023f6c0cb85f50bd2082c182818d0332025c31e8c6d194a34a402f86750cf219ec3b887610ea61a443579087020e043453080b10a064212844c63d14c20d2450e50878d621a5c04b863d020e043405884ff210b05540ac81a8a10342040cb8fdb21070a6c63d5081832e025c31e82e518da017c33b87730d060a3c14a8cff19d22c8483c826104c6316c013807902b2055283fccff05ca31e283ed0110d4132d665a8fff19c5097e0e9825e8de31d84378507b8dc21bf283cc06f04ee097283bc03302b6018434580dca0eb02d40598c871fb631ca839c073201109ce800836a84bf01cc139825ea0e340ec0d3506f94e20d4c60b506d8be217a42c0506b80f20184834d0390d09419e05b8106a0cb13fc5fc5063832e0d72830c34906cd41767ed85f50bd204ec82182fe8db31dd436c5057834e041c829d0110d5d4116388903f8dc21a22810c06f014e09f481050018ece1b9a337c66f0e3934ae7bc852495c30dcc1ad4a8f8c1218ba53dc77b0e571dd439547678ed21d9a51ccc8f1fb631ea4accff920011c5e393873f0efd17863ba871684a30acc167415382a617841289045207e256467f828d19d240241478cd0932b172c696496584c233a24accfdb208a190c31e863f12ca256453d8a8f071206340ab8d43004e09841434959a08a190c2fa85e9060a0bfc804821f061e0a0c4ac4965a08a190c2fa85e906c625644b2830505fe4024695496586c628e48298ae092b325644ca834912c940fe12885e102a6415c81f8c86a0af323c82286430c7e402482e905712b226541a48965061e0e1282bc64320ad4176647864314f6415e141821f19192a3e51c8a8e94f729ec4ac503f8bc20944321863f041640fc1918384a08b190c039806f050e1eca81fc251191e40fc5708a8f069a288c18a8c8ca07f094464785f50bd228e47e8c31505f909462f0825119163f441478c869fa340fc800806f0c8640248228d2b843e0a0a2f0c1530bc234ac0cb905d06b934ae0a985e11a560d6c7d1c373191934ae0a9905d02a617842fa85e906ba066c6959029060134ae1ae80971fa240243318b31853232222f0cadf0bc2323c7d183491839178656f85f50bd23f6c82b8225060a178451c82a514f726541a9894e947328e41a28353166128e653d8349147117862f885e120ae08c411e855d1fb617d42f48225060a32ec6958fa320c2153c534506195be0a8415c86d7065d3e8e82e8b2c8daf0d9c7d186d6a0bb0a944c850579fb62b7c2fa85e905fe415c152899520ba253a82bc5f50bd20bfc56f905714722cc482ec3531a21415e2fa85e905fe2b7c6888349068a29ea829c34d144527467db82cc82a7054c56f49a783360c02128c197202a40d467d41538bea17a482b86d70ef21b1412889a713a23f6c53c83010432054c2e3901682a7) (ReplayFast.packedGroup 6 0x334a4b2caa900f218f400c82ef0a3632c48398c7f0b9632ac5728964994f18f4633c07508352aa663f82ef0b9632ac5728aa90532319a554c2ef003218f403c851f091e146c29083f11551319e31e90250ae201d420d8cc500560982554caa907c92b961f882ef0c7a006403c851b0a42147c247839507c22aa637a87710e121132177cc7f003211041778d25202e01e463f8d0b05df31fc00c844119560a641774aa18b622b7a177c019088231fc1778aa120e63f7c6744aa1803211041778c7f0af232aa37ccae515b515e6149900685df31fc17790730af233a2177cc7f00321104655843d0be217a42c282ef15422aa437c9079194d2aa63208077084210dc3414aa1a04a2b6a341caa31552170455042ef98fe006403c814105de1a0c37c907919d20d741b98ce68df331fc00c844119560a7462942ef98fe00642208cab087a0bba341c031072a108403d86850d061d843b986f90e16319a67bc05b014131fe14b8c7e99d70fdc2234cb180ea18f420d8399003e105c05080a71ebd319e31e83f107c2319c2234c7f853e00648268cf700e6402463f4c8185220a6c6644ae595ca170456f4c7d883a112200cccb1190234a400c8cb1202e01e463e835c996300646588ceb053232aa685cd2506ba0dcc68b4ceb852e32c265dc399014e10ea658c01900f217a42f98c81195632c48398ced19d20d841ae8fdf05c20bdc1b18ff918ea12a465080b7092a415c0a08abd0b8a2b0a658c019190232ac03c81cb05260a741ae8cc906e63332655c6631a59329e14e8cc499030064652801918ff0d0c0e54ab9806201f24b2c29919dd0bbe14e8cd88033338400c85ca82870e541f883e28033006404c8d3305de34a44b28cf100f20d841f880191a760e5455c814298fb0dcc68d4ab985c21bec3a98697052a337417b90671661259603c835d20120dd68028cdc85df006404c8d0b2109050e82383e28033172c00c814305de133432085e90c7e17cc21f8d2f1a4e32ec2548b31190212542808ab9051a14b47fc8d0485df13342e58079013210fc6938cef06ba402412e8cd9051e0a946824143852e133431e8cad18fa01d421f801f083500660a0814305de006463f80791fea34a41b0835d05c20d8c82b8cab06ea346a00ccce1003213341778143028201e45988d2706c20d74170836320ae329c1ba8d188033133431e832b1962007400c801f013a09844b242ef99d63fd469482ef1a3540168029013852a33c2802c07304ba0a3c1528d069feb0cac67880731a17402414d8cdc99d7016465884cd1976338621f85ca9977349c1778d1899630cac63ec4cd00f2190431e8c7d195b33bc0399009177d31f603a843f082e106c015839908760a440508261014e338a5dfc29b19b1265600280608af3400c673413fa0e6339a03cc13f0af2265403c4b3198fe133463e4995844a345a348c7610ccd19e65188cb0827f265403c9073208204fc5988c9a827f18f46858bbf1592342c5df8ce1195a04fc65d819f0d2219e463d4cbb9a163384820899500f241cc0d08663053233ac05b8c74827f342c6709041027e32ec0cf8cea9a17064465d4bbf99c232b4820899500f241cc7fa8d0b0c7a17a42f984a903422efc3314ff599c232b4820807920e6050c6758d0b833e32c2675c07920e6265404f80970c7a0684331829918ea33c424a84cd021233bc34b841b0ea60e3c1cc86fb07c20fb46754ce1995a410403c9073033632c2669c29919d12efe14c8c7519e212545dc85c5177d32ee656904100f241cc658cce9053234b2656d04100f232968398a30990b00d40304c818be613f42f484a90c7a2b3456184cd092a31f258cc153209e326a530c345034d28c614b900492cb106c6774759a0721c322bcc079132a027c3ac8c8b12ca33fc0cd819f1fbe31e468385cf0af202dc2b28d0b1a060fcc24a81091ede0f924b2c07920e61d6414b8ce28eb301e4839809f0b963f7c84786c1852233a203cc09f0b9601e40cd81cb8d820a740e546c199c20a6c696407980f231cc820829d19011a460c9819f194901e603c86c10d22329409b8d108d871dd43ac85dc8d231a4403c8103013e409c14e8cac8d830a6c34846958c7a42241a2834d15991a4604f86910d291a7e31e8a3116320d4c544469180f2327c081902703970a7c668407980f2072c348869f05c22b84666469f8d221b0c03c81cb20662654643809f20ae05746299079198a0a6434ac5cb19c11a4603c809f0b96405a0e5c63f0d820b841ad86430346072c814838c83971b04170819f132a2b846468d1b016e072c65c8cf50cea1dc43488109092a345a0e5c25f052a339a03cc6c3132a072c03c828f0d2a323c67f80b720ce415c348815902ba1dc434f8c5b0cea0184810803519751a5614d80798346040c4ca80790341072e0d18103132a06840e5807999a201e4629908b0d2a334203cc995190e1b0c04b815d034e19e4358832b0ea63314343825d04c600c403c4695852e331233cc0b70d2a05120e5c1a3132a190c320863f05ca072c0c38679071241e414a8ce883970b940e581030d3e2592361c10306c61b0c170835b14c20b9433c869f039625964b28031006a316c65d9021051e41fa4b2c995191e02dc04f80970c7a018433a87710cc200341c7841b1a4e0e5469241cb812e07140e589648cf3))) (q (q (ReplayFast.packedGroup 6 0x71612e81c51599072e0e5834914991a4600c8c2f06562a82347d06f15b517ce266857884bf09944ab425d838a320208fc0a3023d072e31e8a23143a101450b41c58396094c83c80190c8217d42f485f3086e172c22081c5192e32446478c93184a321c628812b08420c1463884a905ca125452241c584a6172c220864120f210dc12780190c7a17a42f981c51876349c37e8d291a4a04ac21084cd18f612a424a8b62838b094c33c812b177e41342f485f5060a41e40398261038a0974131825f0d1e02dc34884cd054a018a348cd33197e317c1ca803b084201f400686910d091a3e32084370c7a2cc4627842115362db41a98a468cf3006414d8c2c882f30ec11d8d1084a7094c14b829519a1094e5da8ce882af133468d413fa0da171a03cc7530d1d006609f8019082e01e46708fde80f304fc00c841700f20d8417b82e106ba0d8c83980750c7a3fe41298ff702ae2aa40ac80b1087e28c414c866284a701e409f8679082d006609f841700f20d8417b82ed06ba41cc321863f0d2a3fdc82181590d2e0e346a190150032054c6358ce318ae340c019825307e241aa34bc69500f204fc1b0805d1ff2417234ac13f0032054c51c8c89051a095c6458ff90b96320c63886410bd218fc2f98441192e12a4296908d192119e61b082ed0032323220dd06314f20dcc1804417827e01e431e85f50bd20d741b0836305c2105c0388fdb1fee055c813830102b2009c058837304c21bd45184417827e01e41ae8019190e0a3c7d18c8a827f105c09f841b05de334220dc13f082e1c02177d07305dd105e20b8ca50396105e2e5813f00f218f404c841702ae009c13082efa11e0bba20bc0190522322a09fc679082e32ac14c813f082f19e403c86410c7a1a5434b9073155228e403a8417083632ec67b4aa98c86190431e8ab69473006458c4a3198ea415c65046978cf2072a34ac6790d2e1a5237bc2e5020d1a5e04c863d00f2055c013826114611a5600c829f193519e600c80790c86190431e8679191e01c47fb8157003602fc55480191472323c636843f0882349c6948d25072a1bda33cc5cb0cf2026414b86948cf310fc04c8697052e19e234bcac720e6110404e809900f218f45dc8fdb02ae009c0588bdd0aca050c37d82970ea633c463a869718b52f762fa85e90436089417f4bb9958e41cc00c829719112b1e04c80790c7a2b1c0ab802704c20a5c5dac29b19892b1e00c829b190d2ade0388ff702ae006c05f8aa98142029c056818a8def0fc424a86c180c20f8434fcffb0ce904fe00c80790c7a323c6748071027d1a5600c80790c7a324409f8cec8cf3006403c863d192633bc09fd01902ad018e34a869e803304fc33c901700c60064692907300c6316200cc67900c600642f885e90d8234da33cc06300f219e41b086f705da345a37bc13f1a060a3c66b467980c6006431e86f720e6172c21f8ac680c704fc00c85f10bd2018c33c8fdf1a1a1b062c285788cf3018c36090730cf11b060e580638b9604fc03190730d823f7c33c46c1887e1104031907307e204fc00c80790c7a17a42f986c106c20b8417b84a915520a345da8bb904ae2ada5dacd07092a31e2554ccf119de31d41ca8fe3092a1a6c83d83e08d8304fc847806320e61b022bcc63d17de2fa42e08be680c704fc03181cb0af23432031c441027e018c66e828f1a0d018e09f8063049e1bd682582951991018e21f809907e204fc5da8261038a074c5ee828f19b232bc01a80630cea1dc437a8aa897bb04fc6828cb5072a00d403186750ee21bd433083e1001a125405a8c79024631aa5dad04919c51bde09f86f7159b3344380c28f19fd1bde09f8c808d8304fc177c6c119c504fe37b82ef20060d0c09f9073201a1c021dac3b5080104fe17786f7200604fc68b4ac5a0a606aa09fc6f7158a198c14c82ef200604fa562c6f705de400c2208d1b0be61bdc177807906c20bdc2f4844109523fe431f86410a5a41cc00c863d176a2b1412b8beb17ba140c5dc4ac58c7a2b345628503156d316e24a8108976b17cc2f484a90c7e1904296863d194231d429184951769316600c863d19da0cac5644ac79a4a33b45638d2e8def1bdc62c82971a213166177907319ce1bde11282ef8dee0bbc03c8ff90032190431e863f196214b462c8c9f19ba148c5ef4c5986860a74380c5cb19551bde37b82ef0cc601e41ae8373053a333237bc2ef00f20d741b98d1705de01e41ae8373199a0bbc21f807906ba0dcc14a90471a320e540a1807906ba0dcc00c86f70ee61c04203842119ce41e462c4ac7865616b456349658ee61c02177c2ef12c9314e03980a095cb01d420b42ef85de11040e542ef85de3494177829b19ad0bbe17789658b96072a177c2ef19a2072c00c843f1a4e0e544b28aa9a08e050a4b2c6f70ee61c042038421052a1bf662d907919d10bbe0e582ef0dfa0a6c66e8495025231ca37ec43f01320fc414b829b195a33141ca907904ba0f8462982630dfa108481f8ab885df10fc00c86410c7a18fc2968297053632b466e8cc5193e41e4291843718a610845b4401998fe0bbc4b280190b9632ac839829919d9006600c807905de2b945549017196318f428f85f50bd20d741b08373094a0c02572c2ef0b952aa64b28c7f1a4926564ca83e092cb25941778c7f155241cc2e58cab1fbe) (ReplayFast.packedGroup 6 0x654062811a99db0af419e82d899d3065c1ac4ce7814e0232671cf7d0dcd337627d808703150c8619082d899b33d2c3294cd783461492662c4511989334e2818c0d19a31494664c71d0efd331660684770e321df265fc2a5071932ee07782d8997307d416b4cb581ee0c6c16c4cb18cb61942657c46509c132b605f814e99570e9423a4ca5810e0a2a1ecc59f0ab90f3e1e7801707b13286026842f193f0e641e84c9b8bf2158264bc5010a49324e22885e108e9324622f848c991f080c16e4c8b86360b7a644c115190f189c2544c838c4e0bfa640c5030a4931fe19a81fd05bd31ee158834d05d131e619a865098eb0af416d4c73866a0b62638c3c70ac131b636d8f7d04a131ae313811505fd317e27e84e098b306f41c34c578a7e00b262ac45318a33e7c3964c4f878210ea626c7390e7617843b384770ba618c2622cc45059d312629f853d005931162ea863098833f0c23a4c3b8c02194261bc60d0c6230ce8008368985f03f416e4c2d85660cca614c1d304b50e16152838482cb06940b24c258ece18c2611c45309a9308603780a501412fae27684e48d2f15d4380869697bb01340454bbf95ca319c1cc8f5e97730e541f98b62976b13d40c54b6d806e0fb45b1c3e30d3e0182598c04501152c66288846509bd2b860ca80c5029d2b36064814e958f1194274850b09bd2ade0a78ff10196137a554c17d0ca12a8613f8650953713e43284a4d830a13ec0464a47867a0b5a35dc4f308691a660f186bb0d3129161ce83d086fb0e041be865094730dbc1564a318bd618ea515c2bd05ad288e02c819b0141287601883f70852285e030906900f5255e13182ac831f01640c74919833e3d9a47ec39107c11de60d4807b20461ab23bac39d07a91dce018815d06e91dc622085cc8ed31a34342476180ce1d64223475fa07606a23aec2b306591d6e214807a8eaf0b3436386e506cd1d567b686688ea70a04328475182b204023a7c10920fa051a3a6c0df00f219a23a3d03900c11d162ac824a8e7f15641ea473d8e22177239ad03900cd0e761ce839b0bf90c0e02f8feb20cd0bee17d85ef06051cce05a90768e5f1da43ad47278ed21d12392c7690e491b4e3b486d28d4b1dd435246678ec2199a37fc7610e991ade3b086b68d1b1d8434646618ee21982376c7710dfd1bae37686ea8dbf1bb436f46cd8dda1b3238ec73f0e791c4e39f872e8e231cfc39347078e7e1c72354c73f0d511c063aa87468cd71de433546e18dc21d4237cc6e10e691bd637087108de71b8437946ef8e661d3a35dc7330d7511763a9845c8d631d4c35846658ee6199235ac7730ddd1a763b986b48bbb1d7c2ee46978eba1772335c7570bb91176389845c801b19ac00646698cd20032333c66700191996332800c8cc31984006441380ea104a046c06f01191576300855c85b7181416d42dd8c0a0b7220ac0750829106603a84188437016c10d426180e6098212dc07304b50966039825889c318f427044e38c7a138a272c63d09c9137e31e84de8237016408d408b80de022a044c06f0111158e30085628abf18042af45618c021582246c60309190b6630282d885bf181416f42d78c0a0b5a31dc5ff0c7505460388150829f01c40a7415580e20552273c63d09cd047e201811e8d23016c79e45f3803231222bcc0191889106e00c8c40882f00646194405803230b21c5c01918410e0e00c8c2486ff14f41d14375a0e2017a0c1c0b502b605120c0c1830c9e0602177c33b0505055e28d851d08ca13920a9c38b0c920e0a08fc0630bea17a408f8fdb0835047e031811f15c23234031811f15c20d840e5809f0be217a40a9823f0b96105a0a9c06306c2067c5708156823f018c2fa85e905de0c040cd835d023e0a947f0411f86fe018c2f482ef1ff2190c32085f1023e061c1ba8153080a41342c286630af22b7c0a08936880b054c2f885e9047e04fc2be86630be6404c66e411f8bd217d4180811f00c6066c7f4437580c617a47fc86430c8218f42f8818706ea41342c28663163216c46628ca118aa33b40ae85711232101421b88fc86eb19040318ff90bd217d4177830103360d7431f83751906325c6448c51086e14b42918421153a0954152896c8cf31b84383437580c60dfc2f485f505de0c040cd85f106ea08fc09f84178afa15e4331437586ba13341ba437f83960bbe814806284bf1a04129c7710d39018e1298d1100c60bbc0318c8084a7018c129822b19022b32129c01918760a4461941c58166041a031c01900c608941138c3680c707147ed80190bea17a41828253082e06346a1813d02a63f6c03181350395018e1bf823b00c5072e00c8c3680c7018c00c8641185a311461182e5080a10dc0e542538032105c0e280710c86190431e867904a641e4130802702aa04c40c541cb839628aa0e2c019038a097c612822b1919097e0e280190d2e071483986430dea1c04195825f045e08ac11082831a321a4482685e90be215ec37c8d228d230cac31e8cfb1a3613344ab82651971097e380832b0dea071483980190d22285c12f821f186d097e00c8c330c8618f4614828304bd285e00c904d1eb51a4600c8c450d223132380c1c520e60064617822b19cd1bd60e282270de9063e0c780a08dfb00ac1eb46f58032089461b4697987608ac68846958222033212ec1310309)) (q (ReplayFast.packedGroup 6 0x83c04e809b065241f41af84c5107a3dfc406834d096e1474784482f834604ea107c325097e196c107863b0c3a421479b882f106a3c5a7bfc4c50fb920d602d90871da520be2628834841f166c2d18837041e12dc067882e904b11447d8420f8b46083c00f800f104a357c1ea8595096e20be426887d10b611447d88f7f1f652096107805900ae20bc41384b7027620ac0d18fa0861b209c06c878a841f166c41280331f16015c02c813b036e12dc262908b1e2e397c1f880b3104e0184415878b106a19d41ef80d90cc21efc107830d0fb9422e04e809b0a393e2e25b809d0136016c28e8ed2904b168c32d85ff013a026c02c8057003e003c8458827096e04ec0db878b01b21efc19a83210bea167c1ea8db91b66145c7c58824a117015c00f800f211642364ca8db2a117015c1f58db49abf357c1f883f71c81357e02b8d6107d6357a844c3f107ee3c3a843c56d1e3d0c4e31083131ebd3cde02b90871e6e0fe46e8508787e20fbc6ec430d8c420c3482a475785621d5a5b6c39116d9421604e809b0c3e1472841c34d1db5336666c8736a0ff20541a68884a0fb026c02d805905f618847af835ca0f30d347cc907786ce41d6375878099bb0cfc66e506f8d8e0b3a345c0df0d16017a836c33d1ea941ae2778650a0d3126c7bf8474a0bb080c82bcc9b05ad415602d8059057a0c02829c34b05cd412629d8580932b167c1ea473d8c2e1cf47d8475b8cf61bec1f8899484bf057c266875b04be41223a3c4470e8e1c32827c3990825412e05683770a56070a824c0b502be051a26cc4d91fa5411e276840f163140fe05b815b0e9d30ce619863282e705cc65650338e321b9a814c5b51495409e5c185bd132140962da8b7e96bb16d45ae501b8b6a240236ec6dd0e26134280cc60b0c59405631385fc9ee319747b85013822a189c80447a18ba617543d0500d89ea14b2676c30b19d9402623284a88cc7171c3315007864a3d7a2cbc53b0b2d327e2ae855b00a6327a802c2c101d60b721e2c501099d0a1e19f8087050d0ede1db83c500593fde1a683689fd33c4c6de83ed1e353e1630e8f5f8cb618ea743ce870f2d3cf6037807304060a22743c06f00e60a940fa82849cfb07d416f4e7380de01c40db81809c4b1c8424d45978b2e156a710c33505ad38261378e089c3b01d403784369c1b026404b807500e217b428e84e69c071d540e24dff83820e326fec5dd0e0e11d26efc4fb086d1eb62de87ac958f388c70e815d1bd51ece3b286c704a11ec63d987b09113416416747b38b6a1eca43bc1f905091fae19c806f00e21faa435c3531ea121063b286c7165d1fae27a81bd030d1eee2c3855c8f5b16dc42047ab88a611da3d2c6cb0e0e3eca3d0c4770f130b3c3c3c6cd0e3d09a603780730511048604b81210042046c25b888c824f0cec3c4412180e6200c7ad82690f4a026403a80710b961e1c3d081210b4e16a473e412180e2049c71081211d0d049e038806f1bfe058473981271d0d1e863f5835311111e1e04b80210236200c7ad82690f4a01d403881410f0e21ac1a987e28f0f119425284e684d31e1c13487a1054a1e5a3d0c64f00de01cc1438797910e16dc3db4793854a0a1a3c1c8770b66221a134c787100609a43c187da8f1307d414447838c9e01bc03990050f5a0a1c14482a103ba0d9c37286c7165e07d43dd42698f0e193c7ad8803020601bc03982b90c1e1e4c3c482e90da21b4c36c86e71e820d9c1508269050e1e0a3c9c09706b23d6c40180210236023c03a806f0f261e5c56381c30f42048470680711d011e8603780710f4237f23cbcddf0f2d1e4e30782b90206401a3c3ce03025a04a40918f5b10061e4c80687868f27200c04b802102361eac701812d0252048c2578f5b020640343c947ab825a048c7ad88030206389479e878710260d4c3d54f3d9006048c0968e0302524032712c2af05720acc63987ba9c07008404b811b1fee200c08187e305723fa4409c60f20111e8679e8e2502be380a3cbc8031eb61e5c3f1860f0572040c04b806f06b2204c1a28f5f05d23cf419786d90da11e4e30782b90f261e24229834505d21b4436c86c31e8216ac3d04e719f0a1df26fecdfd1ce140360a0806f00e239bc6fd81611c39402617486310ce21dba803c141065e3e1436d4c798c0a31e2802c5b70fd5377e08e81211eb61f8c3cb8ddf1025400e28084d09fef01d40388ff588ca13927f4c35310d53f8e01880611f4741a455c4f9f836e0e1a7cbc06f00e213d40dc81869ebf183c15c83451f2d3d6e0378071024604a40c0472f8e5e1df265fc337197d387e327838c9bfb387c0b08dfc9e7b056c0ae8dec9bbf01bc79e8ddf1c1b38340ae8ea29e7b01c47408ddf868a202e1a6880a9a873fac08345d7809a02322e8c5d10bae1262138c6c704e20b4a0ebc1d703b217f269dc72b0e72149269bc52b0a3934ce0e386609a5f03cc16f4d2d814e09dc0464d29832e053a693c6110ca934960568d238326028268dcea51df63c1c0c8837706b120fe2c78b54906716342c48b508eef1ddc3b14825906620941d5883e90670eb41d388329a3330cc7a34a7b94f6134268bc67900193446018842100f5343626684069a1719643284d07816e0512682c7590891340e05980b71bbd33fe0648fd299f7150467bc6250bf933c62b483e299df) (ReplayFast.packedGroup 6 0x35962ad8d638bee12326b0c0571b6a04dc6c5838b8716148c4364d5f80ae357c6e383f51ba5357e1f78d5b87d63732430c3eb1b59141e11e8d848017141c005805710c236d44cac3eb1b65218600581331abd215600d800f09720402283c3f70a0d1be63af805e8a1309bc03e450780160fc478781331c81073e28386f90d35002e00581330a12002c02b83f107de073c6b145098016142402b8d6107f2391402d8e2d051e08f471a45098266002a0f3c2551e8105ce33786328017015c00584891aba0fc471c400b8016079c1f4886100ae13f402d805907e20fbc5b18d5d1b2e35ac09784951b0e148c0b9852d0c6e12c414d885d132a217a0b9c057039601646b5849500b6365c2bc88551ab619440b984b71aee0a6c43880b7053a04247a8869b0df214226adc05700b6365c31b8871053a0a6c7a8887283cf002c71c812f1d4a148c02b8db503ce3a92430c3e90016007c007848507a213cc276842d1ae6356c1f88e391e2a3a0c266812f10c2148c7524d5b80ae007c007848507a213b46b9842d09e635746db8d77099a04bc43085231b0d35662fd85ef09512a8633784749473026c32e835e932b0a747a847778eee2a3a3a8c4f307a1105e0a78d7c823f015c08f84168be7183c8168f8c8af3007c00786030c020f52005c5f30016015c2bc81331b7115e6005838b0be6024402d80570a4e14a409981cb1b2e30d4328829505360a3c6d38db11b5609d451c411f813a016c02b801f194e047c2bc45f38716002c2f989950a562a8409984b92112079e00f800f07d20f542a3805b00360fc41fc8f191d9e0b1c75c8035038e33d433b867b0d3a1ac40f381a905921d42637d05904a12a8609983f11d4926561f881331e2d223e4478632871717cc43643418eca1b1c7c6400b8be621b400580571ac20fe47228d5f18de390c02d8e2d071617cc1f4801f001e14ac29385291c4e12e416383d5068238a2447c7650e7f178423e400b87e2002a1a0c6510a8e00d40e38cf50cee19ec34e86b103ce07940d481ab0592098c0ac83630681002e00580571aba073e02b805b1ab20a3c11e8d5a839b073c0e6866a8d1718b433587628be7148408645838a7615722bfc60520d9127e3d381a51039115636382d285d7160c2f5857e858f007c007873e82e7026c0b9410d87d217cc107805b00b2015c00f801b001e007408282eb1a2a36d47678e5d1e2e0fe48448f1908aa38e424484c707aa123c251849f0a8e155c2ac85fd1d7200d467a81c70cea19dc805869d021a079c17082c9058d1156175810500ae36d478b80591cba016c76783e9041e026c06780330166115433a867720163f9437b8f070d1604ec825815901be11c4084848f098d1a2e02d8ecf051e3bea22ac057205636d2175c10500b20bac4478e6885d70bac0828133013a026c22a851d1c85115617583e9041e11140828455098e11c409b83f70136024400d800f006602cc4478ead1e5a11fc24287691c321a2c0ac815b01163a3c21784df02a11a2e019868a8ed305843b4488f85d6422a3cfc79b0b661e7a431c66f1ee90bae247845507ee04141f48059003e003c09984af05d60f5443142eb85d6123c1fb805910c7357c4318e6685d7123c1fc805905d639ac4318e4485d7123c2f9805b00b20bac72a8e2d10c700cc0598fed02111d362198aa085d715642ab86010a8e016400d801d0e9a386c7348e510066128c24f81c719ea17f433b869d03ce0b244318e6505d60b1a431c059052208f472c474d8a8e123c3a6826310c619d433b900b0d3a0424000800701660794714474d8e9a19d4431ccf5205638a23a6c01d20160424059829504b638c222bc6090ca51156082805700b6367404d829b051e37046d7837306b90f9e043843a820b083c1f783f107d6222c31987650ec61db42f08f4b0d9e1c74082884d1eea11f423a8525019e174c2ed845708aa068c0ef83e700b6016402b8d67111e0a6c32b43e782121a6c83d83e706460c5440c87ed0422414a0efc05900ae04ea082c863132a111442184f708e2218c107888b07d60fc402c8057095e04cc09b885b03be0f1c191831d047a0c5440c87cf0fda04146b482b110260d946b24105841e0c543f6832310320f6c44583ef0c661dbc37587650d8e0fc402d8057020a360c172836883bf027404d80571b96123422f8516820b21d4191831d062a20643e787ed034a0ac408282cf059a00fc0ef874c9e6f21d42dd87b490c7083c44583ef0c661d942f083f100ae3cdc6dd8863013a026c257851c90c70fac22283e9041e131c426848f08ea421c2298862a10f0fbc1f880570266358c6b88f37210e04dc41a5087899202cc81f81091afe1a4c26d89651efe375a83ecd2b0c653e861a48fba9eff0e542034d738136006c7e94d4b820204ea6a4c36d06bd17ce04e809b00ae18f428d85f28f671ecc3194cd799ae352c0af8d7299af05840ad8d48932b0fc41f580571b6612242c3820f111618cc3b6871d00b2015c66b813a8ed301ec3b480de841f083c31c8f7f097e0fa402b801f001e3e846da899521113e861f48057003e003c1f883eb21193e2e8448db49eff083c2d1883696c7015c6da83ef1b75002e02b8d6307de3582001c00b00062d8a6b8c05900ae35c41f78d6c906b015c6c783ef1b15083e1078f37013a026c25b851c841f)))) (q (q (q (ReplayFast.packedGroup 6 0x1262732c0d91f653966383876d151d3956152828a9ca3036471a4e458b321572720c5b3181d38d63068fcc9c6340cc7d9434186823d1a716c3cb040a1582714c93b01b22eba713c18d0141386e2b685069c3307e42b04e0d86220bea6e7c3491f1d36be00587be9b5b07e42b14da983f215726d3c1f90515209e00588269b4706940b14d958b3a0baa6c6cd711659361606c81a51c4536060d28b329ae7355c49b4d718b662c8a6b4c18d0385359e153828a9aaf16cc4964d4f8b662fd26a6c5b3174134de50585c1142134ce7d484769a5328142d98a0c8e9718343a5469b80de1a6a284c03b0a1120fe2c4883e9a37064c69b44178332105a65dc33d197513c601c84f087cf13ec1f34ced8c3e383265ac3351969335e1a68f9898ff067c1af4c19863231fa5b1c63d02aa00a47f8809f18ce065c031411f80ae047c02d828f080913660cc84d896a70cec79e4b4f81de33b2598c1bd2019000e001821295430c044abc5f90b0121c62fd830090c33fac0304835887e173a419c04f02011e663bc8c090b722e0a3bcc5b50b662de23a5c45109391bfe30b860d0c26306237cc3f11a911ade06c8cc48d672d4c4198b4e89b3032c26c469b80ae028c7b3467381462cc22bcc45f09c114a62a1802c8a0f18247eb8652890b0e4c20f8406882f10f426d851a87b70cec82e41d183a2086a002c56d0a9e071c2c8874b0e921bfc34e8ffb0e1a0f8c00281e50b7a11221b6c04d011101f627d818a8017002c68d836d00f90e2e34286b703c90db66b8805900ae0db411e8d6886db015c02c805b051e359a163c4f70919097e2f285df095108360b6808a8357114c23a410d8ce6194a006c0390ef1002e00580b300fa097c1f4805b00ae007c00781371a3621844ab800d00ee00e408681ab082e12146b083d1058e35cc20e84fb19ae1e6403d8d831b1a360434083951a6506ae005825f00fa04dc68d895710c20034086807707d2015c11e81ab0972353c5b18d848357007c007843707a104361f7805b00ae20d46d18dd708422a82006c25f001601f468d886112ae0fbc438813700b6015c0068d831a9a368c08681ab047a36520d5c05700b604dc6c180b3003606ac084901105221abc6cc81a902b2056c6948d7483570fa437c805700b615e404e809b091e12546d082911b321474294836d0ca1003603e8d1b026e015c283825f001602cc03e886107de0e2c25884c307d2007c00784b907a206ac1ed85211aae1a6c35981c50352083400680d701aa0c743e04d57883a148437a844a8357148442e810920220a6c357828f035635563368632871701f468d813700ae0e2c283c835051e141a550c0390166355427849579542255a6a7c44510d92a86430841d085e353c5508d569aab1a14808810907b63552550c00b0072346c03e8137047a2a8441a4d579a3601f412f805707de08f46ab4d4f9a3601f409b80571a9e36166c2805700b60a3c6c14d4f90c210bc20e8d1b00b6015c5b18d4d051e353a6bec4db02a12d8e0058039154304343bc4957813a007c20a4871813640d4031486184be346c438805712ae0a3c43049579a3601f411e8d5e90e3016c02b83eb1b351f963008f708ea318cc2298aa088df11bc2fe4105862a1fba03ec00b00ae346c5b187e51b5635f4438841d00ae346c1f4800b00b235ac059825f07d636cc08284950fca36ac6d486931fca408c3a88b6300b6365c61a81cb0122369c1638d91038e19941ca8db7085a10bc1be8d5112ae01f26d3c05700b235ac059805b1b2e026c048847101be056425c81c306ee12bc17d8db105ca1f82438c0571a360fa400580591ad602cc12f83eb1b661f946d58da90d263f943a88b63186a072c00f800f07a20f4c23884850ab20df46c8803f01be056425c8f5c8fcb015c02d828f1b2d04163a88d1b00ae097c1f7805b00b236e42958105041e21c46d687e505f60d0c6d34dad841e21c402b80591ad6016c6cb82e51b4d36a63a88d1b00ae097c1f7800b00b235ac059805b1b2e1bdc62d8db90a56041410788711b4f1ddc4394d7d807e08d46c84d55807202cc27886852022199c10681069a370fc412f46f9803e003c2198d5484bf002c12f80331fe635f400580591cba02cc37c8da70686068c805810705c2346c02d828f1d9d369e02d8ecf05363c1a6bec1370df135261fb83f91e5d1be612f86f91d4a352475083f9047a3aba6b6c47107a1352637c805b051e3a6237cc10d04be352400580330df10436290810c9a93006c0ac809b0016097c1fc814f1a91358600f800f09da355624283d09a93056c02d8e791d063a4411e828f1cfd28e61a487768f3304343cc47518016033c0ef436d86da0d72086c523021913c60b0807a882f007c00784f10ea1097e02b8d611b6a002c1f4809d0136024400f801b001e12e409b8a39082e149c27484f309ea37440a883d10826022c6be8dc71b9e3554020825e9473002c02b8db51ac204dc6c580591ada1484059805b1b3a35240d486af2022071437b82e11471352602b805b1b3a002c048800f02b205846aa8089051e36bc13b82951b5128e651c8dc0882f002c02b8db51ac214846c58417187e106c328441780ae01646b680b300b6367404d841703521abc80881c50dee0b846a48dc0882f026c02b801b02b2056c20b477982c21de23b4c0390ed1) (ReplayFast.packedGroup 6 0x454e37f915298f7185463d518795ce0d14540518586920da289ec41108693dae277846d02963dac88e84e49ed713bc8af84e1082a052c7b550cfa27a433c5ca5183829213828bdc62522ba17f28b5d16b22f528561a48a14a30300cc030517f87de0fe46da40e781ce00b28bec2bf058200b28aec2c322f9129e02d915c8943129c25085fca2fb0b140164f4f8c123d3a086c60902193bf6769828f1df945ee548835314792ef62818bbc90e71454439851ca2f3401416e82bf005921ce0a481ad030921a6439886909fe217a8bbc62708d20b142fe4fc58c4e3f128bac0871bbd45ce08a82faa2e303bc16f4c899912131a50dc349069a286a8b7c349065945b65428353145945ae1a68349144d45a608c8c86a2cf1b4c3be4d0b89ea342a060c0c1018617f28b2c19106b9458e0c3812f0311458627d8438a2bf13bc26f47fd8ffa140c3fd484190822a3a8aec05901360d7417d515b88da13825e8c60b17a13da619f8087177f07e4144440d9ec62efc2068f68a2b318243068bd6a2af18243078a7ea2ab33bc0c251538c222f3a8a8c1dd0485453e10a83008e8f107c3a3514d8b1630528a5d1090c5945262298451177531e632e8c78a28f44e416b5145869a0d9a8a1c99703c2283a8a0c6130e2e194a53dc6130a0a116453d8652a27f025428f513d88a611645c749738b7225ca2a1c5011f91150631185fd0a53150429442178a86085a86cd0d9005944ee1dc848c8e2f1c5c24d5099981a42643be4e259c4a1d8a89cc1ed03f600b289bc625043244662a085809817189c88c498b931616dc60549918b7616cc4c849938b7616cc4c94fb58c1e3ed25f9c78708f526064c08bf2a26b184c22c850514f6195a041c08300f944ce09e818499a3334432b50e5864a439286fd0df0b6e16cc4c44cd999b21492898c5010a062eea897ccd71f2242ca896c3ab0355145e21e8516a25713fc2925129812a14727a7cf4f0c61449e0058836a24b10f4572512383fa157a890c04d0311447e194863aa00f167c8034b21826e2c8288ec43d0829446e3118580842f085c2c05119862a3f127e5c31118d5278e3078fcb035525064a089e2a007005401583d099ef180429d8cf69307114c801496d92da260a88bc1ff0ac544561578ff2a2270eec2b05111975216dc4bc510f836e054a886c4fb01060f2c21d510b8562183c17351098c12183c3058a74a20f14fc0f78560a20b0e1c1188388a20706440c25101812a145a87fc07100de062287ec53f03b543ee078848c9fcf037c7f381a8a1f316842ad50f7873210524cccc1d0b6e266287ac3c7204f409c2da85b712dd43ce5f485b712fd43c660d8b858b6e265a4b8c971170943be2db8950a1db068c0a950cd81e24332875c625043214ec2cc857ca16f189485b50e98a0a115a4b6c5b70b6a25b283bd059069a41da873c13d09a943962cd8f84a1c718ac49b90a9183543861cc8418a1bf30242dd89909f6f3edc169498396e216f44c14bb78a022eda86ec34d1819436e11382eaa1b318942a185fc978b14142808bc4a1af0ac44444bc18a0a2f02695cd2b0c61435629f81ef0ab92e06304860b1701434e31185fc949316d4524466d8cda18ba868c34d0ead42ee15090baa19f11445de4f3b9e7618b2866c1b70315432e1d58474a193014c1ea50c78b8218443294fb585621b0c7da4feb834a3faa862c5df0bc615ea3c4c78908f9430e28186529cf30ac430c866a98af14cc2e08e78973f158c2ae83cb18ad25de4bb90c30b762e7a861c5b712ef25d42d98976a18306941b54ea18e221c1c30984510a063a8285fc625060142f60ee855ca15714ec501c6252155227650185b31139280e501892aa16b07844e8c9d11e8d22762dd889c940716dc44c49818b6e26024a3d0b5128e16ec50150bb83460daa85cc3170c7542de10c8fd0a16b16cc2db8944a1670ac416649718b6a16dc4b849418b6e16d44a050b1887e0282857c0cf20652e164c985bd1709278e4a385bd13c542a606c90328e87012c04547418e821d0c366870721520b42856c2a1050542ae10c8580a0671e848194feb869a3faa853d0a717e616e45b850a98bb611ea853c5b50b662dba852c5eb0ab53ea67d4847aa14707e414149d1856227421cfc39f01963dac6334f3b8eca1cac79d4e55866e3952756cead0c6142867878f509f6f3edc319509f8b1e23d284ec5251ef33de43164bb78a062eda84dc6db21331824612509796ae16cc5a84e419c82306a84ac1a5068a3462849c00b10794246005883a901b002c406508f834a42361a68d18a06b027c81a508b827a30b2843c45320db021c6208632a0bb16cc6084d0b8bfe342a233c467005909ce1398630a0b318541a6865487430e846334c4189f61d942f08c408d1714cc305868aa0a70d245478f870eb9412e1288fb7151d07660ec81d30ab940d6130802b18cd03160ca80c502a140ce3188d338eca1b1c2f08d329fe727443194feb8d923e327ebc59f1b593f3631c8d869b4f0a946d34e9f9d3e148c77e4f8f8b822d5279ec5c1174d3c3e2e08a0a9d5b11543b24ce381b2338a750c47507d6126274cc45318463e2423a4e9186861dda671c1a51f1a338c1b54e5188a23942747c5df0ca138d62288e349cff3f2c23e401d803a0982658c5ff196139e61ee85729cd70d2455f4e678e4a)) (q (ReplayFast.packedGroup 6 0x205c885828f06cd205e4368503068a20221e2c86d0c0e18c43b286d900160f1428191a30fe50f1640b8627078a12443fd4817a3aa1f821e2c627078a0d243fd48158ede1bac407c36b05220da2335c5d11b5e1f544368503096a1f122e8c3bf0c0e027404d86310ec63d2c2e8848f0cd6189428e880f102a20848638816901f181c318876f0dd6016c407836705423bf4178828f1db5203e02d805906861f5e18a82fa8cd719ac40787f31f920d243eb480f8cd6203c30386310ba21d8c7a587650bc2002c02b8cd7107a12f44288f75074a1674200445b8166116c24d4211842215d2407c62b0ba2123c31447b98542090a335c3bf103117763b187210eca178402d8057097a203c7d984511eea034c24d849907220b943358da08ba30efc2e885dd0f721ff625a880c8f7317441df85dd0c0e18c43b18f4b0016475466b86ab896a20f22eec6070c621d8c7a588110fc2335c42f45d18c4a189c1e28857021a170442c43c58c4e217a1dfc837077e1ee443683c50c0e376c2e886ab0c621d942f08323013a026c28e805b00b2397c76982e51f921ff22e8cddb0c0e189418887cd06863f2442f8851110a20242288d6105661c5438385dd0e421db42e885670c591aae3f987df0d561f826edc4bd212621e6086829f1f9121a636c84909093026c02c805700360c440a781b701e204ea355c62b0c5215941b186070c6211443b287630eda1784390871d1d423ecc7ba84990a4a03641c881a70d560f8a3fecd6110bd1f3602d80591c191ea602b8dd10ae2376a2a5c0d91f1902e605c80b308ed1246159832e877f21243dc886d078a20dc42983bf10be002c41587fd05661324303805900ae18c44448765019e02cc7f787cd0db21a4c3ca8c63036e051c09d905106221f821dfc849092221b428183c5106e214c3dc86070bd617b40058f4910561d9436385e110120acc59782510d86077406788690f5213bc1df88511eea0e942a5856110f121a606c84bd10a121261918868877f12341df83c3109216e443c486990d20f144368f490eca178441b800b1056140c3dc8e6d897a358602c805710a23ecc06780d9027606dc3d44869906e0f143dc88690fc2189442b885f0622016c02c8e5d1ca615b48c5486990be0ac440983530ff91f3606c84bd10951efe22884988cd71d943b185e11eea00dc03086750cc20aec29b866a8f730f1443688370f8a027404d851d0faa140c3df805b1dca01647348fc91e2e0b9418887b88f7f21b441b87c50faa140c04e809b0a3a0f14315805b00b2015c3e68da11cae1efc774805b00b2395c02b8da10f8a36bc8e883fb06223b84314856516d91efe3e284930c56161c1f987bf0f8a1f5428184bd10d21f023e6c60700b6386c3e686250f7235842498e6d0b0e0bac81dc5bf021939b602c8e6d0b3a36ba70dc5711c3535867e482e51c4a3d22423c05905ca397a1e2c83710da0f143e987c5041e140c3ea463580b2015c06780d9027606dc3d344bb834e40ec03043c5906e12ec31a885d109e21b4303889323c23584433908508a2016402b877b0efe1784395871d08ea3ecc4c183c50a4a033c06c813d083e068c3d3884702760ce427d8b209ac321b425d8635112620dc8f0885d109e181c6b090858cae0a7c3294d6180b2015c3bd877f0db2178438e8fb30a4a033c06c81a302761e9c188833909de06143f788051abf04f4828486980ae21a43bd85e1238611d2434c60700b6016432b8653068616fc1758e0d0c5118d641b820f210a196c31a84c510a6177c2f6886d1056477c6b086f91abd214e43688690a06140442944bb906e21b4005883b041e12ec415c82b0a0620f28efd1df09c120ee00584bd10754786449850310b9477e08f809b0036194419c814ea3bb1f8428187f2a3b71b64196482d8a0220b28ecc0d908f9475e25a9090a3ab12d43ee4837801612d441b51d38c4a0c2482a51d180b63b3c24a8ed2a39f07747db51cd856619aa8e5cd970ae236d28c5c05b00b2397417d8571231547262758650a38f0ae41a282e6a38b358c2b051c3874a10020ebc1d704c1369e19b8da6a2c3021c8b05171867a45c289bc59d226d2cc632e8b308d37067c34d519589d246528adc4ef22b5417e1fb905ea3831d6c1f88f6d0212002400086c0a37f07e42c14cb9867632e28dec55b21aa0eda8ddc0d904a146e619d8650a36f01441e851b5983616d45c351b384c20a228d8c5011f3146be0378075087146b6038807509c946ae08b8300860b0bfc10f8304a353044418051a786921b228d2c3c70ab5468e18a84a6a343028c046519f8a7a0ef42ad4b1989de2c628cec5630aba14f41e8519b8bf217ac17f41db8a7e07bc10a81daa33304dc09a8248a2bf0d7417f51538c12454a5dac339037a2ed258cd15f09ca2c640cc80a0a32f14fc0f8855c83b307641304bc5831a3f4a5decbc5177a2f828c3d18716692f460c881808dff1bfc5e84cfb857a33ea8cac50b195d25762da895c9dd70ef4230848c9d67175432b4e099dd63824759518980ea46228c8c63d2321464e1a4832ea323457480a518f8bda16028adc14b22b540562329014a31b055c271518b86863d428c4c3990059106620c853d073215827f7c0b30211329e01580270c7a3f4c7f7809f194e018a364c6c9059944fe049913e89971b6436184cb065d) (ReplayFast.packedGroup 6 0x23c0378073109219245df82ac8fe3161c85545b18f06161c2d8853b1b521e5a2d8c78310ee1fc42d8887e8fe301bc03985870f2e369c6d481f9047617ac14486490c76025c1ac802304361fc440f880711060d1440b48778f0621dc3cb45b18132173c011821b1a8615b42d8495787fa158a43bc06f00e621da43dc5ef12ad202e03a80710bda33b427484e48b6302642e685b08fb30cac3fa880b0fb116c6011821b00ea367c03985b11b4a15a443d45b19b2616c46d24d6182ba06a23c9c06f00e61e5c19b8792870b0cdc1c247b78f6e221c12a88029a8737542b58d9c8b47168c4244cfb83ea45c25f5c4f7078e358c6384b698512007600e8c528f1f00a42358beb0f1e137a59cc2891657029c04542b78a7e07c463840d1856e03441674ac586920f148c24aa9845e04ea54dc6010bc6177c2ff85a504521612546cc4b07e234d251bc4db1ec1084e0e382129463183c81690b291032ce406c88f290f310bc1eb48738a6239e2434c0d91229219e15982550665218e76a8e6105ca3c2a430c3451e820d9c12790ac90b3180c19f8a9a90af167412448498c4242e2423c4fb09ea13bc5b4483b8c0618f48e444578a02115a38bc6130e2e195a416c0b31fcd011602291a0903b3dd42288f808fe70d4c15c832c8fab20743ea87f2905713e42464821861228aa40ec1610fe5205e783856d1d9520465958a8d06a628da36bcf41068a1b5a406c30f101308641224805a0ea3fda3fecb0f1cd62f5a3fbc7f71dc615a477347f78ada15ac79a47f39c02056c6fd47d582be39ba1c5c03b04de0e2c28447b9816e04223d4c339030d1e9e21e84db209d15662ac805287072d8c1c1479b872a0f8a197c2b9065d1e3e0cc814e85ef0bdc17981528f172b1408347558a76391239bc0f705bd014e0298208863f0c7c0fe872f05ae1924518855c8e5f17e42ae4725a2fa00b407182d88def114472c84768d571cbc32b4413887a104a335c60519f5177619a85dc8ca716ec44b46358622443a183c3071f5d17761838a2a8ba3014c8c445798c92191c07884af10e5126e4318fa6890f18547388f98831b06340a7445b82fe2aa21efc39507c10dee05a814686e30dec1b88650878b21a437243bf89d615e21d6c3390c062a6a0e2c7a504a1036e0e2886d01b6216c3ea8f490ec63d2c0e6cc0d0a060a7c08641c590b6036c04e809b0a3a21b40e683ad077e04cc18a91dd038a1fca1dfc86d062a002c8ee87f30fba1f9c08685bf077d071681d800b00b6016402b8503021a0f1472b8da1038a38ba1e2c0590ae21ea47348e43038b07140198860875b036c42d81cd10da3d243b18f4b0016027404d851d075a140c60690dd021a16fc3068323101a177483f83bf80b636521d6c0db10b607347a487630d9e1d9436c860d0646208440491c7052a3d020e6c86d1e921d8c7a587650bc2002c04e809b0a3a0eb41df81cd07890efe1d6886d1e921d942f0800b013a026c28e83bf078b39b441e43bf9e921d8c7a5800b00b601642818c0d021a3c5c76983430b7e386c17d87e71b2a1f721d6c86d013a026c28e84a7075a477443c87f2875b21b47a487631e961d94363860d00b6016402b82b1039a2084859888903ba033c09d81a30f7209ca0e6c05b0a060eb4606410583ba161c12440db81b60efc42e40db813a026c28e80b910da016c02c80db019e04cc082820f11261f4c0e687ef05f60c041a185fb181a3314402835d0ef6213c42486d901e2121c27084910f4e050443341cd8266033c1e28893198a116c17291d0820b21b433591e081b7027404d851d10da073400580db0ba2083a06dc00b112647843e99091097a213c22d8323103a0f7c06d810487bf207402d805707be368471782e1006601840698d4288b71144309805b00b2015c24d91411ade395c73487230ae217845b68f74839b027404d851d10da016402b813b03460efc8f087d3039a0f1641d884e839b224c309805b00b2114429287390e761cdc2f087251e963dd47d9849b09323034020863508b60d0c40e81cd05f60f7a1dfc86d0cd6083a0e6c4930c26140c29287390e6e17847a581cd1eea30341c887550ded0eb64238ed2869f1b64372918485e341d48c240b98f160efc1d683c50d56083c303889301721e3c427845109321c443bf834f0cad02e61d686ab041e424425e878b0d56083c1d683bf078a0274247809b0a3a02e41ef805b00b2224c4368057109e0d3c6698cc51db6068c06782f102750f7e449809b00b61fbc1af908281731e2c355820f075a224c1df83c50fa61e3c42780b90fde036e14790788173114430382e10c4a22041ef85710ade194c8a0877b0bc21b0c7d980b9056a036c701478f875a1aac107883a8f170eb4355820f0f151aae1d6886d0d561e2c30f866a8f17475c42e46ab8d560eb4436848f23c11aae436848f0cd7002c2e8c4c510550f16436881d041e187c1e243ad877e0eb42e8886d0ffa0f16408850310410eb61d685d110da002c42986ab096a20b21d6c66b078a13ac27784ed0c0e18c43b285e1075a42a442643ad801617ac3c8878b0f1e12d43ca8f75074a0eb487c879a878b181c33586310eca1b6400585d109fa0efc2f684e1027a0f1440b88510ff612d43fb4851868a124240bc5d10cd60efc2f684fd09c204f41e286070c621dbc37587630d9e))) (q (q (ReplayFast.packedGroup 6 0xc4a6f1c2b90d85121e243877b0f021b1c36c86eb04a2461481f91929bc316a48ed46bf8d7e15f26eec3491819376e155838c9bab180471691909b9f0f042b14da58b12182c8174da19f76367e3bd86d90e563f1a0a7c14f02aa066426f4d9580ee099c7044d93804e00ac8018b9f07a936161888f9e95df0d141a98aee9adf061c02481849ac7023c04b81c288cf08547e240c38186119a335c2bd0cd643626adcc490406158264dc0490115122e101864f0916326c16e4a2f943628ba540d16b150133662808cd89a77140469d84d09a972ef460242e585ca352c2c7858d180d352e8a68c0e9047143c4114d4980da16741264d47863a45c26a1cc490abd348e8de90d518920edc88b4d03a1663e4482c4cf5867645f416e4cf187920b1a645c33519150c1e19a85dd009e0c1a185c2bd061603cc16d4ced857a0c2c6354c8f862a45ca636c33f0309316615e830b1f8931463048bee985f0cec6474bd1867607d44104bbf80ea016c8584b1180ea10f46914b0989fe2f5a56ccbdf22622fba545cbfb0a02305a28bc1990a2d29d62f685fb05fd298632e833918b1295606c8fbd08f9122e1de83cd091645e2526c605237128de19e8c2e944313e487d449b874a126a50ac1dd18e125ce5268180907f455409d47e7833e1472100c20101fe0b7235fc5f90bd60bf2359c1f90ea914ae21790e087130ce41c44373832e2f42179c335060d0b96359883f16b108ae0269188821f10bc2eb4003800637945308a21162202bc08740039bd60a6c6f6828f1bd228846a38b111bc208ac6f18cf50cfe1bd411e8df507f2000c1b990811be5000e1478de9047a37d45108d470456378c67a86751a7e0b840018dee84570a3c1188de883ab14ac51b410f85ca043c1478de482a3135c0a8410f80b60b945108d47045625cc6fa801107f2028435f8def052637dc0ea8441087e086c6f98df105c20bcc24a810f07be000483d867f00c91afe6fa8def0aca28846a383f905ca0a4c6fb843f14290b961728de880cb0fc403242e594aa2b64172856d1bdd0b965108d47177e016402d8ddd1bca37bc1f98a750d7e1f9c1728ded1bd608c46f1803500c219d47fd8373151637ca35fcbbf1442351c6f783f300b6379417086bf1bc608c46f54a759442351c5df8def07e6016c6f280590b0e21ec53a82e10c4a0c041188de30d7f084c01a86be94eb37ac5df8a751442351c6f783f300b237741b98df316122a2a53ac05b14ea37925dfcad9177e0a746fb4bbf802228846a3822b01420fe421f8def142b37c40a1907b0cfe288450a41d583aa0a346f34a5594aa37d2588c1371bd52c261f986fb20f63db433f8c5b0002019256ec3f319e128de21e8a3695b329846f2410f821e3dbc1ef4ac7847e436a51ac6f5088d08ae6f7822b1bca28d46ee819b14e92b0e1f588fc946b08ac6f28a35092a37cc0cf8a74946b08ac6f2828f1bd2470451a4a75853637b251aca351a8d08ae53a822b201637bc0cd8197033e37746818c5b1be508ae33a822b158637d41118cf51bc52b0e03383f31bdd2a2e24a83e4845708ac6a34a7594c237a41488dec94c308946f5411b8336046a001c3f30ada000a115c22b1bd5295611e8dea8d7f1afc030437386e631fa179cdeb05e6377251ac23b1bd5288609c8dea942b019c6a34973845a37aa448cc6d0921221e044843a910716ec4b9487f8faa2b1a43ccb0306922ab2408c81115ba0d1453a486f94de2c9c1a28ad890cb219451a8353151521961a68349143d2116408834d069228820e8c1d1049920e68b5918690632c2447780d913a920a68ae8c82904713bc8c1481b89f610d235cc7d51c4501e603c86b8900f01343008603100d202e0288100900f0e6443c4805883e112237ec6010c06005437e4803a08a11223ffca8d07de0fe461f47f780120f823fac45318a2133a3f4c51b02ae02823f1c34d14291f6e52a8ab5068a2c2a343cac314ba0d145884145816e1a1434086872022094c358906714c205123ecc3f11ab51e4e26184b70a291e3600a802b07a91d5e0d28fbe8cb303f432c40118f061e5c2c3801103f2158c1e088870b6a2112008c8390022161c2c691bf10fd196619e84f921fd187e07790fe8b9f07f43aa45b19e8e3e1c7a0412780de01cc093457b89ee0f1c8d7451f900a335a0abc63d0132025c03a80712319048603780730c920a22008c0110b0e223418f8782803317bc2fc857a802316c44468329003200443c9809700e20d7c09087f510461f6c1a98e80824300642c38793024201740ab861d1105055e00c858700ba008c10d824903ba004440188911b9e1f4200cc0110b0e1e4c00c8099012e01d40388849103e191c32c815709c6206c038886510062244437850106923a22008c79310361f4444885870f260ca402e80250022147c31088490986220c32384c5097e04a47ad81231c3a0f4443b88310f1a3614414451f812e161c3c9832906ba026403a807300460484441861d0c3e202c10d85cf0a3e092c12482a103ba1fa440387f70fb21d5c79f84cd0fc51fa63ff87e906921d5a441c097011e01bc010801100e218ec26184bf0c8e19248b181c31a9521de2c383f31a91207e04b835c8b6316c443b4807900e15ac2b48ec4900f207c77b45b18b62161c40383131119207e2b68ec6900f1e0c2d88587111a) (ReplayFast.packedGroup 6 0x22fe4df88dd01b22ad245cc1eb03ee00b2373c3690dca1b9c3638767188921e68198a84902726bc828899c8f030d2475991928a230d1419743d9834a46120e7c4b5039d0c5e49c90a91759083e1d58a54839f083c327833f1dce1e0428985110a16073c3138465235a0cdc18a84a722be3d843cc8337094e0cfc327878f22ba3e1c04281f70509083e0e78315095e1e04107864f067e3b9c28984fd039e189c79a8465235a0cec19b84a722be17e456682c3058a3fd418b83a50732202c2e891891baa157402385870276068c1ec8813154e240c52a8b5e9027204c43c8a972152233a409c81315e121e672b8753920a42a45b043178bf21e0428584fd067e073c79a84650c9e46b419d83370c9a190c324856103ba1d4c102915d0ab637b42c3831707b3270c4d889e91472279a18bc2af222a2e2c5ba8aa712062bfc0d291a6841f193c19f84af08ca083c014853d0f1e053c2cf8c9e841f0cfc3c0850b09fa083c3278ee70a26073c3138465235a0cdc1ec915d062e457a1ecc64f067e3b9c3c08513039e189c2328337002608140a783d90bf2457c88e86390796158a409d0a911c11e060e78627067e193c6578ae120111ba684d8ee28da727ec45981a51399121e43c8ba4869f16cc56f41cf895e0cfc19d833711ae22fc1a781cf068a0d2446587db01b240cc54084b3148629541d283ab1fae21920e7c4b10dd222fc19b833b067e12bc46b81cf090e1b4c52788db096e2e6a369c33f095e22fc37481cf090e0cdc19d88d7034a230425b88db121d121e5ce81a51221073e374834f117e0cdc19d833f095e235c264848f039e12dc24380d9034a40cc6024487856624fc465903310263d1c81f8e42839f1ba41a788bf066e0cec19f84af11ae1194264848f0c9e073c0d286d3092204f427084fd090e12dc7e488c88da70cdc19d833f095e235c1a782b3117e1b6c3b386d3096e3e9c46446d38dbe1e0436d86d310a33ddc14e9058839f0acc264848f1172121c27e8caf027a214436d8f7d0da60b3c0e78c7a9173230c06c9033096e299a374c33706760cfc25788d7069e0acc45f84650992123c32783690dca1ba436386d90e3a0b3c248813d232a138427e8525117203644938487118522e65ce8487149d0d3e45f833706760cfc25788d7069e26b445184b1134a069425b8e571355147e2328d690386144c270434f917e0cdc19d833f095e235c1a2834f1a32236c45d81a5096228021a7c33b069e12dc509434f917e0cdc19d833f095e235c15c864f096e12c44ff88b9034a147c27e8caf027a0d3c8c948bf866e0cec45f88f1096e2752478c33b066e22fc4ce89d7067e12bc46b88db8c2a0d4c3278fc90c6213f43b28caf0db2357a45fc33706760cfc25788d7056612dc45f8b35147a20c48b588db09fa3eaa46dc337095e0cfc19d8831147a0acc3278caf027a3f3c19748bf866e0cec19f84af11ae193c23288db117e42a451648db8c1e18c463787650ec623c436c8f4b06a6414462f8f9891af235c54289af119a036425b90331521235e25888d7137e22944db899b069a069468c84b71379235e25b8a2711b6036446b48dba0662b4446d8ae6944f3eec50c48d791a222f466b88d691b7289c15886151fd6222446d4a27943240cc5134fbb956a2acc468908f1555335e06c88dd11b60d342e28f4e955f2ac446c80d91375121e1a282b9090e335a46bc8d701b22aba7d5cfab1f313ebe556854b11a93e7e82e8c1c9f2329ac2d98a769f0f0d7483982fa9f0308a483982849ed70a6c14b8ec29ec30a9c3f44f35895e3cd26c0cc011b0224ea79ac4b71e693cfe0ad91849e6b3cd479f85b5067e3d6e8718ba89e7f16d460d4787874a2952168c78705a13cd62da833b14193bf61a48fc89607239c06c8b029dd324b45028ba12152303a773c4a515c232ba437cba5215224c2432c86510dd3b962dc8c1098bf04f462f4ee38692124256bc9b9155a23548548ad683af17bc2f385f50bf6075a770d09f1259046e14a832c818f031c08d414f829e1392064c0c902a93b6e1a98f9894bb183c3048a5c97e32ef45f84ec781ca03d401645758c2215d2762c61321851f661f787d88f1f10443c74b49804e2d22750c5f7231d00161f780049d130fe4642420186760802740c4f7227533ee18e8cfa9ce3196c40f4e6d80620182735c62322310dee0ad837a89bb18ac26e4195832a3f7218fc59f063d2c662328b189cd30cdc8d94b4980263daa5a2c4ed22791bfe31e901489bb182437f439f89ba0e7a59ecb3d1692140c5a241cf839e3fba0e8c1d10495397e0528bdc841b0294106451789b6145a629c4af19410f4e0268399085e0f4a0bac19718a505460cc80bf02ea054272cc36f06f21942438c5ed10e1395e8c290011f4d133e2678403103531062288c409c8b1b4c1734cc98a0643746648fa49c871d9436c832e83770ce415581bb0719361619c8d848a3f069428f4d238b42348a712ce250c59172610c85c89c5f033c8994e23878236b62d08dac9c3716846e74e038c023d4a6fdc1971fe137de1a2832f02b634626a1c1ef1a8537d60a083491b4137ce19b82a52145058e06c81629be32fbc0a0893c9bdf30542e08c1a9bdb13b420883bb087115d629985c10ae923c658580d911e137ae29d90d29bd318f48354de784160a841224de58b3e)) (q (ReplayFast.packedGroup 6 0x2c4c10784b2850305940e78337067e01dc58b84ad16022a2447281e90f0e3f5a0b2c077066e2ccc19b8165095a2c1a0b2c1e900ee0cfc19d833702ca12dc548814111dd059625b8471152220c40b28491052e30b20f4c4b7067601dc507417383323fc20b2c6db0e321eaa06bcee31b463012064c4af173501de0b9807701ae059406487b30b1a163c0f48337165107a619b86b3164505ce19f81cf0192035c0b2817303d2094436290370e5212c463785d318a2050461684d50b5a2ffa0f4c2510d9a1dbc36586a91f4e37c46d1417381ae03240b282510d9a1dbc03b862b067e12bc81986331f82163c48586b3122101de25780d7019205940b982510d961aa403b81cf067e0a043ab81e88503032406b833f206624320f4d03304a21b1c372890707b22e5a0b9c1cf066e0cfc03b80d702ca0324257903304a21b1481b872905662c044718141065901de03b84b1066e2c7a03bc0d702ca0acc06481cf00ee05cc0a081e882e7035c064816504a21b2c38381730962073c19f88f3122e12ac484845308f60e946d6407781ae03240b282510d8a40dc258833f1dc60a0403b89268503035c06481650566073c0f4cc511111059e08a8315190501de06b80c902ca094436290371dc61b2c354872902e612c40b38077169a12ac0f4842518462e720f4c0d70192059412886c5206e3b8c19f84ab0ea6193c627417381ae059406484b1039e0cfc19b81731636247c5ed814104a21b1481b8ee317f105ce2d984b117fd05962588acf02e612bc06480d7067e40cc0b288d082e712bc06b80c9066e21e20b2c1a502ca0dac13986e50baa41ba0b2c1a505221b9a085c7e31529035e06484b1039e0cec19b80d7021626dc4d789b502ca12bc4d94165834a313464b89be82170cec25889fd01ae073c19d8337021627240d284228217035c25881cf06760cdc0648141021606940b284af138a1eac7c48f9a82cb069428089d682173efc35387190f56042c25789c4821712bc26940d786760cfc45b40c9895e12c40e7833b067e0c5c19b88bf0c9e032400887c90f8e1f0c3c2814102c90326199811506760c5c0e7833f117e22942478337062a032406b81a3026a05cc085814108462722085ce471aee02cc08580331fd905ce18b833b0962073c19f88bf066e229c45888af11a622ea06bc33f039e0ccc18a80c9022a0c5c19d84b51b5e12bc45280cf091e04ec03480d703d222b445488af08a605cc46688b30c6607e43b285e103560e94464856083d3098c3ea815b04f60a047238e7b1cea02cc085803f03921a6206bc333022a033c18a813b067e073c064833b095e0c5c19b88bf114a123c1318e491cde02cc08586931fca1a741958343087205043ea89c913d627641408c3301ae163c0f48e9288730c5c19d8337067e229c45488cd18650cae72480b31cde033c75182fb0656088474e8e9304f600fc35c80dc819303247f8819718d5108e72b89f882cb18cc3b286a50bc21cac0d58c2313060e94211840313ae27a40b280770871134e4f88349120a2302199c317114a0cec19f88a3095e267c0e789a3066e12c44ce89a5034a22fc0a084531a7626b218bc4af062d0cb619988df0b06134a18bc337062e0cb458348df8b5a2c122c1c50116150cb619b81cf067e0c5c06c88e508a6237c45f82b3065a07742c185870c661d942f081ab074a158429d88eb0d1623a22c1c5630b0615741d288e90a5e182c6fe432d866e073c19f831701b2239446f8547117e18ac59786cb0d9a1c1c3b781ab0c6618c41d288e70c160cb447448df862e073c19f833711ee11c406c8b0311ca114c0b984b511bd23de2578337062e2c1a478c34911e122065ae8ba8862f12d418b432d8b2e244218bc8bf0566073c19f84af1102036418b83491f4e1d943b786d90dd60cb41469060862f23dc48e845302e624c418b858d0d6624d218bc4530c663fcc3b281dd0bc206ac1d285610a760c5c345893482e7163c0b990ca924313f464448c991923122488c33f06763ba2473c8cd067e23d2466c33f0b1a24cc3598ee09103220425788bf039e0cfc46689071222234e2808efc919b22fc44084af034a395c5d84881895e22fc25881cf067e23344408b9102822422440c4b1095e0cfc44081cf117e0acc06c891708a6234c31987650bc206ac7f983a503ba154c48f8561124614ec345892091a7163c2c6891f0d662482466c4b1067e22fc37488cd01b2249a466c8bf096212bc3748b9c878b0f141b448bf895e0cec19f8aae914b24e4238833706760cfc47388cd0962229406c88bf136d229623881cf067e18ac19d88d3114a278c22989d1074a154c7da81dd15ae14bc2b04939867e239c49c84af11a124e619b833b067e239c46684b1095e2aac45fc1a5211a22fa466c8cd135e03642578a8491cf073c19b833f1272183c19d899b13562394453845313a23ed431881dd0a9214bc3b288e70bc232ac2b049ab81b2274a4cdc337127212bc583493f852a0b9a49cc3451e8e1d943b786d90dd6243e7a0828d06cd24164f6850113d5046e08d82e6920701bc14248f186d2400454748e1866e0d7246ec5b513c9236e56f88d78b6a2a92467c029002e0402465c1dd0b0523262fc85f7022e0332461c8bf05a512ce2598aea8dbb050422986dd065d23060a08da0917b266c45e80d91431) (ReplayFast.packedGroup 6 0x21c144409b8b662d5a048cf331e621334746405b8016451a02cc32302a5015e0058d42803f002c07c80e68037009c5e2400b8fb2002a007c391075d002e00d8837001602e40488235001e015c3da884c801f02e40058235003620dc4458587001e1d942f08091003e033c02bcc8b01b5006e0058587111620dc3d1800f0f3e033c26084b9104e1d942f0801e801f2a3c316860d10bd002e445800b224e12d4048831b097a016c02b8249001e033c00d91d3013601643b2409b8f8618c200dc01b00b21d945479019110901662f0884d003f3ecc42d400f81220c6c02d8057049207f425e816d098221b425a8335013a026c02c801f001e0bcc09d82d90f86068c2fd887b159a077c2928d1b10a6100427084ed07ad077e7bc801b8036162443e411f86360cd432e81c1070d006e0fe88748017024433687a3003619743cf81c110aa403453084fd0686002a00dc7c70cda1e8c05c8091023e016402b801b001e131c0ef87cd094e146c1bb836f06f204ec83581008017002c18641df904e077c81987ce83bf21b43d1809d00b6172c175910903bd19b6260866c8f8313cc63c40b98f82024402d80570636090c048831b01711f063e7888b224e1f04048805b00ae1fb4187824b048616842ce81dd10ea200443e82b31b491f06445860f0c621d9436382b1059a0774048805b00ae0c8c12147b581ee036a05cc0b903fa3cda3d1c32301211e7e048805900ae070409d46c98cba0ce480f430d9f9220f20efc00b0122033c0ef81a3036e34ac18684fd1b5e1b24639451b813a026c28d88048f2303f451b85fb10551b2602c8d5889d718541a98cd0894f016c02c85e70bbe0c020b6c09100b2015c0db816c8173024402d8057054a02e224fc4511bf904162758c908123024418a9127020a12f442641058fda016c02b849f094e0a843648791020a091c2d087cf10ea42d42dc87b510861e5619f8ca48f23024418e81dd0f9e1b244e887ec8d930244194888a8cdb12d406d44a781220ca444587ed094e114402b8f490eca178423a83a50802161c30d8819069619b2253c4b510b5127e2538819093e1fb47a3876f0dd6130443690c10f45129e048831d05421fb424f805b00ae129c12381dd13a21f3a253c5a10f9e42a43cf449f81220ca4048831d10161f4a082c31d012102e60fa82428123024440c849f0d9221b43ca84a71096183405c8791034a21e205cc05900ae02e409d80ef01b502e64258f490ede1bac0d180b90f822d3c3ef88a50ff102e64258f490ede1bac02d805705920dac05c82a1020a1f7c8a889d0894f12d42534795897a129a24fc091094e1f6425e884e8123129c26088190fb2024441887d30f2a129c04d805900ae21b424f8b4f01de04ec0d184b506b2217472d8f0706d212547ce449f8fb221b440c80910f2a129c02c80571eba127c25a813b06d221740678e308f2b016c02c834305f61fbc1a688928123024443686c98982129a048c8191062129c02c80570122068c0d284b502761b240678e348123016402d809105f60d0c2908831094e206425a8795169e415430388788f2b30dc3e240919032129c0488795096a1f0c3f086310ede1bac3fd88a5868a0da243cc81900b63d7474a828f04e51e5604888191062129c0d181a5096a1b2602c80570f8a1e540b6c0ef0275024602c80571e9211443b285e108ee033c41784511e921d942f084771eea0104067848f0a4220c404d809100b2015c452887920be19dc7f2813b0386056450e80dd016602d46fc816d1c8d041602d805900ae0bec1808343055e1b240828c32914b1f0c695487980b2015c6b584951b6920c6253880b896a0b2426080da900b016c02c8871190d1f7607e833d105617ec16c44a7894e1f64848800b0fba206404d805b06be20f41a68f4f053a3b2a3ecc4c5224d1f2602891208f8f12bc06d4785864632d46458e87095a0b043c28f3722711f0e306860f0fc11e1e4c485bd16f11e1665a85fb1d021e6237cc6f90fb2374a3a9c31b09591c661e384f71ac9157e2f5855e82cf0b140b346e788422ae235dc6bb0ce51b6e83982828d9701c471346b99c22058475446a99fa60602353c2651c091a668ec80d905a117562ea8f0505323bb22eac28d05263bda2e9c60d14b911b67a2848c88d711b4235802c8b5b406c49b448389063d922c1c833101615822bec61119b1144e2cf8848837f10cc5ee40af80d606fc05744d389a62bb226acad516463e8460844d396b22d6c4ee9053152512ce19b833b067e0594476893d11b2414c45b400380c239b40198002895b0cec73e44ab887e105223dc3f5100910e60398f66884b065c5664423947e298c1ee8a56878b2f045fc43338a0213fc5a1432d9e8e3d3482c432b829a144c65743179bde307a140c5ef0bf215f20f4c43706da10d20e7c9931315059619f893a82c7077459740d7827a0f12064c2c50d2901de25b833f00ee24ec2588077039e12dc0b281e902c62b440648be1028203648dd86c50d9640dc35480d682c7058c03b84b7039e2fb20b1c16300ee12dc0a08ae2841f03643d5416383d2083c06c8165034a01dc0e784b702c61a9c7be87190f5646ec565420f82ca069403b81cf096e12bc5ca8ab3028201dc25b8165156607a45628bb282cb073c19b833f03d201dc0b28b1711ca2a242568b010502))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22243b7892d03ba033c37587fb0ef10a062c4828101a629ac4148ad48b13162460848cd865a0a4c8a248c995b6163454948c1867e30ea45fc52d201a193c0df82889173237450642ed849a0bb412348b1878e04fe457858d027d22be8128c12901b26ec508880d13a521364ee858d14151fc66d69026827f22fc5ab40d3827e12f4069471788c622e2069c71701a616345ad8b570b822d0409f884d09722d2a069c7f1027e034c60988af078e4092457c7f101a622bc0fc88a88e2f12bc09f449b8b6e252209fc7f1027e034c2c3871709362e9c2c68b3b1182220224dc49b182e16342608b5a893722c4260849a91830f040368400893716345a0849b16ad22fe2da8b368937034c2c385b7093625aa458cbcd01a6161c454849b83f2126c2b147178fe204fc38b8b9917622ea479e88b08e2f1fc40698717182e30742c68b5b133216d47118b888e2f0c5409f87f122b2034c0088587117e230403688c9204e1ed408887171b520d0c8cd4717919a2f4c38b8bfe919b17047a748c980da034c2c383c1080123062c68b4b16822d5c2e0884c917f04fc8ac80d30b0e304c5e68bfb0a0622a42da81f916fe158c6e783a516aa0fbc40e47f18fe2034a458c84d171920860fe8820865742a4499413f896a034c19581f9027e22a42c6854396ae16dc4b5432b896a0c5408a80d30b0e15748cd8343027e12c429e85f90be2158c86a86270c0200444588a45005a0cac45f858d16962d6c2a18b46917f305c5f38a8b1f910cae06985870aba0c5408a919b0be2180400884ed208e0cac050806b049a39641ae48b18b0e158c0348051049a3fe409d413f8c02161c29d821921d639ac09f9177116122e60ff81ef005922c600885870eaa43540ff802c915f161c2b148ad8a7a14fc07548a9982616dc4c748a7983a16d45c447bb8a761eea074c0e91055224e3e2855a9117044c17d48858776156a28dc5630776146a43ec4ff17f921e62818fa490eb00442c38719a33e0f1c38c855b0a7e1f82436c095013e070a42fc98d0b7a2df2417c45123991c5e28184510e2e331466880cf020620ba274c4e90ca121764a290a912e9216e19c90cc878b0f145ed4853812644a2374cc930ef51afe1d28f7481ff01dc14440eb81fe03aa335c51d033213922c4c58f16b514d60cf80a0829f12d417240d381a6163c84b84b5029d0bae2d98ba882ab02fc0aa42818b1e425a0a7c0d30b12053c31582e5179a16247a487650bc20a0425e8ba6829f034c2c7814f212d0a062a68f7482c716cc5e9414f8c4a086418a8567002244dc2c3806d10a60922069c0d3096218ac0a7853481d703ac016414f8cd6034c1888ad50b0e18945e48163125a304410c856705d6053c5f181410d7e0a0453d414f89d23a840a742eb99c20baa335cb231792058c4968c110cd62f8c2828df515a919ae5e4821902c624b406980110b0e18f4750866b140a394425c8ba0850316fc140466b8c4a086418a85670c0a213c33546bf8a0a116417e83010686040c38b4567858a46a20b1c1630c5614d617284c101a5135666e879882c730445e4860d01a600442c38b4f140a058c19c830f0cba06f41c3838d15aa0d0c1ab82ab056602840868be308b21414355852f1405058e5e48f490ec63d2c26a816317c513567a58c110a0a13520b1cb4f140a086406984f50b0e3a845918c1115aa135462f86e8821b143459840d397ea058c5a78a050c5604341728c0701a612d45e440d38c1618c43b187210eca1b1c1708ad518de2cbc01f84bd1742114406991cd0ace14dc29a874b201e19a2086c2190b0e0c540868bc910f63f12086c3150432161c60886250a0604347e485bf06861afa42ac0e90059214e3f490de901b0d247a7416382c6355c49541638c56058c172880d10a5058e0b18ad517ea2c8c0d28e571821214e25e884a901b2f4486f41638b0e2b546088fa721be1d945e882a50d8e28140b1880c85a3114406c82d108ed213e0fd830a909b140c086484b925a2e848548a048a83030c071854090870c8c418483f86a646c428081411b3d20f659e85010a0a2cfa41bc33f077f021c27d8186865f0d4c7a590371f3213f4197813d077d0e2632e81bd071120c632e8dfe90530d4c15c86091e8e1d943b186d90d9e24fc3f947e389e62932073c4fb01cd042e0858a2902162bbc541410b82160d143f18a428f0b03dc3c24827854e028240cc1dd0ff5202e8598f8d03ba201606787fa900319b418047fb99ba42ec3ca47f9826a090a04ec33f01391fbe11c883e8fdb065c881446d85560282005c00b08d910e600584388d97002c365446b801611aa3f4c00b11711f860058ec682eb002c0ba448b8016122a3efc00b19e91f660058d5a8fa7002c58847cf8016364a061c00b018514a600585288a83002c2a0466b801619aa115c00b0455174600585d08f9b002c41447c7801645ea3e2c00b18911f0e00587e88e4b002c39247b58016348a3d1c00b16311e7e00591888e77002c8be466d8016457228dc00b173d0ede00583b689c7002c69244a7801630821bbc00b12310dbe0058f588143002c050402d801600b2186c00b1e890bce895873b0c1a3092143c4510c2e14c46fe41df956e138a0b6c367049e0a8414340e7867e021c8b081890806439a06dc337054a12b4097838c81732d442dd896a813b) (ReplayFast.packedGroup 6 0x7e4082c86111ad01e625c80790502183c07c811b0c5e1db438e87650d4a237427b83c7076a22dc4fe89f31f4a13fc4fb845f020a033c12a43b591ba0f1c2bd80f114422fac483871684ab3e9462f8da280f312e430780f9023618bc3b286c71f1a033c1408a3103ba2fac03c811b0c1e18bc3b786eb0b6a240443b8b7280f3183c07c811b0c5e1d943638f8d019e0a0451881dd17d611c42a3815911ae28c4307862f0eca1b1c7c6803f05621d8c36786d904aa0d1428885b105d202dc0e481e500f2037a140c73b091616cc1da82808e7734a430780f9023618bc3b786eb0eca1b1c5188f8d03ba033c46f90de891712e486f8d2901f2046c2458d4f11a6355a245c60f0c5e1d94363876f0dd6202c3bc43cd9f660e94067848b0ac103e642a8b0f1b1a03e4307811b0c5a1d941e685e1160e3ecc06787bc891717e461743cd81ee0f32231c3c702090f3610085b7120a1ebc163c3c7110a241c23182c68403122c5a98203040230bc77583cd0e7523b607b87bd863a12b207cc0f9023635c426789d30c1e18b43b286c71f1a42cc06781dd17d61e42267c9d30c1e18bc3b286c711da152c58340f99ae2239407c447987761cea07cc0f91ae2046c26784c108f221540dc8cdd0f2111e6307862d0ec61c843b587010eca178436380cf01da03847c689c70f7a270422887c508f20e94171855b0b32273a267c4b9160d03e608d80f9160e1e44587845120da2152075c0eb05b103e66b880f1099e1e441e38beb01fa077407c44cf8236183c31687650e5603c43c883c717d6288407e810503ba113c4e889c9138e13fc26749178b6629223a5c2b10e9524461dd8b4492170f9c3cf9174921314cc6f146c187221b02482c5b712b90cb65d8832d174d22b64829059142121562db89668e970ae44d7468b8d22090a171c4510c1e0b8a2e1c5a103fa373a171c5330d160f742bb82e30e9514f62da8af2842314cc2e1821081f713e42b091c5220e14f407d885483cf25f40f38abe910b31c42bd88ad17d5080619d90050fb215842fc820081d717ec07543b78b420eda3e7c0230f9d1e1619a878481fb196407e44838736120a3c7c4ed0f1d0bd629e8884818f0bd4063490788c23a02360c3f10d8123ae1508d948f9f00543e7448b96a6122a3eccb530fb1239e2cc88e691c73c441f58f188f0b0c6447187848d7f178435f48cd8b1a2334177c31d197207d415281d705dd23362c68bd10d6621368ab811b0c5a1dbc3758f9f1b1a23347c847fb80fe359a3dac261013916362e790de8b1307ec02882de81d70afc0758cf10e75016e18e873b00b5039e1d280e6876b30245918ba10b12281208dc0d3076a3e4406983b514ee046c2da85b71496388c4a843b5876a163486f8cfb1a52437c3cc80870c1e18c44e890d70ede077406786eb1caa1fec6c6458d82360ed430785870b1a373c0ee89d11e85163608d80110f6a00a425e884d11022d2431883a50eca178425a858c8a330a9481343b58a320ed202dc725004e016a123c33521be07d415282468a33161c008811b076e1462415c64905051e462da8afc876f07f41db831d05b6038c3da40fd81fa1e44415820711d50cb62e0832c920b34dc50643b78bf20afc16083b7224523de13e8ce691e735345d448d9918e24dc44f88ed03ce23621dac519023601b418e80110b0e1e6486f833b197212b415f80f3076a1c92477c1fb01e6322a464cb6b0b6a2fa2408c6b3204d146608d8519102223241e1858709ee10ec2008e231169232628c811b10220f0c426c7f10235204628c811b0b0e20444268f431b9d213645c88118a32046c4268e23102122c67ba8914909b034c4228341110203642d64845949616d453b4519823612f428c484388a22452408c0d31eb61cfe39f85b7113d1cfe88885b701b20d044a8454f8a9e294236dc337054a210a2c6d14908e9153e85488c68a872d9c2da8bd28a33034c3158d291dd2153c2d989d114ed0f165db83c4884b1a4414142478db6091a19ec84510210a0644e89772152251a074c5f701d21f12139c425032e32b416c40f993a2272a00fc0f903f607b400f40f9867a291c16f80f90e75007e19e801f0e760b6209fc3231a91046e31580110b0e0a0408d82e5027e23bc30788f7232e36a428c85f90a7a0e9461780cf01d639fc59d413f850218ac172811b01a600442c3858d14e223cc8cb8da90a3217e429e83a5185e3d1c06780eb0eca1cfc5d3411b8502161c09f811b212e09cc0fc88b10ac509ce08d8542827f0a042c388f70236425c4268b3b03f2158c1d288c911ea241415082a515da0a0484b81f90b0e158c1d288c911ea23bc30782730682068c0678cdd027d241619f8904919323bc15888c882370a042c6811b1415232606c87888237034c53888c90236305a482c795051602048ce48f78a8623ce2c68281115123be0698a4086570cac5d348eb83e60c32231c46306dd095e12b8a6a91d328344a489d304aa26ea473c53b234923960fe8d4691c707f439b425784ae2b5246fc7fb0f31234e7a3876f0dd621de1a58f9484af095c2d8411b8c1e18c43b186cf0eca1b64158835302351eee43b83ef07ea371a140c2810d661eec0ee828101a63d0c468c9d1111343bc53b47bb8f760a02414c1ab13ed1e9606c87a484ab09542d845898562183c7a390a913a2)) (q (ReplayFast.packedGroup 6 0x91e18f90de81b7036c18c825509861b6c12385dd1ee6092415f82d90435091e06d81fd048d0b6646690f084ab131c06d831f048d047e22f82d881b70c6419a811f1d0e23bc02d80db0db60954245902684ab11e4240411f86c60b2408f81fd08f20952240c2c9023e0d8c12a41bf88fa444208fc11f037e0ee618d833507720c6c31583350466133a0dfc31b023e0cd42408e2114560afc0df88cd0a23086c12444cf9062131a245c3bb20ad06fe08f847906360cd42408e210bea122c32e88310f8206fc813448b8c56131a240c1fd023e091c23cc62b119a1692199c83d167a0ccc5a642d99b360fac6ce40c785b2031c09d445f87ee0fc476f43db8f761be21e6c33504720ee609882de876b0d2c1fc83f51b650d2e6dd83f71e210d165ea8bed0a0a307a171d17f05c50cb67ec8ddb01110b5e16b8f8a81d712241dc80ea8657125478d42e39b760fc478c42dd85ba0b8a154c5f9074509ce3098c5684073e3c5ad411f823e036a0e0c2e50b4a3c8a08fc4c3023e0cd418d8831038224ec1398131039616cc607865d066a0c6c4188b85037f0c6c19a83db040604141548c3b037e400c73440db81b6131a179c445170d0ba6281893c85c72f0c601850515b10b768988b0915b10b5e8448994858f067c1b04255941a09545964281a1e204148da427385be09cc810887e84ab306c06dc31f0636196c06d90de84033f346c741f38c7a13bc61d40e98af60f1c07440fd81fa2faa0f3cae918ae2be207ec57b078e13dc775843b0096002c15b8089012a319c7bd40e38f1e19b203ecee31e7e094203cc07914ee07cc03e8201109a01e408d90ef067640a407e85d301c603cc31787d90eca0e942f08a511eea296203ec079040201f44638a5114b239444d4407d80fa079c10080790372046c8778cdd019e294453f86f714b1080625c807c83e712c403e40e58af62fac63880e501ea1f12082c33b01fa2d4c10183db05ae03cc23c407d80f2046c0f3807d109a43bc082833b01fa033c07180f30fb20e9431987650bc211f4528407d840201e44d4811b00f2079c03e8a3b0a9e18cc3b786eb0eca1b1c52881f31351080603c90ee83e741b481985db019e2064166407d80f2079c426857b078e13dc08d85b703e626944a682b700fa033c07280f51f6e1f1450a41f380f22134877811b00f218cc3b6871d0eca1a940f3857b078e12bc27b82b703e6080403e80cf01ca03d412a87c51342473c638407d80fa471212ac60d0af613dc06780e501ea12043e28c7103ba3ab445181a504aa0bcc4d1420180f228ea0f9c3c707cd079e03c9028820b15ec07b82c680f301e408d8b2d15be183c317876f0dd61d9436c8345121d03e65ff844516ad02ee5f583c7056e01f6102800a80f301e425880bb01f2183c03e811b0c5e1dbc37587650db216dc46c895b03ce261205dc079095e03e403e848f22220564307811b0c5e1d8c36787650b6e02ec4ad40f981f201e403b81f3020a046c03c807d03e612bc100860f0c5e1d8c7a582dd05021acc45642818c1e18bc3b18f4b0eca1b1c2a5828112790b76307862f0ec63d2c5d882818b8a4162100c1f300f201dc07c820101de03f2100c07d01f201e40f984af040212c403b84fb0c7a30ec12bc62b0cbd080608d860f0c5e1dbc37587650d8e202c10089ee81cf1eac0d580cf01cd080684389f683e7183c03e811b0c5e1d8c7a587650db216cc7cf81f315a9079e0d288a481770d1436c860f057214440f382e90176114c3a741f39e8216a482c407d90aa01e407c807d00ee35c4082cb5301fa03cc07187d90776016a07ec20305ba03f42fc911281fb080c5a982dd0fbe17e4716407d90aa01e408d84af099e01e407c811b01fa021c27d80770372061c09e807d019e183c31787650db21d2c7dc881313ad03f6315807901f235c4257811b160e03f427d80770c7a197c61d40fda10e2c5207cd0270f223d1c3b786eb0eca1b6403c807701f21de4101810481f3237408d80790f2201dc7a3876f0dd61d9436c8a3103ba041203cc079040203f430780f9023618bc3b285e10db216dc888897d113e3ecc6fb895a80f303f403c80f904ae183c08d81f284af03e42d9825683e718bc3b786eb0eca178436c833b040621845588abf040607ca0f3c60f03cd080603c88e50401081e16082bf0ac20eec1e5802c840301e467d90de83e70f347ba41e78b6216ac6f140fd897201e407b81e701fa22142bd84f7078e07cc103800a81fb03e403c81e701fa03dc10085b70b6a25b444a909512a503f607b820121ea03f20f3c07911da437a03cc1e709360a0419581e700f21acc08d89ef09820d2a0f3c1e705020cac03c80f9023628c40ee832d098244443aa90a905c50cb619690a909821acc171c60f0c5e1d8c390876b0e02245447a82e312650cb6359832c8697183c31787630e421dac38089f313ba0b8c505432b81f2046c0f3832b116e27f40d2834b18650cae0f38079050203e408d873f0c1e18bc3b186b3065614cc73c83b52152210a1dac90d11a62e620f3c3b500f2046c0f388e913e627bc228906c83cf0ed403c860f01f2046c317876f0dd61d94363880b0c1e046c31787650db216dc88881e712b611442d885ab1f690ed603c83b511ba16d444090a912010ed6813833f0502183c07c811b0c5e1dbc37587650db2) (ReplayFast.packedGroup 6 0xc3c12182f7027504961888153024a3832185c8450236409c03c8df3049e183c31787650db2236c3f988a683b3076413085a12006441a184c2a5202d0bbe44081ab11910b6e41489ee859303643d08d330c590b0606c8bf30a950afe7d1903c821700ec08583dd06790af61fd84c685532e9c5c683dd16750a260e3838a85032a9456784451525062e328818b0372197a123c65d076d081e3068e2483fb024c88041bf872a345c7bf404b809623da093c9510b7a292a07ec0fd14b6185c53940fd8c32186c5e740bd88c603f200cc0bd00322f4412340bd80322f4405e81cf063a02f41404089802a0222061c22105f502f617780bd17a201e205ec8cd21be07f417784810612208415e8c75148e193c81380c30ac246bc2fb85eb040e049c17f80bd06161f12061d0df03fa409c4428481061231d40df8c59042a030a0dfc3a5019e034c26e862d0eca17840df4207887601240448435012a0e820fdc12305f5019601a806483db0e7423740c38c4e0bbc4278ced022a207c7d680c3095107466fd82fa8343220c42f4127a0c63eb427041058c1a182c5e340f79046028200cc31d003103be86a8510803f244c1ee892880330bbc00c833b003e131423c40eb930216ec4c2402187fa144200fc01f0986008200fc019067607b400c864f003e387407582db0bf2081c08240eb81d603dc077810580320cec86f40ef863e131a075c4b700430bbc00c833b08f1007e00c833b08be0bbc00c833b00f225c200cc01f063e074400c8021003e17d4685401f803e171c177807906b60cd200fc0211976006400f802109ea03ac077917103720614677813b044221ea075c01f0042006427a80ef22e206e43f7401f896200660108019003e187c27d8126803300ac010810501d6006417a90de80330414010802b01d600642e190de80330084082802b01d6006412381a083eb2ec479e8ba881d707d43da401981d607ec0108019197507ee177802101d6041403c859b1072173c2ce90970cbe0d6c0fd839900c615fa0fdc7dd0b3a166c00b8029004a131c12a822f0799078e2fd82a8834323942d24127824e13a2075cce1020a00840d0831f01d6206c2c481e30042041467081a10b8e166c30e881b0b12085c18f80291216437a0f1c4c507a90686177835b19c2018c01081050cbe15fa0abc035177105560228135031504160108cfb11ca0b0201dc03b0d0d016e30a86551c8a1df201dca2f06a6286c543402182ae00840fd81f5020a0e8c65c82bf04c100860ab8cb900760a242e381fb0f32049c02d84ad057e07d4261802102aa1cdc3fd84c5055e17d4177835b096e04bc09881230f2614440d08637149a078c24582af03c6171c1ad8255073210cc2218b68851307ec0ab8799095a32e415f803b0986008417784c506b6166c25b81310f260b2414483331e110a261ad82dd05110c1e6e283f11e510b26171810a8513370c1f88f2683c72194294810b067a14c416e87fd22921cf201dc15703ea1cdc1448cb90bea00ec3f181fb0242016c177878f00f220e42588345060d00ee14484c102ae12b406781f50e6e0bbc1ad83cf212e133c03c83a919720afc0fa81fb059210c475f82631656098470a8ef3007607240f1869d0cee0a5481e8ed9044e36fa218c28b0ce609521d1cb3905050a260ab8cb90bea1e64177865f149a07ec093805b057e07d4144843323650a2615f85f90bf607d4130828908620e8a267c865107214a42c783ab08fa1c1c3b691570c590ea61d484cf174514a63ed916d06920d3450c41fb83f634ba245c33304063caa0abc247091500860ab878f00421c92274c7ad0f61133e1d383ab16f50ea61d483ab16bd122e878848185de01e223cc07921e1117e18f82c0876f18f4274438180f20cd641c83171e19055e3c784ed02ae00b2177c2ef01723a1c1db90de863341945f24307975e29f449d8bed0dba2b8a125c3fd07f6092a16fc64707021ea2160c7870b7216ec4b740c7977a352c5f884ff17b102e606380b902623062063d0df017204c43a940b98632072c06384b701722f4405c83351042437a0e8ccb921bd03ce2d282e2817302e474380f311de0cd402d81d103ea07b60fe90de83a30c6419a848b0b4a07b2079c0f303ea1632079c0c70c460c6419a82df1c4217ec160812f01e6117c18381d1209a0062183c2c702a50746114904d079902e606384b703a2031c31382bd060e0cd4302882117a211e42d28785148a02e223cc0c7043231620e8c1d1096e031a0e8c51903a1117e09184a883db388422f824883a307b418c847903fa16940e8447986323884121845f857e086a0f6c785063207b460c82d5879e0b5c84b41ed9d0e031c302845f009e0b540f6854088bf031c31183191c4217ec0978153024612a40cf845e879b188c2948584877313346eb425584aa0fdc1dc42559b7e0fc479240db80520f52063c0c704aa0c6406380db079a1b24119917088bf17741b040eb8cb203ac3ee40c781b6117c32d80c688bf036c1e6865d018d0f363c284c6818f06dc07780c687730fac6e040db8f0a036a18dc31b1b2d080e1018b5686430c842b5856d1e350c8676785691dad02e61ed80b886370fc476742d980a20f52063c31b066a031c1c340db81b6095416c86db077243c216cc0db098e095618d8335079a3d7c09885ef0641))) (q (q (ReplayFast.packedGroup 6 0x318c1d987f5028d134e016866d229d0d062d282e51c750bd60ee8de68137026c0bc811b16b1026e5ad909705ea2bb405c89dd02f22d6454787650d8e026c0ee834081370bd457680b913ba026c47a833902f22d6454787650db203e427d8a932096033c0db8cdd030a25ac09e886716ad0bd60bc8b59151e1d9436390970032277417a8341965e2a4a17ac36302f22d64547876f0dd6026c47a81dd01f22a4c2699061049e099404e896a813716b40bc8b5901360c7c59b85b90b7a2d440fc896a813705e45ac809b16760b240bc8b590136034c17a8a40813705e45ac811b02b2026c5a8817916b202f40678fb703ba039217acb3b01b205e41a08b5882f3425c17a8179068612dc5a0854315da02e432d8d85097e277447a8b3b01b20714549454396b605e41a48a9282f312dc17a81791bca2bb20bcc2f50a260d8c5ad84c316962d04606877f0e3a140c2a186470c9212fc59d8cc51f4a033c0bc88f48a87150c576856f1525150e17a84c3169602e432d84b71b0a150a2b7c2f509862d2c1948b5b0ade1b14371918520c20f640d188f5169e277415982cd096e2d042818ddd1e121dec28a86d909de1d741d48265067e25aa2b7c4c316962d6c7a58ddd0b690bd62d685b516b62904549835305ea2bb415c84c30ade2d2c5aa85030b2a232c89742f596b62904549835305720ca432d84b705ea2d045aa856f96b6185425f84c316762d2c2288503181a16c4355877d0ade399a2dac4b71681150e2a184bf16750bd630e82f48b63185417391671f310bc61788ddc8b5b00644ee42058bc21b1c138407d8dd61b3436f807c83e308140f8802c814b02943a143c5964624b40d28bf4863336dc6dc84cd1aed031e06383c306320f145e541d383a6006410445ab87e23c1a2d4c41f19d516861f584488b33402c7fd84950fee316a18cc3c50631036e1fc83ef1b81004e00980da8b1f386c040458d878e158a2c4cbeb010116163238e1e8a1b034c7a842f58b2a18ea042c015040a0214734411783f201dc08b91b3010a1f14889802c858707e41528da7010a1614286824305861f1417a45859be60854130457d983e2fb460a8d810af91436313850c85eb01a401682f5077608e42b0439d81b231541ce446981ca03e21e4c5992155045e0098029022e11a41e487cc8b0721545964437886e160c32080c08aff11145bc454f9262153c504456b87760f2c336454f81b22e92286c2c52355046608c819314ea321a267c2a5039d0cce08c87cc83bf143420781de842f01b400c8625099e0ccc2ce821700a61002076c339036e03b22a1cb4113ba2d6c35b88f48a831ba4762453d88a2185c6fe42f398020bcc5ac41d1822207440644519849204ac17d4467843242fa161c2c308cd13a67878a0c899f189410c8567226e1fa419940af80fe0a9c05743c986ba3eb48b4405580d2015207ac5471b19015604280f507920152256c073120512a61418491a0e6090a245c75900cd120602383d481070f5416c808288f31b1c36c83a888df0f0c03c4463826a04c466e445f9b760afc70842078a06081a02cca7900b110c61b0838688330a9419843c3867a06dc19e83a31322021c27d87a914f2264402cc2a500b10ede2f48e8e86eb00d41ba40ed81da020a198c33906460cc21d4c2511c5e12421d1c5470f310e862dd8954873b05044c1433d80f2046c19e838b8a8e3e7a1a2c5471ae642a45d4433d8b6600644c88a8f0eca1b1c2a38a0d126e0cf47c8854b175218245ff84af054a0c8c5e98503213242741a190ec867b1b6c4c8413f864601b41528337050604fc345433b86863552138c0d905a6154c7d4416984e205a2199c21906150c7e07c8798863b07cc502430b80da215a108c6190421008e00a802280af0d7404f835b043217347ef82271ffa072a011c02300ad0bbe1118f80821b16e45c440f78fd6043407b41f38b7227920f3c3db0272238a07dc3391bd103e6408808183ce03e418e862b0cbe0204813833f04d207cc24480fa83e713e419f885903e6106403181798fda0d72040c62b03ce0c7408d801901f2197c813833f03e618cc3b285e104d20c2c45c888120660bbc06783a50ac202042fb85f10bf214fc34a88c102f246ca0f3c4b901f2409c19f830b03723e5c0f385610ac602042fc85eb062a03840888aa90601020619f808083cf12c426e811b0c5e1d942f083a5063d02062b0853f0f8a02048d940f9866603e41e187f081f30e2c00c831d02360ccc07c833b17122e04319876f0dd61db438e87631e961dac38087650db21b1c0f3433b8c56197c31987631e96409c457807710762e245c185c116e6115c5b540f9871616d407c41e7867a079c19d8345073a377403e88fa873b2a743418ec4867b2bec47f8b7107b22a8a19dc33d11f201f44ef41e78b6a079c19d438b89720cce00c811b06650d164f0887911550cf654c85b515790cee29e8b0c866b11648e64333910222e416485ac866306dc1c6431f91023dd42a1431d83b20c2c28c85a1061e255c126428189f2216a0ecc5190616076418f859910110766185811b03b20c7419c84f9204e0a0c127830f0d9212bc0788635036e06141a1813d09ba18b43b286d906620a020ecc31d0672409c0ec828282ab04c40aa431f861e0c2a18ec30b204e0cdc141828b20e619cc187824285ef) (ReplayFast.packedGroup 6 0xa1400e860100ae158407f8691066e167c20e854700f2171c1ad8839062e3b047818e1705123b7200ec01d03f2018c142824f02921584300805701fe167c2c38315015e05b41178135025604c417d817510fe12ca0b6c315092100760fc85610c02015c03180ff00ee31c400e41498c02015c0fc856100c603fc03b864f18e2167c00d86b302920a14177816d03ae0af407f809f050a098401380770c9e077c31481ec82db027c15e81df081a0c543fc852c829307e42b0860100ae018c07f827b18e21acc03b83370b3e0af42e3814882ab38a45074149813e14842cf86b3083a0d740a4822d062a01e441c83171dba0a5477a4149821e08bc09582fb0701043e0878dab052236c2087c76106160fc41498efa81ff1944219828a80c707e42b08c710b3e006402b801b0c020a9411f823d054e018c0a4810f013e05540e1874d057a03fc0eb84a10276110c251843682ab015c3008f6304fe3d4a087c1f9021e209c134864f1c39043e35981f90ac20eec0aa8149045208f411f82a518e238b42cf8057083a098c300816d057a01dc3288433035a01e40878c14835b025c199416d80ae18047a9827f02aa0524114823d047e0a942cf86b3083a098c0878c15111601e20aac149045208f40fc8561047e0a94638859f1c461acc02b860102aa06440cf81ad00f230540b6841d04c60af403b86510866043a0d6c19f0322066c114823d10e232240b6c4f30a5905560aa81f9104e23841344155854a1b520a4c6b30b8d018e114823d0b3e1acc41a860100ae07e42b0842d0ca209d403b8e230d6601d415382a5077631c471680630bda17bc87e802d0c52044417d8ff91f5a22fc64440638c02015c0fc8561085a194413a82a50d66158403a83bb1c5a018c470835b03362002031c561085e01d471680630ad60e02031c07700ea158430085fd21fa0bf4235839f00f2120c18b883902ca38fc745815f1c2d015e2f8863d0c861acc0fc8da90b8e158402b80630a560a2c11f823d0395015e2fa85e90612405c1ae835b00ae08f44d3401d8b3e0af200dc01b067e0efc03881f90f2a00740a49175081e209a00ecf69067e006c1df8cdd017e3f4c81a9174803706b40da812f03f20cfc27d80870312377c04e801d081e006c8d9411fa32e46ca087c10f1b7a0afc709410fa3960afc70785711c0d03de0ee86eb1009035e06b80cf04a21b1436390370dca05b43ae40d789f6021c19f8cdd0312068c06b40e19e420cac73140db89b6104a066c5f70bf20332065c49b1419023623f83d48053413415582a50646047c0db83e9011a01a411f8227158e03840ec809f01b608cc19c812b0052032c28d80f7070e146432d82e510c6150a07bc11f05560fa4034823f01b60a9408780e103b2032c1bc809f1faa0aac7e984d901ee1e8c8188849075a131a065c2a50646047c1f48069047e08cc56380e1013e0aac11381d90052052c09580cb0a321e4c0aa811b21e105564318888819713ec19c8379076e159c1b04029826206dc19c8155008a190432584f909ea135c8ce8cff0d52009c01480cb0a8a17f4251851483b306dc19c813112e5038619181b701b60ce4236819f03320e1c323825c81b704c4739408da09a0c8c155811f07d20b8c11a82d7054a0c2c04685d70502036a046c11f06460fa41718a9b011a072c27d8e5881b70f3c2cf875503b20c5a046c323023e023422080db053e0c2a06dc0db064616ac08f40db811a0c8c08f84411b7a0a7414f80db1b3208a4183408d85560c8c0db811f07d2043c19c8387054a191c53087c3033235bc16f808d10360e942bc865b098e061407080cf012e0b8c8bf822904aa4104185cdbd07e23c6a12ac5bf079a07d44478316834f41c4033411f834e047c0db832304aa361a0d3c11f0646069c12a8db4834f0c2c08f832302b20d8c82681a706ea08fc11383b386423b5414e8f2286eb36f42b485711b7608a46cb41a78f361bec35881a68617047c08783231b6e0956036809a823f05641b180670cf61ac40d38323036e043c7538323036e047c033867720460564688825506161104236806f1c010c2e0db83231d55095619181b71d4a019c33a8ffb036e0c8c1ca829d15ba3a541148ea8823f043c0db832302b20d8c04f819f03320674033867b0d62069c751836300ce19ec35881a70cea3fec08f8e4d1c960a7c3cd8cc31c9d047e1b180670cf61ac40d3867504a6402c737906706a2341a087c1b706460ce40ac82a505560d8c03a843d08da067c0cc838705be043c1d983db046a08a408f825506161dc42b7829b1d6e0dd4751456f80ce19ec35881a71d2e0a7c74d42558136047e02e811f053609521edc1b7064601d421e846d0766017419c8199033e0e1c16f82a50556043c1ed8075087a11b40cc819f054a0c8c0db8339070e191c6b782ab05be043c1d9805d030a03844498401212d0ece0db833900ea10f423681990646067c1c38647030a04c41d9454394fa0f0c53543b386c60a940ac8323036e100c03a843d08da067c0cc819d14c20ce41c386471ade0aac16f808d021e061406783b31ad6150c6bc829b1ae9150e2a181a71b120a6c6c143b3883a13f410e822704520eca2a1c6ad18c61abc80880b70f72051c24783b5899214521d9cd871b2235dc6d98d6b1b760ed402180b70aa2069c35786ad0de2)) (q (ReplayFast.packedGroup 6 0x381c0bd8e9502b2003c29081a90d5e40e40988d970636019a056c41d088d014600781590a4204c46cb80511d2a0c6c051c75f1cd901460988159001e05ac0d781bd1cee014408e8e5280a3012c6cb8675063639b2025d00b04a6419c683835105c20d6476540379ff6402c1f080090211003e767812f1d2a048c72981311b2e003c25a83e923821254769803700a20fec76a8011014639dc0538685015a3b240258e0700620574215807a815b00f414982911dae0ddc765404b8262003c01b83fb1daa1314124827d00960f04054c11b039d029e39a8d9681473b546cb800f07d2145c0cc8ed10e6a004401e870d0142110476b844905320a4c20e84211d863b246968e06806f048c72981311b2e470424a8ed3001e12d41f4803d1d9a100401b905f07222db42c386750cee19fc80586f5014e381c0518e7702e2054428b84351935028e8e08493092e02dc8338665057614dc36186970da20a7c1734095807a10742148c9b1c0d003e098800f012a131c18d8178812b3b3c24781311b2e4704057400f812a122476680a308e204c46cb8037001e417a051c3f70262365a04ac489084e3b32007cecf0cee1ad40074093999633341b8837d1d960a44764408f900601ea032c1291ca500f60328ecf0146381c04780a91d2a02547668429007a1684386870b203a25948118ac30126123c264913e812b023c1fe80c10135023e0518e071b2e03fc03280a31c0e10a4766808f012a3b3c0568e9509c60304125809a815b381c6cb80310182043c05686850d5e1c0c38680a71d9a02fc2238d61083a108473b87a71da102fe29081fd099210ac049c09309e201ec7bf80be814f10a422440a38182028c6cb806700ca3b3c0518d97015a029c76480c1012a19fc37a844d0a420a443f38eca815b123c25291c11ca5019603280ad1d9d03fe0608d051cd902b604980951da6148c74a84a71c0e045c768811f012602542918e95094e381c0568ec901fe024c04a85231d2a129c70380a91b2e03047f141178a463a540568ec9012602542538e070152365c0608395084203fc37386850d02407437683df09fe101a032ced31d9e019408b8e06823f025420e84290291045e08b80c102ca365c0558ec9051a3b0c08f870d0e1640744b2902302da3b441ca842107be343420384951cee13240ca8e5282db05b42848fff1d6105b620e842909560e6476641658182043c386842b088d045e76b82931d9202ac6cb80ad1d2a0304840870d021f030408b40659d9e043c76880a31b2e03040b280651d99059601b874680cb029c7648065051a3b0a032c04d014e028c0b2806504f21d140e940659b2e0194758410f821e059633f86f5023d052687b8ecc823f0304226410f814e3b2404a828d1d86043c20a802b04c1043e0518d97085e043a08bd0391cd9043e82f8ecc81ff098c13782671d6230a476140bf9c5602fc76840c1863602ac76480c101fb0a4c76b40f78256394a060c0950b9502fe0ac815d1cee02fc6be40af8246394a03fc6011ea9018e0c4824f2115010e15986330f663fcc07b876e807f07e407c402d81a61dda00ec1f9003a158c3598e23007e01dc3008057005a0e946d485eb0a5e163400d8019223e010c08d8079062a18cc78c87650bc2026c1548063122a0f7449940639eea47644f9404380ee0e9460a8ae3175e283c5ea82b30a7900fe0fc801d0ac6180402b86510866047a016c337054a03fa00ec01d008607e401f859f0d66305400e85570bd617e429785871c46015c20e82630c02151c18b85c700c613b4328807716b2307c8a9802d0caa1df4393857307ba2f52016c34310723f4418a90730059018e2cf86b3003a171c01f8c150aae388c031864f00ee10ec13f827b16b22f541ee85d480c700fc02b8e030b3e1acc00d83170afa300201fc01d0a7e07e401f807704d2010c03c8315022d010e29f82611be500fe0fc80e50d66388c00e85570a7e167c0fc8057083a098c3008547098e3d4c36d8079062a09842e3802d040600fc11782d6807f17ac2fc8fd10602066c470402d9e263bc475e8f1b0392010c1c881e50d7a1bcc14a83b11dae08bc7f4401d8b3e388c0fc801b0d66015c3008e2d18e215841dd8063095a03fc19b8149003a09ec05780790cda076c01680b101fe0cdc03c807f085e09ec03b84ad0b0e107415e8633062a04443b1872101fa22fc27e80c1045e04c443882fb03a20d0c34d84c90eee043c75e8f1b1e3a38f477881c9007e06fa087c20303ea305c4128bd68183044418a8521083a090c09d85c901820be408740af83f2158400e807f0c02015c03180ff18e2052403b84ad0b3e02bc15e80fd83660282057c60100ae07e42b0806301fe167c3598c711c46006c00c80fd0482059460a8077074a04c45ac80af07ba055471c40fd8c02015c0fc856100c603fc2cf86b3182a007413d8c711c46006407e813302ca01dc1d28b59015e0f7477d828d1ddd03f6300805703f2158403180ff0b3e1acc00e807f085e09ec6388e23029201dc25683a5003605b415e88bf09fa03f409d819d014103f6327807702e6059460a8019062a03f45ac81750e463ec405741758bc211d45d58a5312122aca0b9c44f09ca433a057c0af171d05b615e8ae1117e05cc28784d9159a04ec2fe83150c5102be5608a5513e9007635981f900c6) (ReplayFast.packedGroup 6 0x119467b4093941a126c2768d290c7a18047b88a110b8a2032047c1f9128102060408941011e2814040803e811f07cc040cd29011212e405e8a0d010227f43e885b712920adc04789f712221f82047c60d02363cec2018f7a8117034c4d44089941a34a400d849a810312bc4f94059866e06dc27d808700b2061a03ac45301cd018e27d833f010e018c04e40658056005c104404ba39636f201ec14120a100de1a4850c801f13cc18f400d902e3c2a001c00d1d2a04a401b8d9700060c6c0078e2b0066341403040038006394a01bc00d026a3a52001c41d00063b440068e95007a108420f8e071d9a013472f85d7041a05640bf8e77001e38ac059800d1d2a000c76880370d26318c0a384cd1da6064c25384411dae0a4c14c8ec904ee3b0a01bc00f1c5602cc767800d1d2a316c7698193026a365c18d803300c2024c0258674801b003c715803d006e00342918e0700ca3b34040841d17ba05640d486af20223b3c03a80c081030204729808900eb3b3c03a812b063501d60018ed1072a40e480e800f1c560f8403a91811b2d022601b85230e1a112a040c00f1c5602cc01b852308961c34767901118b50196032800d1c0e00dc29180031da2003c7158393083e02546cb80a3003201041d284470e1a1c3c37886b1075e06a406c81590d76276a032cecf07d202040328ecc8103000c7688395006e148c20f8095088e365c3868075203a0f82032c3e9001a381c01b8523007a0ff405386af0e1a01940d44075817e00da032c159015a2f7201bced31d9e00dc006831b07de381c76a823f1d920a44765869b01f900de769809b1d9e000c768800f1c560fa403284c1006e123c25283df015e394a032c3e900063b447678395001e38ac01e83fd07f6365c76a803300c2004405386750d423fec80583e306420ddc7658291052e3b0c21c8199033a39dc72980b502b6060c25d86d7020d00de76680031da200dc1ff8d9720be19d437683b5090900de76683e91d9e3b540018ed1001e38ac01b841f00820e5438686f10a9a0ec201bc00308f63b42003c66b0a29000e0018e07000e3a54006c00f1c56058400640039d9e000c032808100ea00f4050819f1d963dac1488ec904ee022412d400380ca020401b800300ea00f41f380a1033e3b2c7f08f6a80cb00dc0018ecd07d6001c74a841d1da6148c223870d091640740328d96810300dc0018ecd07d6001c74a841d001e38ac21e840f1da6020429181a9088e05640ad87091cee16640628e52806f001c74a80031d9a00dc21e808a806f000c766800f1c56023c01b848f094a3b3c72983eb11fa02be7b78fee806f3b3c0478007001e00dc6cb8673008a02bc2938c6d09b64492057c0371b2e0114339808f000e003c28b8c6d09de2b9201bc0031d9a0e4401b808f09fa001c74a800f1c560104201905f16da19d47fd82531586185c05785210a2e39dc05a815b0e66051c0c186611e72116415985371f0502be0018ecd20be19ec358808f00ea00f405780a0811f001c74a80031d9a022e7698523010206a40ac86731b2e0fdc245908081033b3c0018ecd0d5e40e482f8d97203a3b4c032c0bf158500de00180a31d99001e0038ece80131324633400780ca001c0018ecd026a365c82f8675201600f462d87d31da5001e0078e2b01660192001c00f1c56001c70380091d9e00340b0815f1d2a39dc09a8d970636000c33a81291ca616640ea8ed2800f0e64217804d000e00dc25e83d6806f001c1fd803d085e175c8cb822b006e013401e842f011610f48ad90e0806f10bc87b4007807a10bc2eb804d01160e641e883d30a8e11c40078e2b006e365c01981591d9e098c03a83f100c219dc7f2869d01be02c400381f103ca3ac201bc04d007a10bc2eb839907fa0f441e984b9097e1acc0fc808105e5003601b800f1c56003405980f6801b003401bcd97001e38ac01c831b006d003604783a5001e38ac02383fd026a3a540958e531d9e036c7688399001a002406e400d80720034416841d1ad9037603a85210a463b4c21e85171cee0374222809a81bb003c7158039007a01ec0a285351d95036e01c8421072a01ec3b486850d021a3480886670dda03747f782b50812124c24b85391bf9028e1f58ece811f3b340078e2b00723b3c21483eb011d00de2158a1680130e642478075007a00dc1f483fd07f63b3c6cb8ed51cda029c33a870d1ff60f841f280090642036c21f8e53094a3b4c051818f1d2900de07f8d97095e00da07fc0ff1d9e003c71580390732123c03086750cfe3fec37a83e10012036c72984a51da6028c0848e948147003c71581610a46028a084c48f07323b3c07f800f1c5600e4030867f0dea19d47fd83e10012019406dc75b1eda1ee462d8e771da631f406d40379942381c07f83991d9e123c02383d1083a003c715813502563a5472984f1006e1a0207fc399091e003c71583e90636011c6298135095e0f447038e95025610742788e530d0a40447f740c19ca602cc62d40bf892a03da05bc3ef013502be0078e2b0326066474a8e7702b606a204ad05f0eb216a2028c36f0201003e00781311b2e1484057831b012a3b342448051083a111c053870c80a302547668051001e148401e8bdd236e381c1cc8e6d1da219fc2108a34815f1304007409580a2003c290809520be1d64675405180a2)))) (q (q (q (ReplayFast.packedGroup 6 0xc5419e86010bfe180c30280c117420364496406780ce00441f88d0080a701cc06380530286053c131822d0c0217fc05480111a1233041328cf28287014c0398143029f0c54348414380a608b400880730c9a031c14181430bfe046c4cb41438022342414985c71a89014e00880c700e6014c12686010bfe16941f48587196e050c642867f0dea004467c860105260a442248f511dc9050e30085ff0b4a32dc1f48c850cfe1bd430085ff181e16e422440c780e6087c1118d1d023617fc0e8405380a6087c61a405380e6014c625811b0bfe18040088c31181e18143268c2722860a0c34882ed052230e2039c0c700e6067c008814f018e15943268d35151a055c68e821f0285053e0c9814f018e067c12c828d19e5067e2ce822d037e026a0c9c0c700e5055e54684010135050e1458cc1100e00d40308d3d0d3e050a0a7c0c7002234246188d0107e2167404d40c7829e0044063821f19f1053e00880c718620fe42b28cb31d1219f410c86ef02ad031e2b280c7008208641f4814f02af164c2378590829f1b8433f8066818f031c04d83ef187d031e10c85ff0c0a03042b2820b0c02031c8ab846f14d618c43b186cf0522442a063c3e90022180432685ff0c0a164c60787491ff630d410f8c27018e450c1458c3f100e1e6c62140c7984e154461e40739896014e1168c3480930fc404d404187f2026a008c0110136012402087fe809308ec68a823b047e004404d83ef1a390106020823d1a290106008809b07e201040248c4b04763472020c0b700231934020801100a601cc0f2826880e7014c02080730f6e3392029c04100e60044112823d19be0a546794041808208f42ce82290006171c14e8d20809308f411f8c3480830124029807902360102029c6010bfe3902024c06d07d21934322832300a611b40d8838706ae1304024405389820c8c68e806d0c0217fc029821701a6305468a85690b8e3482029c2ab054a031c61a83e900ce19fc37a840100a631f437e40538c0218140298510818f027c0a7864b0bc6177c2f285650b02431410e8441177e137c0638c471a8234c465e81571a71012619182ab054a0d8c0a7864b0c9a19142f2846d03620e1c3f38a23032e04ec27080c71952311c64a81a70ee605640248c5c818f18042ff80c6829f053c11282291a3a075461a8d1507e612d404d414f8bc6053c0c9809b03aa067c19181c883ab076c0a7419f83be07541af819f0336097a0efc1df029e178c2ef823d044a16020f2c2351a39077e0ea8d0f0bfe01e441c41db8bc6177c113823f0b01076620e84f083ab053c2f38219181507462e383171a41053e0a785ff0c0208fc11e82350b4a123c65b8c35006a0fec68a86c11a25053e30085ff03aa133c25885ff0c02053c2ff860303aa0a8430086051a3a07445d08a0717ee2c9418a8a6d19c624bc2ff80fc83a3347411d8c4b03a217fc30181d5054218145d780c12286300459985b90b762e1c15f831518c229f40438ce31275075608d85c71a8a3474112829d19bd074e60485c11821074666082311a39072661a81bf87e234520dac6d10ef62142059ca31016617ca0d9c8f103460d241d440df8cba015c06f41af823600641648088835b27f4057891e833b006404441999f5e22f2093c127128105860b0895a825f382409786a71c150656120823f02a5064e2ce911a832324b404482c9174103de86480f6830707740c1402980520cc20c1c31d13a2060a0c7c11b063e07745188183922e29a20bfc1dd003205e20bdc5b7126d05e631588d10181026630b882e812f025c04c851c82eb02ec8a540e381c627f20b9c0e5098d022e05d876f0dd61d94363817313fa275c4df808b117505ce59788c282db0d3415886eb0ce20d9c1478f7682d70d0c1d4416588c20dfa0b0c5b715bd057e27980570fc905761d08aac82b71e942a54151923605268548b92828f07e406d414583f211a2074c0f9012b44340748094825f3824475826b1d69049e4e88126823f3c7c2b68f16823b021c5da4063819e018a08cc0190181045e3b286c7021f0b4c0604109859a0302061c237018503fe77d8f0706ca3a9207ece41236a006c87840f787aa013414540e78b16026a071cb2f159d037e27a88c0811b0e6c04640dd8322046201cc0330071036e3aa858e814715ec05140c58af61c62011c027004503060448a0e817f416c4ac85f51fb6190c65391b30bd20c12024c049065902ee0698632816b2cbc12880b383ba033c3aa8588803b07e400e80f8815f0b245cc40758bc21cac03a40ad9cae2b3a053c3532269028e27b80ba813b307c1a48b3280830c5468e4039807201046a9409598e203e2049ce550cbd023e3008dea811706941a383688113032c508808901160e9404940899422046c54787631e9602244fb845721d2023c4fe408b9422046c54787650bc22834694808113de0224274859713ba0b6c1d389e50036169c0454093811202047d3866f05b500fe00d803e8117284430489bb011227dc04089ef116e0504611872d0e621d9c36f862f20a2022a047c4b113e502266948089011e03e2044c9bb011226a415c811b141a284454783530eca37847a840899422024c4fe8a0d1376046c3198089116e126c3b786eb1a521f441ec89d3010a038c1aa811b0c661d8c7a58a0d0c7a34a460690a113e6) (ReplayFast.packedGroup 6 0x21c0128cdd031206dc05f814e804b264425e819d08de02ec3b28087067e1dbc37585e10a8e18ac067845503ba1e541508025030e04e42608092804b068c0dc81b7004a0dac5878fb3160d022e07d802c80eb137c01640398c1a0cd2012c07501761d9436381150c56009418a846704320abc8b98ff9026a086400c824303ba0422012c037015e01d400c84af01761db438e87650d8e068c012802d007207740718c97011500e60578075006e0c540568077063e1fec06e81c2804b00dc05780f322ca0094056807700ea006425780d300720c7c3fd84ed0a3d00e60b3818d022a0c5417088330fd2030c11184b50f1e398471d8dbb1d0a02941e78039060503ce0579165191e01d2057c0750c560c4425a809b026a03ca012c0ad00ee01d425780d3006e18ac0128d63054a12d42d280f703ce026a056c019095e01d405d87650d4a00dc0d180ad09fa404c016810d015e057428089fd1732247c06c816882bb21bc504410d81761d942f085bb021a1404450894b041e25ea086c5bb01761d942f086c713fa2e641388896815b068c01b8075095e02b2057c85d113102b6069907d13fa02bc32981ac806f00dc03ac4b5007900de03a8b4f037227f456784af173200dc05d87650bc21b6436380d3036e068c08685bb0b72057405681ab00c6211c57a81b316ed0576363855301c504360dc8075034606dc0c94075834612bc0db815d01761dbc3758075021a203c593410d834602ec3b6871d01a641f427e810c80eb02ec3b6871d0346034c83e84fd00ea043664b9013005901d60db80bb034616ec3b786eb00ea203c4b44075895e06e406981a320fa13f4315807508ca12d4644407581761d940168075021905765838815017500de5a780d3036e06e425781a30c9e01dc0be816f033216ec056819f12be250c0ae803712f502b64c380ad12c1067e05d87650bc2034c0cf419981761dbc375819901761d942f080d30326067e83e84fd195e00b428081ab1f8606820cccb07090e0da20c9cb1b015a2fe20c3c6412366329c0c3411d8c7e106206fc0df023a1e620c7c0d91121045e2798116831702ec04a40cd819a1f120bcc5bb174105d64a480d912f1055e6bd84cd1b91018e597825103ba018a008c0110e9903ee00880fa82a30044123414f8022062a0a4c0111cb1050e00887c6827300447ab41378022116a099c0110ee904b60088a44824f004437f411780223dc206ac0110ca103460fc8094817300f406880b9017a12bc3158019012a077406785d310ea045c31640d1807a02540ee801903f2049a05cc03d007e409c01e809503ba006400d8178812b00f407c80b9012a00f407c80b909f6006c08d80190c5618cc3b2911101a242bc06040d18db201e419c862b018205e44cc8161036e061423c813d06a630b4877826d129d02e601e84690136006401e811b0eaa02e431581750ec63d2c3b587010eca1b1c0fa910901822ea45d3890d1762294429982730aea03448598f8d01aa3ed42b98b8d038e0e5c33484b108ba115c5cc40b9803200f408d8755221218b43b587010c5603041648937118e084449940b389da00b201ec07921be02e4096803d0786212a01ec3c3007a2fd40598137026600b209bc0b307863e447d38763065e2b52099cfa70ec63d2c304850108ae0a7c32b412d80b200f404d83c30afe2fd201ec03d023602cc27a81bd0cba0a941c483430eee13f4296411d802206f432e8337023a3d5c0438837194e410c88291b281670f0c608403d81660f0c05c811b007a29bc158860f1f7212e42a7403d8022046c19b80b3078602e40968247005a04cc54785f30eca1b1c36c803d09720662099c011016604b419b8133048e00b42798f7116c60f0c08d8a1f02820e0c64c8241191904ce1e1818e825b046c1e188c512560ac454787650ec63d2c00886d90c120cdc12388d5005a21ac76d83530fe616bc26540b381720f0c50240a9a046076203fc6210c75019e16b809a80a7196c19c807f0bd2401a016c05317c600b4033897f00362322033c26321e500de8298299006d00b6033802d17d902261d5809a805b246c01681af172501ce3b786eb0eca1b64830828d22dd00b625c8bdf0112148416e807300ce2fb40698bef0a0e0a7c016408980ce2fb400c8089095e019c0a88bec80cf00644fb84b700ce2eec56481c501b2246a039c07301522fb419e8be2815301cc5f680a914be246c08d80b3029102a600c89f680e700644fb84b700ce2eec52f815b1235019e25f8b9280a716cc5f44011802204e4029401180ce026c00883ef1a2900460088cf900a6347411780c680cf014c03383ff1a39019e0088cf900a618042ff83fd1a260a3c0018221196e154408d8c0e80c305c4467405380ce014c063806700a602a4039812d051e32741918061006604cc632406180c219fc37a82912102333c66d831518fd04b609b806700a6031e147800280e7014c0398c2a8153019c02980a9051e30aa054c05307e23354039c28f00cf019c008813319f1019e0088c690bfe180c302806702aa02a40088053198e1914198801119f2192c326829b19fa33a45904067815200446188053198e019c33d86b10cea402c0398159018e004467c8fa7025a04dc3b18c7719463d2c14d81a9181a3fba063c60108de3042054c011062a33e2039c01119f2)) (q (ReplayFast.packedGroup 6 0xfb404d40f787ee026a07ac3f5013503ce1ee809a81e313247e9402d89c200b2074c4e50059038e273802c81bf103c01640dd882200b206dc14d0059034e285802c81a3119401640cf8c7a00b2028c3bd02c9013e02780508107020c1e740c989a21cc438986df0efe1e0205fc6391d4902ee28084ea813b052c016400b8016027205cc00b02a902d60058c14815b002c44640a5801625c204ac00b1b01024e0058316810f002c6f7408180162f5203ec00b166501e6005893a80df002c600406d8016307a031c00b15c501660058a7c80ab002c5d7403f8016306a01ec66d1f9500de00590f0806b002c0e74025801646d200fc00b1c81007600580fc8023002c179400f82920ab2005c00f007a02e4005801d001e11a4008401d8022003c1e3910701761d9436380190c5607740ff8093019e043a005c00b204d004686f800b80160c7c0fc87988017004400784b9006a02b425e84af001607e40f5831503ee077405d87650d8e026c00c80e3003e241c00e866d15c2119c012810501761d94363876f0dd6034c01b8b2f059a2aec56985d900f900de01b8025006a00644e686d306d60a44619401f801e02b405d87650d8e1a9401a80370032009406787e105a61e3c4e688b313721d5c016401d801607dc0f5800f00220c34056890701921fa2008c00f097202b418a800b03f2077405d87650d8e00d401b8019004a01c4037879d0f960b4c6b187d48017003c27b8e1d00160044113822900b1004600780ad006e007401284b9062a12f401a805501a618ac2d2824d026a0f14754400b801e02b418a8055003a12f4315800b0b4a0912005c00f015a0c5425e8035095e015401f801d01a6026c012862b0b4a347c0058f1923321224008801f0d720d0202ac00f003a02b405d87650d8e034c01b8019004a08643c18063055e01543368907062a033c091813104860b3c17d82a10676273202ac055001d018e00780ad043200dc18a90b7217e066c1ae4059801e02b425e804381360c54171403f80b200dc12b400b801e02b406984bd013613dc18a8055069604c4095848d00160854438403580f216dc036803f001e00f405c80bb0eca1b6436380370032009401a8043139a018c4b1404380da00d486f803d007e003c05c80d30032010c040403580da00d203cc06d004a3022039c1d3180d01b6007803f01d207fc0f783c701e2024a01fc799007e409a01ec4bd001d00de01e80bb0eca1b1c01b800f003218ac0b080b521bd016625c800e806f00dc01ec0ad001d00de19b82a501760c3c3b286d9007a07740ce82830952093c839812506861d7401b403d81761d94363800f003200dc5978080806f007401ac02515a900760a2800f801e18ac01a81f9003a02fc07c8121062a00dc16184b10cbd00de007803500e6046c0ce82c9007e40cc48a800f006a1acc26e81f9028e062c3b285e100e6067404d80bf062a11447ba83a51c3214bc36182cb07d63ae201ac073001e06740128095007a02ec3b286c70db203440678035010e3374031803718822aea01ac073007a02ec3b285e1004a016425a80351eea2f2201ac0a5007a00d402c807301a2033c03c831500da04ec01290a7020611cc25a80d3084e081c5b240a5804a304203cc03d00b212d401a80bb0eda1c740d18427004a2df40528b6e80b300d404d802517ea00942bf4035812a00f405d87650d8e003c0ce81b9006a0b4c06784d4806b025401e831500e606e400780df01a6098c0ee8059006a107404388370f2a337422f9063045207ea01ac3150982034c170862b079e01e47888db30b4a00d402f8565043219d40018d3f042501e605d87650d8e130404d800f067e13d406f86d901a6067401283a716fa2bdc0d98a9e80b3025400784630f3100f603c803d012a003c00c802500b2060c09f409582360064012819080e7003c315809500e607e400e80bf01f2048418a80db02be0b0c26340db9762003c03980bf0d66036c0fa850c81b72c1c1a48ab0812b003c0128147174101ce0128ba0801f046c03980bb0eca003c0ee86c7033a2cbc0b0400f9332437c007862b01b602542b085f70bf2037418a8c6b068624843bb40dda1be03e406d800f0c5605ca04ad0df01b603e4007862b02e6437c07c800f01b644441d28751005a13b405d87650bc211d422791ad0ad60f2c4cc862b024e1f1464484fd1d22059a039d0df02fe0252007c9990236437c0ce800f012a07744208160801f0584039830f1332046c54787650d8e44440ce8b2f2376077400780dd0db21b1c19c81bd02d62982039c99902362a3c0ce858302c20acc03940dd82f6227a04ac0db01290346819819c817f051c06840b5816a0302057c8b1121902b625e80b8814b32045b2407d81761dac38080d307ba00e62b9829d0aed00961d1819d08de02ec3b286d90d8e26442d9802500c62b7a012c0250a8e35ca012c5b3033a11bc05d8765004a12bc1028ba8804b16cc5e9802508de02ec3b2819d0db21b1c4c885470b662b7c0318d72804b11bc0ce838b017600942d987631e961dbc4c88adf00fa03d419b8151039a2ffa012c19d08de02ec3b286c70ec600b41a78b2f004a152401c4025804a12bc0b1402588de02ec3b2802d0bc2009404d912d05d5024e27b91af001500962d98025097a0d140ce402588de264431584fb067e) (ReplayFast.packedGroup 6 0x7600580170072161c2cf801d01b21a643a085d905621554535401d801612dc01a8055001200fc4994015801600a432d8cbf096e00d402a80090032005400e859f113600fe05787150e422454228861701e60ba424c401d83ba005c02a8035003a00fa00ac1dd003a01140278014808b002c01c80d90f12176c8ec871f0d9a152c38a865b197e005c02a859f008a29aa00ac01700aa002409d80150a21013e095801700aa00d401fc5110f9e00fa014c00b0cb632fc25b8017006a018c02a80090072012c5cc892500ca167c8038607003a01ac23e87150e42013c09d810300e21a640ee85110f9e00a2038c01700c6015401c85db0562295c211849c809f002c025803500c62e6425b865b197e01942cf801d00d611f438a8721002e401c3cb860700120d8c49280550072006446780150a2204140ee804f0d3202c42ed82b114ae108c3c5849c80d70e9401f406580c603aa029c2b1004f42f434c401d8016196c65f8009003a014c7af85eb00ca054c119855d004e2272032c00b003a014c004865b197e22d400b8055003200d40328691044e08840978175113d019600b8055001240c42e68a7907661f5449940538096005c11f8195045e000c163828f1d3d0076098801d1c7608fc11780c71c65007605b8e38802f002c00b804b1bca196c01a800900a601942818077074a00740d1852519a61ce41a185e1070a3dd44bb401d801601c400480170cb6168c0358de5006a01dc009801d0f1a0c4c00c8cbf0ab20bdc155836d0faa227203bc00b0cb6168c033806b8016379432d8135197e437a00bc00b00e2196c2d180171c6e026c71c40178016196c2d180711bca0c4c0048035079e014409a823f00d6120465f8585002d01c6005865b0b4637940048019006a233c16c800b098a04c40334065801200e401a8bb101b224f2029c00b006a12dc01c891501b22e32025c10d001200e401a8b9901b2249200ac019006a0052013c039003200d406c817902e9005600a8027020101160f0898f10e62542004c1b7001100ee3088613179900ae2818bfa801f167c005400980160ce432d838d001201bc1198235006d002600583390cb60e34152800b0012196c19c8387071a003c02280ab026206041b9823f00e2028418990308053002c2af8f5e801f002c037803521ca003c2cf8de50a22008e3e78022801f01bc004803505a9002600584c5001601dc27d83390cb60e341c38019006a03b401480530102027c0cb87ed026201e40078235041201943c68008801f002c32d802906720e1c040819709f601e43f68131013e01f4872838d006a003c114821b00561f3c004c0090095003e00584fb0cb60ce41c380810fda04c40cb87a921ca12dc26181bb005201dc1c68085085e00ec007811b0cc610142b8841a810b002c27d865b06720e1c04087ed0262065c01481208103002c32d807d067210c203ec00b0cb60ce41c684fb062608fc0e58cb080f3002c32d808a80ef002c32d811d027101be262800a80ab439400540398016439400c803513de01541d2803900322814036c00b200e167c85240558032018c02a89fc80c7130c005405580aa016600c8a1080ab010400c80550a8227ca02ac01909d100e600584c50016006419384c313fa00d44f7808900b2166c0058019064e00d44f78089008227cc22884750e361c0402a8a0b0c2e03cc298803880b3002c01a801913de01044f9865b1f0a18ec5088a0b0c0e015e281811480ab002c00c858701ce3e1450540519aba012471c4041896e002a01fc03f008203d405b8dc6807f00fc6e6809b1ba5012e0258051008203d40ab4051808203d46e5404b821203dc048403f81ee0124797403d9e26026c78d403b8076372c04d8dd0807703dc0248f2c806f03e46da80f900823c6201ac4bf00150096005861d0b2a412200fc03b0a52042c40e401d95c2063409d40118b36002e01e8025002200dc036800b095e00740404011801612e400584af010201b40318055003e012c01a806f00b220fc05d80a70022068c09e883700f1007e00584bd006e02b4008801f0016006c05182b7007e03743f0403f801613dc70e80bd00a21f8201ac03f001600d40524055897a002a025c03f0792007a01fc3230016171c04984bd004a070400583c7018a039411c804a807b12e4005c0250016007a00ec06300de01f406b809505e1002e08c803d003a01e402a803f00c60504005818e807f049401b807700ae00f400e80b31876018c068807900aa002c32f818f01a603ea01ec03700da015c08b806f0032030400e807900aa02b4092803f0172018c04291bb073a1b1405980d11e96023c05a8087218e349c27e834300ea037401e408f81a214ec04781430ad603740f140b98d6601b400e80190172171c04381f91be60a943488323048604c471e412580c6007404080550032030405c81c482430c640248f171d06133478a411b979a141443e40f9816e01246dd408f81a2023a025c0b50b8e024c11180f900950456079881c81af018c005801900fa035c060403591ce00d200bc1e9002e0e6444340f99e2603e478d410d89860432087c089050d043625c810d003202e2086c65d09ea06f4296865d005104266ec83b91afd04160828049016e363a082cd8b00823aba07ecbcd01ce2f2207dc13d0059026e1f5809a81f3))) (q (q (ReplayFast.packedGroup 6 0x1bc0048043001e00d41e7841d004e00040458087026e088c1148d511b2214246d5400180120b846b590671aee01bc01a83cf083a006409d82d9119e041c0ac8171000201ec6a84007800601dc09580090fae030c113822f00fe0094415801e800b01bc004807110a6025c05087e7022629d417f87d7058a00140348227045e134c03f8647000e0e6401e8293005100166de829f1b61000e2e38005003604ac11c822100060ecc5e6829d01c1006e002800900de010c6de823500550016004806f003600140218dbd04520082002c0090256089c11f800310e20bec03f80790c8e00b41d9811b1d763c7c0028f16803701bc00d80231b7a3c04095828f000608bc79180e101f9008e011802b852636aa011c02302560092014ceff01ea3be2012c00900e241cc0eb83008047007c004882b00fe08bc010c29d0005007e86f801b801201c4037800f010a010c397812b00d204c42ae82ff00fa01e40664015801a2b8407884fb00e9003609080e2801300240958063003600340048041024604a46778015067e061427d8798802b00240918041006a01bc00d8019002a007c0448023004227f45e1892514ca114416040238032284449e80d900a1008601a80150082002408180190042008c43489f28047184c228850320d10086004812300a1007e0408bf480370024095800d03f21d5400780ee801b003400790de801b01bc004812b006d00260378029001e00340048025044200da006c01b00520024110800f0006007c010802305360032011c03900c600aa010c01f0012006c110803900c600a400790310b9a0ecc015401f8052003c00f82c71e3e02dc78b401f8052002400d8135044208cc007801f0ee20ecc025868f01fe02dc785401f8012006c11080030052003c784811f0d1d006e014800f006d002601a8029001e158c1d2855d0a5e1d5401c801900122ec45088a7f012a305a004c0290eaa003c86a8511026215742b1804700c617ac01f864700421cbc2f88035025a3874066813d0f8a19241d285f70072123c309801f0036024400a82451eea1c547a587290046036c41380df00ea13f40048656803f00a43aa800f21aa1444098855d0ac6011c2f5803f0c8e008439785f1006a04b470e80cd027a1f141d2852f003e00e401d809d0a0a116489a80c9069a289201dc019002a3dd438a80cb115202640b0401f803e00860148755001e43540108562803f00a400787550072018c01a801f00ae144409880690aba158c8ce85f70bd60e9401f8f750c8e192438a8e1d0e52033409e8023009603cc30b808f103a46cc27e842f00e900e60328041007600a401c875503ba1acc00c8a5913e625f415190d0807700e401486b3133100e601c8041179900e603680410052003c00c8a5913e600e42e08bd280730ac41a690771a060bd402d4029808201140318059010600a4020803b00de006401c89fd17f62994158810f17e900e601c8503009e03cc40e87bf01121c44535877f21b9013e603801901123dd438f8a0b02da29c201cc0390096140c079809300a900e60358053009e00e204ac2b10a79024e044881c810700d4479405980b201b60208bd680b300d453f8bb100b20ac4037806d021e3042036c029182d01960208064809f114400c853101123dd40278e790e2900a60378799006a00a486f806d002200fc324864707ce45d41d2878d00260e6420185d11216020c3fd87c90d9604f406f8e9911e5020604a8054805300a40208081012602564968a6b1792332460840939ae601047c88f9f0b6633245e9402980c601bc01a8a65008200644fe8b9918060ac40148bf51786022464981b4805700ac60b4087810e0bea048c221044e1092011c0231f25002e2c380910092002a011c4ff0a0a300a00fc00f03de008a004c009003d002e05f800a81230804005407f80fe002a047c0090b05022e004886c810f00248b240858a26002a040c0091b1901f6738800a80f30024831407780123eb2038c621001501b630e800a80d7002458e406580122c3a02bc009160d01560048b2280a7002458d404f8012274a025c009165100fe31d800a80730024519402980122c7a013c6370015005600a890c803b0ca40054017801600cc2cf805f079e02a433b40158016130c5d88009160e2e640d2801505e22ac200ac041171900260058325001613140058063006a00245cc8015034612dc00b8a51171a2ec4669835315610026005803f200e17ac2cf8015001200740d184b7002e018c01c80270052249453282b1217a0b42014c5030a4a1ce435f855a804f002c80385eb0b3e151c00b80090072245452c82b100520e94013403f801612dc01f804582c62f2201fc01d002a068c004803908a200fc28185250e7217847ba8e65011224b201fc01700c6015401c804b17ea29945fd847710e61c5200ec00b003a12dc00b8055007229fc60b8c1117ae0ac430c80890a62127a00ec00b002e002401c859f200e17ac03683a5127a014c53f4015801612dc00a83a5003a0224014c009002e00e4036892d14d6056c5e4401d801600d400a83a50cb632fc4bc85bb00da2e8200ac00b006a005432d8cbf222100560058029096e01540048015003a3d7c303803f1266245402b893c807f002c0148015003a3d7c30384b7002e015401c8699056229fc538805714b1) (ReplayFast.packedGroup 3 0x3974170805f060619d474186ed082e3c5420585b300e5001e004806f0092397401a82e1000e002c18180791d05002e009878d0092017400c802f006600c41ea808d0f3e014470780610019001e0378049053e3c1a002c06f00ba019a001c00100ba01bc033800100de0124094812300120444089805d0086003c01a83cf0016014420e902b002e19d470786ed009a10bc1ea808d1e2a0e3c20383b5002900060048071006a01bc00183b50ee2033c002809f087a001c0218db500ce36dc013800f079e10740598f7f0e061c1433c90110d461a240008123025235746c3837b09e235dc6a8804d026603540bb8acc8003)) (q (ReplayFast.packedGroup 2 0xc03780110085000e000812b001201c410c801115410006020806f0002012400185c71e35000e004806f00020174021800f006a000c0028013079e1e340248019000e0ed4059800b005e00cc01883d5011a1e7c0288e0f00c203a2005c001001201bc02e8043001e000c0028007076a00d41e7841d0092) (ReplayFast.packedGroup 0 0x7403180090002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27915 : (runProg 6 (evenMask 217) (s27915,get4 s27915 0) p27915).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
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
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 55] [2] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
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
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [57] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  intro h3 h23 h28 h30 h40 h46 h54 h56 h64 h76 h84 h93 h99 h108 h117 h120 h127
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u104 := (R u40 Z2030 40)
  have u44 := (R u108 Z2242 108)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have good : Claims4 f s27915 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4410 u56 56) u93 93) u120 120),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z907,(R Z5402 u127 127),Z907,Z907⟩,⟨(R (R Z1867 u99 99) u104 104),(R (R Z5850 u56 56) u120 120),(R (R Z1867 u99 99) u104 104),(R (R Z1867 u99 99) u104 104)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6936 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z290,Z4702,Z290,Z290⟩,⟨Z1119,(R Z5508 u127 127),Z1119,Z1119⟩,⟨(R u108 Z2166 108),Z6232,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z3372,(R Z7353 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z491,(R (R Z5009 u56 56) u120 120),Z491,Z491⟩,⟨Z1391,Z5609,Z1391,Z1391⟩,⟨Z2404,(R Z6506 u99 99),Z2404,Z2404⟩,⟨Z3663,(R Z7696 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z699,Z5292,Z699,Z699⟩,⟨Z1652,(R Z5746 u127 127),Z1652,Z1652⟩,⟨(R Z2663 u99 99),Z6779,(R Z2663 u99 99),(R Z2663 u99 99)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4466 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z999 84),(R Z5426 u93 93),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u40 Z1928 40),Z5960,(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u121 Z3048 121),Z7067,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),(R Z4936 u127 127),(R (R u71 Z333 71) u87 87),(R (R u71 Z333 71) u87 87)⟩,⟨Z1182,(R Z5537 u93 93),Z1182,Z1182⟩,⟨(R u108 Z2219 108),Z6304,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3445,(R Z7437 u99 99),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z575 76),Z5037,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1436 76),(R Z5639 u117 117),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2454,(R Z6566 u28 28),Z2454,Z2454⟩,⟨Z3716,(R Z7767 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z754,Z5318,Z754,Z754⟩,⟨(R u65 Z1704 65),(R (R Z5776 u56 56) u120 120),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u84 Z2708 84),Z6815,(R u84 Z2708 84),(R u84 Z2708 84)⟩,(R Z4108 u117 117)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4540 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z1016 84),(R (R Z5451 u56 56) u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u71 Z2023 71),(R Z6004 u99 99),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 Z3198 126),(R Z7145 u99 99),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4956,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1271 121),(R Z5557 u93 93),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R u76 Z2286 76) 108),Z6394,(R u108 (R u76 Z2286 76) 108),(R u108 (R u76 Z2286 76) 108)⟩,⟨Z3503,Z7538,Z3503,Z3503⟩⟩,⟨⟨Z609,Z5197,Z609,Z609⟩,⟨(R Z1547 u93 93),(R (R Z5677 u56 56) u120 120),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2547 121),Z6702,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3782⟩,⟨⟨(R u76 Z803 76),Z5340,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1750,Z5796,Z1750,Z1750⟩,⟨Z2836,(R Z6849 u99 99),Z2836,Z2836⟩,Z4274⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z4622,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z5487 u127 127),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨(R u121 Z2117 121),Z6094,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3317,(R Z7255 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z467 76),Z4980,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1341,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1341,Z1341⟩,⟨Z2344,Z6448,Z2344,Z2344⟩,⟨Z3613,Z7609,Z3613,Z3613⟩⟩,⟨⟨Z663,Z5240,Z663,Z663⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5716 u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R Z2611 u118 118),(R Z6741 u99 99),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3854⟩,⟨⟨Z882,Z5366,Z882,Z882⟩,⟨(R (R Z1787 u3 3) u39 39),Z5821,(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨(R u121 Z2950 121),Z6886,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4334⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4418 u93 93) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z915,(R Z5407 u127 127),Z915,Z915⟩,⟨(R (R Z1894 u5 5) u39 39),(R (R (R Z5857 u56 56) u117 117) u120 120),(R (R Z1894 u5 5) u39 39),(R (R Z1894 u5 5) u39 39)⟩,⟨(R u57 Z3019 57),(R Z6972 u28 28),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z294,(R (R Z4720 u117 117) u127 127),Z294,Z294⟩,⟨(R Z1127 u118 118),(R Z5513 u93 93),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u108 Z2177 108),Z6248,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3380,Z7367,Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z515 u3 3) u12 12) u15 15),Z5014,(R (R (R Z515 u3 3) u12 12) u15 15),(R (R (R Z515 u3 3) u12 12) u15 15)⟩,⟨(R u84 Z1422 84),Z5615,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2426 u15 15) u39 39),Z6526,(R (R Z2426 u15 15) u39 39),(R (R Z2426 u15 15) u39 39)⟩,⟨Z3689,(R Z7738 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z703,(R (R Z5300 u56 56) u120 120),Z703,Z703⟩,⟨Z1656,(R (R (R Z5751 u56 56) u120 120) u127 127),Z1656,Z1656⟩,⟨Z2668,Z6784,Z2668,Z2668⟩,Z4072⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4476,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1003 84),Z5431,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u40 Z1937 40),Z5976,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R Z3069 u127 127),(R Z7088 u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u71 Z365 71),Z4940,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1222,(R (R Z5541 u93 93) u127 127),Z1222,Z1222⟩,⟨(R Z2241 u99 99),Z6338,(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3456,(R Z7451 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u108 (R u76 Z579 76) 108),Z5042,(R u108 (R u76 Z579 76) 108),(R u108 (R u76 Z579 76) 108)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R (R Z5644 u56 56) u120 120),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R u108 Z2486 108),Z6592,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3733,(R Z7780 u99 99),Z3733,Z3733⟩⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u15 15),(R (R Z5324 u56 56) u120 120),(R (R (R Z780 u8 8) u12 12) u15 15),(R (R (R Z780 u8 8) u12 12) u15 15)⟩,⟨Z1724,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1724,Z1724⟩,⟨(R u54 Z2723 54),(R Z6822 u99 99),(R u54 Z2723 54),(R u54 Z2723 54)⟩,(R Z4118 u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4550 u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z1020 84),Z5458,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R (R u40 (R (R Z2053 u8 8) u39 39) 40) u56 56),Z6020,(R (R u40 (R (R Z2053 u8 8) u39 39) 40) u56 56),(R (R u40 (R (R Z2053 u8 8) u39 39) 40) u56 56)⟩,⟨(R u126 Z3203 126),(R Z7192 u28 28),(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4964,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1288,(R (R (R Z5563 u56 56) u93 93) u120 120),Z1288,Z1288⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,⟨Z3566,(R Z7578 u28 28),Z3566,Z3566⟩⟩,⟨⟨Z629,(R (R Z5205 u56 56) u120 120),Z629,Z629⟩,⟨Z1557,(R Z5686 u127 127),Z1557,Z1557⟩,⟨(R u54 Z2567 54),Z6715,(R u54 Z2567 54),(R u54 Z2567 54)⟩,Z3793⟩,⟨⟨(R u1 Z817 1),Z5344,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1756,(R (R Z5804 u56 56) u120 120),Z1756,Z1756⟩,⟨(R (R (R Z2874 u87 87) u117 117) u120 120),Z6857,(R (R (R Z2874 u87 87) u117 117) u120 120),(R (R (R Z2874 u87 87) u117 117) u120 120)⟩,Z4288⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z4646 u127 127),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u54 Z1080 54),(R Z5495 u117 117),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u121 Z2125 121),Z6126,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3323,(R Z7275 u99 99),Z3323,Z3323⟩⟩,⟨⟨Z473,Z4986,Z473,Z473⟩,⟨(R Z1364 u28 28),Z5587,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u126 Z2377 126),Z6460,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3618,Z7630,Z3618,Z3618⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5246 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5725,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z6753,Z2619,Z2619⟩,Z3861⟩,⟨⟨(R Z890 u20 20),(R Z5372 u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1818,(R (R (R Z5832 u56 56) u117 117) u120 120),Z1818,Z1818⟩,⟨(R u121 Z2954 121),Z6890,(R u121 Z2954 121),(R u121 Z2954 121)⟩,Z4352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4434,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u23 Z935 23),(R (R (R Z5416 u56 56) u120 120) u127 127),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z1902,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1902,Z1902⟩,⟨(R u57 Z3029 57),(R Z6999 u28 28),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z319 71),(R (R (R Z4728 u56 56) u120 120) u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5519 u93 93),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨Z2202,(R Z6268 u99 99),Z2202,Z2202⟩,⟨Z3422,(R Z7381 u99 99),Z3422,Z3422⟩⟩,⟨⟨(R u76 Z522 76),(R Z5020 u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u76 Z1426 76),(R Z5624 u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2438,(R Z6536 u28 28),Z2438,Z2438⟩,⟨Z3696,(R Z7746 u28 28),Z3696,Z3696⟩⟩,⟨⟨(R u71 Z739 71),(R (R (R Z5307 u56 56) u117 117) u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1663 1),Z5761,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2689 u20 20) u56 56),(R Z6796 u28 28),(R (R Z2689 u20 20) u56 56),(R (R Z2689 u20 20) u56 56)⟩,Z4082⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4488,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u84 Z1007 84),Z5435,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1959,Z5986,Z1959,Z1959⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7111 u99 99),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z387,Z4945,Z387,Z387⟩,⟨(R u57 Z1239 57),(R (R (R Z5548 u56 56) u93 93) u120 120),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 (R u76 Z2275 76) 108),Z6356,(R u108 (R u76 Z2275 76) 108),(R u108 (R u76 Z2275 76) 108)⟩,⟨Z3472,(R Z7491 u28 28),Z3472,Z3472⟩⟩,⟨⟨(R u108 (R u76 Z587 76) 108),(R Z5046 u127 127),(R u108 (R u76 Z587 76) 108),(R u108 (R u76 Z587 76) 108)⟩,⟨(R (R Z1471 u30 30) u61 61),(R (R Z5649 u117 117) u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),(R Z6642 u99 99),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3741,Z7806,Z3741,Z3741⟩⟩,⟨⟨(R u76 Z790 76),(R Z5329 u93 93),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1735,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1735,Z1735⟩,⟨Z2735,(R Z6839 u28 28),Z2735,Z2735⟩,Z4212⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4586 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1025 23),(R (R Z5470 u56 56) u120 120),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u57 Z2086 57),Z6040,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 (R Z3210 u118 118) 126),(R Z7208 u99 99),(R u126 (R Z3210 u118 118) 126),(R u126 (R Z3210 u118 118) 126)⟩⟩,⟨⟨Z446,(R Z4969 u93 93),Z446,Z446⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5570 u93 93),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6416,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3574,(R Z7591 u28 28),Z3574,Z3574⟩⟩,⟨⟨Z647,(R (R Z5219 u56 56) u120 120),Z647,Z647⟩,⟨(R u23 Z1564 23),(R (R Z5695 u56 56) u120 120),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨Z2576,(R Z6721 u28 28),Z2576,Z2576⟩,Z3800⟩,⟨⟨(R u65 Z840 65),(R Z5348 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1760,(R Z5810 u127 127),Z1760,Z1760⟩,⟨(R u57 Z2939 57),(R Z6866 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R (R Z4304 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4666,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u54 Z1095 54),(R (R Z5500 u56 56) u120 120),(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z2136,Z6172,Z2136,Z2136⟩,⟨Z3339,Z7298,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z479 76),(R Z4990 u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1374,Z5598,Z1374,Z1374⟩,⟨(R u126 Z2386 126),Z6484,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3635,(R Z7651 u28 28),Z3635,Z3635⟩⟩,⟨⟨Z683,Z5266,Z683,Z683⟩,⟨Z1635,(R Z5734 u117 117),Z1635,Z1635⟩,⟨Z2632,Z6762,Z2632,Z2632⟩,Z3866⟩,⟨⟨Z897,(R Z5381 u127 127),Z897,Z897⟩,⟨(R u40 Z1825 40),(R Z5837 u127 127),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u121 Z2958 121),Z6895,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4458 u56 56) u120 120),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u84 Z952 84),(R Z5421 u93 93),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1922 u117 117),(R Z5868 u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u57 Z3033 57),(R Z7019 u99 99),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4931,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5533 u93 93),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R Z2210 u44 44),Z6288,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3428,(R Z7416 u99 99),Z3428,Z3428⟩⟩,⟨⟨Z538,Z5031,Z538,Z538⟩,⟨(R u84 Z1431 84),(R Z5631 u127 127),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2450 u127 127),(R Z6548 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3710,(R (R Z7752 u28 28) u99 99),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5311 u56 56) u120 120) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),(R (R Z5771 u56 56) u120 120),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u84 Z2696 84),Z6809,(R u84 Z2696 84),(R u84 Z2696 84)⟩,Z4094⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4504 u56 56) u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z1012 84),(R Z5439 u117 117),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R Z1975 u118 118),Z5994,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u108 Z3117 108),(R (R Z7130 u28 28) u99 99),(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u1 Z402 1),Z4950,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u57 Z1248 57),(R Z5552 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 (R u76 Z2281 76) 108),(R Z6364 u28 28),(R u108 (R u76 Z2281 76) 108),(R u108 (R u76 Z2281 76) 108)⟩,⟨Z3493,(R (R Z7524 u28 28) u99 99),Z3493,Z3493⟩⟩,⟨⟨(R u108 (R u76 Z592 76) 108),(R (R Z5053 u117 117) u127 127),(R u108 (R u76 Z592 76) 108),(R u108 (R u76 Z592 76) 108)⟩,⟨(R u126 Z1542 126),Z5665,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2525 57),Z6662,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3759⟩,⟨⟨(R u76 Z797 76),(R Z5334 u93 93),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1743,(R Z5792 u117 117),Z1743,Z1743⟩,⟨(R u62 (R u54 Z2789 54) 62),(R Z6845 u28 28),(R u62 (R u54 Z2789 54) 62),(R u62 (R u54 Z2789 54) 62)⟩,Z4254⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4606 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z1070 u87 87) u93 93),(R (R Z5478 u56 56) u120 120),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u57 Z2095 57),(R Z6064 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3302 126),(R Z7241 u99 99),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z459,(R (R (R Z4976 u56 56) u93 93) u120 120),Z459,Z459⟩,⟨Z1337,(R (R Z5576 u93 93) u127 127),Z1337,Z1337⟩,⟨Z2334,Z6428,Z2334,Z2334⟩,⟨Z3591,Z7597,Z3591,Z3591⟩⟩,⟨⟨Z652,(R (R Z5231 u93 93) u117 117),Z652,Z652⟩,⟨(R (R Z1600 u87 87) u93 93),(R (R Z5705 u56 56) u120 120),(R (R Z1600 u87 87) u93 93),(R (R Z1600 u87 87) u93 93)⟩,⟨Z2602,Z6735,Z2602,Z2602⟩,Z3835⟩,⟨⟨(R u65 Z856 65),Z5355,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1764,(R Z5816 u127 127),Z1764,Z1764⟩,⟨(R u57 Z2946 57),Z6881,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4316 u93 93)⟩⟩,⟨⟨⟨(R (R Z268 u5 5) u8 8),(R Z4690 u127 127),(R (R Z268 u5 5) u8 8),(R (R Z268 u5 5) u8 8)⟩,⟨Z1108,(R Z5504 u117 117),Z1108,Z1108⟩,⟨(R (R Z2160 u44 44) u58 58),Z6192,(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3353,(R Z7325 u99 99),Z3353,Z3353⟩⟩,⟨⟨Z483,Z5003,Z483,Z483⟩,⟨Z1385,Z5603,Z1385,Z1385⟩,⟨(R u126 Z2393 126),(R Z6494 u28 28),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3645,(R Z7689 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z687,(R (R Z5274 u56 56) u120 120),Z687,Z687⟩,⟨Z1641,(R (R Z5740 u56 56) u120 120),Z1641,Z1641⟩,⟨Z2646,Z6770,Z2646,Z2646⟩,Z3881⟩,⟨⟨(R u84 Z903 84),(R Z5396 u127 127),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u40 Z1837 40),(R Z5842 u127 127),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u121 Z2962 121),(R Z6907 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R Z4382 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R (R Z4412 u56 56) u93 93) u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z908,(R Z5404 u117 117),Z908,Z908⟩,⟨Z1871,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6937,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z291,Z4704,Z291,Z291⟩,⟨(R Z1124 u118 118),(R Z5509 u93 93),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2171,Z6236,Z2171,Z2171⟩,⟨Z3373,(R (R Z7355 u28 28) u99 99),Z3373,Z3373⟩⟩,⟨⟨Z493,Z5010,Z493,Z493⟩,⟨Z1392,Z5611,Z1392,Z1392⟩,⟨Z2407,(R Z6508 u99 99),Z2407,Z2407⟩,⟨Z3665,Z7704,Z3665,Z3665⟩⟩,⟨⟨Z700,(R Z5294 u117 117),Z700,Z700⟩,⟨Z1653,(R (R (R Z5747 u56 56) u117 117) u120 120),Z1653,Z1653⟩,⟨(R Z2664 u99 99),Z6780,(R Z2664 u99 99),(R Z2664 u99 99)⟩,Z4056⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4468 u127 127),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1000 84),(R (R Z5427 u93 93) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u54 Z1930 54),Z5964,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u121 Z3058 121),(R Z7072 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z361 71),Z4937,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u23 Z1184 23),(R (R Z5538 u93 93) u117 117),(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R u108 Z2221 108),Z6306,(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3446,(R Z7444 u28 28),Z3446,Z3446⟩⟩,⟨⟨(R u108 (R u76 Z576 76) 108),(R Z5038 u117 117),(R u108 (R u76 Z576 76) 108),(R u108 (R u76 Z576 76) 108)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R (R Z5640 u56 56) u120 120),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨(R u40 Z2463 40),(R Z6568 u28 28),(R u40 Z2463 40),(R u40 Z2463 40)⟩,⟨Z3718,(R Z7768 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z758,Z5319,Z758,Z758⟩,⟨(R Z1706 u99 99),Z5777,(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u84 Z2712 84),Z6816,(R u84 Z2712 84),(R u84 Z2712 84)⟩,(R (R Z4110 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4542 u56 56) u120 120),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z1017 84),(R Z5453 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R (R Z2024 u99 99) u104 104),Z6006,(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨(R u126 Z3199 126),(R Z7155 u99 99),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4959,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1276 121),(R (R Z5558 u93 93) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R u76 Z2287 76) 108),Z6400,(R u108 (R u76 Z2287 76) 108),(R u108 (R u76 Z2287 76) 108)⟩,⟨Z3505,(R Z7568 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z618,Z5198,Z618,Z618⟩,⟨Z1553,(R Z5679 u127 127),Z1553,Z1553⟩,⟨(R u121 Z2548 121),Z6708,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3783⟩,⟨⟨Z808,Z5341,Z808,Z808⟩,⟨Z1752,(R (R Z5799 u56 56) u120 120),Z1752,Z1752⟩,⟨(R u23 Z2838 23),Z6853,(R u23 Z2838 23),(R u23 Z2838 23)⟩,Z4276⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),(R (R Z4638 u56 56) u120 120),(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1076,Z5489,Z1076,Z1076⟩,⟨(R u121 Z2119 121),Z6100,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3318,(R Z7256 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z469 76),Z4981,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨Z1355,(R (R (R Z5584 u56 56) u93 93) u120 120),Z1355,Z1355⟩,⟨Z2345,Z6452,Z2345,Z2345⟩,⟨Z3614,(R Z7612 u99 99),Z3614,Z3614⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5241,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1606,Z5717,Z1606,Z1606⟩,⟨(R Z2612 u118 118),Z6746,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3858⟩,⟨⟨(R Z885 u20 20),(R Z5369 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1788 u3 3) u39 39),(R (R Z5825 u56 56) u120 120),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u121 Z2951 121),Z6887,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4340⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z4420 u93 93) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z917,(R (R Z5409 u56 56) u120 120),Z917,Z917⟩,⟨(R (R Z1895 u5 5) u39 39),(R Z5858 u117 117),(R (R Z1895 u5 5) u39 39),(R (R Z1895 u5 5) u39 39)⟩,⟨(R u57 Z3020 57),(R Z6982 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z295,(R (R Z4722 u56 56) u120 120),Z295,Z295⟩,⟨(R Z1128 u118 118),(R Z5515 u93 93),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2180,Z6252,Z2180,Z2180⟩,⟨Z3413,Z7369,Z3413,Z3413⟩⟩,⟨⟨(R (R Z517 u3 3) u12 12),Z5016,(R (R Z517 u3 3) u12 12),(R (R Z517 u3 3) u12 12)⟩,⟨(R u76 Z1423 76),(R Z5616 u127 127),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2428,Z6528,Z2428,Z2428⟩,⟨Z3690,(R Z7739 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z704,Z5301,Z704,Z704⟩,⟨Z1657,(R Z5752 u127 127),Z1657,Z1657⟩,⟨Z2669,(R Z6786 u99 99),Z2669,Z2669⟩,Z4074⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4478,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u84 Z1004 84),Z5432,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u54 (R u40 Z1940 40) 54),Z5978,(R u54 (R u40 Z1940 40) 54),(R u54 (R u40 Z1940 40) 54)⟩,⟨Z3071,(R Z7097 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u71 Z366 71),Z4941,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1225 84),(R Z5544 u93 93),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u108 Z2270 108),Z6340,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3469,(R Z7452 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R u108 (R u76 Z581 76) 108),(R Z5043 u117 117),(R u108 (R u76 Z581 76) 108),(R u108 (R u76 Z581 76) 108)⟩,⟨Z1461,(R Z5646 u127 127),Z1461,Z1461⟩,⟨(R u108 Z2487 108),Z6596,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3735,Z7795,Z3735,Z3735⟩⟩,⟨⟨(R (R (R Z783 u8 8) u12 12) u15 15),Z5325,(R (R (R Z783 u8 8) u12 12) u15 15),(R (R (R Z783 u8 8) u12 12) u15 15)⟩,⟨Z1726,(R Z5784 u117 117),Z1726,Z1726⟩,⟨(R u54 Z2726 54),(R Z6829 u28 28),(R u54 Z2726 54),(R u54 Z2726 54)⟩,(R Z4120 u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4554,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z1021 84),(R (R Z5461 u56 56) u120 120),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u56 56),Z6022,(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u56 56),(R (R u40 (R (R Z2054 u8 8) u39 39) 40) u56 56)⟩,⟨(R u126 Z3205 126),(R Z7195 u99 99),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4965 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1296,(R Z5564 u93 93),Z1296,Z1296⟩,⟨Z2308,(R Z6410 u28 28),Z2308,Z2308⟩,⟨Z3569,(R Z7588 u28 28),Z3569,Z3569⟩⟩,⟨⟨Z632,(R Z5207 u127 127),Z632,Z632⟩,⟨(R u23 Z1558 23),(R (R Z5690 u56 56) u120 120),(R u23 Z1558 23),(R u23 Z1558 23)⟩,⟨Z2570,Z6716,Z2570,Z2570⟩,Z3794⟩,⟨⟨(R u1 Z823 1),Z5345,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1757,(R Z5806 u127 127),Z1757,Z1757⟩,⟨(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),Z6860,(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2875 u87 87) u117 117) u120 120) u127 127)⟩,Z4292⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z4648 u127 127),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨Z1082,(R (R Z5496 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u121 Z2126 121),Z6128,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3327,(R Z7276 u99 99),Z3327,Z3327⟩⟩,⟨⟨Z476,(R Z4987 u117 117),Z476,Z476⟩,⟨Z1368,Z5590,Z1368,Z1368⟩,⟨(R u126 Z2380 126),Z6464,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3619,(R Z7633 u28 28),Z3619,Z3619⟩⟩,⟨⟨Z679,(R (R Z5255 u56 56) u120 120),Z679,Z679⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5729 u56 56) u120 120),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2620,(R Z6754 u28 28),Z2620,Z2620⟩,Z3862⟩,⟨⟨(R u84 Z891 84),Z5374,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u40 Z1819 40),(R (R Z5834 u117 117) u127 127),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u121 Z2955 121),(R Z6891 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4356 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4440,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z941 u3 3) u20 20),(R Z5417 u127 127),(R (R Z941 u3 3) u20 20),(R (R Z941 u3 3) u20 20)⟩,⟨Z1919,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1919,Z1919⟩,⟨(R u57 Z3030 57),(R Z7000 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z320 71),(R Z4730 u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R (R Z5529 u56 56) u93 93) u120 120),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨Z2204,Z6272,Z2204,Z2204⟩,⟨Z3424,(R Z7401 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u76 Z525 76),Z5023,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1427,Z5626,Z1427,Z1427⟩,⟨Z2440,(R Z6538 u28 28),Z2440,Z2440⟩,⟨Z3703,(R Z7747 u28 28),Z3703,Z3703⟩⟩,⟨⟨(R u71 Z740 71),(R Z5308 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u1 Z1666 1),(R (R Z5765 u56 56) u120 120),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2691 u20 20) u56 56),Z6806,(R (R Z2691 u20 20) u56 56),(R (R Z2691 u20 20) u56 56)⟩,Z4084⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4490,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u84 Z1008 84),Z5436,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1968,Z5988,Z1968,Z1968⟩,⟨(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R Z7118 u28 28),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u1 Z389 1),Z4946,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1242 57),(R Z5549 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2276 108),Z6358,(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3475,(R Z7502 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u108 (R u76 Z588 76) 108),(R (R Z5048 u56 56) u120 120),(R u108 (R u76 Z588 76) 108),(R u108 (R u76 Z588 76) 108)⟩,⟨(R (R Z1472 u30 30) u61 61),(R (R Z5650 u56 56) u120 120),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2518 57),(R Z6644 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3756,Z7815,Z3756,Z3756⟩⟩,⟨⟨(R u76 Z791 76),(R Z5330 u93 93),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1738,(R Z5788 u127 127),Z1738,Z1738⟩,⟨(R u62 (R u54 Z2777 54) 62),(R Z6840 u28 28),(R u62 (R u54 Z2777 54) 62),(R u62 (R u54 Z2777 54) 62)⟩,(R Z4240 u117 117)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4590,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1027 23),Z5471,(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u57 Z2089 57),Z6052,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z7217 u28 28),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z450,(R Z4971 u93 93),Z450,Z450⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5572 u93 93),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6420,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3575,(R Z7594 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R Z649 u93 93),(R Z5224 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1566,Z5696,Z1566,Z1566⟩,⟨(R u54 Z2579 54),Z6723,(R u54 Z2579 54),(R u54 Z2579 54)⟩,Z3823⟩,⟨⟨(R u65 Z843 65),(R (R Z5349 u56 56) u120 120),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1761,(R (R (R Z5811 u56 56) u117 117) u120 120),Z1761,Z1761⟩,⟨(R u57 Z2940 57),(R Z6867 u99 99),(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4306⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4670 u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1103,Z5501,Z1103,Z1103⟩,⟨Z2145,Z6184,Z2145,Z2145⟩,⟨Z3341,Z7306,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z480 76),Z4995,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨Z1375,Z5599,Z1375,Z1375⟩,⟨(R u126 Z2388 126),Z6486,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3641,Z7652,Z3641,Z3641⟩⟩,⟨⟨Z684,(R Z5267 u127 127),Z684,Z684⟩,⟨Z1637,(R (R Z5735 u56 56) u120 120),Z1637,Z1637⟩,⟨Z2634,Z6764,Z2634,Z2634⟩,Z3868⟩,⟨⟨Z899,(R (R Z5387 u56 56) u120 120),Z899,Z899⟩,⟨Z1828,(R Z5839 u117 117),Z1828,Z1828⟩,⟨(R u121 Z2959 121),Z6898,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4460 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z969 u87 87),(R Z5422 u93 93),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R Z1923 u117 117),(R (R (R Z5869 u56 56) u117 117) u120 120),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u57 Z3034 57),(R Z7046 u99 99),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4932,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5534 u93 93),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨(R Z2212 u44 44),Z6292,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3430,Z7422,Z3430,Z3430⟩⟩,⟨⟨Z545,(R (R Z5033 u56 56) u120 120),Z545,Z545⟩,⟨(R u76 Z1432 76),Z5632,(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2451 u127 127),(R Z6560 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3712,(R (R Z7753 u28 28) u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z748 71),(R Z5313 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z5772,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u84 Z2701 84),Z6810,(R u84 Z2701 84),(R u84 Z2701 84)⟩,Z4098⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4506,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u84 Z1013 84),(R (R Z5440 u56 56) u120 120),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5996,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨Z3119,(R Z7135 u28 28),Z3119,Z3119⟩⟩,⟨⟨(R u1 Z405 1),(R Z4951 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u57 Z1250 57),(R Z5553 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2282 108),Z6368,(R u108 Z2282 108),(R u108 Z2282 108)⟩,⟨Z3495,(R Z7528 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u76 Z593 76),(R (R Z5054 u56 56) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u126 Z1544 126),(R (R Z5669 u56 56) u120 120),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2535 121),Z6664,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3760⟩,⟨⟨Z798,(R (R (R Z5337 u56 56) u93 93) u120 120),Z798,Z798⟩,⟨Z1744,(R (R Z5793 u56 56) u120 120),Z1744,Z1744⟩,⟨(R u62 (R u54 Z2790 54) 62),(R Z6846 u28 28),(R u62 (R u54 Z2790 54) 62),(R u62 (R u54 Z2790 54) 62)⟩,Z4256⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4610 u56 56) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z1072 u87 87) u117 117),Z5479,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,⟨(R u57 Z2099 57),Z6068,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u126 Z3303 126),(R Z7248 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z460,(R Z4977 u93 93),Z460,Z460⟩,⟨Z1338,(R (R (R Z5578 u56 56) u93 93) u120 120),Z1338,Z1338⟩,⟨Z2336,Z6438,Z2336,Z2336⟩,⟨Z3593,Z7602,Z3593,Z3593⟩⟩,⟨⟨Z653,(R (R (R Z5232 u56 56) u93 93) u120 120),Z653,Z653⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z5706 u56 56) u120 120) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨(R Z2607 u118 118),Z6737,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3837⟩,⟨⟨Z859,Z5356,Z859,Z859⟩,⟨Z1767,Z5817,Z1767,Z1767⟩,⟨(R u57 Z2947 57),Z6882,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4320⟩⟩,⟨⟨⟨(R (R Z269 u5 5) u8 8),(R Z4696 u117 117),(R (R Z269 u5 5) u8 8),(R (R Z269 u5 5) u8 8)⟩,⟨Z1110,(R (R Z5505 u117 117) u127 127),Z1110,Z1110⟩,⟨(R (R Z2161 u46 46) u58 58),Z6200,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3355,(R Z7333 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z484,Z5005,Z484,Z484⟩,⟨Z1388,(R Z5604 u117 117),Z1388,Z1388⟩,⟨(R u126 Z2394 126),(R Z6496 u28 28),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3647,(R (R Z7690 u28 28) u99 99),Z3647,Z3647⟩⟩,⟨⟨Z689,(R Z5276 u127 127),Z689,Z689⟩,⟨Z1642,Z5741,Z1642,Z1642⟩,⟨(R Z2660 u99 99),Z6771,(R Z2660 u99 99),(R Z2660 u99 99)⟩,Z3882⟩,⟨⟨(R u84 Z904 84),Z5397,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u108 Z1858 108),(R (R Z5844 u56 56) u120 120),(R u108 Z1858 108),(R u108 Z1858 108)⟩,⟨(R u121 Z2963 121),(R Z6922 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R Z4386 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4414 u93 93),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z909,(R (R Z5405 u56 56) u120 120),Z909,Z909⟩,⟨Z1879,(R Z5852 u127 127),Z1879,Z1879⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6949 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z292,(R Z4706 u127 127),Z292,Z292⟩,⟨(R Z1125 u118 118),(R Z5511 u93 93),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u108 Z2173 108),Z6240,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3375,(R Z7360 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z509,(R Z5011 u127 127),Z509,Z509⟩,⟨Z1393,(R Z5613 u117 117),Z1393,Z1393⟩,⟨Z2413,Z6512,Z2413,Z2413⟩,⟨Z3666,(R Z7717 u99 99),Z3666,Z3666⟩⟩,⟨⟨Z701,(R (R Z5295 u56 56) u120 120),Z701,Z701⟩,⟨Z1654,(R Z5748 u117 117),Z1654,Z1654⟩,⟨(R Z2665 u99 99),Z6782,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z4060⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4470,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u84 Z1001 84),(R (R (R Z5428 u56 56) u93 93) u120 120),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u54 Z1934 54),Z5968,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R u121 Z3059 121),Z7073,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z362 71),(R Z4938 u93 93),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u84 Z1219 84),(R (R (R Z5539 u56 56) u93 93) u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2222 108),Z6316,(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3452,(R (R Z7446 u28 28) u99 99),Z3452,Z3452⟩⟩,⟨⟨(R u76 Z577 76),(R (R Z5039 u56 56) u120 120),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1438 84),Z5641,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),(R Z6576 u99 99),(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,⟨Z3719,(R Z7769 u99 99),Z3719,Z3719⟩⟩,⟨⟨Z774,Z5320,Z774,Z774⟩,⟨Z1712,(R Z5778 u127 127),Z1712,Z1712⟩,⟨(R Z2713 u120 120),Z6817,(R Z2713 u120 120),(R Z2713 u120 120)⟩,(R (R Z4112 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4544 u56 56) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z1018 84),Z5455,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u40 Z2041 40),Z6008,(R u40 Z2041 40),(R u40 Z2041 40)⟩,⟨(R u126 Z3200 126),(R Z7156 u99 99),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4960,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1277 121),(R Z5559 u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 (R u76 Z2288 76) 108),Z6404,(R u108 (R u76 Z2288 76) 108),(R u108 (R u76 Z2288 76) 108)⟩,⟨Z3563,(R Z7571 u99 99),Z3563,Z3563⟩⟩,⟨⟨(R (R Z620 u5 5) u15 15),Z5202,(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨Z1554,Z5680,Z1554,Z1554⟩,⟨(R Z2556 u117 117),Z6710,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3787⟩,⟨⟨Z811,Z5342,Z811,Z811⟩,⟨Z1754,Z5800,Z1754,Z1754⟩,⟨(R u23 Z2840 23),Z6854,(R u23 Z2840 23),(R u23 Z2840 23)⟩,Z4278⟩⟩,⟨⟨⟨(R (R (R Z165 u3 3) u12 12) u20 20),(R (R Z4640 u56 56) u120 120),(R (R (R Z165 u3 3) u12 12) u20 20),(R (R (R Z165 u3 3) u12 12) u20 20)⟩,⟨Z1077,(R (R Z5491 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u121 Z2121 121),Z6118,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3319,(R Z7258 u99 99),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z470 76),Z4983,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1358,(R (R (R (R Z5585 u56 56) u93 93) u120 120) u127 127),Z1358,Z1358⟩,⟨Z2346,(R Z6454 u28 28),Z2346,Z2346⟩,⟨Z3615,(R Z7615 u99 99),Z3615,Z3615⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z5243 u117 117),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1614,Z5719,Z1614,Z1614⟩,⟨Z2613,Z6749,Z2613,Z2613⟩,Z3859⟩,⟨⟨(R Z887 u20 20),(R (R Z5370 u56 56) u120 120),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5827 u127 127),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u121 Z2952 121),Z6888,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4342⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4422,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u23 Z928 23),(R (R (R Z5412 u56 56) u117 117) u120 120),(R u23 Z928 23),(R u23 Z928 23)⟩,⟨Z1898,(R (R Z5859 u117 117) u127 127),Z1898,Z1898⟩,⟨(R u57 Z3021 57),(R Z6992 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z296,(R (R Z4724 u56 56) u120 120),Z296,Z296⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5516 u93 93),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨Z2187,(R Z6256 u28 28),Z2187,Z2187⟩,⟨Z3415,Z7375,Z3415,Z3415⟩⟩,⟨⟨(R (R (R Z518 u3 3) u12 12) u15 15),(R (R Z5018 u56 56) u120 120),(R (R (R Z518 u3 3) u12 12) u15 15),(R (R (R Z518 u3 3) u12 12) u15 15)⟩,⟨Z1424,(R Z5621 u117 117),Z1424,Z1424⟩,⟨Z2429,Z6532,Z2429,Z2429⟩,⟨Z3691,(R Z7740 u28 28),Z3691,Z3691⟩⟩,⟨⟨(R u71 Z733 71),(R Z5302 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1658,(R (R Z5758 u56 56) u120 120),Z1658,Z1658⟩,⟨Z2674,Z6787,Z2674,Z2674⟩,Z4076⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4482,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u84 Z1005 84),Z5433,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z1955,Z5980,Z1955,Z1955⟩,⟨(R (R (R Z3092 u44 44) u58 58) u64 64),(R Z7100 u99 99),(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R (R Z3092 u44 44) u58 58) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),Z4942,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R Z1232 u87 87) u120 120),(R Z5545 u93 93),(R (R Z1232 u87 87) u120 120),(R (R Z1232 u87 87) u120 120)⟩,⟨(R u108 Z2271 108),Z6348,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3470,(R Z7471 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u108 (R u76 Z582 76) 108),(R (R Z5044 u56 56) u120 120),(R u108 (R u76 Z582 76) 108),(R u108 (R u76 Z582 76) 108)⟩,⟨(R (R Z1469 u30 30) u61 61),(R (R (R Z5647 u56 56) u117 117) u120 120),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2504 u104 104),Z6600,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3737,(R Z7800 u99 99),Z3737,Z3737⟩⟩,⟨⟨(R u76 Z785 76),(R Z5326 u127 127),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1729,(R (R Z5785 u117 117) u127 127),Z1729,Z1729⟩,⟨(R u54 Z2729 54),Z6831,(R u54 Z2729 54),(R u54 Z2729 54)⟩,Z4196⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4578 u56 56) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z1022 84),(R Z5463 u127 127),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56),Z6028,(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56),(R (R u40 (R (R Z2055 u8 8) u39 39) 40) u56 56)⟩,⟨(R u126 Z3206 126),Z7196,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨Z436,(R Z4966 u93 93),Z436,Z436⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z5565 u93 93) u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2310,(R Z6412 u28 28),Z2310,Z2310⟩,⟨Z3570,(R Z7589 u28 28),Z3570,Z3570⟩⟩,⟨⟨Z638,Z5215,Z638,Z638⟩,⟨Z1560,(R Z5692 u127 127),Z1560,Z1560⟩,⟨(R u54 Z2572 54),Z6718,(R u54 Z2572 54),(R u54 Z2572 54)⟩,Z3795⟩,⟨⟨(R u1 Z825 1),Z5346,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1758,(R (R Z5808 u56 56) u120 120),Z1758,Z1758⟩,⟨(R (R (R Z2876 u87 87) u120 120) u127 127),Z6861,(R (R (R Z2876 u87 87) u120 120) u127 127),(R (R (R Z2876 u87 87) u120 120) u127 127)⟩,Z4294⟩⟩,⟨⟨⟨(R u84 (R u76 Z187 76) 84),(R (R Z4662 u56 56) u120 120),(R u84 (R u76 Z187 76) 84),(R u84 (R u76 Z187 76) 84)⟩,⟨(R u54 Z1083 54),Z5497,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u121 Z2128 121),Z6136,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3333,Z7290,Z3333,Z3333⟩⟩,⟨⟨(R u76 Z477 76),(R (R Z4988 u56 56) u120 120),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1372,(R (R Z5595 u56 56) u120 120),Z1372,Z1372⟩,⟨(R u126 Z2382 126),(R Z6468 u99 99),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3620,(R Z7636 u99 99),Z3620,Z3620⟩⟩,⟨⟨Z680,Z5261,Z680,Z680⟩,⟨Z1633,(R Z5731 u127 127),Z1633,Z1633⟩,⟨Z2623,(R Z6757 u99 99),Z2623,Z2623⟩,Z3863⟩,⟨⟨(R u84 Z892 84),Z5375,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1822,(R (R Z5835 u56 56) u120 120),Z1822,Z1822⟩,⟨(R u121 Z2956 121),Z6892,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4358 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4450,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z945 84),(R Z5419 u93 93),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R Z1920 u117 117),(R (R Z5866 u56 56) u120 120),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z3031 57),Z7001,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4926,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5531 u93 93) u127 127),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨Z2207,Z6282,Z2207,Z2207⟩,⟨Z3425,(R Z7413 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u76 Z529 76),(R (R Z5026 u56 56) u120 120),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R (R Z5629 u56 56) u120 120),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2448 u127 127),(R (R Z6542 u28 28) u99 99),(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3707,(R (R Z7748 u28 28) u99 99),Z3707,Z3707⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z5309 u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1672 1),Z5766,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2694,Z6807,Z2694,Z2694⟩,Z4086⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4494,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z1009 84),Z5437,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5990 u28 28),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u108 Z3105 108),(R Z7121 u99 99),(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u1 Z392 1),Z4947,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1244 57),(R (R Z5550 u93 93) u127 127),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u108 (R u76 Z2277 76) 108),Z6360,(R u108 (R u76 Z2277 76) 108),(R u108 (R u76 Z2277 76) 108)⟩,⟨Z3489,(R Z7512 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R u108 (R u76 Z590 76) 108),(R Z5050 u127 127),(R u108 (R u76 Z590 76) 108),(R u108 (R u76 Z590 76) 108)⟩,⟨(R u126 Z1539 126),(R Z5652 u127 127),(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2521 57),(R Z6646 u99 99),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3757,(R Z7822 u99 99),Z3757,Z3757⟩⟩,⟨⟨(R u76 Z795 76),(R Z5332 u93 93),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1739,Z5789,Z1739,Z1739⟩,⟨(R u62 (R u54 Z2780 54) 62),(R (R Z6841 u28 28) u99 99),(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩,(R (R Z4242 u56 56) u120 120)⟩⟩,⟨⟨⟨Z87,Z4594,Z87,Z87⟩,⟨Z1032,(R Z5472 u127 127),Z1032,Z1032⟩,⟨(R u57 Z2091 57),Z6056,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7220 u99 99),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨Z457,(R Z4973 u93 93),Z457,Z457⟩,⟨Z1322,(R (R (R Z5574 u56 56) u93 93) u120 120),Z1322,Z1322⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z6422 u99 99),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3579,(R Z7595 u28 28),Z3579,Z3579⟩⟩,⟨⟨(R Z650 u93 93),(R Z5225 u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u23 Z1568 23),(R (R Z5699 u56 56) u120 120),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R Z2584 u58 58),(R Z6724 u99 99),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3830⟩,⟨⟨(R u65 Z849 65),Z5350,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1762,(R (R Z5814 u56 56) u120 120),Z1762,Z1762⟩,⟨(R u57 Z2941 57),(R Z6868 u99 99),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4682 u56 56) u120 120),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1104,(R Z5502 u127 127),Z1104,Z1104⟩,⟨(R (R (R Z2157 u44 44) u46 46) u58 58),Z6188,(R (R (R Z2157 u44 44) u46 46) u58 58),(R (R (R Z2157 u44 44) u46 46) u58 58)⟩,⟨Z3351,(R Z7310 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u76 Z481 76),(R (R Z4999 u56 56) u120 120),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1379,Z5601,Z1379,Z1379⟩,⟨(R u126 Z2390 126),Z6488,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3642,Z7659,Z3642,Z3642⟩⟩,⟨⟨Z685,Z5271,Z685,Z685⟩,⟨Z1638,Z5736,Z1638,Z1638⟩,⟨Z2635,Z6766,Z2635,Z2635⟩,Z3875⟩,⟨⟨(R u84 Z901 84),Z5388,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u40 Z1830 40),(R (R Z5840 u56 56) u120 120),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u121 Z2960 121),Z6899,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4372 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4462,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z997 84),(R Z5423 u93 93),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),Z1924,Z1924⟩,⟨(R u121 Z3046 121),(R Z7058 u28 28),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4933 u117 117),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5535 u93 93),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨(R Z2213 u44 44),Z6298,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3441,(R Z7424 u28 28),Z3441,Z3441⟩⟩,⟨⟨(R u76 Z573 76),(R Z5035 u127 127),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),Z5633,(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨(R Z2452 u127 127),(R Z6562 u28 28),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3713,(R Z7758 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z749 71),Z5314,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),(R Z5773 u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u84 Z2702 84),(R Z6811 u99 99),(R u84 Z2702 84),(R u84 Z2702 84)⟩,Z4100⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4510 u127 127),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z1014 84),Z5441,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u71 Z2018 71),Z5998,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7136 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4952 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1265 121),(R (R Z5555 u93 93) u117 117),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R u76 Z2283 76) 108),Z6390,(R u108 (R u76 Z2283 76) 108),(R u108 (R u76 Z2283 76) 108)⟩,⟨Z3496,(R Z7530 u28 28),Z3496,Z3496⟩⟩,⟨⟨Z599,(R (R (R Z5055 u56 56) u120 120) u127 127),Z599,Z599⟩,⟨(R u126 Z1545 126),Z5672,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2541 121),Z6666,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3762⟩,⟨⟨Z800,(R Z5338 u93 93),Z800,Z800⟩,⟨Z1746,Z5794,Z1746,Z1746⟩,⟨(R u62 (R u54 Z2792 54) 62),(R Z6847 u28 28),(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩,Z4264⟩⟩,⟨⟨⟨Z141,Z4614,Z141,Z141⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),(R Z5480 u127 127),(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨Z2105,Z6090,Z2105,Z2105⟩,⟨(R u126 Z3306 126),(R (R Z7250 u28 28) u99 99),(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z4978 u93 93) u127 127),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1339,(R (R Z5580 u93 93) u127 127),Z1339,Z1339⟩,⟨Z2339,Z6440,Z2339,Z2339⟩,⟨Z3595,Z7604,Z3595,Z3595⟩⟩,⟨⟨Z654,Z5236,Z654,Z654⟩,⟨(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R Z5714 u56 56) u120 120),(R (R (R Z1603 u87 87) u93 93) u127 127),(R (R (R Z1603 u87 87) u93 93) u127 127)⟩,⟨(R Z2608 u118 118),(R Z6738 u28 28),(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3839⟩,⟨⟨Z864,(R (R Z5360 u56 56) u120 120),Z864,Z864⟩,⟨Z1773,(R Z5819 u117 117),Z1773,Z1773⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6884,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4322⟩⟩,⟨⟨⟨(R (R Z270 u5 5) u8 8),(R (R Z4698 u56 56) u120 120),(R (R Z270 u5 5) u8 8),(R (R Z270 u5 5) u8 8)⟩,⟨Z1114,(R (R Z5506 u56 56) u120 120),Z1114,Z1114⟩,⟨(R (R (R Z2162 u44 44) u46 46) u58 58),Z6212,(R (R (R Z2162 u44 44) u46 46) u58 58),(R (R (R Z2162 u44 44) u46 46) u58 58)⟩,⟨Z3357,Z7337,Z3357,Z3357⟩⟩,⟨⟨Z485,Z5007,Z485,Z485⟩,⟨Z1389,(R (R Z5605 u56 56) u120 120),Z1389,Z1389⟩,⟨Z2401,Z6498,Z2401,Z2401⟩,⟨Z3651,(R Z7694 u28 28),Z3651,Z3651⟩⟩,⟨⟨Z692,(R (R Z5282 u56 56) u120 120),Z692,Z692⟩,⟨Z1646,(R Z5742 u127 127),Z1646,Z1646⟩,⟨Z2661,(R Z6772 u99 99),Z2661,Z2661⟩,Z3883⟩,⟨⟨(R u84 Z905 84),(R (R Z5400 u56 56) u120 120),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1859 108),(R Z5846 u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2964 121),Z6923,(R u121 Z2964 121),(R u121 Z2964 121)⟩,(R Z4394 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4416 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,Z5406,Z910,Z910⟩,⟨(R (R Z1893 u5 5) u39 39),(R (R Z5854 u56 56) u120 120),(R (R Z1893 u5 5) u39 39),(R (R Z1893 u5 5) u39 39)⟩,⟨Z3018,(R Z6961 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z293,(R (R (R Z4712 u56 56) u117 117) u120 120),Z293,Z293⟩,⟨(R Z1126 u118 118),(R Z5512 u93 93),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u108 Z2175 108),Z6244,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3376,(R Z7361 u28 28),Z3376,Z3376⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),Z5013,(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨Z1421,(R (R Z5614 u56 56) u120 120),Z1421,Z1421⟩,⟨(R (R Z2423 u15 15) u39 39),Z6524,(R (R Z2423 u15 15) u39 39),(R (R Z2423 u15 15) u39 39)⟩,⟨Z3670,(R (R Z7734 u28 28) u99 99),Z3670,Z3670⟩⟩,⟨⟨Z702,(R Z5297 u127 127),Z702,Z702⟩,⟨Z1655,(R (R Z5750 u56 56) u120 120),Z1655,Z1655⟩,⟨Z2666,(R Z6783 u28 28),Z2666,Z2666⟩,Z4064⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4474,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1002 84),(R Z5429 u93 93),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u54 (R u40 Z1936 40) 54),Z5974,(R u54 (R u40 Z1936 40) 54),(R u54 (R u40 Z1936 40) 54)⟩,⟨(R u121 Z3060 121),(R Z7075 u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z363 71),Z4939,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u84 Z1220 84),(R Z5540 u93 93),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2225 108),Z6328,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3454,(R Z7447 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u76 Z578 76),(R Z5041 u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1439 76),(R Z5642 u127 127),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u108 Z2481 108),Z6580,(R u108 Z2481 108),(R u108 Z2481 108)⟩,⟨Z3722,(R Z7779 u99 99),Z3722,Z3722⟩⟩,⟨⟨(R (R (R Z779 u8 8) u12 12) u15 15),(R Z5323 u117 117),(R (R (R Z779 u8 8) u12 12) u15 15),(R (R (R Z779 u8 8) u12 12) u15 15)⟩,⟨Z1723,(R (R Z5780 u56 56) u120 120),Z1723,Z1723⟩,⟨(R u54 Z2722 54),(R Z6819 u28 28),(R u54 Z2722 54),(R u54 Z2722 54)⟩,Z4114⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4546,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u84 Z1019 84),Z5456,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u40 (R (R Z2052 u8 8) u39 39) 40),Z6018,(R u40 (R (R Z2052 u8 8) u39 39) 40),(R u40 (R (R Z2052 u8 8) u39 39) 40)⟩,⟨(R u126 Z3202 126),(R Z7178 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4963 u56 56) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1282 u93 93),(R (R Z5562 u93 93) u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2289 108),Z6406,(R u108 Z2289 108),(R u108 Z2289 108)⟩,⟨Z3564,Z7577,Z3564,Z3564⟩⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R Z5204 u117 117),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R u23 Z1555 23),(R (R Z5684 u56 56) u120 120),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨Z2560,Z6713,Z2560,Z2560⟩,Z3789⟩,⟨⟨(R u1 Z814 1),Z5343,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1755,Z5802,Z1755,Z1755⟩,⟨(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R Z6856 u99 99),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127),(R (R (R (R Z2873 u87 87) u117 117) u120 120) u127 127)⟩,Z4284⟩⟩,⟨⟨⟨(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),Z4642,(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z166 u3 3) u8 8) u12 12) u20 20)⟩,⟨Z1079,Z5492,Z1079,Z1079⟩,⟨(R u121 Z2123 121),Z6120,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,(R Z7265 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z472,Z4985,Z472,Z472⟩,⟨(R Z1363 u28 28),(R (R Z5586 u93 93) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2347,(R Z6456 u28 28),Z2347,Z2347⟩,⟨Z3616,Z7622,Z3616,Z3616⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z5244 u56 56) u120 120),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5722 u56 56) u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2616,Z6751,Z2616,Z2616⟩,Z3860⟩,⟨⟨(R Z888 u20 20),Z5371,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R (R Z1791 u3 3) u39 39),(R (R Z5829 u56 56) u120 120),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u121 Z2953 121),Z6889,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4430,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z932,(R (R Z5415 u56 56) u120 120),Z932,Z932⟩,⟨Z1899,(R (R Z5860 u56 56) u120 120),Z1899,Z1899⟩,⟨(R u57 Z3022 57),(R (R Z6994 u28 28) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4726 u56 56) u120 120) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R (R Z5517 u93 93) u117 117),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨Z2189,Z6260,Z2189,Z2189⟩,⟨Z3417,(R Z7380 u99 99),Z3417,Z3417⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),Z5019,(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u84 Z1425 84),(R (R Z5622 u56 56) u120 120),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2431,(R Z6534 u28 28),Z2431,Z2431⟩,⟨Z3692,(R (R Z7741 u28 28) u99 99),Z3692,Z3692⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z5304 u56 56) u120 120),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1659,Z5759,Z1659,Z1659⟩,⟨Z2680,Z6791,Z2680,Z2680⟩,Z4078⟩⟩,⟨⟨⟨Z35,Z4486,Z35,Z35⟩,⟨(R u84 Z1006 84),Z5434,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1957,Z5984,Z1957,Z1957⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),Z7104,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R Z386 u104 104),Z4944,(R Z386 u104 104),(R Z386 u104 104)⟩,⟨Z1235,(R (R Z5547 u93 93) u117 117),Z1235,Z1235⟩,⟨(R u108 (R u76 Z2272 76) 108),Z6352,(R u108 (R u76 Z2272 76) 108),(R u108 (R u76 Z2272 76) 108)⟩,⟨Z3471,(R Z7472 u99 99),Z3471,Z3471⟩⟩,⟨⟨(R u108 (R u76 Z585 76) 108),Z5045,(R u108 (R u76 Z585 76) 108),(R u108 (R u76 Z585 76) 108)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5648 u117 117),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2507,(R Z6632 u99 99),Z2507,Z2507⟩,⟨Z3739,(R Z7801 u99 99),Z3739,Z3739⟩⟩,⟨⟨Z788,(R Z5327 u93 93),Z788,Z788⟩,⟨Z1734,(R (R Z5786 u56 56) u120 120),Z1734,Z1734⟩,⟨Z2732,(R Z6832 u99 99),Z2732,Z2732⟩,Z4204⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4582,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1023,Z5466,Z1023,Z1023⟩,⟨Z2083,Z6036,Z2083,Z2083⟩,⟨(R u126 Z3209 126),Z7201,(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z440,(R Z4968 u93 93),Z440,Z440⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z5569 u56 56) u93 93) u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6414,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3572,(R (R Z7590 u28 28) u99 99),Z3572,Z3572⟩⟩,⟨⟨(R Z646 u93 93),(R Z5218 u117 117),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u23 Z1562 23),Z5693,(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R u54 Z2573 54),Z6720,(R u54 Z2573 54),(R u54 Z2573 54)⟩,Z3799⟩,⟨⟨(R u1 Z827 1),Z5347,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1759,Z5809,Z1759,Z1759⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),(R Z6863 u99 99),(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩,(R (R Z4302 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4664 u56 56) u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1088,(R Z5498 u127 127),Z1088,Z1088⟩,⟨Z2131,(R Z6142 u99 99),Z2131,Z2131⟩,⟨Z3337,(R Z7297 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u76 Z478 76),Z4989,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1373,(R Z5597 u127 127),Z1373,Z1373⟩,⟨(R u126 Z2384 126),Z6472,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3633,(R (R Z7645 u28 28) u99 99),Z3633,Z3633⟩⟩,⟨⟨Z681,(R (R Z5265 u56 56) u120 120),Z681,Z681⟩,⟨Z1634,Z5732,Z1634,Z1634⟩,⟨Z2629,Z6761,Z2629,Z2629⟩,Z3864⟩,⟨⟨(R u84 Z894 84),(R (R Z5379 u56 56) u120 120),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u40 Z1824 40),(R (R (R Z5836 u56 56) u120 120) u127 127),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u121 Z2957 121),(R Z6894 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4362⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4454 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z947 84),(R Z5420 u93 93),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1921 u117 117),(R (R (R Z5867 u56 56) u120 120) u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u57 Z3032 57),Z7008,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4930,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R Z5532 u93 93),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨Z2209,Z6284,Z2209,Z2209⟩,⟨Z3427,Z7414,Z3427,Z3427⟩⟩,⟨⟨Z535,Z5029,Z535,Z535⟩,⟨(R u84 Z1429 84),Z5630,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2449,(R (R Z6544 u28 28) u99 99),Z2449,Z2449⟩,⟨Z3708,(R (R Z7751 u28 28) u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z5310 u56 56) u120 120),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1674 1),(R Z5767 u127 127),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2695,(R Z6808 u28 28),Z2695,Z2695⟩,Z4092⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4502 u56 56) u120 120),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z1010 84),Z5438,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5992 u28 28),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u108 Z3114 108),(R Z7129 u28 28),(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4949 u56 56) u120 120),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1245 57),(R Z5551 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 (R u76 Z2278 76) 108),(R Z6362 u28 28),(R u108 (R u76 Z2278 76) 108),(R u108 (R u76 Z2278 76) 108)⟩,⟨Z3491,(R Z7522 u28 28),Z3491,Z3491⟩⟩,⟨⟨(R u108 (R u76 Z591 76) 108),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u108 (R u76 Z591 76) 108),(R u108 (R u76 Z591 76) 108)⟩,⟨(R u126 Z1541 126),(R (R Z5660 u56 56) u120 120),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2522 57),(R Z6652 u99 99),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3758,(R Z7830 u99 99),Z3758,Z3758⟩⟩,⟨⟨(R u76 Z796 76),(R Z5333 u93 93),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1741,Z5790,Z1741,Z1741⟩,⟨(R u62 (R u54 Z2781 54) 62),(R Z6842 u28 28),(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩,(R (R Z4244 u56 56) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4602,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 Z1038 23),Z5474,(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u57 Z2093 57),Z6060,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7224,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨Z458,(R (R Z4975 u93 93) u117 117),Z458,Z458⟩,⟨Z1336,(R Z5575 u93 93),Z1336,Z1336⟩,⟨Z2325,(R Z6424 u99 99),Z2325,Z2325⟩,⟨Z3589,(R Z7596 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R Z651 u93 93),(R Z5227 u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1585,(R (R (R Z5702 u56 56) u117 117) u120 120),Z1585,Z1585⟩,⟨Z2589,Z6729,Z2589,Z2589⟩,Z3833⟩,⟨⟨(R u65 Z854 65),(R Z5351 u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,(R (R (R Z5815 u56 56) u120 120) u127 127),Z1763,Z1763⟩,⟨(R u57 Z2945 57),Z6872,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨Z247,(R (R Z4684 u56 56) u120 120),Z247,Z247⟩,⟨Z1105,(R (R (R Z5503 u56 56) u117 117) u120 120),Z1105,Z1105⟩,⟨(R (R (R Z2159 u44 44) u46 46) u58 58),Z6190,(R (R (R Z2159 u44 44) u46 46) u58 58),(R (R (R Z2159 u44 44) u46 46) u58 58)⟩,⟨Z3352,(R Z7322 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z482 76),(R Z5001 u127 127),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨Z1384,Z5602,Z1384,Z1384⟩,⟨(R u126 Z2391 126),Z6492,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3644,(R Z7672 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z686,(R Z5273 u117 117),Z686,Z686⟩,⟨Z1640,(R Z5737 u127 127),Z1640,Z1640⟩,⟨Z2637,(R Z6769 u28 28),Z2637,Z2637⟩,Z3880⟩,⟨⟨(R u84 Z902 84),(R (R Z5394 u56 56) u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u40 Z1831 40),Z5841,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u121 Z2961 121),Z6900,(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R Z4374 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4464,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z998 84),(R Z5425 u93 93),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u40 Z1925 40),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u121 Z3047 121),Z7059,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4934 u56 56) u120 120),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5536 u93 93),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R u108 Z2216 108),Z6300,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3443,(R Z7434 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u76 Z574 76),Z5036,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 Z1435 84),(R (R Z5635 u56 56) u120 120),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2453 u127 127),(R Z6564 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3715,(R Z7766 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z751 71),Z5317,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),(R Z5775 u117 117),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u84 Z2707 84),Z6812,(R u84 Z2707 84),(R u84 Z2707 84)⟩,(R Z4106 u117 117)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4530,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z1015 84),Z5447,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u71 Z2019 71),(R Z6002 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 Z3195 126),Z7144,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4953,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1270 121),(R (R (R Z5556 u56 56) u93 93) u120 120),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R u76 Z2284 76) 108),Z6392,(R u108 (R u76 Z2284 76) 108),(R u108 (R u76 Z2284 76) 108)⟩,⟨Z3498,Z7531,Z3498,Z3498⟩⟩,⟨⟨Z606,(R Z5056 u127 127),Z606,Z606⟩,⟨(R u126 Z1546 126),Z5673,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2542 121),Z6672,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3763⟩,⟨⟨(R u76 Z802 76),(R (R Z5339 u93 93) u127 127),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1749,(R Z5795 u127 127),Z1749,Z1749⟩,⟨Z2825,Z6848,Z2825,Z2825⟩,Z4266⟩⟩,⟨⟨⟨(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R Z4618 u127 127),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20),(R (R (R (R Z162 u3 3) u8 8) u12 12) u20 20)⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R Z5485 u56 56) u120 120),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u121 Z2115 121),Z6092,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R (R Z3315 u120 120) u127 127),(R Z7254 u28 28),(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R Z462 u12 12),Z4979,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1340,(R (R (R (R Z5581 u56 56) u93 93) u117 117) u120 120),Z1340,Z1340⟩,⟨Z2342,Z6442,Z2342,Z2342⟩,⟨Z3596,(R Z7605 u99 99),Z3596,Z3596⟩⟩,⟨⟨Z657,Z5237,Z657,Z657⟩,⟨(R (R Z1604 u87 87) u127 127),Z5715,(R (R Z1604 u87 87) u127 127),(R (R Z1604 u87 87) u127 127)⟩,⟨Z2610,Z6740,Z2610,Z2610⟩,Z3840⟩,⟨⟨Z873,Z5364,Z873,Z873⟩,⟨Z1779,(R (R Z5820 u56 56) u120 120),Z1779,Z1779⟩,⟨(R u121 Z2949 121),Z6885,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4330⟩⟩,⟨⟨⟨Z289,(R (R Z4700 u56 56) u120 120),Z289,Z289⟩,⟨Z1116,(R (R (R Z5507 u56 56) u120 120) u127 127),Z1116,Z1116⟩,⟨(R u108 Z2164 108),Z6224,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3359,(R Z7346 u99 99),Z3359,Z3359⟩⟩,⟨⟨Z486,(R Z5008 u117 117),Z486,Z486⟩,⟨Z1390,Z5606,Z1390,Z1390⟩,⟨Z2402,Z6500,Z2402,Z2402⟩,⟨Z3661,(R Z7695 u28 28),Z3661,Z3661⟩⟩,⟨⟨Z693,(R (R Z5289 u56 56) u120 120),Z693,Z693⟩,⟨Z1649,(R (R Z5744 u56 56) u120 120),Z1649,Z1649⟩,⟨(R Z2662 u99 99),Z6777,(R Z2662 u99 99),(R Z2662 u99 99)⟩,Z3885⟩,⟨⟨(R u84 Z906 84),Z5401,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u108 Z1864 108),(R (R (R Z5847 u56 56) u117 117) u120 120),(R u108 Z1864 108),(R u108 Z1864 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6931,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4404 u93 93)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27915 ok27915)
