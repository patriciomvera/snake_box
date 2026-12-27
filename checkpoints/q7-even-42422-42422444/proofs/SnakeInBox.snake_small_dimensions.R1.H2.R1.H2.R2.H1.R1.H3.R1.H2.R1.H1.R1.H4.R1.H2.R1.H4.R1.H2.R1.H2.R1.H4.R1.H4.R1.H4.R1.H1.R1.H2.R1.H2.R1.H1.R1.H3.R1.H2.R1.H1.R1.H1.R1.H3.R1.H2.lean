import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s39607 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3457387) (lf 90117) (lf 90117)) (node (lf 10625756950164884652048) (lf 8412724216084984234060) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 14161633475) (lf 7231916391796985692180) (lf 14161633475) (lf 14161633475)) (node (lf 131407143297191) (lf 1044949476047454278) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1155085) (lf 1035940073810214988) (lf 1155085) (lf 1155085)) (node (lf 15637749927) (lf 855768599447978010) (lf 15637749927) (lf 15637749927)) (node (lf 8634058123378647646346) (lf 6493974574551758274586) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 9372022478413690945710)) (node (node (lf 1204243) (lf 8855464061865049227292) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 7231979435594699227144) (lf 1450033) (lf 1450033)) (node (lf 102157552558725185994768402) (lf 127557845647392) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 3227913)) (node (node (lf 1269787) (lf 116560312827956) (lf 1269787) (lf 1269787)) (node (lf 171527438237736) (lf 7305676342096147333132) (lf 171527438237736) (lf 171527438237736)) (node (lf 53332690001951) (lf 7305793455477668479024) (lf 53332690001951) (lf 53332690001951)) (lf 3350935))) (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (node (lf 11476983971) (lf 9371972926716181774420) (lf 11476983971) (lf 11476983971)) (node (lf 125907840311429) (lf 891794096388620308) (lf 125907840311429) (lf 125907840311429)) (lf 61030076801099)) (node (node (lf 7527046286980775231620) (lf 1035951068926492768) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129204361732267) (lf 909831586185822270) (lf 129204361732267) (lf 129204361732267)) (node (lf 936861435992506508) (lf 7453367395972985421850) (lf 936861435992506508) (lf 936861435992506508)) (lf 974965)) (node (node (lf 46732801122323) (lf 7822338313941447966760) (lf 46732801122323) (lf 46732801122323)) (node (lf 132503030800529) (lf 1044946173351772168) (lf 132503030800529) (lf 132503030800529)) (node (lf 1531287650685190164) (lf 7305793449980110340134) (lf 1531287650685190164) (lf 1531287650685190164)) (lf 3162391)) (node (node (lf 120407194820755) (lf 139650057355316) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532085) (lf 1044939576550342668) (lf 1532085) (lf 1532085)) (node (lf 193520556818464) (lf 8781560002974881234992) (lf 193520556818464) (lf 193520556818464)) (lf 3244363))) (node (node (node (lf 9463472261) (lf 3441023) (lf 9463472261) (lf 9463472261)) (node (lf 15369347205) (lf 126458467762266) (lf 15369347205) (lf 15369347205)) (node (lf 127008023044291) (lf 1044926383081701398) (lf 127008023044291) (lf 127008023044291)) (lf 62129856929895)) (node (node (lf 1302667) (lf 15436177510) (lf 1302667) (lf 1302667)) (node (lf 164929965760524) (lf 5903624711100845686792) (lf 164929965760524) (lf 164929965760524)) (node (lf 14027448519) (lf 7305703374689027883040) (lf 14027448519) (lf 14027448519)) (lf 958549)) (node (node (lf 117110136283269) (lf 9371972902526925963304) (lf 117110136283269) (lf 117110136283269)) (node (lf 12550856883) (lf 7453151215494289850380) (lf 12550856883) (lf 12550856883)) (node (lf 119311441748119) (lf 7231916403891613597738) (lf 119311441748119) (lf 119311441748119)) (lf 3211553)) (node (node (lf 1279039888305586188) (lf 117659958689846) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 105015911309471) (lf 8781559983183671934988) (lf 105015911309471) (lf 105015911309471)) (node (lf 15772459235) (lf 1044943977952362558) (lf 15772459235) (lf 15772459235)) (lf 3424599))) (node (node (node (lf 1368199) (lf 11274616843) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 131956831289446) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979639883) (lf 972881983183503382) (lf 58829979639883) (lf 58829979639883)) (lf 132507192058063)) (node (node (lf 3288473609) (lf 8412526031313100505116) (lf 3288473609) (lf 3288473609)) (node (lf 4228243499) (lf 7231871349203642138632) (lf 4228243499) (lf 4228243499)) (node (lf 132506252353741) (lf 1044942876427452448) (lf 132506252353741) (lf 132506252353741)) (lf 2089198)) (node (node (lf 7896026205551422750854) (lf 119858310889516) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3691307031) (lf 972862191302819852) (lf 3691307031) (lf 3691307031)) (node (lf 50033349713947) (lf 7674737340853250474026) (lf 50033349713947) (lf 50033349713947)) (lf 3522861)) (node (node (lf 6375596059) (lf 9371900854828492554298) (lf 6375596059) (lf 6375596059)) (node (lf 175926021586976) (lf 6272613642368306118676) (lf 175926021586976) (lf 175926021586976)) (node (lf 15638241477) (lf 891820484667686980) (lf 15638241477) (lf 15638241477)) (lf 3490145)))) (node (node (node (node (lf 286731) (lf 3285391) (lf 286731) (lf 286731)) (node (lf 10805813393) (lf 8855473095452583051340) (lf 10805813393) (lf 10805813393)) (node (lf 5704818755) (lf 1044931880505704468) (lf 5704818755) (lf 5704818755)) (node (lf 1071984270166769830) (lf 1071965570348073030) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 81000833945388945089052676) (lf 14227767303) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11879653513) (lf 909818392046288934) (lf 11879653513) (lf 11879653513)) (node (lf 44535388921869) (lf 7453205266386399789082) (lf 44535388921869) (lf 44535388921869)) (lf 202317723713584)) (node (node (lf 5570256915) (lf 128653330300956) (lf 5570256915) (lf 5570256915)) (node (lf 62125695672361) (lf 972881982243979272) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916691) (lf 6494019617145101828134) (lf 14295916691) (lf 14295916691)) (lf 3195149)) (node (node (lf 50031738724379) (lf 8412697181293080428596) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414164371814629418) (lf 7231916387398939181068) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825364451415) (lf 1044942877501194288) (lf 69825364451415) (lf 69825364451415)) (lf 3522881))) (node (node (node (lf 1597579) (lf 3187075) (lf 1597579) (lf 1597579)) (node (lf 15235113123) (lf 131955623329876) (lf 15235113123) (lf 15235113123)) (node (lf 1026932878448541828) (lf 118757188681748) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 1630363545428901930)) (node (node (lf 647185) (lf 15033524320) (lf 647185) (lf 647185)) (node (lf 129205167055019) (lf 108859503657030) (lf 129205167055019) (lf 129205167055019)) (node (lf 1695823) (lf 1044943975536443418) (lf 1695823) (lf 1695823)) (lf 974947)) (node (node (lf 10182981046450943836164) (lf 116559507521576) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1080961229026328720) (lf 118756383375368) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 118761551708356) (lf 7453376409769309945894) (lf 118761551708356) (lf 118761551708356)) (lf 3293463)) (node (node (lf 8043492070650799079562) (lf 8486340043499488362550) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1482909) (lf 1044942875085275148) (lf 1482909) (lf 1482909)) (node (lf 15101264032) (lf 118759067729968) (lf 15101264032) (lf 15101264032)) (lf 3440973))) (node (node (node (lf 10000375941) (lf 1138695) (lf 10000375941) (lf 10000375941)) (node (lf 1026915284316078212) (lf 139652607492186) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1035945575395639430) (lf 8781415873493153955862) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 69826572574767)) (node (node (lf 1433735) (lf 16107233392) (lf 1433735) (lf 1433735)) (node (lf 11611234445) (lf 7010438362724686807048) (lf 11611234445) (lf 11611234445)) (node (lf 16040714439) (lf 8781442900588476366880) (lf 16040714439) (lf 16040714439)) (lf 8523800631)) (node (node (lf 10256777031044682629126) (lf 139649252048936) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824083) (lf 1044916486805815308) (lf 12550824083) (lf 12550824083)) (node (lf 118761685926038) (lf 1044931881982099498) (lf 118761685926038) (lf 118761685926038)) (lf 3227943)) (node (node (lf 86322065875085) (lf 123157516910646) (lf 86322065875085) (lf 86322065875085)) (node (lf 140200551833775) (lf 127557845483532) (lf 140200551833775) (lf 140200551833775)) (node (lf 15504007363) (lf 909831584642318398) (lf 15504007363) (lf 15504007363)) (lf 3440987))) (node (node (node (lf 11342520453) (lf 954862086377865268) (lf 11342520453) (lf 11342520453)) (node (lf 6715398561535624495238) (lf 139654083887216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385788735498) (lf 8781532967083465801750) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203773485287)) (node (node (lf 5436219409) (lf 8412535038512355262492) (lf 5436219409) (lf 5436219409)) (node (lf 7449600047) (lf 972868788104249352) (lf 7449600047) (lf 7449600047)) (node (lf 1080987069898670284) (lf 891800693458386976) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114710206)) (node (node (lf 10805764233) (lf 126455380754476) (lf 10805764233) (lf 10805764233)) (node (lf 105015642841239) (lf 7010483400919983849484) (lf 105015642841239) (lf 105015642841239)) (node (lf 12765570287405265141786) (lf 972888581595545642) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3391797)) (node (node (lf 10805829787) (lf 125356808634426) (lf 10805829787) (lf 10805829787)) (node (lf 5570601027) (lf 7305631310497920057364) (lf 5570601027) (lf 5570601027)) (node (lf 13208400242012121219142) (lf 972891881875308612) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424613)))) (node (node (node (node (lf 548899) (lf 3408241) (lf 548899) (lf 548899)) (node (lf 1008894837821505680) (lf 139651667968076) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 6778691653) (lf 972881983049285652) (lf 6778691653) (lf 6778691653)) (node (lf 132506789404841) (lf 118760812560458) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552868493) (lf 14362435670) (lf 112711552868493) (lf 112711552868493)) (node (lf 1044931881915957384) (lf 909820591069544490) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 1495239061920104460) (lf 6494019610548032061466) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 132507192074417)) (node (node (lf 14161191059) (lf 94569274638376) (lf 14161191059) (lf 14161191059)) (node (lf 7583703057) (lf 972885280778911752) (lf 7583703057) (lf 7583703057)) (node (lf 14698569923) (lf 1044931881713664038) (lf 14698569923) (lf 14698569923)) (lf 3211535)) (node (node (lf 85232590831888008332066826) (lf 8634103146174271488052) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325099) (lf 972874285930905612) (lf 12819325099) (lf 12819325099)) (node (lf 69825364418591) (lf 972886382974910512) (lf 69825364418591) (lf 69825364418591)) (lf 3227975))) (node (node (node (lf 7158066364012550996100) (lf 3416479) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15369347235) (lf 125358687682646) (lf 15369347235) (lf 15369347235)) (node (lf 1630279) (lf 972862191973908502) (lf 1630279) (lf 1630279)) (lf 131407411765419)) (node (node (lf 647199) (lf 15301927012) (lf 647199) (lf 647199)) (node (lf 8633913991695816810634) (lf 130857453920366) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449747535) (lf 118757591334938) (lf 7449747535) (lf 7449747535)) (lf 811059)) (node (node (lf 117108525670547) (lf 8412697174696010661928) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 5682263784414951669772) (lf 3691421747) (lf 3691421747)) (node (lf 118761551593620) (lf 7674755353052736733222) (lf 118761551593620) (lf 118761551593620)) (lf 3244315)) (node (node (lf 1286173) (lf 8633995060882726027318) (lf 1286173) (lf 1286173)) (node (lf 4228341815) (lf 972886380558991372) (lf 4228341815) (lf 4228341815)) (node (lf 1859683) (lf 7305793463174249873470) (lf 1859683) (lf 1859683)) (lf 3375445))) (node (node (node (lf 13221666949) (lf 10470088732) (lf 13221666949) (lf 13221666949)) (node (lf 1368103) (lf 131956428636256) (lf 1368103) (lf 1368103)) (node (lf 4765294601) (lf 7674638250666331865110) (lf 4765294601) (lf 4765294601)) (lf 110621361578709332567638062)) (node (node (lf 1695919) (lf 17046790270) (lf 1695919) (lf 1695919)) (node (lf 11879686285) (lf 7453178234893030866952) (lf 11879686285) (lf 11879686285)) (node (lf 6510223437) (lf 972881983854592032) (lf 6510223437) (lf 6510223437)) (lf 3113076)) (node (node (lf 12282159251) (lf 8412535047308448284716) (lf 12282159251) (lf 12282159251)) (node (lf 1387172460461703188) (lf 7674521151578461880332) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123709622509781) (lf 972881984525680682) (lf 123709622509781) (lf 123709622509781)) (lf 3162411)) (node (node (lf 10537312397) (lf 126456051843126) (lf 10537312397) (lf 10537312397)) (node (lf 1144019321196298398) (lf 6125012668180596998164) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 8634112179769926238370) (lf 1044949475510583358) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3211615))) (node (node (node (lf 106507) (lf 12080021515) (lf 106507) (lf 106507)) (node (lf 8486322024707295297670) (lf 666609718516678668) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 972888580253368342) (lf 129206375243971) (lf 129206375243971)) (lf 140203773485231)) (node (node (lf 14026940557) (lf 112160655638556) (lf 14026940557) (lf 14026940557)) (node (lf 16040468655) (lf 7453250292487068925960) (lf 16040468655) (lf 16040468655)) (node (lf 1080987069898670224) (lf 972888580924456992) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3227907)) (node (node (lf 14563942549) (lf 100067638165556) (lf 14563942549) (lf 14563942549)) (node (lf 104465887019158) (lf 7674566187574735667212) (lf 104465887019158) (lf 104465887019158)) (node (lf 14698496154) (lf 118758665076778) (lf 14698496154) (lf 14698496154)) (lf 3359035)) (node (node (lf 12819095707) (lf 128655343566906) (lf 12819095707) (lf 12819095707)) (node (lf 97322144410151951708749891) (lf 1044923084412551188) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 128108608643271) (lf 127556502929476) (lf 128108608643271) (lf 128108608643271)) (lf 3359079)))) (node (node (node (node (lf 1204357) (lf 3506545) (lf 1204357) (lf 1204357)) (node (lf 1368227) (lf 8412724220483030745172) (lf 1368227) (lf 1368227)) (node (lf 125907840311491) (lf 972885281584218132) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108541542568) (lf 127557308235856) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 6346382602072256233604) (lf 14630838362) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90067113590792198824411146) (lf 909823889604427824) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 114912724082829) (lf 1044931880908357658) (lf 114912724082829) (lf 114912724082829)) (lf 132507124957360)) (node (node (lf 12013756563) (lf 9371765736944066543656) (lf 12013756563) (lf 12013756563)) (node (lf 132503030849705) (lf 972886380290555912) (lf 132503030849705) (lf 132503030849705)) (node (lf 46734814781461) (lf 7453340380972290916390) (lf 46734814781461) (lf 46734814781461)) (lf 3326223)) (node (node (lf 87421711769747) (lf 126455917625396) (lf 87421711769747) (lf 87421711769747)) (node (lf 105015911276699) (lf 7453340366678639755276) (lf 105015911276699) (lf 105015911276699)) (node (lf 105785658223678075989245982) (lf 7674755358550294872112) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3408201))) (node (node (node (lf 4630585349) (lf 3539325) (lf 4630585349) (lf 4630585349)) (node (lf 12148088965) (lf 9372026971011221946454) (lf 12148088965) (lf 12148088965)) (node (lf 56630151012419) (lf 7674566193072293806102) (lf 56630151012419) (lf 56630151012419)) (lf 130857655943338)) (node (node (lf 1187975) (lf 1080990363735162982) (lf 1187975) (lf 1187975)) (node (lf 26941055131661) (lf 7305541231908302716936) (lf 26941055131661) (lf 26941055131661)) (node (lf 6375989319) (lf 6494019613846566944800) (lf 6375989319) (lf 6375989319)) (lf 1859763)) (node (node (lf 12147925125) (lf 123156577386536) (lf 12147925125) (lf 12147925125)) (node (lf 3959873587) (lf 6493920523659648335884) (lf 3959873587) (lf 3959873587)) (node (lf 12618104422856248672278) (lf 8781559997477323096102) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 3440925)) (node (node (lf 18143888187405) (lf 8486457137089800208438) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341855) (lf 7674755338759085572108) (lf 8523341855) (lf 8523341855)) (node (lf 7181492323) (lf 1044942878440718398) (lf 7181492323) (lf 7181492323)) (lf 3490133))) (node (node (node (lf 319495) (lf 1026913083346157608) (lf 319495) (lf 319495)) (node (lf 88859811120685952419553286) (lf 128658162139236) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 180325276237832) (lf 7231979443291280621590) (lf 180325276237832) (lf 180325276237832)) (lf 140203907735787)) (node (node (lf 2214731789) (lf 8855193845887406506012) (lf 2214731789) (lf 2214731789)) (node (lf 3288719399) (lf 7674566185375712411656) (lf 3288719399) (lf 3288719399)) (node (lf 7583965201) (lf 7453367399271520305184) (lf 7583965201) (lf 7583965201)) (lf 1720444884563640414)) (node (node (lf 14429905047) (lf 112161729380396) (lf 14429905047) (lf 14429905047)) (node (lf 1499191) (lf 7010456379322219577356) (lf 1499191) (lf 1499191)) (node (lf 123159866687700) (lf 972885283060613162) (lf 123159866687700) (lf 123159866687700)) (lf 3309867)) (node (node (lf 2214846487) (lf 139650191573046) (lf 2214846487) (lf 2214846487)) (node (lf 516145) (lf 7305604288900155785236) (lf 516145) (lf 516145)) (node (lf 195720855199812) (lf 1071961172301561918) (lf 195720855199812) (lf 195720855199812)) (lf 3342687))) (node (node (node (lf 1155211) (lf 12214951990) (lf 1155211) (lf 1155211)) (node (lf 2751782921) (lf 909804098395127820) (lf 2751782921) (lf 2751782921)) (node (lf 129207314768067) (lf 118757322899478) (lf 129207314768067) (lf 129207314768067)) (lf 9372026984762366017710)) (node (node (lf 11879587985) (lf 119857237147676) (lf 11879587985) (lf 11879587985)) (node (lf 12819226791) (lf 7674638242969750470664) (lf 12819226791) (lf 12819226791)) (node (lf 6107603027) (lf 972891879459389472) (lf 6107603027) (lf 6107603027)) (lf 3482023)) (node (node (lf 118757994446996) (lf 8855355988668131672116) (lf 118757994446996) (lf 118757994446996)) (node (lf 450613) (lf 7231871351402665394188) (lf 450613) (lf 450613)) (node (lf 53332690034767) (lf 7231979457584931782704) (lf 53332690034767) (lf 53332690034767)) (lf 3506491)) (node (node (lf 2214830097) (lf 8634031101774372962380) (lf 2214830097) (lf 2214830097)) (node (lf 15235326147) (lf 6494019607249497178132) (lf 15235326147) (lf 15235326147)) (node (lf 128108608413863) (lf 909835982688829510) (lf 128108608413863) (lf 128108608413863)) (lf 3506535))))) (node (node (node (node (node (lf 155653) (lf 3506539) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 8634085144969901506636) (lf 10805829789) (lf 10805829789)) (node (lf 15235375299) (lf 7305703368091958116372) (lf 15235375299) (lf 15235375299)) (node (lf 1071984270166999238) (lf 118760544124998) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 24740957921293) (lf 13691314252) (lf 24740957921293) (lf 24740957921293)) (node (lf 97318121824393) (lf 909811794976522266) (lf 97318121824393) (lf 97318121824393)) (node (lf 8634058124478159274122) (lf 7010483408616565243930) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1974385)) (node (node (lf 1543675923) (lf 125354795368476) (lf 1543675923) (lf 1543675923)) (node (lf 3288719405) (lf 7305766411889671651336) (lf 3288719405) (lf 3288719405)) (node (lf 14430150867) (lf 1071975469308297248) (lf 14430150867) (lf 14430150867)) (lf 3260681)) (node (node (lf 32437673631771) (lf 8412679166894570913844) (lf 32437673631771) (lf 32437673631771)) (node (lf 1531963) (lf 7453250294686092181516) (lf 1531963) (lf 1531963)) (node (lf 69825498701903) (lf 7453367408067613327408) (lf 69825498701903) (lf 69825498701903)) (lf 3375425))) (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (node (lf 12013854883) (lf 8634112170965712289876) (lf 12013854883) (lf 12013854883)) (node (lf 125908377182341) (lf 8781541973183208931348) (lf 125908377182341) (lf 125908377182341)) (lf 61030076604459)) (node (node (lf 139275) (lf 15033171975) (lf 139275) (lf 139275)) (node (lf 129204227498147) (lf 104461457145918) (lf 129204227498147) (lf 129204227498147)) (node (lf 114362968260748) (lf 972885281986871322) (lf 114362968260748) (lf 114362968260748)) (lf 958563)) (node (node (lf 46732801187861) (lf 8412634124301227360296) (lf 46732801187861) (lf 46732801187861)) (node (lf 797232803100295312) (lf 8781559980984648679432) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 119311307530437) (lf 7453367402570055188518) (lf 119311307530437) (lf 119311307530437)) (lf 3211543)) (node (node (lf 120409073901723) (lf 7822257256844736544822) (lf 120409073901723) (lf 120409073901723)) (node (lf 1532077) (lf 7305793435686459179020) (lf 1532077) (lf 1532077)) (node (lf 193520556703776) (lf 972891880533131312) (lf 193520556703776) (lf 193520556703776)) (lf 3260747))) (node (node (node (lf 10000343173) (lf 3473791) (lf 10000343173) (lf 10000343173)) (node (lf 15369412741) (lf 128657491050586) (lf 15369412741) (lf 15369412741)) (node (lf 127008023109831) (lf 6494019608349008805910) (lf 127008023109831) (lf 127008023109831)) (lf 69826572574827)) (node (node (lf 1433739) (lf 1144040758518464614) (lf 1433739) (lf 1433739)) (node (lf 11879686315) (lf 7231790284410349322248) (lf 11879686315) (lf 11879686315)) (node (lf 16040730831) (lf 7453277327278972731424) (lf 16040730831) (lf 16040730831)) (lf 958517)) (node (node (lf 7822230220957683957892) (lf 126455112319016) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12282388643) (lf 7674512144379207122956) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 7453277332776530870314) (lf 119311441649815) (lf 119311441649815)) (lf 3277089)) (node (node (lf 88521223397525) (lf 8634058111277509328950) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551866551) (lf 972891878117212172) (lf 140200551866551) (lf 140200551866551)) (node (lf 15369789635) (lf 8781541996272953114686) (lf 15369789635) (lf 15369789635)) (lf 3490135))) (node (node (node (lf 1630343) (lf 11275427880) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 139653412798566) (lf 127005875314855) (lf 127005875314855)) (node (lf 99739700883462732043010058) (lf 1044939577221431318) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 132507192058031)) (node (node (lf 5435957257) (lf 8633886960198017777692) (lf 5435957257) (lf 5435957257)) (node (lf 7449468971) (lf 7305658325498614562824) (lf 7449468971) (lf 7449468971)) (node (lf 123709085556881) (lf 7453376406470775062560) (lf 123709085556881) (lf 123709085556881)) (lf 17114710206)) (node (node (lf 10805764245) (lf 8634085127377715462188) (lf 10805764245) (lf 10805764245)) (node (lf 7986405415) (lf 6125039685380314759180) (lf 7986405415) (lf 7986405415)) (node (lf 1558297154224275530) (lf 972886382572257322) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3178801)) (node (node (lf 4228112407) (lf 117660227125306) (lf 4228112407) (lf 4228112407)) (node (lf 1597507) (lf 6493974571253223391252) (lf 1597507) (lf 1597507)) (node (lf 127558718603460) (lf 1044943978355015748) (lf 127558718603460) (lf 127558718603460)) (lf 3514795)))) (node (node (node (node (lf 548875) (lf 3309935) (lf 548875) (lf 548875)) (node (lf 15100813469) (lf 126457528238156) (lf 15100813469) (lf 15100813469)) (node (lf 46734412128323) (lf 8781442893991406600212) (lf 46734412128323) (lf 46734412128323)) (node (lf 1071983720075411622) (lf 1071984267951456326) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 81000834017446539126980612) (lf 14228185172) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15637815465) (lf 855777395541000234) (lf 15637815465) (lf 15637815465)) (node (lf 42336231399437) (lf 972865490777276442) (lf 42336231399437) (lf 42336231399437)) (lf 1657386792661942320)) (node (node (lf 10134659219) (lf 131951865233436) (lf 10134659219) (lf 10134659219)) (node (lf 3288702993) (lf 855758702299824136) (lf 3288702993) (lf 3288702993)) (node (lf 14698602707) (lf 7453250308979743342630) (lf 14698602707) (lf 14698602707)) (lf 3244301)) (node (node (lf 32437673615379) (lf 119858847760436) (lf 32437673615379) (lf 32437673615379)) (node (lf 1414164371814629402) (lf 7305703363693911605260) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 52232909938719) (lf 8781532981377116962864) (lf 52232909938719) (lf 52232909938719)) (lf 3547567))) (node (node (node (lf 1335443) (lf 3219847) (lf 1335443) (lf 1335443)) (node (lf 11611218083) (lf 139652204838996) (lf 11611218083) (lf 11611218083)) (node (lf 1026937276495052932) (lf 127557845549076) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1630361895557480490)) (node (node (lf 253963) (lf 1144037459983581280) (lf 253963) (lf 253963)) (node (lf 129205167022243) (lf 127556637335622) (lf 129205167022243) (lf 129205167022243)) (node (lf 5436465227) (lf 7674755346455666966554) (lf 5436465227) (lf 5436465227)) (lf 974931)) (node (node (lf 10537312403) (lf 8412679160297501147176) (lf 10537312403) (lf 10537312403)) (node (lf 1080961229026295952) (lf 127557845450760) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 118761551708308) (lf 7674737338654227218470) (lf 118761551708308) (lf 118761551708308)) (lf 3326231)) (node (node (lf 8043618172539944263818) (lf 8633913996089433210934) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1417373) (lf 8781532961585907662860) (lf 1417373) (lf 1417373)) (node (lf 15101198496) (lf 127557845778480) (lf 15101198496) (lf 15101198496)) (lf 3457357))) (node (node (node (lf 1155205) (lf 756690508633669660) (lf 1155205) (lf 1155205)) (node (lf 1026919682362589316) (lf 125359358771296) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1035945575865442438) (lf 7231916392896497319958) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 69826438324327)) (node (node (lf 1695879) (lf 16107044875) (lf 1695879) (lf 1695879)) (node (lf 11611234445) (lf 7453160220494521352200) (lf 11611234445) (lf 11611234445)) (node (lf 1712209) (lf 7231979448788838760480) (lf 1712209) (lf 1712209)) (lf 7986798679)) (node (node (lf 10256777044239291965446) (lf 8412526040109193527340) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 6863008549520194945170) (lf 8781316788803793485836) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 972895731106496662) (lf 7231979454286396899370) (lf 972895731106496662) (lf 972895731106496662)) (lf 3260711)) (node (node (lf 10537361557) (lf 8634103147273783115830) (lf 10537361557) (lf 10537361557)) (node (lf 140200551833759) (lf 127552744833036) (lf 140200551833759) (lf 140200551833759)) (node (lf 15504007331) (lf 1044946176975650878) (lf 15504007331) (lf 15504007331)) (lf 3473755))) (node (node (node (lf 11342585993) (lf 981883684142137396) (lf 11342585993) (lf 11342585993)) (node (lf 8486285992611741450374) (lf 765686711295754248) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 120410416455883) (lf 7453376400973216923670) (lf 120410416455883) (lf 120410416455883)) (lf 131407411994831)) (node (node (lf 9731940489) (lf 8633895967397272535068) (lf 9731940489) (lf 9731940489)) (node (lf 11879702699) (lf 1044926382142177288) (lf 11879702699) (lf 11879702699)) (node (lf 1008921229322190992) (lf 1044943975939096608) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3162371)) (node (node (lf 14563942551) (lf 128654404042796) (lf 14563942551) (lf 14563942551)) (node (lf 100617327796375) (lf 7231844329804901122060) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 909820589526040618) (lf 120410684874907) (lf 120410684874907)) (lf 3424565)) (node (node (lf 10805829783) (lf 9371972912422530613306) (lf 10805829783) (lf 10805829783)) (node (lf 5033746499) (lf 7453205263087864905748) (lf 5033746499) (lf 5033746499)) (node (lf 13208400242012121219110) (lf 1044949475913236548) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3457381)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441009) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 117661971955796) (lf 1335331) (lf 1335331)) (node (lf 5704818693) (lf 855765299369590804) (lf 5704818693) (lf 5704818693)) (node (lf 132506789388457) (lf 127557845991498) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 112710479093893) (lf 1144031962425442390) (lf 112710479093893) (lf 112710479093893)) (node (lf 1400875) (lf 936842188833816618) (lf 1400875) (lf 1400875)) (node (lf 1495237412451287052) (lf 7453250302382673575962) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 132507191877809)) (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (node (lf 91882494582086001678942224) (lf 882780300064096264) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14698569875) (lf 8781442903887011250214) (lf 14698569875) (lf 14698569875)) (lf 3244303)) (node (node (lf 85232590957989897477251082) (lf 125356405981236) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819325083) (lf 1044931879968833548) (lf 12819325083) (lf 12819325083)) (node (lf 105784551419033653416149022) (lf 891809489551409200) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3260743))) (node (node (node (lf 1089541) (lf 3441021) (lf 1089541) (lf 1089541)) (node (lf 15369412771) (lf 126458199326806) (lf 15369412771) (lf 15369412771)) (node (lf 6912794691) (lf 7231844335302459260950) (lf 6912794691) (lf 6912794691)) (lf 129207851638955)) (node (node (lf 647215) (lf 15301640203) (lf 647215) (lf 647215)) (node (lf 8633913990596238000266) (lf 5460866824533992112136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 5302214727) (lf 127557845598234) (lf 5302214727) (lf 5302214727)) (lf 679987)) (node (node (lf 117110136283283) (lf 8486484150990983086120) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 5903624713299868942348) (lf 3959857203) (lf 3959857203)) (node (lf 1761367) (lf 972888581327110182) (lf 1761367) (lf 1761367)) (lf 3277083)) (node (node (lf 18143888236565) (lf 112162400469046) (lf 18143888236565) (lf 18143888236565)) (node (lf 8523341883) (lf 891789698342109196) (lf 8523341883) (lf 8523341883)) (node (lf 6913040483) (lf 7453367415764194721854) (lf 6913040483) (lf 6913040483)) (lf 3391829))) (node (node (node (lf 1613957) (lf 10470121500) (lf 1613957) (lf 1613957)) (node (lf 56628540153895) (lf 9372026976508780085344) (lf 56628540153895) (lf 56628540153895)) (node (lf 5436399625) (lf 972874286601994262) (lf 5436399625) (lf 5436399625)) (lf 110621361578709332299202606)) (node (node (lf 7600842271574581133446) (lf 6346436651858344083484) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1417357) (lf 7231844327605877866504) (lf 1417357) (lf 1417357)) (node (lf 7583965261) (lf 855771896439357472) (lf 7583965261) (lf 7583965261)) (lf 2089087)) (node (node (lf 14429642899) (lf 8633895976193365557292) (lf 14429642899) (lf 14429642899)) (node (lf 1482931) (lf 972859992279531532) (lf 1482931) (lf 1482931)) (node (lf 14564384981) (lf 1044939578563608618) (lf 14564384981) (lf 14564384981)) (lf 3195179)) (node (node (lf 720662262378037388) (lf 9371981917422762115126) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1144019321196232862) (lf 6272586620770541846548) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876069) (lf 118760007254078) (lf 1876069) (lf 1876069)) (lf 3244383))) (node (node (node (lf 221195) (lf 12080734260) (lf 221195) (lf 221195)) (node (lf 1384489) (lf 720652914045222924) (lf 1384489) (lf 1384489)) (node (lf 129207314784459) (lf 1044946174291296278) (lf 129207314784459) (lf 129207314784459)) (lf 140203773452495)) (node (node (lf 10805715081) (lf 8412670146501176623132) (lf 10805715081) (lf 10805715081)) (node (lf 11745452199) (lf 7231916385199915925512) (lf 11745452199) (lf 11745452199)) (node (lf 1080987069898653840) (lf 909815091967901728) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3252619)) (node (node (lf 14563844233) (lf 102266661453876) (lf 14563844233) (lf 14563844233)) (node (lf 100617260679318) (lf 972865489837752332) (lf 100617260679318) (lf 100617260679318)) (node (lf 120410617757850) (lf 127557845729322) (lf 120410617757850) (lf 120410617757850)) (lf 3391803)) (node (node (lf 12819095703) (lf 131953878499386) (lf 12819095703) (lf 12819095703)) (node (lf 13356277955) (lf 7231871355800711905300) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 1071964470836445252) (lf 128108608643239) (lf 128108608643239)) (lf 3408231)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (node (lf 1400995) (lf 123159530176596) (lf 1400995) (lf 1400995)) (node (lf 125908377182403) (lf 1044942875622146068) (lf 125908377182403) (lf 125908377182403)) (node (lf 131957033582760) (lf 15571026014) (lf 131957033582760) (lf 131957033582760))) (node (node (lf 7526974222789667537028) (lf 14630871130) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 90068884478223274941366282) (lf 936845487368699952) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 112713566560397) (lf 7453340374375221149722) (lf 112713566560397) (lf 112713566560397)) (lf 1085498367650955440)) (node (node (lf 14161240211) (lf 8412553059507934543912) (lf 14161240211) (lf 14161240211)) (node (lf 97318390276241) (lf 1044943974328483848) (lf 97318390276241) (lf 97318390276241)) (node (lf 1531287650685304900) (lf 7674701309857208188966) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 3178773)) (node (node (lf 120407194837147) (lf 128654940913716) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015911211163) (lf 7674701295563557027852) (lf 105015911211163) (lf 105015911211163)) (node (lf 1843297) (lf 972888581998198832) (lf 1843297) (lf 1843297)) (lf 3424585))) (node (node (node (lf 1409392645) (lf 3359103) (lf 1409392645) (lf 1409392645)) (node (lf 15369412777) (lf 139652339056726) (lf 15369412777) (lf 15369412777)) (node (lf 56630687948871) (lf 1044923084546768918) (lf 56630687948871) (lf 56630687948871)) (lf 129207784521898)) (node (node (lf 1302673) (lf 15435874311) (lf 1302673) (lf 1302673)) (node (lf 164929965760554) (lf 7453115184498247565320) (lf 164929965760554) (lf 164929965760554)) (node (lf 7449731143) (lf 7453250305681208459296) (lf 7449731143) (lf 7449731143)) (lf 1728691)) (node (node (lf 14295408773) (lf 8486529186987256873000) (lf 14295408773) (lf 14295408773)) (node (lf 12282405043) (lf 7010429357724455305228) (lf 12282405043) (lf 12282405043)) (node (lf 12618104419007622332438) (lf 118758396641318) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 3473693)) (node (node (lf 1279039888305635348) (lf 8634031089679745056822) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 69823216705591) (lf 972888579582279692) (lf 69823216705591) (lf 69823216705591)) (node (lf 6913024067) (lf 7674737351848366751806) (lf 6913024067) (lf 6913024067)) (lf 3539285))) (node (node (node (lf 581639) (lf 1035920282600914984) (lf 581639) (lf 581639)) (node (lf 88859811120685952352403462) (lf 131956697071716) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 7305766419586253045782) (lf 1663051) (lf 1663051)) (lf 132507192090831)) (node (node (lf 3288473613) (lf 92369446043676) (lf 3288473613) (lf 3288473613)) (node (lf 4228259887) (lf 720650713478463496) (lf 4228259887) (lf 4228259887)) (node (lf 123709085573325) (lf 7674728328156437577760) (lf 123709085573325) (lf 123709085573325)) (lf 1720444884563640382)) (node (node (lf 100615985488019) (lf 8412670155297269645356) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691405351) (lf 7231817308207136849932) (lf 3691405351) (lf 3691405351)) (node (lf 1794139) (lf 1044942877098541098) (lf 1794139) (lf 1794139)) (lf 3375405)) (node (node (lf 6375612447) (lf 112162668904506) (lf 6375612447) (lf 6375612447)) (node (lf 516129) (lf 7453178241490100633620) (lf 516129) (lf 516129)) (node (lf 128108474425541) (lf 1071984267414585406) (lf 128108474425541) (lf 128108474425541)) (lf 3375457))) (node (node (node (lf 1269899) (lf 1053944576715079738) (lf 1269899) (lf 1269899)) (node (lf 3288670217) (lf 936825696159399948) (lf 3288670217) (lf 3288670217)) (node (lf 8043708269824413548682) (lf 127553415921686) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 8855513644349823500462)) (node (node (lf 14027071633) (lf 8634085118581622439964) (lf 14027071633) (lf 14027071633)) (node (lf 16040452263) (lf 972874285662470152) (lf 16040452263) (lf 16040452263)) (node (lf 5704933443) (lf 936836689732173856) (lf 5704933443) (lf 5704933443)) (lf 3383707)) (node (node (lf 118757323341960) (lf 112162266251316) (lf 118757323341960) (lf 118757323341960)) (node (lf 3691421737) (lf 7305658327697637818380) (lf 3691421737) (lf 3691421737)) (node (lf 69825498701915) (lf 7453340386469849055280) (lf 69825498701915) (lf 69825498701915)) (lf 3522875)) (node (node (lf 53328528777233) (lf 116561923440716) (lf 53328528777233) (lf 53328528777233)) (node (lf 13624729795) (lf 7305676346494193844244) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526599) (lf 1044946177512521798) (lf 131407143526599) (lf 131407143526599)) (lf 3359083))))) (node (node (node (node (node (lf 286725) (lf 3244399) (lf 286725) (lf 286725)) (node (lf 123705863954589) (lf 123158993305676) (lf 123705863954589) (lf 123705863954589)) (node (lf 8338874188302428700867) (lf 7453277320681902964756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1071984270166999206) (lf 127557845958726) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 42334217805837) (lf 13691347020) (lf 42334217805837) (lf 42334217805837)) (node (lf 128104984289447) (lf 792721503199559712) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 7231844337501482516506) (lf 1679437) (lf 1679437)) (lf 62129856716849)) (node (node (lf 1812111379) (lf 9371972895929856196636) (lf 1812111379) (lf 1812111379)) (node (lf 7583703087) (lf 7453340364479616499720) (lf 7583703087) (lf 7583703087)) (node (lf 14698586323) (lf 127554087010336) (lf 14698586323) (lf 14698586323)) (lf 3293449)) (node (node (lf 50029859676187) (lf 8634040095779488186420) (lf 50029859676187) (lf 50029859676187)) (node (lf 34638576050203) (lf 8781415867995595816972) (lf 34638576050203) (lf 34638576050203)) (node (lf 69825498701855) (lf 7674728336952530599984) (lf 69825498701855) (lf 69825498701855)) (lf 3408193))) (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 15235080355) (lf 126458065109076) (lf 15235080355) (lf 15235080355)) (node (lf 1026937276964839618) (lf 972888580119150612) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 1630363545429098570)) (node (node (lf 253969) (lf 15033491552) (lf 253969) (lf 253969)) (node (lf 129205167038635) (lf 127556100464702) (lf 129205167038635) (lf 129205167038635)) (node (lf 112713499443340) (lf 1044942876024799258) (lf 112713499443340) (lf 112713499443340)) (lf 958547)) (node (node (lf 46732801122309) (lf 112161460944936) (lf 46732801122309) (lf 46732801122309)) (node (lf 1080961229026328744) (lf 972891877848776712) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 117112149942421) (lf 7674728331454972461094) (lf 117112149942421) (lf 117112149942421)) (lf 3227927)) (node (node (lf 120409073868947) (lf 8043618185729653817398) (lf 120409073868947) (lf 120409073868947)) (node (lf 1532061) (lf 7453367388276404027404) (lf 1532061) (lf 1532061)) (node (lf 123709622460577) (lf 1044949474571059248) (lf 123709622460577) (lf 123709622460577)) (lf 3342667))) (node (node (node (lf 1122437) (lf 3506559) (lf 1122437) (lf 1122437)) (node (lf 810742502202294404) (lf 131956025983066) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 963883583311200390) (lf 7453250300183650320406) (lf 963883583311200390) (lf 963883583311200390)) (lf 69826572574823)) (node (node (lf 1695883) (lf 15704580202) (lf 1695883) (lf 1695883)) (node (lf 11879686315) (lf 7305577260705321746440) (lf 11879686315) (lf 11879686315)) (node (lf 13893198023) (lf 972874287273082912) (lf 13893198023) (lf 13893198023)) (lf 8523800679)) (node (node (lf 1237015) (lf 128654135607336) (lf 1237015) (lf 1237015)) (node (lf 12282388627) (lf 972858892767887372) (lf 12282388627) (lf 12282388627)) (node (lf 118211661586583) (lf 7674638261661448142890) (lf 118211661586583) (lf 118211661586583)) (lf 3162407)) (node (node (lf 88521223397517) (lf 119858981978166) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551866543) (lf 1044949472155140108) (lf 140200551866543) (lf 140200551866543)) (node (lf 15369789603) (lf 7674755366246876266558) (lf 15369789603) (lf 15369789603)) (lf 3359067))) (node (node (node (lf 2751602697) (lf 11543830572) (lf 2751602697) (lf 2751602697)) (node (lf 127005875298467) (lf 131957099724906) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291179273090748661770) (lf 7453367393773962166294) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (lf 140203907735759)) (node (node (lf 3288604689) (lf 98966515908636) (lf 3288604689) (lf 3288604689)) (node (lf 4228243495) (lf 7453232278088559411208) (lf 4228243495) (lf 4228243495)) (node (lf 132505178579089) (lf 7674737335355692335136) (lf 132505178579089) (lf 132505178579089)) (lf 2089150)) (node (node (lf 10134659209) (lf 123156845821996) (lf 10134659209) (lf 10134659209)) (node (lf 34638307581975) (lf 6272613637970259607564) (lf 34638307581975) (lf 34638307581975)) (node (lf 1558297154224275482) (lf 1044943976610185258) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3309873)) (node (node (lf 6375596055) (lf 119859250413626) (lf 6375596055) (lf 6375596055)) (node (lf 4765294659) (lf 7010483405318030360596) (lf 4765294659) (lf 4765294659)) (node (lf 1892455) (lf 8781541999571487998020) (lf 1892455) (lf 1892455)) (lf 3375461)))) (node (node (node (node (lf 286739) (lf 3342703) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 128656551526476) (lf 123705863938193) (lf 123705863938193)) (node (lf 5704884293) (lf 7453340371076686266388) (lf 5704884293) (lf 5704884293)) (node (lf 132506789404901) (lf 972891882277961802) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 112709673787525) (lf 14228217940) (lf 112709673787525) (lf 112709673787525)) (node (lf 15637749897) (lf 882798993305272362) (lf 15637749897) (lf 15637749897)) (node (lf 44535388872717) (lf 6494001596149522546714) (lf 44535388872717) (lf 44535388872717)) (lf 202317723467824)) (node (node (lf 10403094675) (lf 9372026939125384740892) (lf 10403094675) (lf 10403094675)) (node (lf 7583703085) (lf 1044939576281907208) (lf 7583703085) (lf 7583703085)) (node (lf 14430134467) (lf 7453277330577507614758) (lf 14430134467) (lf 14430134467)) (lf 3293453)) (node (node (lf 50031738740763) (lf 8412724202890844700724) (lf 50031738740763) (lf 50031738740763)) (node (lf 1414162721943142426) (lf 7453277316283856453644) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 69825364451407) (lf 7453376415266868084784) (lf 69825364451407) (lf 69825364451407)) (lf 3457347))) (node (node (node (lf 1597587) (lf 3375485) (lf 1597587) (lf 1597587)) (node (lf 12148088995) (lf 119861129461846) (lf 12148088995) (lf 12148088995)) (node (lf 8412670172895966150788) (lf 6493947550754970746902) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 131407411962059)) (node (node (lf 385035) (lf 1080989264223535204) (lf 385035) (lf 385035)) (node (lf 6862972516324592599178) (lf 118761215402064) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 972888580521803802) (lf 5436465223) (lf 5436465223)) (lf 974899)) (node (node (lf 12147925139) (lf 8486466136592473571368) (lf 12147925139) (lf 12147925139)) (node (lf 1080961228892078224) (lf 127552476397576) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 972894631594852500) (lf 891803991993270310) (lf 972894631594852500) (lf 972894631594852500)) (lf 3162395)) (node (node (lf 8043618171440365453450) (lf 102266795671606) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 102266662387868) (lf 7453376395475658784780) (lf 102266662387868) (lf 102266662387868)) (node (lf 123709555343520) (lf 1071975470382039088) (lf 123709555343520) (lf 123709555343520)) (lf 3490125))) (node (node (node (lf 13221601413) (lf 963856091493089308) (lf 13221601413) (lf 13221601413)) (node (lf 1026919682631024772) (lf 126458870415456) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 8486466157489704943750) (lf 7305703369191469744150) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69826438324303)) (node (node (lf 1433759) (lf 16107266160) (lf 1433759) (lf 1433759)) (node (lf 1450157) (lf 972859992011096072) (lf 1450157) (lf 1450157)) (node (lf 53331750412365) (lf 7453340377673756033056) (lf 53331750412365) (lf 53331750412365)) (lf 7986798647)) (node (node (lf 84023517546408279781031942) (lf 8633886968994110799916) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 7231799293808627335180) (lf 1482805) (lf 1482805)) (node (lf 118761685827734) (lf 7453340383171314171946) (lf 118761685827734) (lf 118761685827734)) (lf 3309863)) (node (node (lf 88521223348365) (lf 125356540198966) (lf 88521223348365) (lf 88521223348365)) (node (lf 860289795624386718) (lf 7453160227091591118868) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 15772442819) (lf 8781560010671462629438) (lf 15772442819) (lf 15772442819)) (lf 3490139))) (node (node (node (lf 756683911430455428) (lf 12080021511) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 8486322021408760414342) (lf 909801899371872264) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129206509478091) (lf 891795195900248086) (lf 129206509478091) (lf 129206509478091)) (lf 131407411994799)) (node (node (lf 10805715085) (lf 100066027552796) (lf 10805715085) (lf 10805715085)) (node (lf 11879702695) (lf 8781397851398063046664) (lf 11879702695) (lf 11879702695)) (node (lf 1080978823360118928) (lf 8781541979780278698016) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3187075)) (node (node (lf 14563860617) (lf 131952938975276) (lf 14563860617) (lf 14563860617)) (node (lf 105015642742935) (lf 7305631306099873546252) (lf 105015642742935) (lf 105015642742935)) (node (lf 14698561738) (lf 1044946175633473578) (lf 14698561738) (lf 14698561738)) (lf 3522869)) (node (node (lf 12819112095) (lf 126456320278586) (lf 12819112095) (lf 12819112095)) (node (lf 5570617411) (lf 7674566191972782178324) (lf 5570617411) (lf 5570617411)) (node (lf 13208400238163494748198) (lf 118760409907268) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3506533)))) (node (node (node (node (lf 1106053) (lf 3457393) (lf 1106053) (lf 1106053)) (node (lf 2886000675) (lf 8412697198885266473044) (lf 2886000675) (lf 2886000675)) (node (lf 55531042086981) (lf 1044939577087213588) (lf 55531042086981) (lf 55531042086981)) (node (lf 131957033582820) (lf 1071975472126869578) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 112711552835717) (lf 1008926172627337306) (lf 112711552835717) (lf 112711552835717)) (node (lf 32438747504683) (lf 93466340868138) (lf 32438747504683) (lf 32438747504683)) (node (lf 1495239061920055308) (lf 7453277323980437848090) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 132506789224625)) (node (node (lf 12013723795) (lf 6863008542915004121128) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526761) (lf 1044942874816839688) (lf 97318524526761) (lf 97318524526761)) (node (lf 8043744303020015894674) (lf 7231979452087373643814) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3260687)) (node (node (lf 85232590957988797898440714) (lf 9371972909123995729972) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12550824107) (lf 8781442889593360089100) (lf 12550824107) (lf 12550824107)) (node (lf 105785658228184424664121374) (lf 1044943977012838448) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3293511))) (node (node (node (lf 872488965) (lf 3473789) (lf 872488965) (lf 872488965)) (node (lf 11611218053) (lf 128657222615126) (lf 11611218053) (lf 11611218053)) (node (lf 6912860231) (lf 7305631311597431685142) (lf 6912860231) (lf 6912860231)) (lf 130857656139978)) (node (node (lf 81605370723245044590002182) (lf 15301959780) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 8633913991695749628042) (lf 5682227753418909384712) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6375989323) (lf 127553684357146) (lf 6375989323) (lf 6375989323)) (lf 13651122103079349665842)) (node (node (lf 12147990677) (lf 119858042454056) (lf 12147990677) (lf 12147990677)) (node (lf 3557187619) (lf 6124985642184786214924) (lf 3557187619) (lf 3557187619)) (node (lf 52232641372183) (lf 909818390502785062) (lf 52232641372183) (lf 52232641372183)) (lf 3375389)) (node (node (lf 18143888236557) (lf 7896161326730020814902) (lf 18143888236557) (lf 18143888236557)) (node (lf 8523341879) (lf 1044943974596919308) (lf 8523341879) (lf 8523341879)) (node (lf 7181475939) (lf 7674728344649111994430) (lf 7181475939) (lf 7181475939)) (lf 3424597))) (node (node (node (lf 73735) (lf 774711504212951080) (lf 73735) (lf 73735)) (node (lf 88858040197222780681601030) (lf 139653010145376) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5436383241) (lf 1044931880639922198) (lf 5436383241) (lf 5436383241)) (lf 110621361574202983892762670)) (node (node (lf 1187857) (lf 6862945485923151052828) (lf 1187857) (lf 1187857)) (node (lf 1433647) (lf 7305631303900850290696) (lf 1433647) (lf 1433647)) (node (lf 62128917192781) (lf 1044939577892519968) (lf 62128917192781) (lf 62128917192781)) (lf 69826975227999)) (node (node (lf 12282224791) (lf 100067101294636) (lf 12282224791) (lf 12282224791)) (node (lf 12148170901) (lf 6125012663782550487052) (lf 12148170901) (lf 12148170901)) (node (lf 15101272279) (lf 8781505956480817807402) (lf 15101272279) (lf 15101272279)) (lf 3244331)) (node (node (lf 1302559) (lf 128655075131446) (lf 1302559) (lf 1302559)) (node (lf 1144019320927797406) (lf 7010456383720266088468) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 1603345245797105732) (lf 127557845893182) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 3277151))) (node (node (node (lf 352267) (lf 12214919222) (lf 352267) (lf 352267)) (node (lf 3288670247) (lf 792710508083281932) (lf 3288670247) (lf 3288670247)) (node (lf 120410416439491) (lf 1044949472826228758) (lf 120410416439491) (lf 120410416439491)) (lf 140203773452463)) (node (node (lf 11879456905) (lf 116558702215196) (lf 11879456905) (lf 11879456905)) (node (lf 12819226795) (lf 7305703361494888349704) (lf 12819226795) (lf 12819226795)) (node (lf 1728595) (lf 1044946174962384928) (lf 1728595) (lf 1728595)) (lf 3293443)) (node (node (lf 14563942537) (lf 8412634130898297126964) (lf 14563942537) (lf 14563942537)) (node (lf 104465886920854) (lf 1044923083875680268) (lf 104465886920854) (lf 104465886920854)) (node (lf 120410617757850) (lf 1071975469979385898) (lf 120410617757850) (lf 120410617757850)) (lf 3440955)) (node (node (lf 855771900802187414) (lf 9372026955618059157562) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 13624713411) (lf 7305658332095684329492) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 1071984267817238596) (lf 131407277777095) (lf 131407277777095)) (lf 3424615)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (node (lf 1466531) (lf 8634103163766457532500) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 7674737328758622568468) (lf 125908377247941) (lf 125908377247941)) (node (lf 131957033566376) (lf 130856380121182) (lf 131957033566376) (lf 131957033566376))) (node (node (lf 7527046280383705464964) (lf 1144034161448697946) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 90068884532267570048622602) (lf 96764875751472) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724033677) (lf 972881983451938842) (lf 114912724033677) (lf 114912724033677)) (lf 132507124760752)) (node (node (lf 7748434236364146507923) (lf 102265856147496) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 132503030833321) (lf 7674755336560062316552) (lf 132503030833321) (lf 132503030833321)) (node (lf 1531287650685304852) (lf 855775194974240806) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 3195157)) (node (node (lf 120407060603027) (lf 9371999930721760002100) (lf 120407060603027) (lf 120407060603027)) (node (lf 102816351084699) (lf 972881982512414732) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332689952801) (lf 909823888060923952) (lf 53332689952801) (lf 53332689952801)) (lf 3490121))) (node (node (node (lf 4630618117) (lf 3383707) (lf 4630618117) (lf 4630618117)) (node (lf 15369314437) (lf 123159932829786) (lf 15369314437) (lf 15369314437)) (node (lf 98531217821735768159698950) (lf 7453232285785140805654) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 1071985919098699946)) (node (node (lf 1433745) (lf 15436144742) (lf 1433745) (lf 1433745)) (node (lf 1351106279510458380) (lf 972854494452875272) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7449862223) (lf 8781415878990712094752) (lf 7449862223) (lf 7449862223)) (lf 15168323762)) (node (node (lf 14295670933) (lf 8634103139577201721384) (lf 14295670933) (lf 14295670933)) (node (lf 12148170915) (lf 7231790286609372577804) (lf 12148170915) (lf 12148170915)) (node (lf 12618104422856248573974) (lf 127554489663526) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 3490077)) (node (node (lf 1279039888305635340) (lf 116560447045686) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 96114251522628260181950494) (lf 909804096851623948) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6913024035) (lf 972886383914434622) (lf 6913024035) (lf 6913024035)) (lf 3359063))) (node (node (node (lf 1122439) (lf 1053934681110429736) (lf 1122439) (lf 1122439)) (node (lf 100616656707747) (lf 139653278580836) (lf 100616656707747) (lf 100616656707747)) (node (lf 58829174317131) (lf 7453340372176197894166) (lf 58829174317131) (lf 58829174317131)) (lf 132507192090799)) (node (node (lf 5435957261) (lf 94568469331996) (lf 5435957261) (lf 5435957261)) (node (lf 7449485359) (lf 6272640657369000624136) (lf 7449485359) (lf 7449485359)) (node (lf 132505178595533) (lf 972885282389524512) (lf 132505178595533) (lf 132505178595533)) (lf 1720444884563509310)) (node (node (lf 118209782145171) (lf 116559775957036) (lf 118209782145171) (lf 118209782145171)) (node (lf 4228309031) (lf 7305604284502109274124) (lf 4228309031) (lf 4228309031)) (node (lf 52232909905947) (lf 8781532978078582079530) (lf 52232909905947) (lf 52232909905947)) (lf 3391789)) (node (node (lf 2080595991) (lf 8412670162993851039802) (lf 2080595991) (lf 2080595991)) (node (lf 4228259873) (lf 972862191839690772) (lf 4228259873) (lf 4228259873)) (node (lf 15638241507) (lf 7453376426261984362564) (lf 15638241507) (lf 15638241507)) (lf 3408225))) (node (node (node (lf 1400971) (lf 12483354682) (lf 1400971) (lf 1400971)) (node (lf 11879653543) (lf 76973666451468) (lf 11879653543) (lf 11879653543)) (node (lf 8634004080183119200394) (lf 6125039693076896153626) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372026984762365821102)) (node (node (lf 14027202705) (lf 123155772080156) (lf 14027202705) (lf 14027202705)) (node (lf 16040583343) (lf 1044931879700398088) (lf 16040583343) (lf 16040583343)) (node (lf 6107619411) (lf 1044949473497317408) (lf 6107619411) (lf 6107619411)) (lf 3178761)) (node (node (lf 118757994446984) (lf 8265096207105371308084) (lf 118757994446984) (lf 118757994446984)) (node (lf 450601) (lf 7453232280287582666764) (lf 450601) (lf 450601)) (node (lf 53332690034719) (lf 972881984928333872) (lf 53332690034719) (lf 53332690034719)) (lf 3211583)) (node (node (lf 6509830173) (lf 117661435084876) (lf 6509830173) (lf 6509830173)) (node (lf 14161600707) (lf 7453250299084138692628) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 8781560015069509140550) (lf 131407143526567) (lf 131407143526567)) (lf 3391851))))) (node (node (node (node (node (lf 155659) (lf 3260783) (lf 155659) (lf 155659)) (node (lf 15100813471) (lf 125358016593996) (lf 15100813471) (lf 15100813471)) (node (lf 1613893) (lf 7674638249566820237332) (lf 1613893) (lf 1613893)) (node (lf 1044962122311188646) (lf 127556637147206) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 80999653353768227677749252) (lf 981901276328181844) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 128104447402121) (lf 909815093511405600) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535388921925) (lf 7305631313796454940698) (lf 44535388921925) (lf 44535388921925)) (lf 202317723713616)) (node (node (lf 1812127763) (lf 126454307012636) (lf 1812127763) (lf 1812127763)) (node (lf 3288703017) (lf 7674701293364533772296) (lf 3288703017) (lf 3288703017)) (node (lf 14295916739) (lf 1071984265401319456) (lf 14295916739) (lf 14295916739)) (lf 3178765)) (node (node (lf 32437539397651) (lf 117659824472116) (lf 32437539397651) (lf 32437539397651)) (node (lf 32439015923739) (lf 7010555458514021908492) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232909938767) (lf 972885283463266352) (lf 52232909938767) (lf 52232909938767)) (lf 3473729))) (node (node (node (lf 1335435) (lf 3449251) (lf 1335435) (lf 1335435)) (node (lf 12013887651) (lf 128657088397396) (lf 12013887651) (lf 12013887651)) (node (lf 954875284410613892) (lf 1044946174157078548) (lf 954875284410613892) (lf 954875284410613892)) (lf 1630363545429098538)) (node (node (lf 385041) (lf 15033171979) (lf 385041) (lf 385041)) (node (lf 129204361715875) (lf 936857581996605510) (lf 129204361715875) (lf 129204361715875)) (node (lf 114362968211596) (lf 7453376403172240179226) (lf 114362968211596) (lf 114362968211596)) (lf 958515)) (node (node (lf 10182836931262867980292) (lf 8412670153098246389800) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 8855234388183685070992) (lf 1044949471886704648) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 119311307415701) (lf 882796792738512934) (lf 119311307415701) (lf 119311307415701)) (lf 3277079)) (node (node (lf 6862900449933387776138) (lf 8412553067204515938358) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1482925) (lf 972885281047347212) (lf 1482925) (lf 1482925)) (node (lf 15101264080) (lf 8781587024572645507120) (lf 15101264080) (lf 15101264080)) (lf 3391821))) (node (node (node (lf 13221568645) (lf 3539327) (lf 13221568645) (lf 13221568645)) (node (lf 1026919682631073954) (lf 9372026973210245202010) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1035941177349128326) (lf 972870988067061782) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 69826572574799)) (node (node (lf 1302663) (lf 15704612970) (lf 1302663) (lf 1302663)) (node (lf 1417387) (lf 7453151213295266594824) (lf 1417387) (lf 1417387)) (node (lf 16040714443) (lf 1044931881311010848) (lf 16040714443) (lf 16040714443)) (lf 8523800663)) (node (node (lf 10256632915856606773254) (lf 131952670539816) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 12550824099) (lf 666609716973174796) (lf 12550824099) (lf 12550824099)) (node (lf 118761685926086) (lf 972874287944171562) (lf 118761685926086) (lf 118761685926086)) (lf 3211559)) (node (node (lf 10805813403) (lf 9371927874227233570870) (lf 10805813403) (lf 10805813403)) (node (lf 140200551866527) (lf 118756651810828) (lf 140200551866527) (lf 140200551866527)) (node (lf 15772475619) (lf 972888582937722942) (lf 15772475619) (lf 15772475619)) (lf 3391835))) (node (node (node (lf 9740061023700435124228) (lf 11543863340) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127005875364007) (lf 139653681234026) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385855918090) (lf 7674728322658879438870) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (lf 140203907735727)) (node (node (lf 5436088337) (lf 7527091322972686172188) (lf 5436088337) (lf 5436088337)) (node (lf 7449468967) (lf 7674593206973476683784) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 972886381901168672) (lf 132506252353681) (lf 132506252353681)) (lf 17114710206)) (node (node (lf 14563860629) (lf 125355869110316) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841255) (lf 6493974566855176880140) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558295504352788506) (lf 7674755355251759988778) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3375413)) (node (node (lf 6375858207) (lf 123157785346106) (lf 6375858207) (lf 6375858207)) (node (lf 5033730115) (lf 7231844334202947633172) (lf 5033730115) (lf 5033730115)) (node (lf 61029808136231) (lf 1044946177378304068) (lf 61029808136231) (lf 61029808136231)) (lf 3391845)))) (node (node (node (node (lf 548883) (lf 3375473) (lf 548883) (lf 548883)) (node (lf 15100813457) (lf 131955086458956) (lf 15100813457) (lf 15100813457)) (node (lf 6778626117) (lf 7674701299961603538964) (lf 6778626117) (lf 6778626117)) (node (lf 128108608659625) (lf 1044949476315889738) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 112710479126669) (lf 14362402902) (lf 112710479126669) (lf 112710479126669)) (node (lf 128104984289417) (lf 891806192560029738) (lf 128104984289417) (lf 128104984289417)) (node (lf 1495239061920104516) (lf 7453232287984164061210) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 132507192074449)) (node (node (lf 12013707411) (lf 139648446742556) (lf 12013707411) (lf 12013707411)) (node (lf 7583703081) (lf 7453367386077380771848) (lf 7583703081) (lf 7583703081)) (node (lf 14430134419) (lf 972874287675736102) (lf 14430134419) (lf 14430134419)) (lf 3162383)) (node (node (lf 85231410240267290920763402) (lf 123157382692916) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12819325107) (lf 7674638245168773726220) (lf 12819325107) (lf 12819325107)) (node (lf 69825364418639) (lf 7674737344151785357360) (lf 69825364418639) (lf 69825364418639)) (lf 3211591))) (node (node (node (lf 1597603) (lf 3391869) (lf 1597603) (lf 1597603)) (node (lf 15369314467) (lf 123159664394326) (lf 15369314467) (lf 15369314467)) (node (lf 1026937276964839556) (lf 7453178242589612261398) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 131407411962027)) (node (node (lf 385055) (lf 15301640199) (lf 385055) (lf 385055)) (node (lf 8633859947400709554314) (lf 15570215006) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376005711) (lf 1044946174559731738) (lf 6376005711) (lf 6376005711)) (lf 811091)) (node (node (lf 14295408787) (lf 117659019165736) (lf 14295408787) (lf 14295408787)) (node (lf 1466419) (lf 5534689831825006821388) (lf 1466419) (lf 1466419)) (node (lf 117112082825364) (lf 1044943976341749798) (lf 117112082825364) (lf 117112082825364)) (lf 3195163)) (node (node (lf 8043618172539877081226) (lf 8412634131997808754742) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564735) (lf 7674737324360576057356) (lf 1564735) (lf 1564735)) (node (lf 123709555343520) (lf 1071984266475061296) (lf 123709555343520) (lf 123709555343520)) (lf 3227987))) (node (node (node (lf 1220741) (lf 1053928084040663068) (lf 1220741) (lf 1220741)) (node (lf 1026919682631073924) (lf 128657893703776) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 5436399685) (lf 7453277321781414592534) (lf 5436399685) (lf 5436399685)) (lf 110620845065368920025317422)) (node (node (lf 1695903) (lf 17046757502) (lf 1695903) (lf 1695903)) (node (lf 11879686285) (lf 5903651732698609958920) (lf 11879686285) (lf 11879686285)) (node (lf 7583965263) (lf 7674701306558673305632) (lf 7583965263) (lf 7583965263)) (lf 7986667575)) (node (node (lf 10671546515) (lf 98967589650476) (lf 10671546515) (lf 10671546515)) (node (lf 3557187605) (lf 7453160222693544607756) (lf 3557187605) (lf 3557187605)) (node (lf 118211594469526) (lf 7674701312056231444522) (lf 118211594469526) (lf 118211594469526)) (lf 3326247)) (node (node (lf 10805813389) (lf 9371972910223507357750) (lf 10805813389) (lf 10805813389)) (node (lf 1144019321196298414) (lf 972859992816402452) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15772442787) (lf 936853182406590526) (lf 15772442787) (lf 15772442787)) (lf 3539291))) (node (node (node (lf 1138699) (lf 12080701492) (lf 1138699) (lf 1138699)) (node (lf 8486322024707362447494) (lf 936823497136144392) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 120410282221763) (lf 7674755344256643710998) (lf 120410282221763) (lf 120410282221763)) (lf 140203773485263)) (node (node (lf 11879456909) (lf 102265050841116) (lf 11879456909) (lf 11879456909)) (node (lf 12819243183) (lf 6494019600652427411464) (lf 12819243183) (lf 12819243183)) (node (lf 8855446076609906966672) (lf 7674755349754201849888) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3195139)) (node (node (lf 10805747849) (lf 139649520484396) (lf 10805747849) (lf 10805747849)) (node (lf 104465887019174) (lf 7453205258689818394636) (lf 104465887019174) (lf 104465887019174)) (node (lf 14698561690) (lf 8781559999676346351658) (lf 14698561690) (lf 14698561690)) (lf 3309881)) (node (node (lf 10671579287) (lf 9371981919621785370682) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 972865490374623252) (lf 6644359235) (lf 6644359235)) (node (lf 131407277777123) (lf 127557845942340) (lf 131407277777123) (lf 131407277777123)) (lf 3539301)))) (node (node (node (node (lf 1138821) (lf 3482023) (lf 1138821) (lf 1138821)) (node (lf 6644129827) (lf 119860995244116) (lf 6644129827) (lf 6644129827)) (node (lf 117111747289283) (lf 7305793440084505690132) (lf 117111747289283) (lf 117111747289283)) (node (lf 1080992019110461608) (lf 127557846040656) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 112711552966797) (lf 1035947770391609434) (lf 112711552966797) (lf 112711552966797)) (node (lf 58827831877675) (lf 855780694075883568) (lf 58827831877675) (lf 58827831877675)) (node (lf 114912724082885) (lf 972874286870429722) (lf 114912724082885) (lf 114912724082885)) (lf 132507124957392)) (node (node (lf 14161207443) (lf 100066832859176) (lf 14161207443) (lf 14161207443)) (node (lf 132503030849709) (lf 7453376393276635529224) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 7305766428382346068006) (lf 1744981) (lf 1744981)) (lf 3293455)) (node (node (lf 85232590957989897410068490) (lf 8634112153373526245428) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 12550758555) (lf 7231979437793722482700) (lf 12550758555) (lf 12550758555)) (node (lf 105785658228184424395685918) (lf 8781541988576371720240) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3342663))) (node (node (node (lf 1409359877) (lf 3506557) (lf 1409359877) (lf 1409359877)) (node (lf 15369347241) (lf 131955757547606) (lf 15369347241) (lf 15369347241)) (node (lf 6912925767) (lf 7453205264187376533526) (lf 6912925767) (lf 6912925767)) (lf 130857656139946)) (node (node (lf 1187979) (lf 1053968765970890854) (lf 1187979) (lf 1187979)) (node (lf 1417261) (lf 5903588682303826657288) (lf 1417261) (lf 1417261)) (node (lf 7449731147) (lf 7453232291282698944544) (lf 7449731147) (lf 7449731147)) (lf 1859795)) (node (node (lf 14295474325) (lf 8412724196293774934056) (lf 14295474325) (lf 14295474325)) (node (lf 3557187603) (lf 6272559594774731063308) (lf 3557187603) (lf 3557187603)) (node (lf 12618104422856248672326) (lf 1044946175365038118) (lf 12618104422856248672326) (lf 12618104422856248672326)) (lf 3391773)) (node (node (lf 15944730714125) (lf 8412670160794827784246) (lf 15944730714125) (lf 15944730714125)) (node (lf 8523341871) (lf 8781541968785162420236) (lf 8523341871) (lf 8523341871)) (node (lf 6778806307) (lf 972885284402790462) (lf 6778806307) (lf 6778806307)) (lf 3473749))) (node (node (node (lf 188423) (lf 837761898996252712) (lf 188423) (lf 188423)) (node (lf 88859811084653856798556166) (lf 126459138850916) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 180325276237892) (lf 8781442895090918227990) (lf 180325276237892) (lf 180325276237892)) (lf 132507192090855)) (node (node (lf 1140957193) (lf 8412471988117571960860) (lf 1140957193) (lf 1140957193)) (node (lf 3288719403) (lf 7453205256490795139080) (lf 3288719403) (lf 3288719403)) (node (lf 7584096337) (lf 7305793446681575456800) (lf 7584096337) (lf 7584096337)) (lf 69826438225983)) (node (node (lf 14429708439) (lf 102266124582956) (lf 14429708439) (lf 14429708439)) (node (lf 1482901) (lf 6272586616372495335436) (lf 1482901) (lf 1482901)) (node (lf 15101272277) (lf 7305793452179133595690) (lf 15101272277) (lf 15101272277)) (lf 3260715)) (node (node (lf 2214846491) (lf 131953610063926) (lf 2214846491) (lf 2214846491)) (node (lf 9371806279240076607646) (lf 7231817312605183361044) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 195720855199842) (lf 127556100276286) (lf 195720855199842) (lf 195720855199842)) (lf 3318163))) (node (node (node (lf 614411) (lf 12214255627) (lf 614411) (lf 614411)) (node (lf 26940786663433) (lf 855760902866583564) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314800843) (lf 8781587010278994346006) (lf 129207314800843) (lf 129207314800843)) (lf 9372026984762366017742)) (node (node (lf 14026940553) (lf 117658213859356) (lf 14026940553) (lf 14026940553)) (node (lf 16040452267) (lf 7453277314084833198088) (lf 16040452267) (lf 16040452267)) (node (lf 5839167571) (lf 8781559994178788212768) (lf 5839167571) (lf 5839167571)) (lf 3318163)) (node (node (lf 87970997764232) (lf 8633995059783214399540) (lf 87970997764232) (lf 87970997764232)) (node (lf 855784546461073558) (lf 6494001588452941152268) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332690034775) (lf 127554758098986) (lf 53332690034775) (lf 53332690034775)) (lf 3473723)) (node (node (lf 1318945) (lf 139650460008506) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 7453232284685629177876) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777063) (lf 972888583474593862) (lf 131407277777063) (lf 131407277777063)) (lf 3457383)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 1859747) (lf 125358553464916) (lf 1859747) (lf 1859747)) (node (lf 117111747289221) (lf 972886381095862292) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 130857454731374) (lf 1925227) (lf 1925227))) (node (node (lf 7527046286980976582794) (lf 1026943869671735392) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 90068884532267569981440010) (lf 127555160940592) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114362968260804) (lf 855768597904474138) (lf 114362968260804) (lf 114362968260804)) (lf 132506722107568)) (node (node (lf 1220629) (lf 9371783751342576058408) (lf 1220629) (lf 1220629)) (node (lf 132503030833297) (lf 909801897828368392) (lf 132503030833297) (lf 132503030833297)) (node (lf 12544308434414017740820) (lf 1044939578295173158) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3227925)) (node (node (lf 120409073885339) (lf 131953475846196) (lf 120409073885339) (lf 120409073885339)) (node (lf 855786745484361882) (lf 855760901323079692) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 193520556818512) (lf 1044946176036126768) (lf 193520556818512) (lf 193520556818512)) (lf 3195211))) (node (node (node (lf 4630683653) (lf 3408255) (lf 4630683653) (lf 4630683653)) (node (lf 15369412781) (lf 125358956118106) (lf 15369412781) (lf 15369412781)) (node (lf 118211393151171) (lf 747680007824130070) (lf 118211393151171) (lf 118211393151171)) (lf 1957999)) (node (node (lf 1695889) (lf 15435874315) (lf 1695889) (lf 1695889)) (node (lf 164929764409356) (lf 5682263782215928414216) (lf 164929764409356) (lf 164929764409356)) (node (lf 14027448523) (lf 7231916398394055458848) (lf 14027448523) (lf 14027448523)) (lf 958565)) (node (node (lf 117108525670533) (lf 125355600674856) (lf 117108525670533) (lf 117108525670533)) (node (lf 12148170899) (lf 7305577262904345001996) (lf 12148170899) (lf 12148170899)) (node (lf 119311441748167) (lf 7010555475006696325162) (lf 119311441748167) (lf 119311441748167)) (lf 3522845)) (node (node (lf 1279038238836817932) (lf 9371900852629469298742) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 105015911309487) (lf 1044946173620207628) (lf 105015911309487) (lf 105015911309487)) (node (lf 15504023779) (lf 891817186132803646) (lf 15504023779) (lf 15504023779)) (lf 3408215))) (node (node (node (lf 1237127) (lf 11275395112) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 128658296356966) (lf 100617059377319) (lf 100617059377319)) (node (lf 58829979623499) (lf 7674701301061115166742) (lf 58829979623499) (lf 58829979623499)) (lf 140203907735783)) (node (node (lf 2214731785) (lf 7527082315773431414812) (lf 2214731785) (lf 2214731785)) (node (lf 3154468903) (lf 7010510420318724866056) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353743) (lf 882793494203629600) (lf 132506252353743) (lf 132506252353743)) (lf 1720444884026638398)) (node (node (lf 118209782210711) (lf 117659287601196) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309015) (lf 7453178237092054122508) (lf 4228309015) (lf 4228309015)) (node (lf 52232909840411) (lf 7453376411968333201450) (lf 52232909840411) (lf 52232909840411)) (lf 3457325)) (node (node (lf 4228112411) (lf 116560715481146) (lf 4228112411) (lf 4228112411)) (node (lf 401441) (lf 6125039689778361270292) (lf 401441) (lf 401441)) (node (lf 15369789637) (lf 972886384317087812) (lf 15369789637) (lf 15369789637)) (lf 3440993))) (node (node (node (lf 1663115) (lf 12483387450) (lf 1663115) (lf 1663115)) (node (lf 11342766217) (lf 936831193717538838) (lf 11342766217) (lf 11342766217)) (node (lf 8634058124478226456714) (lf 6272613645666841002010) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 9372026984762097385646)) (node (node (lf 7674638256168252833928) (lf 8486529180390187106332) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8781505959783715651750) (lf 8781442887394336833544) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107586627) (lf 8781587015776552484896) (lf 6107586627) (lf 6107586627)) (lf 3211529)) (node (node (lf 118757994430600) (lf 8412670159695316156468) (lf 118757994430600) (lf 118757994430600)) (node (lf 434217) (lf 6494019602851450667020) (lf 434217) (lf 434217)) (node (lf 69825498701911) (lf 1044939578966261808) (lf 69825498701911) (lf 69825498701911)) (lf 3277119)) (node (node (lf 6509830161) (lf 119860458373196) (lf 6509830161) (lf 6509830161)) (node (lf 15235342531) (lf 8781415872393642328084) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 972891882009526342) (lf 127008828350631) (lf 127008828350631)) (lf 3441003))))))
set_option maxRecDepth 524288 in
private def p39607 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e8e00f802d088d3d9e0398fa29e1b01d403c829d056e3c322c3c5890b0e3d9c1de4fa58b4a13c2226c06308993e6e13b8f9a9f47065c7d0c733053d3e7e28585729e87196437347339e861cca7cec0fb09d93e6e070874c938f09d44e34f9983ba3e5e1b0874c9f2b0f646a149c784f22bda4e1c3d907b6330a4d2cf93138615c44e383b3134a0e7c35c863a9f270d741af8c3c938715c44e147a58f021e927c8c8290e593e3e081814680db01740364f8d821a00c2732c0451cc93e2e0f580d29f13054408e4f7b84320922790cf21053d392e03e8e4a8ac31584726471580b23dea05ac71501691cc602c87309f0f03f47c2c4c101a53c16782808a8f1f3b943c74f8387d63da2778cef101693e0616f8ecc9eff03f47be479f90561e7a7bec07d05d6034a23fc07f08fd3dee1ae825a863f0c7c0694f798dae1662779c0b51de60522241c07f09053dde03082ed01a53dc60ef80731ee13dd61ae8ecc9ee70d943a64f71820e0d9478b4f6f853e00340c74f6d9e321d5238cc71901693dae02a81489ed3188c234470f8e1e02d2767cecf04ad3d9e7b380b4922b0ecc48a4eff8d2a0caa76fc0bb019a1b5c329868306551d3602a8eff0fae1d3412a800d000a3b7a77fc0550e0a1ca477f4ef19de209627b3c7150eff20243bf4f65859e3d8e34a83269ec30adc1914731820e077403a838506ca063c7a68ef50e613b8600980b51dc21bba7afc7d70eb13d7617886808f2f1e043cb4f059e0a02d27adc04b05923d6610d82448e231c4405a4f5785e21a5a7aac0ef06453d4e10c82449ea302ec1914f4f9e321c2a7a6c107028d0a661c282989e9713f42bb85649d8b01847624f4983e23d1e17783d29e8b20fc3b9c8310ee53d0e40487569e830a6c79fc0870eb21f5c3864f3d81de0b3c1914f3b80f203bc1678f0c9e730bb41344ec585da3b1279bc83f0f8f20c43e34f359dea1d5238bc71701693cce3e187e310891ece41887b29e63097c1b7478384c60dba3b8c7830ee13cbe270869c9e5b07cc1b94f2b8d8e15fc36e4f2983e20f5a793c33907760e2a776c0ed1dd93c9626180d29e0703ac7814ec9817603047644f2385363c8605a8ee10ea53c7e41487509e3b08542f3825a9e3720943a44f19904a1c023b1c05904ee1d8a78bc057016a3bcc0a64f15907a1dc23b1c03700cd1c26415870886271d8c1894e4d8d6a1b44726881a9e271b7441dc6d11c9a20ea788c7e50df71bec41d86dc9e1f38dc3f24ed78d6a3b5c3f24f0d80960262785c07500b20854780829b0e8e3c2641587529de33bc43a44f0780b23c02782c70f10521c1a781c07900820262389c71301691e4641287908def1bdc1894f01842a095a72dc3eb0a6a10f2379c0451cb51bb602b80e104f602d438787130dda1bcc37e87251dff019c00181469dfb01147314efb80fe3be625f80d29def3bcc05a4eef9dde02d277ac8250e493bce3928ef1904a1c4a777c7150ecb39fc0a346f78dee1d92776c079039a3b22390c8290e413b2e03380b51d961bf2775c8090e653b6e76d87449dd307740a34ee790521d12772c82b0e5d3b8e05a872f1dc320ac38841ab80f606aa393c72710121d2a76fc14700ce3b763908edb90521bf276cc82b0e393b5e41e881a849f01f41274ed58dee1d32769c2f906e53b4641f87fd90621ff2767c74d016a1bdc38b424f85ea0ac2123c2470036093a0d7c07b035d3b3610a8254835f044c0d74763816a1d8c765c8290e1d3b2602480989d8f018417c8ec5843209a2761c06105f208641354ec19086205634486f98df2205275fc01d1d7b00bc1224ebb808e396a75cc4cb093d0f4603d81ae879f0f4406683ce9d6f1a7c26186809d6b088c11286bc9d6705641b94eb1831206ea3b4c8310ed13abe07d82109d5b1b2c755c4370a6d3aa673880308f071bec3c14ea78b421b0427b87df0f6a1472752c6c90db93a8e2cf87b310621f72739c5030aa604dc295476b8da239cc3b5481d903a1ad2750c4e50d393a7e39c87b5904e1ed274ec7cd0fc61de274dc7b10f8b20f43e24e9981f20c8a74bc5370f621ef641e87bc9d2b209c3b54e93805600b42e84e9185ea0ab2747c2f3055d3a3620e849e9d1711cc24f44f38db21a1c41d883d101d13a627480bf09e53a2636084f70a353a1e00c802d084d3a1603e821b05ea0aba741c21b058e0ab2730c3fb1cc13a0603f84c507f6120a3c9c7931cff20243934e7d80c6131473dc4470be21af273cc0c5019600c273bc6bf0bb239d636887e91ce7209c4194e71843a087c35e4e6f80c613142224e6d92da0e8c4f94e6b82221452734c6b70a91399e06682109ccb017407a828900d9398e02e828d00d9398603f84c508f5396603f83f51cb1397e2608e5d80c60fcc2234e5b80ba03dc0364e59892e12fc23d4e578982111272ac243046600c2729c45f1ca3158c727c6d10f8a393641e882c9c970bdc1584e4984420ab2723c45f0c511f9e41887e69c8b0aec721c6d10ebe205c41a4e418d7638fe13183729c7b1aec0f781f106e138ee22f85669c7318047164e37907a20ea71ac11b035138ce35b86070c060bec1344e318a0e14240184e2f861a1a326ecc33907620e2268ecdd91b7e179c68e4e2d84420bcc1384e2b8aee38a627e85629c4f13447104e25861a0aea711c4d309ae2812710c43708ad) (q (ReplayFast.packedGroup 6 0x52438b8533087612a458b844d07c60fcc009803d161d3ea655d8faf1f1e2b1a7d3c7890da13e560b781691f420ae47ca4fa19ede2d3a7cac21505ae0a6c7af870d1ede2f345a7803b036e021a7c7c03b010d31ce7b78c729f0f05947c04f839cb62b5c075804100da0a3467a4f819ede30da7bcc1cf01313dc673a85d49edf0d847b6ce390e4e38d27b5c7c30f5d3da6075806c9ecf041c0eb870b0e0e3bd47c88147031e3d061ac838307993ce61f984289e3b03c4785c49d01393c162298d331a6e34a429385e107e610aa780c29b1eda019a76fcedf07be32da3b1c72d0ec6127a76fce5b16fa0ae406d8f011dbe05bc5fb81b7020a00ec043870b0e3e3bd40b48c3d1c6a0dec0934f0196fa036c15c8ef117ee06dc01d80870e163c64780806715c93c065be8bf70076036c0db80870e163bd438f810502d2049c61e83791c693bc60b88d329dd312bc69a4edf84f62b92767c3f907ee1af2766c0671dba38d2748c83b0db13a3e0db8e569d0720b473ec7e10b3d39ee07d84ea9cdf1eb44164e639e3638e272dc04b039e3e8272bc1051061392625e8ede8b0f079c2c3483d80e23c1241cc0591d9d20de02c8ef0906b018c73d483387f639f2418c2e11ecd0a6603a8298905f01dc7b4482b80ee3e0a414c4bd1ef1209e1728f70904b016c78e4823896a396a40ec1d91f1d205e0318f86901b07647b5480b85be3c2a033c05500cd063e039818e84ab016412a408b80e2022a14dc075053506460398190832f01cc0cb408780e2021a232c07708c910f602d843c832701cc0c9425b80b2096a12bc05904ad096602c8258829b015c0a6414980ae05220a5c0570295051e02b814688c701dc231446780ee119a044c0710111202626a848e86a31b0c1a845218d82148228fc6c10a3d1476360851c853f01d414f446980ee11a228dc6c10a350a7603a829c832b01cc0ca45d98d7e17622eac6bf0ba9175e35f85d68feb209c40e47e9904e1fd23e0c8270f811e6e413879a8fc7209c3f447a79062208a3c5c8310f4d1d76418875c8e6f20c439b4501904a1402378c8250de11c7e412871e8e1f20a438746eb90521baa3c4c78b0f111dee3c5877a8edb1e2c3b647618f161d8239fc78b0e7d1f863f187e08f9b1f8c3e647c38fc61f0a3dcc7e30f711eb63f187ac8f3b1f8c3ce473d8fc61cf21f8c81707e1200640b88008fef205c3fb47ab902e1eaa3f5c8170fd51bd641e86f48ff720f43fd47f1907a1fc23c0c78110191f663c087d88faf1f5c405476f8fae1dba3eac8090fa91d0e40487428ddf20ac37746d190721b42416c8370da1208e41786d0904320b4368481f906a1b4240dc8330da11ad641186b48f5f208435a478d903e1ad237ac81b0d6914063d7850087e31e341f840138dea004a378c6f100251bbe37780128dd71bac0094e3980b23e0271ac10700ae3ba2716c0611e7135ee03e8e8e938701f4748476580fa3a0a3b1c0531cc51d660318e5688f701fc23d40a180f2028204ec07901391d4e0308e3884d30184134447d80fe11f2240c07f090109c6030827084db0184136426b80c209aa137c06104dd0ad603e82b4855b01f415642af80fa0aba158c07d05611d4603e8e48856701f4159444780c6111a0b0c05f02c1026e03c809a813301e404c409f80f2027a3a4c07b1c6906a603d81a8834f01ec0d341ad80f606b2224c0630891112e031844a888b018c222474587f639ba396c0f71df91c960308e2c8e3b0bf479247018e4a1c0468c8d7b0eca353410a8c9b00e635ec16c8163181a1c745cc80db057200ec0db8f408e3b326c0b18c0d020a353410a80731af60b6402c8aa100f203b40b48b0501c209dc01b87630dfa1bfc414882b0dd61d143a8871d00263c04766829b0b761b341ad82b7009602640d884fb825213ec72647018e4a270c39687490e023e9c3a98fa900e60b6c1c28215053e1d6413b8f6e8eb30b6c56b875915751d4e03982db1a162b9465b8b7d070a03840da803505721d4a380cf9502c60b6c03a8fab17b6323c5688b5f042a0ae414d8755104a1c047864fab80ea058c16d81df070a3eac10a829f0eaa20947d64faf958e06dc55d4fab80ea2df45fb82b9020a06dc14e8733031d1cb64e1872d0e9332546868d4300e60e1417282150e911cb63968f949e7f1734018475f902e1d7a396c9c30e5a3cfc7d3821500ea0b6c1c28749853e1d5441287488e5b01d416d89c30e4a1cb410a81631f5a20943aa829f070a2b445ed8f0d1db63eaa7d6c2db0e931d247d5c05906ba271c7664f0d81c21d8a396c0ed00ea0b6c4e1872515ca323c02a80e103be0e140b18bf704f600dc08280670dfa20a43968751031e06c47864fa181da01e4169809893871c940b489c28eb3036c15c81b50eb13dd67ba81b503662d027bacb6f036e2faa3acc075070a0a7c3ac87d70e1a3d9c00180869edf1d54412874900b20b6c7ba4f6780ea077c1c28fa1031d3cfe1ee8cb68efb167469a472f80ea1d0c3a0880910561d5c3978f6e8ea73cfc14e47258e4a34646bd8c9b1a9a1d4c62e476587be33323a9c10703ba0b6402c836104ea3b343b2874a8e4b0f6464a8d0d1a86313c03981df070a041c02c82e5042a0d9414f8f670eaa1d4c412882b0e4a1df40a683bd0b1236727d4c3dd19753e9e1ee8c889e9b077c02c83651e99) (ReplayFast.packedGroup 6 0x2bdc1398d3906460adc0438707187a1c3a69ac013171a1df45be8d350e352bde033827315ed34d66478d3515c93b7e2d985d49b3f01cc774870e9a6b03e46d082ef01ae00d46cf86ff0e12021c15b8d349b3f03e40338d9984e636625fbc2e30e251c6e5c68ae50efa2df406b80351a16323c0098d1905c20e140ef8edf1b063674397870704e6021c04482b7090a1c6c5fb8ef11a62367c07e8cb70402166c1918f0581a213aa778c04f08aa3c146914d9f991e342c3be8b7d171a2b9401a8d191dbe035c6ce82731b061c1c0448087056e367c38dcd830e36041474781270252084c1a6840d048a014c6914edf991e1df45be8da1836a06dc65b8d9f9de22fda6ccc2cd064536362ad81969a6b36341914c3d897a34d23bec0130efa09cc61e82ef1e7930f661e8cb707b6346261ec1cf1e76004a3bec01301de01e45c68ae5191e342c72d8cb701be36646ce8d1905de1df401b8bf7101b074479d477d81be075c02a807300ce1bf43818f190e423e443a182010efa30f4083880d032215dc69a477d80be07cc06984a90e260b8c69c871d0efa34c26cecd830dfa019c00180051061360e1c282e11f223c7c6c1800d053d366607781b103662fdc02482d1013136361458d369b070e140ef818e9a87004c661c1b11e753256013884b10ba04d47e7824a989f0744781470185de1c02602c5c70c752e36732801295ef0cac3488d369533196c069470185123cf21f6c2d11dd9004e0098c9500e6350c68682df00b21c046cf8af7138e3dbc62781f307da330c0eb80df15322e3401a81b500ce1bf437f87030e1e1c243a18a790952022410080bd090a166c26684eb1b312a6654c80f11b323efc60281671b352a6603c80df03ae07cc02f807305be016454c8d8d1faa1c3c37e80671f82114c6cc4a9980f2037c0eb807305be016454c8d991f821c740338da10dfa3b7c3874a9981be075c0f9807305be01647df8fb5180a1c5c0858ed51c720d647d8816087db350c7b78c4f042a01cc16f80591532360c06a80a901c6035c6cc8b8d00f21c746d08fd91b1a179c4058f07056e1d1c3a78eed1e121e04602829f0c9e19540828037070e1bbc1f783ed1b3a1a3436a86f90f193f6603c871d1b42350c10a807305be01647ec85e510163c1c15b87470e9e3bb47848781180a0a7c32a8105006e0e0c36986ef07c61d640ac83ce9fb313042258fb18a86366a6c1c21500e601647d88b8d006a019c37e86ff0e123b640b18c05020a06dc375812901120f8c28b84850816360c02984269f6307cc02f821505be01646ce80ed00f201cc0f08fd9095212f47d84fd98e221c3c78486fd0536019c15b80371dda301276fc4bd1b391c760f9805f0e39367e0098d0d1a860b7c64a8edf1986367c3968d991f6a039c0eb807300b21c4c77a8fc71fb13f6e2f284469fb3313c0b68d9a9fab12a425d8fb08e83080404487090e813b7e0798edf04e63f36022806c9dbf004c6a18d0d192a3dbc0b48c4e89f73b3c2154013802613ec1ef8cba9acf3ef41c444fb802613ec07480e11ace3f3457844fb9dbe004c64984fb1fa93f5e1f984449fab09d457882d91f3231140b58d689fa70de40934fd186d21af21f8c3f10f193f3e2e0863a9f97021c093871f8e3e1c2a6b5c72704b113ee76f801319260b647e58d6b03ba13ea6b5c16f17fa041403980591ad61c4c77a814709f535ae6b58d671f9b1cb46b64fcb86c213ee0b48c4480273b7c10a82d91f960ae414d87551e363c64040801304ea38e41ef8361191230bc0b184fb02d22b427e5c3df00262d7c72d8c889f2b01247ca4fc99c2a12f47084fc786c238d27e2c33307113f0e24680889dbf323c76f8d0a9f8303c416f821500b200cc01c8d83093a027415b829b10163c242f287111cbe10d46c64fbf806e075c03980e305be016403386fd1f6a1c3a7decf1510413eee1f984269f7300bc2144fb79ce209227dac4af1b393ece29a814c9f63034c17e8da09ad712bc6b54fad8ef61ad2009c3df00253c362578b1e9e030d641e64a878c7617042e7824c80273b7c13a801286c70fcc226435b8e5a2efa009cedf042a0b5c00980e1150e0d6c1b18b6e99e33c640334c258dfa29e610a8fac89f703847868067006a2d021adca870026038476f821505ae0d6c0b18fa106c70ae401a8f0086b72a1c00980e11dbe085402c82d700ea3dbc61282b914f22d0408280371e1a1bf437f8f191dce3c7c3758ed904aa3c1c14f85bb06c60d6c27d85e507c612a421c8447175913ee389818309f5309610a82d705361d5478c8c24950f396c76f8cf1150d3eb67738f1f1e8309547a0829e99e33dbc61b816719e13eae15b8f9583a20262399c18f0e660a7a543ce5b0026012c54380e11dbe085402c82d700ea2fac0828f0d006e1bf437f8ee71e3e1bac76c82551e0e0a6c14f85bb0d9a0adc1c384fb0362060c04c870f01e233bc2578cf29f1f39c41264f879db638e2612cf0d184a05ac5e64c259e1a3092731ce630ea93e0e1e78b0f879a0bf437040139dbe004c06d8b0f16de2aec0b48fa0961f004c0748e5b15ae33bc386c72d19e910ee3288b2280273b7c10a82d71f06004c5b78ad705720a6c7af870d1f0e2dbc7ba8f8f17d5004e10a805905ae01d47ca8abb0572202c14d85e50eaa3d7c77a870d1f52058c56581dd020e))) (q (ReplayFast.packedGroup 6 0x1bf40338035006e3e840b18b408317396c13c82ef00f203bc16f805900ea062c37e870f09520a5410a8f1f05360adc14f83831dce1c8471c835907e2080464a8d3684030bbc10083cc87e33e6461b429580be07cc069420183a23b220c5c27905de019c01b8f3d1e760a2c0e88c268307064c0c181090316326c13c8b5f006a019c37e8ee71511062e64d8d0b19360b7c10a827906ba38e43a38ed51e121c1414d8067056e00dc7768bda8307064c08482df00ea0164009818301de03e407e871b03162e646e2803504f2019c37e870f095e37220c5c71b05be08541c2829f04f210d20c1c193021209e40c9810905be085403a805900260a5410081df0e360fc45cc803500ce1bf437f8f1f0e123b6414f81830316058c04486eb181a12141f181290a2e102c6d98053085a17846e543f19cb61c6a100c0130212064c14a82df042a01d402c8439086a0a7c1c2838715422e6401a80670dfa1bfc3818ee70e1e1c2476c87431c723c1c25486cd07e230340b18ccd036a022410084850b3613346e284ef0d2a372a1f8cf9107e110d616f807500b21d547848f191e361c440338f07095200e401a84350bca2e9472e8bac8873004c0848193052a10e416784ff199a32547ca8c0c992b041401b81b300ce1bf437f8ee71db23f4c71c44ff80f2017c16f807500b207ac7768c0d006e019c37e870f0952034c1788dcd097a372221cccc31b390fc608281b70dd6064404481290b7610e427f840b07e10a5616f8215192a31741c28d9d053e06c43aa8f1900ce00d414a4c9585be3e620c9c1090026064c64a8e6515a134a633786e0992b0bbc16f821500ea016464a80bb01ea03e407e8ad7163a075c694827316423c3438887171e121f5c14f829b07060adc1e983250da61a0c348843a9a53075c786872e992b0bbc16f821500ea01647328d9915ae075c64a827316420c8c19582b70d221a5414d8b23163a3c242588710992b39946cc8ad703ae367c56581f300be0bbc6988abb036a34a400b8c9505162c82698c1d71a6136661778d991cca0b7c6cf8acb03e6396c1778a790e0e2c841458323056e058c7d44d9f85de0b7c10a807500b207747e38f6f0e4639fc1398b211e1202d414d82b7064e1a4434a8b2309622c726c1c01700d934e62e085e2992b212c64a81d29a6f3f1c5e64d358cb218e2698c0791a53034c254872e9a470e941e9472f85be085403a80590e261c5c78d8f5f1e810a5679d8b4e8327042416f821500ea0164009819301ea03bc07c80fd15a22c1456b8abb0e362c741c281b50e5e1ccc14f8d830402000c78487070e22133404441938212004c0c98c9b15a20a54685c3db19110a5668582950ec732dc020835d039a2f6c16f821503c6040c0a387231e120a6c15b809d0ec632ba685cf3b052b2d7c14a8cb782d230ba14ac36503c60a542cec16f17b50a5616f821500ea016401d8103028e1c8c3948e7f0dde3b5405a83e304b612a421c85e5088e329a0c9c10905be085403a805900260a542ce871b104e39940c9482781020b7c10a81b51eea2b5c6668385053e1d5477a8f4d02ca30da2cec215191e16745828e8f0e62209a5dec2f1064516762ce804502d22ef22cec2151d1e1cc42ce4c8f81020b7c10a81b710622c147d78385053e1d5477a8f4d1783058c5654831906205bc606483185be08541c2829f0eaa3bd47a6859d82d205bc5e6429582120b7c10a807500b20a542ce871b1062064e5828ad7070a1cbc14f82010eae3c247758711032615e458f483190622e641ed8b6e90630424009883100822f040364bbd977a3172418c21510621cc40828c3d02ca0f6c5f54c3d87b630da2cec295021208542ce8b0510621cc408288279596058c563459d852a04244138b990e621672413c1cf104d2f061478dca977b3dbc3bec27300d90a5608482950efa2bde58283db15ad1df616f82150efa06c416f82151e060adc14d87551dea2bdc66681b3181a05942c34af783623c0c15b804100da085416f829b0eaa3c6c1398a8986ba38e214ac2950362042416f821500ea01644138b0515760e140ef8079053e1d547848ef50e223d342548acb134b017c7c5482782120b7c10a80131e762e641c2829f0eaa3bd47a6859d82d22d3a2c3cfc718b90a560d881090026161c14a8abb05a2167214ac2df042a0a543becb991eea0e1414f87551dea3d340b28b4e852b06c414a471b83be075c666459d83623c0c04c8ad7009206cc563458780260bc416f821500ea01642c38b0516462c7c1c281df097a3c822c3c01305e21b9c16f807500b205a41ba829517322f045de8b4f070a3e4c4d284bd0b0e209a14acf0300820c5403641098026323c6858b8d15ca1df45be871b05de368469a8cb7187a0b8c69c8109017e03f4698845508a634dc6918d2907e617d4223410985c634e40eb80d7006a2a2457b86fd0dfe1c0c7c887090e86021c10082b7052a0ca40c7819310421a4c08487c51a6216742b14c3d8026323c5c68ae50efa2df469a8cb703ae368461e80fd1a62035c01a805508aa114c69b8d231a52014c2f083f31b3e10a43838485011130f60098c8f171a2b943be8b7d0e36368406b8d35196e075c01a805500e630f437e86ff0e061c3c38487430952022410084850b3613342758d30987b075c6d082ef01ae00d402a807300ce) (q (ReplayFast.packedGroup 6 0x18da536c82106663c541c648318f561f2a413c4d50921205e0fe81bc8abb15747c983611a312036263867a900b13e42b3479585ea0e6c794478d8f561cea3bec0590f2a1e4476a87130012095a3b5c07901da034a3b1c01904891d562f587438fee1e32399c04d01350ef61c283bc8e6311fc24183f5094d1c6e02b853510461e4c0a647018076015c06c8701103a1c3639087068e0306e404346ff8b8e18d2378cd9108a2361a36ac0410135167617886930b0f130c33d455d9f26317227fc1ef0226069a277c28b1ec510ee1af8146881703d4023840a826b39c4027813506961af473880310b860932219c50b0ad90fbe08681e90386069a1f6c1a70356046c2b6438781a213b20c7c2df042a0e141b2818e8327173c79f418b8bf61af20c1c5d10d79049e177832882130ffc1fe86bc814701d417083851e41004e0938013171a2bc406f80d71976396c5c14013824e029408480130316037c07180d7014632246558b5f03060fb45ed418384f201e40c182ef03da205c6538451195e32846568695093a169427441839936060c617816b1959060e1b281031c721c9c0a340a3824e062c06b80e301be029c084801301462dbc5dc818317320bbc0c98273086a2efa0c9cfa102d62eea0c1c27909fd028e093818b01c6037c06a8109002601e4051804904f2060c17783ed19de3e040f9871d102e33dc21d8ce28307028c093818b01be042410a80a70306064c6664183842a3bb415b829b0eaa3bd478d8e3902c63e4c2c340a3824e062c0848013030609e4177807901c6037c10a80a3014e035402c8e5b17d633bc08280371f0207cc38e881719ee338c2f38f0710161d1c15b86ef07ca33640268f0a83f33b3c2134183824e062c06f8109042a02940538013030633345f58385020a330c39941838316042413c81270316038c05180a7021207e40c184ff02d6371a0c1c183020a00dc1c38f6f18b90e1e10a8059070a0a7c3aa8ef51e361bc47a68f0707c610cc2f28c6b06b713042234183981a060c5e641f9842a064c6e2418b824e0294084801303162b440fc8c9b05de0e1c5af80dd01b232ac64483ef06b616721f7c273086a32ba1adc35b06c232da1c3c1f90e02326a0fcc1f916be0374655872d195d0d6e71c874b1cfe05a46178103028d07e606a8d0b0ec63cea0c5c1270212004c0fc82ef03160fbc1ad8abb01ba2c741c3818b07de0d6c55d80d915ae3dbc5e0435b82de0d6a266c5030a510fbe0c582ef01aa0fbc27784cd163a039c72d8ad689df012403c82ef01aa3dbc56581f302c62b5c0738b1d0e3a205c5918b170877179c7d5880a87df0b44627418b85de085405280a7031639945638faf1576041406e80d90e662c7456b838303da0f341e983590da610ec78d8e39070f09cc21a8b2086b70e1c38680d906b50e1e1c380d901ce2ee21c3cb6f01ba33ba0c5c2ef042a02a405280a701aa01e43808a6d158e041472d818b15ae1ccc0738387163a13347b78acb03e61c7440b8b23163e2c5c2f38f070e8e1d3c77287970f02064432a85890aba1b5421e83ef1c9913361398f65164110ee05480a701aa1d54402829b056e0ca434186930875102e147806c83f3049c084840b03f2133438d86ff09de2aec06c8ad68e3713340fc840b0212049c57b804901aa13bc3be8f6f02ca3172277c73102ca30f2266c40b0212049c053816f02c613320fcc40b023e0424093801309de209c6a181f916dd13be0d88c8f10623cec55d440b8212085409380a70026102c73284ee8dff2e6406c8ccc89ff08540c944ef960a395c563440b8362102c79d8f74881706c4647840b1e7605a455d440b842a3cec5cc840b169d133610a8b051596102e1c28f4d1e6a0a7a0c9c38506ba063e731829e83172b1c0d98ad683070d947b641278212004c18081831522062c0c98279031e049c5c1803500ce1bfc38484ee832b19943704127824e20345fe418f824e2ff413c8c9303623cec5c18035036a019c65d86fd0e42058c205412784f20ebc6498301020a00dc03386fd0dfe3e443848ed9099a049c094834f09fe2e0c04382bb0eb63c543e28389031e06540f084f90ac513fe6498279006e019c37e87211f8e31140f98f1905de01cc02c807901de3cec1678e5b052a32ec25481d70e260b9c1948d230cca35ba266c1b1036e3cec5c141938316060c6498a910212004c1808d4d05ca09e47cc8c451ada0a2c0c982e504f20d745488301006e019c37e86ff1dce1c2412a8213099a2e0c0db84ee899b09e401b80670dfe3b64082804b059e3cec12281b1069a049a0c9cbfd03262e0c01a80670dfe1c2426684ef9c8a021a266c1b502c632ea0c9c2cf1dda064a205cfc71889080626484468317004c0c1818a83270f6c65d418b9cca2bc20c1c1090026064c0c1818b04022d7c13c840a886b03f477f440b806a2a0c1d782df042a019c37e8ee71e3e38e414f833907e33ef41c5420183160bbc79e828b195d062e13c818b03c2075c67982010316396c0f081d719e5062e13c818b05de0fc405d8435081600d401b8b4102ce2eea205c2df081510d616f8fa1006a102e612806687e3085416f843505360adc17783f10dfa102c0f98a7888731dac1a8440b856e0c8c1458c7287e3019c01c8035006e2e945a08bbf051617841ab824684030bbc16f81ed14f2) (ReplayFast.packedGroup 6 0x6e40d98b5c959f1acc356853695831c840a34abf8a0631aa55bc4730c692ad60ee8f808e3f1c7c5608ab3036a2afa38fc71f156e06dc567471f837206cc55a412981121c7c094508189ee3ab283fc453165941f6031805f0a06152a83dc05d165141e612d8727029935b61ba837306820f4a696cd6d0fb531b6031806100be31b41b08d2c9cfb1b7473e8844a0ef1e24423507585860c8a1bbc06100be0f0c1a08376a0e7018402f833b06e541c62df8606a0df092c836c3a704913dae3658f6b1d5941ae00d8268a0d30b6441c5067856a0e8c157506585ce095a831ce79088d41862fc8f8aa0bf0fd423d505d820a06dc0c8505b9d6a09a282cc55f032d415e0ee810702994156286905388061af2828c2df04b5413e0288428a09b078c0a6504b8396338a824c4c70c5a100c23e4f998aa2400c2d481631f31411e28586ad0d5215bc2b6818108b60e2c7f98624a08b060422d8570a087207c4008624a0831de43e68564a07f20043e5503d8e62128a81dc06104d6009c0695039810a3a7a81bc65f0dc140d628186bca067104479a503182b240be285856d1976153a816c40f0ba940ae0f68ee89b3b15ec6ce86af0d56189476886d89b3b15ec6ce901c8a331abc28c85d4998717047e78cc30c6940a623984a4a04f1eb43f64ca78bc6014c65350258b820a8431b5023810a408640f87ab092910be2da842f0c49407e0188e31025e14aa80ec57b0ac539be7378808a03716e43125019811e128a74fc1c11d3e147a80bc5571935405602680a0980b01fc03e8c049a271f8c4094c678c46344a5a8c40709492d3636083390776359a455c4d30d0d22762d986bf1c99121e44e8b51090e2d3244ec4890916319a44ac8ab112a15fc44e48ab8aee1624455501389aa3a0a808cef10b41403e71b86da8f5f1ebc3dc851aa01b117c715500b885214ba804c63f0db5401e32b8698a00b18fc1d786e2a00715446064b2396461b42800c07f00f213842514be18b6a175a5b2c29716c92f4e03f807b0ae12d9603e8bd316ca06d40db8be096cb2f4c03c807d166e06cc5b24fff88be158a7fec4f90a393fde03f807b1fed3fee2da829708be18aa7fcc76d0f753fde28285729fab140c2a9852a9f3f00d40334a819fee3f5443f80250182058406183cd150221e22f7c5ef0d792a06429833900fe01ec540877b071606247cf889a95033f6444d818900f62a043684ff790fe0ec443c4ff5903e1be43434ff390021dda7f8c815103d31fe3f585d497a701e403e807b16ae31fc0dc8bd29fdf20043134fed8b7e1af27f5c2971fd32a443134fe790761b6a7f2c81f0d171be43454fe38aaa16a27d7c07f00fa34d2641c07900f62d666418b58982330440db8b9c99073ebc5f281b716d12d665ac8c829fc31dec1c54fdf89e2128a7eec57b0ac93f6603f807b1f3d3f561d48fd390f20de44394fc180f201ec0b3816b03a53efe37c881e9f6b13e45e64fb19782146a5eac6590d392d665ea81b916b13ebe0d981b516752dce0db8b729f570bcc110826a9dbb3b740a3492785da086413e826a9243249c20789209f531aa435785369f4305647ccc5030a913e5632587a7107e3d8a6b3c2971acd089e11382290d793e4e3e387dd0b413e4603a82d70e2d3e2e10c828104d53e060838e629edf33bc2414f6d85ca079c3894f6583e20e6c0d34f638d8a1b6a7a7c0f91e9b07b40694f418992112a79fc695098213b277bc2eb0586344610d82ac95fb07b477b4aeb95d62bf413c8d1095d709d413d8aea9e7b104473b4f378a1a0ffc35e4f1f80be3c7a79ac5b50ba93ca63da87fe9e433cdc2b24f1f80c61532786c4c90dc13c2e07d80ed168517ee1ff86e10bf6111a77fc60104e13bde17783cc9de73d3c0434ef18fc220b2774c07d05ea034a76cc6371d013b2608181071661398e02b8ef29caf014c0184dcd8b921af26e5c0d1017e37261358dc5803601b26d9c1ef0226058265dc4c5197536860ec8ef70295367e0f8839b05ea0f323c6c085092a1e340df4d9d8f9a21143e588010c8618946ccc6a90db10cb6077809c864b0cb405e83249aab0a5c3218d549adf13b42d54d6d9c6e1b626a6c5b30bad350e27b851c9a6f17ac698c7f10fc933ce27b8cf29a3315fc685cf2b19ef16843f0884499e73cac28e87b5108133be285856e99c704340d34cd98c861b6a39bc7370fb93336282852899870bdc3b24cbb87f6111a217c5d50fc61ffa212c425003a10ba65bc81f0df21a32657c0f1013932ae026849b194f0fd42134ca18af6168264dc5050a5532562398432991f1754357851a8ad316242b44c898a0a14ba639c50518d710742974c5d8f161f72627c8210ff618a2622c1590a9d30f619d8bda986f140c2964c2f9c860afa613c81f100218aa612c6b70bc6014c1fb8426981b140c2954bfd88e615ca5f5c4e10b5d2f6e0ac8370979b14745e0c7b910592eee321862897731ed43ba4ba58b8218d25ccc4730ad92e3639e882c96df1f742cf4b5f833e15ba591c73f037d2c8617a83d2963f04fc2974b1d8b8a170c0184b178996167a18fc5050ad90c5e18b831e960b2b5c2d54af78dc2199c33280d315ae139c2d54af18cce034a56bc20d040a034a568c30d05792b2e17e867a958f048c0df4abb880e127a550c1f10dc92a46400881e95073c5439a4a79854a)))) (q (q (ReplayFast.packedGroup 6 0x1834866497592ea0e8c8f886c1105a1ee409191f3010a426c8fac1810ade13d428e51f38d82463450351f192b2476c4b351ef882a479a4bac3a312ea47b68e391eb08f9471e017801d238d47ae06880bf097e131c89086970c260c8a8f4c5b90c9618928f3c5b51ee125d61d18974a3cb0214249497592ea16d4360881b0fc625ec8f1c4150ba9478607e832292eb1b0422d894b92ea252c8efc085105a1eb48eec40d0925476e20a85b50d823dc28ecc7e30ba9475e36091d590361f8c81951d38fc640b28e8c4c701a5473e20a91cd810a472e41691c98f5a124a8e3c40307ea178c3098244a38b012c04d51c3a34226028ddc7ed0fde1db43dc91bb06a147068ce88e4a37f0de44e451bda32623928ddc6b30a3d46e620185d0a36f0de44d951b586fe24928d9c18119dd448625f9120a363144c8d7c1a50add46b625f847ca3570f0c3724ea78afe3a9a5e0cbc10a4146a620a8e88a34f0d046e651a58afe40428d1c3fb098a11f28d0c3791379467e1bf8938a33b0de4476519b86f227128ccc91306fa25c28cbc4fd1c9946563628a56a3270dfc46d519191ca262c8c7c1fd0af640428c6c5b5231739d42eb518985fa1a728c3c5b52085461634786e0a30727c44848189148546063259136a2ff16242b1517d8aee40428bdc6c70b123c4a8bcc483097e129a8bbc12f1f113e3603f85290a560fd47c64b1f883e2c7a8bac7ff22e71f8c79a51718d7e264a8b7d11f10dd3a7674e838ca2db07c41e94b6f8f8e2dba8b5c37f128d45a626b8686a2c3008c8b051678a1a00c28b2c6c9076a1b6a8b1c20301a545860658482a2bf0f0c374515d899616aa8adc5bf0c1545663dc87eca2ab131c17b9154a1d343a435186a50c5640fc2b350e99042309c3e290e8a2af100c1fa85e2a2ab0ad40178482a2a707bc08981a8a2a31acc28e514f81f613c28a6c5b32155452e0fe81c0a2932e340e051478b663dc28a2c4d71de1393e7279134a2871ff48a0c8110d0d44de2c49136a27f1b1432286d8a27b03f4195513b87820dc289cc2c3052144de21b8e08a26b13e480e51338a3614dc227859ea26300c41a4912f8a1e1af2896c1530a9d3a6e27c88051d36146a895ca4914c628ec843c4370aee380a56dd08715b544a6287815d0a9d449e029842aa24b449452749bb86f226ea892c57b1485448e1bf8944a243131c34e511f86f221d27d3cfa707c1447621b85e8a23716e436586f4a2331fd43ff862aa22f0ecc4f44d0b8afe0ecc0fe8d0aa22b10447445113880e132c2535111888a182a853c12303fa429c6a1510f828a14e2886c123086e307a885c379139944261bc89d4a20f200442186daa20b242c0918a28a2071b044c051018c8a3d8a87fc1e901a543f621084a69b43015c6d050fb83fa3bc2879c6bf21e543e60fe81ba8e6f07f42d1873703752f9611082f305692f8e5f183d917c943de3068680a1eb07a410850f38b6a309a84dc6c102462c8a051c1df01451d0606c8740a1271b148494f9784f23e5a7b6c0591ed93e862a98fa08e37079438d43bd85c20ef27cdc2d91f35422e265909aa0b3422c7024d9d8c8636727e1c1e120b1037606e8fc29e7f03f479f4f4f85de3d3a277c0fd09dd10ee0f1843a8ad313f42b4429985c20a62417c4b7105d20ae259882a9053079c414482585c62092411c05b10453d4e13f8f52a18f014c86340898076022277fc2fb1dfd43c61da8ea4903b015c40e50b18be642c2851c2f521453da60208f688ea30bcc3a850ef80960932876c611088d43ae23f847d0a0a0fd429750e98d5e159a873c19f0ae1439617b80d2a1c713542cf50e18d86207a86fc19f2185437672182bca1b70d041b750d98d8e1b6286bc2ed04dd3de60768f78a1ab086413640a786ea21d2052c6b90c0d00de1b08279020600dc0538147015e029476dc2591db6019a053c03704f21ca473f8ed50e0609640538066a1a71aec1b94f53808a3d4a762c27d1d894346078809ea0a308548284c11809e050a5b9cc1119392d865b08b731915433e36586c714c5426e229909aa19b16fc30150cb81ea0caa844cb2b21123812864ca25082a282a779c0351de51b5607586d4a18f0a2c16185e1218b086c12450c38a0a15ba860c6bd1d9e42fe2e58030a17b0fcc3ac50bb8bea08026bdc2211af542e6172835d106d3bce06b8ef300cd42de06f8066a16b1b841e950b38b9a11c431a4679843209c233bc67701a219e269bc5b31a9a191469b50b18d6e0a1475a82ed04d542be0268098a15b007422250ab86623932832c5e720c942a627c851aa14f1ecc3ee85a28e8300ec3a04ef19de2168a852c4b91cc5428e1c88764a1430d646cf47938f2610f284fc5150d792d860dc81b316c142760f285350291426e6f184551c0102260dc80d901111d060dc8740825300ec06c812895b3178c35b852e95ab140c2974ad395a62b642278ad4a133032405c82c50651425e2c987d90e55425614b8dd8a12719142f4509180c6017c35b854ea11f19141da8f62a11b038413b82d90e1e398c37e800300cd422e2288deea113114c70b4fa9842a20e2783c2df1e0d336e7d485e899af335c2298cdaa10f33ec2298ce8a10b1adc2a5508383fa21427b9c2e51ee53e0601a8eca990f031c00f80150396412c1d08142825306e40944b5d96ba321c0db8b6c96bb) (q (ReplayFast.packedGroup 6 0x488631f86e09ddb13842d58eed094d48662df860d0bc5406e2a390df074614142b7921912a2406a90fc40f1e69486e1bc8954a037151c86f83a30a0a15bc90c86c308b6259c90d921d21be240c36185050ade0604525882d104207f439e87fb21f2047c2959211202215fc52e90370dc2295c31f901aa437240c0c08f8d140e485c5255219830245c44a79219243648762708492a43723944c99171131e206c41681fd0fc61cf40dd811f0a5e101c79a521991ca06047c6897b131e485e042882d0e7a205a827c52919360fd482741bf905a021439e87ad037d3e3690a847d005e008c00e85571f19485625f84938aae169a0dfc493037e484e203811f0a5d48462a98a30a41f29548f48a4ca41b12fc263869aa4171ffc3f485eaa4131414855c05311bf013c297454791be151c5134f63876a3e52768c64b23d23b447b145478a8e47fc85551618746471a855d16112a242aa8f6c341073d458646f8a1ea157237c4c0494ba3d23b448fe48df8a8e47fc2a3894b206e46ac46f899b0d82296452f89d5148616cc36684f92155393e27c89cb89ee28b246fc8df0a8e47fa4d8c3a323d9237e46f8547129626c40ca91ab0d82116c727863f1395393e24183f522c201fc37383c5078e034c272869d01de129a4d8c5471296065423f494b9c9e252c4d852078b62178a902c41512a54806208851a9c9f151c8ff85471c9e47544a59200a3ab12fc8ea52018b561b041059200a40710444a95201a31a240a4c1c48313061cc2727c5471c9e47fe1d191baa3fb192c36286d8a3f713e44a951eb84c6436a727c94b0a8e393c8f551f5869e3932727c45b0d82463472751eb874a243a8efc37f1269477640d8e950fc6475e1a886b10bad4756270847e9297252c2a3899b02461b047da8a4292970e8c2a391bb1296048c360854723aa1b047da8a3e9c9f1b045258e4f147d26ee20889ba932b03b404c4989898e1a5a4c1c01d1ef1252e36091d50d82151c22d894b074620843e291bb1312265427c91350ac626342c484e1130615542d351bba38e47ac241494b8d82116c24083a3238e252a4ddc12323763cd24dcc01b1c5926d62bf86d88a8f151c8d586e10c7e47748ef91d7137640dc8d5837908b626e44da85b90d9610dc31291f18ffe1fa42f451ef878e1b928efc98123bb151c8ee9151a2a2266a8eed1dd074a46ac8ce86e10c7e116c09186c11036207c3da88010c4a1abc28e51dda06e1b8431f845b0d82207c40086250b7226628ecc7f70bd1475e67783930dc945468d59108a23f0cc436686f49397461c88547a98b72192c88e45478f52272c2a3807f236211bc22d91510d8628ac513888b103e20048f48a250b7e18342f18421006208bc88f51518a8e260288fc37f125143de2658ef09397151c4c091df144d2546361918c8a8f1ea44a883a5139611ac8a8854709c2169c2d590f702d6081c88f4f579eae1a7a88fc07f223e184c8c9511f8d3e1a5c8eb82f1223e034a8ebc69f1eee3ec28e5c6130d3d3d767ae869ea2671f843e187b90d8e44ca8d0c57f1e25151e8a887a912a20e944e5890f0d8246c4237807f08b62424428882d103e1ee440091e9120e16fc30685e3080e10841bc8e89006223b447b83470a8d44ce27b857f226545464e583a511c9272e3d489cb09c216ac0fb91a10f52272c27085ab0b4e15548a850f7817a03e434f90f70d394546270898709ee254c2038e5b094d3ec61a08372939745443d489510d82475c8e5845b149e207c400837923d22724526834113963ec28ebca55239707f48d0c1230d821b44416873f0f7247d40dd51518f5225444d0898f03fa46c44cd86c108de01fc22d881f202220042bf91e910de261c4cc850b0b7e18342f18e71084200c22a3c9cb0a8d3ec62a385bf0c1a1d142f184970d3e399484445478a16151c7f68cba939715642858fed2061254e3608fb092a325444a989b1874a24224d7c0810581254e4a891d7074a240a4a8c7a912a2254c4d784e10b4e29643608555103628d43da9114935f048c3608a4f03fa206c36887b50e7e350c0dd91b31469265e8a88350932305642a449538f52254436091d512a6442a4bbc4e10b55254e8eb895292eb104428f495382461b04235807f08b6206c368881f0f6a1cfc400837f14ba47a4458893f14ae254c308826309c21a7c86d8f4f0b55254e5258d4321f246cc518495191be266a4a6c4e10b4d23ae270869691cf0c8418c80d291bf475c4c947a9874625d48f687a911be46ac8d048df874647b44c087a992ea0e948d587a911be239c1bc88ea91cf46ac1d2890323b60de447348df8d820e9446f88e323de23823d4c97523560e8c3d4894d08b625444bb837912a602148e5497786f226c24a8c379139525361d189750f5246ac22d86c1105a1eb44a691db236d25364a68951010a47724a8c37912a125361bc89ae8f5340dc22d91f112ee25344c88997082a02142d9849323b21ea28f8c97b23b6264a4bac975144e0e8c8f6897523e147e6265863f0d3947de02580a0a3e326048efc6c3231a287a8e9d1d3103525d61d2897512120e8c1d289750d82468c22d91df238e11f426391f1121e47cc48351df874a25d447891db120525d61d189750d82116c4b591df1419472e36084152395414e200905292eb0e8c8f68974a3e7207c40091e8a3e3) (ReplayFast.packedGroup 6 0x4c72989c34326254b5e03080c925ad4c7e98c869c9e3b013478e45418a821af298ec96b12d2255c4a7895d0b721b1419986c30f5d4c6e0a98176a63302f405f8680a62f25942bd8960a62b130c2755313868a00c2988c2fb04d5423602c908ca61b0dcc986836ea61f13442d1530d85ea07cc1e9530b93e2192c4f6519fa33e263a984c57f14594c1e0a88374a60b26841bf894883330664095820303a54c0e28783450d794c0627e85891d594bfe0ac89910a9a1434223512ba256295297ec9df081a276a97dc40d14554be61bc89aca5ef05641ba52f58d760dba536c6c314d94bce8b292e725e31b144e852ef93ca37644e252e7a2ca4b9c36d4cc587b20f6c66252ed87660e22975c92906fe2602974c3b525cf0ecc4d652e5833615ca971c9df13ca276c75189e6a2c727144d989bd1d462722087c10f02221af2104c20922c54b860f683d29e5b0dbc79683d2a5bf0f440e940a3842a028a96ec3b322014b6e2698cb6a453134491452d9953632da96bc05f018e0f4c1ba52d58a2615ba969c15f0a9d48a62068de8a33348a48cc52d1933e0c3c48952cf8a2211f2966c4f924c94b2e3628a32a5930fcc22452c78b6a189288ec64122394b163f39140a4cb499441052c38d8e1b244e04f218d8e162427e8f210db14b061da883b22010f161e292bf8cce1b8a95ec4f909fa284a95dc4e309b6034a81fd03f1c754ae62378030a0371afc80d52b78d7a42fe2e490bea56b48bc01852b3882e14ba958c053085200bc1244f339e6614e2359c6b30ac94ab608f92aca55f0ebc5ed52ad880e14c2955c22d047200c2954c45b0ac54a9e4d092a586f22762951c50d1b994a369468e24a54346fc4c75109a212266a94fd1b712f54a4e8cd898aa2eb45d4949529d8862180a418c831091d403e807880ea537116c26584a2a5331b1c27e85891e421b723fac3310d9e1fd267bccf70db936666cc8626a52f13547785295875e1b7a696cd2d0b4141de83b83e09473291c7a58a38a20f441c949c5b50c4d4a4615f928da51a2f82947c6c723414a363b087eea51710448545289882247ea7f7c81f0b6a3fba943c2530bd54a16263905309054a0e4029281a07e189293fc45f091d49f63de8820a4f7042422652798d7e463293bd1590bb149d6269848ea4e7178c02982448f0f1be43c35271819e13aa937c4371c0949b62868e54a4c349842cf4eb988b63ae27f2c30d1fc92dbe5b78562a4d70c2434452698a1a1af255dc45b1575499e1ed8f129fe30c347f852658f8a1592751c40d09a23a8c85447c98f92498e3da90a8a4c31f8440c525f881a254a92ec64322c9496e1868688a4b3101c4a952578fe2203a92ac2190c0d494e3d3883f0dbd49462068e88a49f142c68951ff843647fa926c4f908be146e20684d10a36492e24792498f561eda923c40d23f543f622f8e9a9fbb13e47ee4093812643f2922c6c90db5490e18482baa48328f427c8a1aa4530de4914523f861a32da7efc07900fe02dc0628fdea47b13dc4a9523b888a182291cc4e5094548de7a5857716dd48d62dc86410c4d48ce09b852e869336cc0bb4347868e0d24018523189ae38ba914c37f122d45e68bc84a4a3ff0bac15751bb87ea11f28c8c3470b8a1af26cec45f1b39463e2bb8b6f1c5545fe7398a2ca2a3098c2df860f0c09453632284f2a1bf117c4a550d98b124362849c4c309e13e361328d138c0e1814591c4c908892b6e7388244940713f48bf499d8c86189435486da930b100c2f149838bb2344c717496380620d1c86048fb886e424a39dc4d120451cde1fa84808a8f14dc3e087c8871f012404c41bf8a8e06fc4c1873b13361cdc39d81bf0d8623ec81b91ab071e28d45218a5914be275427e86cf22990e3e0ca838e91f71cec0df83a514ce1b0c5218909231e293a471c1fd0b411cde8ff81bf8a8e06fc282856f243a3e320dfc73b13360e8c2a3873b21be14142b781810e6e1b0c22d81bf141a242490b896a837f280c47d81bf12c51cde39d91510e6e1cec2a390df08d6464447184071cee2962471c5470e76437c282856f0e6e293c29785290aa605cc0b8874516462674471898503fa15fc56d4b238a0a14bc2538081023e06043618b2312114646282841d0746486429784a70092026405e80ef0d021a6c30991228e6f151c282856f0e76437c24b852f023e132c0c08a4f0e6e2422891d12313353d767ae86968e77151c39d89830e76116c9149191074646ec8b889932442461a8c8c3a32452263c39d83a5134246ec8b89190a4531cec91483a3237646ac4a8910aa4530e94914522f8b961af2914c951245148b6077869ca4530e8c914522b8b1215ec51752298d861cec8dd8a3f14ba292c8c78902a09f1adc8275227876a3c4a912c1fd2021485630985e2a41f13442cf5055826e2b62827c2650c15260e1d18982871f120c372838f20a9260e8ea85ab242a260a80dc81b1d2a1f8c1a892130ba926c6282904e8e77406c39d89b09ddb021440b473ba036151c282856f0302437c22d841d0a5e486408f920f11ca26641d185b91dda263c87c873b100247a431292211341483e2a3901b07461b0c20e921921be116c90789070b7220843fd91e90c4a4884487520f883a14142978eed0d86047c2b7818108b6483c911cb8d21f1483e3619219152229342dc8625241e))) (q (ReplayFast.packedGroup 6 0x106c21183a9233209147398f8c83930ea401081c92332389c20e84a5238e48cc20e84a70d6e1aec28285e322f21a3c1d286371f564c32713c0210a8a00849828e73259604dc8cf87c9074a389c203852f0a0a3af49bc917f2246117c9aa4e27a2261b0c1bf882d128624bc3ce8e26a22726644c389730afe389c1d993410db9258e2bf8e828a8b082c28dc5570b51008628d83a92432014c2df860d23324e043b1821d048a099420c8021004e0dcc1b786070c0a344c0af85450cc6258c1e9451b8752146a5a8cd671469146e28d8b5109c22dbe10585aa96a3146c88192eb278215543e4882d0f722d441bf9251130d2d46928892e8f9346d44bd451ba206466498281c9233e4bac28d87c9074a448c5a88ebd105a1f8493993532536167a5a8d12325d615ec9a9845b16a247ea3e4d39d08b611cc75e84f90af61f248898b6e9d7b477c4c547c98f9244d228dd19f260a440c8cc851b074a448c41687a70fc220fc98a8ebd24e715fc81889e307664daa75ed1fd0b3e1344505451ba5d6467c8cc937d25fa0e94993845b24e640c42ac8ebd0a360dfc183897b081a361a28dc92f124a13dc28d53c7848a4f1610c8eb2a7870cec6e653c1841616a29dfc0510396109c1fb8572a77b19749c8869ca7770a5c15d5273a6fa49ca9ced39d26453b4622f8ed088ff11fc9bf9350a7734dfc89053b7886e28ea9dac41d094d4ece20d85070a5d4ec632b8636a75f471c24053ad8d5a1b729bcd3791dee49ca9d5c57300f600c29d4c7510c094e9e1be8954a74b134477853a3a6321a6a98bc07f262d4836612856d241a4e4a848c6b70b8a31142a78a8121214e861d9838aa73f4c4c9cb539d974a1a3c251539b816e030c19152d5833a4b529ccc2eb05614e5e28586bca72b471c2415393a38e11f29bfc0d126fd4e4617582f10c6d4e3e2e086571dee18da9bec3a526f94e3617582aca7170a5c1c453819d7a486297dd2fb270149c605d9270a7133d5498c8698a6471704991938780a6178a803c60d200d3d460668f509d7b014c75e8426a70b4cc49c1c2ef06452ef698c8bbca70328ac8fd8a48a6ff02fc19140dd807a03729bbc21b056549ce993937f26ed087635c821d24e54dfe32d912117494df677b85c1264e18dc3488ca6a6cb07c41e8476380561d8a98bc3f500614b8e890847aa2c728ac9b28a549a33440c68c9163262e262c4f293431485458e9be857b25c60eec8b1537d93ca0eec4e2537b81a20ab29bcc5c10c6e18ec32d9377a38e11ea97dd2fb14214d965338a11249a292298bcd190af64b8c78986ad0d8a359c52f4d1992b225844ae93171d45176e994894e8537188c14d41d1880211ea0e4c3a9074a34642ed81c903a23d6e2ab85308393466496b8d190bb601e40258f5b26ca17041d593270c6e09148e3865b0cba087410c81c908f6023c069815506e54d9668c85db026e14bc35d86b70bc6012c8cc92d7260a467c68c85db243201e429785030a0a38c4118821926ca0dcc1b78155075e348c177869d099645fc9658e7c8393141429781c90add45fe915917f0afe28f29b2d31926ca027268cc3a51a314d7e936935ea6c3281450d9247147949b6897926ca5e31b7475292f09a3334640e783ab00964d842d553758c7e18da9b9ce5b0b554d8e4a1837f13314bf6488837f129d272e4e58f12a2071b0c88152cba19e4b2a4e5d3370766272c97e8952a6c313846574d1987524d841d58f6900f2466496b8d190b82012c99382451eb64c4c10c86370cb619749b99363011e034c0e88e5b26ea057c1b953758ab205fa9b9c473013a4cc41b7537182b23acc9b7c37126db0be41354d19a3324b5c9b083ab00f2012c12293130056171410c8d190d7a466475985149a33012c12282191ed239c48cc919f09ea142c1b78559075e4c1497591230d822f3408f936b02fe07dc68c536b93c6257c9a18986979b1b045e6536985fa1a026b1c4371ac54c7698e896ea6cf14d455a512d93ee0ec44ec50918d6e44b484853658d1e4a1424f5363813a02fc23d53278b824c9c5d25361875600bc00e83a904894d7e19d86bca6bb11bc24f4d8588f22e9257ccaf91b0a11446c75091a12200c29adc51326b5272e95e89caa6b715b42b7847d033a39e29acd2bd1396285a98ad315233d4d5e0cd856ea6ab4c148919353a6aa0dfc9a953559296250a9a9c94b13314d46890847ea62b4bac891931506fe25ec926898aa62b24d492689248bb70e942ed4f558d3e4c5434c41f582aa07d278ec93909a224922edc5db0c1a0eac78e8f54a69f4c4c35e534d93b2299c5088a4908be15729a5d3210d79176e2ed82b71e3a17847aac69f1eae3d529a4c9e70afe278a9a3c6c1265d4d163fd8626923f0fcc831491992320ec448f4915876a24529a1c3331acd4d063cd8840a67f1a0434e533d930e4cee1bf892ea65b4cb451553399f2a293a99bc3b313bd4cd61b99333822e1af2998c0bd01760f4a997c3b31f294cb691e8a3aa6571b045e0532992e60a5c4cd531d94ce0a5c4fb45db87563c7499480ef06460bc42ed8696a0ff381c83f8e188bb70eac026932901de027424d832305d63f3c20c841d0bb60ea4982931d23314ca61d58f1d0bc21a7a993c63b04364c9631d865d05594c8e2e08f590c754c8619e833f00614c7603c804d25ae4c4c20386bd09ea) (q (ReplayFast.packedGroup 6 0x33ca0e1d3811149029e452806100be01740bb81f7119e4e042d087db1c6e3cac1d78c3f014d00d602f805d02f6233c452801f002a4f040a1888f0afe41ec02f8c7900c234ec02e817d04f20d840e181cd19622f1c06b80351d994f0606380b900be017409b821102f94efe22d8634a75f04dc0bb53ab86660e2a68bc35f1a2d4e8e2288deaa7131dcc1c55381919e15fc4474c3f80c2017c1af835d187d4df60a1817aa6f3048c290536b80c2017c9a9c6b906e54d3619986f4a3ab1ecc7444731a3aa1cc2996c601262134de3628d36877b077c1de4f9b86c23e6a04bc097094945563189154a2e31b0c8b84e4985d23922777c0571ddd4c56163876526ee093417b8ba48e071d2c3818067000a095a55ac07315694c360228ea8a5f71afc3d352f38cea1b8a96fc13d240d483607d8f24a40f155c29551b5861a0f82578c66515e1458e235856ca257206c3da851d12a60d3c20392071c99444e2bd8ea49a33013402881d2826b02f405f867c81d718dc3a8860a80430ea41d583a51a32008430980eb026a13847ab869720022c14848c4c70b56073c251505980f201fc252505580f601fc2b94fbba0b22caa655c15d0a912626131815d06e50716989912e826b03ac0108613026a066620e9054826b0e9468c8021047a184c11781990bc6170c09a92d517a600c209ac0210c2606642f185c30d721adc90c83a5045e04d4075823d22f201e4018812b038a04740a881530ab211248958559079e32aa0e2c12b0042184c2f185c322f208f408981c5131215640bc49898b861adc90c8989093e0d6c84841998bbe06624c4ce810a9d224e0a8837290d30dc434dc25f22d90666075840722060e940108613026a066403d807900fe030406184a307a615c434d811f10d23eec449855902ce26241b84fbb86f221e234dc0c101860f4c34d8fbb1127407c70d889524e6224a80fc1591f8326445e0c6bb06e121a65e088689f7701ec03c81d30182030c1e985591f8205d49a98989a5ee1aec1318e5f0a9d1a6e46888c710fe21e44468b4d10cd0666010861301d610641d2822f026a08f4018869b0256101c4c4901f033215647dd41998256054c0cc849d1cb61a7c1448176a03f046408d86bc9f773eec989815102f609fc1b94fbb879e4cb4655d27325d2374a34dc513033a15cc655849708d63d5c34d41998256054c28784a30332074c26e84e50a92034c0ba831905223cb617d86989313125c4c48482826b03ac01086130b8204d46afc41d0bc504d601080eb074a184c11785c10bc610849938cab092e11b409a8d190d3701fc98b819901a60824190930c826b0c6432e869a81d70eac07585450269272e2df8a9486930a5c6af40eb8042184c09a8cd1047a08bc4e583a51a3203ac7fb91b481d700843098135139608bc66883490b7e0e941598e73152a4a9c96180ea952b098c68940eba4e64ba454a8f12813b03ac04e4d19a5ae45ba1a4c0210c2604d44e583a506924e2419083191e5a4f5c98a4a958d86176c54a4cd18b86106c2f14349826a00843098e73026e4ecc4e593af074a0f3c8b7823d045e4e241908319051209f404e93150692031480f816b269a4b0c93993d09397008411e8613045e17042f189cb19a20e9499392d725aa4c5a668c1350042272c7fb86130b82178c20d823d045e45bc96a803093970e949bc41358042184c1178c25026a48647dd823d084e00a49c08e87074a0d2c86041cba62e15ca09acd190396008430983a5026a4b5c9aa93d90416272c9064cc5998a35f41ef8cd093970e94309822f06420c6404e8f2d26d63a1c98b93be839704d401086131a320e949aa93d903964e8c34c869f09be1a049b480cd04be0dd4148815102d2059496f41cb8042184c6128d19074a4d5409a93d906420c6413e8f2d084e0fcc0e580291d0e101c04e828925ae440c9e0937d023e059c9ea83af25f61e9c5e092cb107e444c36d41cba5a6348c97b41358042184c09a81cb074a4d5490641cb826a00843098699074a18fc88192fb0f4e20fc97941358042184c68c916f074a4f646128321051202749e5812b03964f042aa813500fe15cc97d91032596224444d858913953466010861327b64e240108613184a4f6c1d283191a324b5c7968e87045e4f6498b93ab0ada458a9d5c0210c26346418c83a5184a4b5c7968e87045e4f6498b842707e631142b6910324e64b2c4e54d198042184c9ec93db074a3094117916f1a324f7c2f185c327ba4d6c9d553df9d0e4d8421353dda7264ebc9ad8e78a6c30d2c7674d19a5f634649b053db8042184c1d29354a7b308f40105353a6a615621a4c34903a53cb62f1827d1e594f5e0108319019e0f4c117841b084639e40a893d4a62b1a0498a53d584fa0dd29e9c6b906e14f469748aa31e254e8e04e8caf27454f3e1b793cd82aa0f4a9e5c20b03a605fc0bb85551b654f2627c851ea73b05cc1485381802a008c213536b83a601ec9b581d2a6fb082c0bb81d302aa0f449b5c19b01a6137c2d553558b82329c9934fbb8c2616fc1318607047a3eea9a9c15906e24d069708176a62b13ac34b530d80d603fa010c3ab00414c26718934ea537141428483d09e5b1ae47965273a4564c2451e51b5a6b600c28bfc1ed03a5444e512864b144d389e0a9811c83930d0475940218042072490c860d0b7e) (ReplayFast.packedGroup 6 0x52d625c8b46a9670e0c1eb54b185b62ceaa57c21920dd52b622994ab956652a60ba8b44a0d741ac03649b9850626e403654a782aa0dc2a52c2c51ea1528e1f3947116793ea603a8fa8a943076c5a3549f8e1e20e437e8005216d1cce12c88371dce0004399549d8e5a2d22a4dc27716922acca4c872d168552665a4845315663bf40799488a377125c8dd549785b220e410a90a3166d52562fa8b489f373e6c597549387b22ceaa48c27f1ef5523e0b68b44a91b2cf45a4840b29170f7c59c548987be2ccaa43c4452887150c5a24b2587220eac4e14b11832a034a4f7c9ef1622114c6f449ef889e114459249eb8a06510a4e9c9ef0762274a4e7c9cf076227aa4d3c3b50766269a4d4c3b5076626a2a42c53f0d7944b6974912ca9074c4c1b8415f82be1522a40c759003a4f72996c4c9265a1804017844ca8ff432452b547d803a111aa3dc1031ddd51e60ac8558885b014c216547780a2050aa3ac37128e707c408e5471808e01b2a37c3f50855450e32b9142a8db081c2d6421d843a091a4f0c119034d26fe4df83b113c151ae27e8536a8d34e4432e86989e4306247904b1588a6113c58a5467994e1092a32c1fd1d61518e1e992f6a6fb005c9be4bdd83fa4c3a5c1c3390762359a5b2c0c1016e08425abc4d50b45216604281230381215657686b720a9212e03c807b03a6212c42a8b6510b121ee14b807f00f201f403d808517062d5c22f818910f52d865b08bdc90b32174a2a8858a68b107482c528188be4a042b15187a4fa14da7a2c6bf230d367635c860299030a5ca0b8f4522c92f669dd8297268a1d6a5b3c26305212d8e042849496bb3c546ec48c396ce06dc64048b9836e2d8a45bd46310c522865ae8bd8912f030c06083cc910322e445088b71186225c6ce8880a8c70dfc439546180fa01ec1e191ec95db01fc03e863a95bb2b743118aeca8bf15d444d45278a4e10aaa2ecf1527551e3e411878f1f8550b62e3942ca8b700bc016834aa5731414297813b0ada04bc95c54598a2215b2a2bc41708de1292a2ac07d00fe3f3aa29c60b0e8a18d2a28c46d0c691cce37e8066893b1274399544f824625eaa26c2070b51512e2739444a893199c34c54478cc64832a22c20f0b5d510e100854ea8830ccc14b838ca87f1874302543d8d920eec7f3543b99b23c3c5f054398b8e18da943c6cd250d435e13790d70d3150de2e386690c6d416e305905b06ce1af2946c2972519416e17c905aa86b043c01854338d7e479aa18c3c323d550be11382aea85b19a43014fb980363ee2a15c049014150a620e8528838b0714018542788e6439aa12c6130d2d508e3348604a1834c4c860542188ae070c854541f80aa038416b80b4a2ef14141a081a522ed50762818f3382b2152a04ec6c71e661b72020c041013932be0258caea837400c2a8941980a214a274bce8909ee3a5aa0bc3bb06720e227ffc4fd1ffd50560ac817aa827190c31353b18b8e4ec2a08c10d022215ba279c6450d8a13caa07c4e1093d503632b86fe96ab01f417b920c836706e40d98b54a81709fc10c836d05f209a2a04c6e50ced501e17b82b4a80b50144008625133a1a8c41d54059086207c35086daa807130422554018ade11ea9ffc5a701f616a2642c6c10f4d2fbe5f781b703662daa5f7cb5b037232125eccbd9167d2f465e88b3497bb2d145ee81b517dd2f7e5eb81b517cd2f665f481b517b12f465e881b517bd1c0e13b8702a7fb00a42144149820e05229fdc22705594fe60f8839b07d94fde05d80cf09d94fd608b8160a37712fc8dd53f388b615b29f8c1a727cf00649f353ef86720e2a9f6c0530062106c9e253eb896212ec5d753e98bbe4f129f3c02d08514d86017802d26c1345e1b08d16a7cb01142f1824aa7c708841798268a7c30bb419553df898a0fec22653dd81fa0a0c03653db8016004441c53d9897a1952137c2fb04dd4f5e0ac817ca7ab15dc2d053d185f619e29e5d3af26263aca9e2c05304994f061328244a75f17242208606a7030cec9e29370a6d71adc2b7518d8d7615223a1c7430bd144ae27b912aa287171c3025139894e13c423684a4a0f70a4c7e24fefa242196c31a4fb384a20dba77cc7f7108535b68808f0f1a9934ee19c881707621cd478a838a98db450c3124b1380a64c5a464c6bf1fdd23164e88379133122c60f4807b01f63be240ec1e9034d09b675a826c856309141d089c284530ac415682290c691c360f28fb281130224386881c910703c425f84990136007423d48658b8218da3ccc6590d3100d601a886f111e1e64452806100be0de41bf887510be0ddc1ba8373075e1aec46488c5162621f43618ef109a2220c6368865075a0a5c09b8fc50a5e1dd4203841d0fc63cd44584c6d846e46344584b1380be01740fb93af21052326030805f06e61aec4528b13119230fe32c86e096270ddc43e936b00c2017c1ba84d7075e2c4c3bb87cb27563f140c082930c76116c715856f11312c4e341806300c2017437c8e2f10ca1a1c31f860b0c6e44e411b8614919f196431b479990de018402f805d0ab205ec08f916f06e60cbc447888b1a8607363dd876d06a1070e3d98798814f0ebc3724035911e00d406388a50192018402f80a7038607346b68874839b233c363811f00ba31b40e6888b0a4e30fc73e8453089e2c4a0e6c8cf187e))))) (q (q (q (ReplayFast.packedGroup 6 0x18bc1e68b21068a44bc33494f329d93db659a82e516760b540078f6d07a60b7c59b82e5209f0e4459d4f6d85ce2d2c16f8b3705b22ce416a802b0cde0b0c1574f2585ce2d2c00784c31efd3c66263862d1edd088e78c8223044a52145a24f19805e1122764c343209e48ba6d0c2e70a6a179c82b428383c63c6402b80e3298e2cdc37e80070e1e0b9416d8b3516720a0c5598da12a0a3eaa71ac3db01f22cca6d0c60129d90a0e14194d51f551e4e0f1805701c6000400181471dea249c2298b3f0c022d2c25882e90e2513be03a80e304f20d7471c8f1b1eda2d1a14dc2f11e49039e171829a815b52e459a4065801e0b5416e94cf1671003e5a380e7156652a4599800f00ca2cba007c4ef168612bc0738ab329522ccc071906b167e003c59a80cf0f2607c459d82e506ca02b42f2844b197614cc5a080771b411e4e0078b3501ce2acc3c982d91cca2ce23c9cb3100e63b242778b43095e038c0078b3503aa0d8477740e789de2d0c071906b167e003c59a80cf08aa2d1459e8b491cba3f5c2f285f50a66150c5a38b4b165e37141739079156a2cec0f88b30815b003c59a84ef1686038c05681d505ca41ac59f836520f220dc29982730f2502b62778b4301c641ac59f800f166a033c03b8073015a2d0459883fb03de07c45978b3b20f214cc22240e381c6039c71a506b89de3f1e5a18f7388a6523455944ef969213bc3968ab29b8b12e47b98b3e89df003c59a8dc5167607cc0f88b2f166213bc73f8fc689df2d246e28b3b168e07c40f68b3301be13bc59f8f73166201cc0078b3500b2075483580b49ee712f425a8b4b1ee62d02835c00f166a033416f82d920d513be6e28b3b03e22cc403981ed1666037c5a381f3165e2d240078b3503aa033425c8535211a4d9c59c82df09de2cda6e2cdc5165e07aca604f7387f642ea6e2c00f166a0d9417281d51ee6371459980df1f2d3dce0078b350e523b5413c800f166a0d945a481d5019a3dcc71c80e120d72cdc59c84ef858613ba6c6c2b509060e0c6c64edd819e02ec2784e4981ca038471ad4ab1665003e0078dc985022d226e2c1eb03d22cbc71a8b3091ab52a4a45465388962cfa007c00f03d62ccc032c1f32999003e0078b4900ca23545a58b2f0ca603346e28a718bf209aa46ad5070176006c036800f965e2acc0078dc9165d003e59981ed16762d1c0f48b31019a003c13582692a0e17941ac8b4b1c6a12f4174872929f21f5c0708e48801f2ccc0f68b3b03d22cc400780cf019a031c0608a710446088459b839f070a08248a488d49b9337245a582192a0d372655980df03aa536ca818dc90002000c77782dd05c6533459c94f7166d3726007950301be07546e48067000e3b726e4c055001e075406f95031d9a3b2c59882e903e22cea3c9c0cf017642b4036406581760334835400f84e60194597948f001d0196139879300ca003a3c9c273019a09a400d80bb00da003a032c06504e62d242fb85f91696194e59f84bb017651c459e8359089e2d0c3c994e31675019613980bb019a3722007c0cd16923e2c5a48ab300aa075405d80cd0bca17dc2fc8b4b167e12ec0078b2f03e607bc0f58b3b16622d1c59982e90dae01cc06f84510e221c5c59e8f090fae194c341806504d24f8c1098b3705320adc18483271671019606380c104ca0dac0ad8e56801f2d242fb8b4b0bf22cfc25d8ab32a022d1c59f8535169617940ea835902961cac3cb843d00ca002c0078eef05ba0b8c59c94a5166d541e06694d504d539267248b38a9f753ec5995505850a2d22a81c3592a03033410c8268a9ff0f7459d54fda25e1112a7dc3dd167153e6083807303aa0d7c77754f79d8a0f0477b54f580da2acaa79c4c9089953c60f98160a9df03e44d254ed88a62cfaa75c36d292553a6030836b0d7a3b3c08b8e310a29539e72e94c8a9cb2d241428b38a9a30a1ca68479385f203dca548b3303b23aec0368b3d00362d1c1f2826b0a6a17943c9814a8817102c2278b3ca9c752a4a6054e186be2cba6b5cd6b0295537e0848446a90f0f7459940e996961a1425880e90bca0b540688533290e2cbc02b81e320f22cd41798b371f221f5c32986d7168d41e60f1805706ca00243898f171e36003412d4009800e002483c54878882521a834c075042a41a413982771f9a2aca82bc25b0e4e415aa6ecb4b29b712f45a3533386da058408a933281eb03d455980fd29b3114c5a154bb8a6614d4a5d54d782321af4016802b05f217f4138820122511c96390872506b20db40a58b2e8e4b1c94a6ac5f71691534e30f82b4a9a317e46e58446a99f017407a80d2a99b0f6c59d54cb8bc252ba85bc0fd29922d0a019cb3904f6035485b8033000a52842f09069166a0864140906ea98f01d41708712a92b525455984a902b2531c5a184ad167e3f5ca64c4551679531ea4a8ab3015202cc2548159298a3b6e1ac8fd72806111459e85e5021200e41b58b3504f23b6a7bfc2d905be2ce47bf8b36a92b05640b494951686530459d836929865316a5a8b3ea98704243ac549582b212b425584b1167e2d045a5949527bd53061ed8b329caf3b3c72b54ad80c2019c0198219007200c47678b3ca91b52b4599844f291952fe3698596a97b52b478554bb82c22cba6e2cdc5017e00bc22394b98bf22d22a45d48b166552de10c827f04d5) (q (ReplayFast.packedGroup 6 0x1640898b3100e60194080846902ba0f5c5a3838303c23b8c7e1446988d22cfc0728b4b096e0ef4012801f001e02a406980d501462cec1c88b3502262cc40328101005a11342f2864c88d303945a58391166a179c3d140e5877a009400f800f0152034c06a80a316760e4459a805902262cc40398117022a019401680e50f4a187c2ca8b41100e12e435e862f07aa2cdc1ac815d042a38e43a38f1b1e121e7c389829f031a11a2403c115022e1e942ca8b4101ca17940c587a3167d1e9607280a901462cec08b81150efe4da23d1c3bd004a007c00780a901a603540518b3b07222cd40898b3100ca0404259864d968e016403981e1106e02d41ac8eeb07ae0e0c7e140e5877a009400f800f0152034c06a80a316760e4459a805902262cc40398117022a0194080802d00561b4c35e8b4703c203945a084b50abe02d438b87191dd61f5476a87a51f8616641c1853308d20ad459b8f011c7111a630f85c708d253cc1f58b3e877b02a408b8115005a2d241de8835167d0ef6012800f01520e4459a949b1672533c3c740e58c5a1d5a054c391166a0ef4054864d167d02a61de827307222cd407280a9166e12a405f805902262cc40398065098a13245a38b41169607842af87190f4a20bca51878f84f22aca1dec391166a03940548b370952028c59d81131662003c1de8b3f098a13245a38b4116960784311872e877b3f1c07280a9166e12a405f80a316760e4459a81131662019401284c10e3a2cfc5a58b470bce07847d440e587222cd4089811701c60a645a184c1097e2cfc2ba864d01ca2acc06f8b3302d62d12072cb3101c62d0c25f8b41168e157c2608b4b01ca1cb430440e5a9522ccc0728b39166a038c5a184c1167e179c14489328153044c59880a903f707845a340a98152131425f8b3f1686114ca478ab28153044c598807300ca12a41c88b3500b202d477587190f4a02a4080802b168207ec15a83831f862d1a0fdcb41095201cc03280590e321e9430f8ba503f6157c5a341fb895200b400c846908ce0f9c2428429167902a62548101005613242638b3f168e2d042af8fc307d61e3a051c391166a01640898b3100e60194080802b03be02a414c83bd1dd6028c25484c9098e1c6459f8b4716821e942af8fc307d60e140fd8468814702a408b811501461dfe2f78b48814702a414c811316620e4459a802d022a045c25c83bd1dd604040158b4701462d047e18385166e419c31786bc81472cc405187578ade120a051c0590c3e18c40518b3689732d1c25c84b5167e2d0438ad4f31e321af21dec0a90532044c59881df07222cd402c8073022e0454032802d016a0ef45a345958c5a1af21dec4b9167e062c1004299803e009400780d501c6034c2618b428153044c59881df07222cd40328101003e0094015800f16960a6406a80e301a62d0c26084bf167e2d1c5a085e70dae157c5a280a9100e1e8c9ec882b03f7187c8338b368153038c5a18b47097e2d042af80a91dd61f540c8859503f605ac59942999696044c59881df07222cd402c807300ca0a64a6d87170e263b543c883bd0a66510c59f85e7087a004438a43bd82262cc4039806503be0e4459a805929b61c5c3eb8ed5005a2d1c1de85e708922cfa1dec6d707222cd4032802b27b2187c8338b3720a20d641de464da93609e459c8e6515650ef60898b3107222cd408a80650056419c59b835d07790a662f28b4b02262cc40ef8391166a016408b811500ca006401586bd0b8e16fc8338b37042a0e143268299056e536c7d4827304911936039806502021d5c7848eeb0e22065c25d84b70ab62cfc7408b40877b077c1d7805900e60a4c1c29051073e26ac3a58f1b0efe1c4c32683bc872305441c84eff8bfe1af23c7c46908170e0ca694391822e045401582710d7a17cc5a4406580ca2d2c1c894d507220b547c58b4880cb1e3c1c882d5005618fc16e8b3900ca1bfc170d50504d5019616e8b3905d22cec032878f07220b54015800f05c209c41348285285a0f52170c78f05c62cdc31982dd167218fc0328b3f07220d1435e8513124e180c1708ab30e5a102c5a142e188a22cf472c94d880cb1e3c1c882e116823bfc5a582e900ca2cea77fc02d00563bfc300862d068a41aa032c02505aa007c00782e116821314069878f072200b400c802b05c60b740328b37167218cc7a7904f04d20c6c1569131266605da827c2e1168213143c782e3166e18cc016834529f90b863c7839108b6413c1a282e116760db48568b4b05ba2ce431a90b1169142b6016860129e6143ca6b811c85c30d143c78391005a0ba41708b4b166e1804317906ba25e53ca7c2c01f004a03dc7c2504f88b61e3c1c882d5005609c477f86fe8f1f0e443c78b4b05c62cdc5f282e9209d1e3e3c784c30992415e5a18f6d9ee62cfa3c7c39105aa007c012802b001e034c3c782b5166e0b5c59c94d50cf60c84135478f804a0b5400f800f01a60e44016801900560d1c3c78f2504e219ec135868106420f0ca588b389e4b17f435e478f805a0e0c1c882d5020200ac08b851302362cbc2418b3116823c942f28601167e1e3c5a34d7b874635ec1cf4f2584e21a041e1906723d90e4659a82e505be2cec59b8391166a0b6459c800f004a0b547b694cf15660b9459d801f1e4a2d0c16f8b3705ce2d2c016802b056a) (ReplayFast.packedGroup 6 0x3bd40048b3503ca14d40568b310232015c032802b1e2e531c0058b37087a0bcc2f2837104e1002620583d7167202a459f82991696179c0728011165e079429a8065020202d40048f1681cb02a459f8011165e040417582ef166e2cec1b280e50e190a661eb8b3900222cbc0f280a9167e14d4032810105e20a6473180ad166200b4015807500ee2cdc15a8b4087af004459781e501522cfc29a8065020239241eb8ab329522ccc2ca8b4b1cc600ac03a8077166e2d0425486338c62501a2cace4900222cbc0f280a9167e14d403284b98bce526c0a644a9815a2cc41cd94fe87af39241eb42b5898e18c415a81a509050f5e0088b2f00ca0e460f28f96829b1df49ed843c815b05341c88b4b015a2cd40088b2f03ba0194012800f05e20a641eb94cf1f2e2aca1ebc391169602a459f84c31f8d05360088b2f015a2cd41b080a9167e52d459c8e4902990e460568b3500222cbc0ee80a9167e01942f384bb0972165459c8e49072212a4559836507ae2cea2cac4b901522cfc0568b3500222cbc17582ef166e2cec10a83651b422d1a25cc0a9167e02b459a85e700222cbc25c8361016912e60088b2f015a2cd41b084a8816b02a459f8011165e040400f8025001e035407180d3168612fc5a3871b168102b601580ad016a392459c82ed05c102d625c8011165e02d417c8b3b06be053205ac07300222cbc0ee806500ae02b425c80b51cfe02a459f8101005618cc13844b981525312056c18101522cfc01584b905f21654056826906b252d40a640ad8302004405494d5050202b2319c3590e1a2d1a2cac5e501522cfc0088b2f0202007c012802b001e03540718e490532034c5a18b39015a12fc1428e2d168e2d041ac871a897300440158b490972392459c82851c5a0d141b844b996762d242fb8b4b014612a60548b3f097605360548b3f00222cbc03981dd0202019478b8535168d02b66ce86030d6e0472054c14d015202b2205c01106c22cba1ebc2ef05ea2ce459b8e4904ee3ea2054c011165e0d8405443bd84f22cd20a6c02d088e02a41ac8011165e00ac068827106c22cd2054c0a9168e004459784a903ca13045a180e3020201942628b4100ee3bba054c011165e01940168019001e111422385330bca0ef45a180a9156652a47c280f7166601b40ec827304c235ac59a40a981522ce401684450a1e14cc2238011165e04045a381e5029a39fc72485e500222cbc0328703166a3bfc300811916962cc425e8ab481530ef45a1801f004a003c05480fd053653721decb4701c600b422385e5088a143c2998011165e019408081e5095e3c5c039800916622cd408c8efe815300445978101005a02a417682ef05d62cd459d8b37088a111c29985e5209a03963939050815300445978065020200b400f8025001e034c06a80f91666076477780731662046408d80a881470044a704059898a2d1c2af8b4080230194080802d0226045408b8b3100e6004405180e516960bc417e82f705f62ce459d8b37166a39241c2805907ae0ef459f8b470e2a2d047e184b51dc50ef600880e516960bc459c82fb166a09d417e8b3b05ee2cdc544801101ca2d2c17d8b3500b2044c59882fd16760bdc59b8385042a0bc459c8e49014603440398065020200b43a38f1b1e123b94389829f032e12cc30f83bc87af03945a58117022a1dfa072c01101ca2ce417782eb05da2cec59b8b3507ae1d1c20585e506ba4142205c3d70e8e00440728b3905da2cd41778b3b05d62cdc2058b3f06ba2092205c01101a23e8a1ebc113166200440728b3905de2cec1758b37070a0bb459a8215014603440328101005a3c24772829f032e187c31183bd8ab6120c5a040e58022039459a82f92925039600880bd00320394139827729e9039672480a3002203440898b3100e601940168b47097a03945598391167e3f6c7248fa9166e0bd485c8b3a87235264a4e8b4281cb028c02c8113166201cc03287171daa039459f906503f7001476540e58022034408b8115005a02a641a8b488147044c0fd8b308023044c59881fb004a007c00780a901a60f5c5998f0b01ca2d2ca778b3909620ef406a80a316760e4459a8113166201cc008949687af03945a594db02262cc40eb801108162d040728b4b077a009400f800f0152034c06a8391166a01640398065020200b401580b50e2e3bac3eb83d71f52195459b861f1b1900460088b3f015200b47ed43d782262cc40eb80a900222cfc01686d31fb60e4459a805902262cc40398065004a007c00780a901a6035405a8eeb08162d041de80a31676045c08a8101005a20dc7d48359166e0f5c1c181970ab6120c234c6330d7900462058b4101ca2d2c1de8025003e003c05480d301aa028c59d8391166a01640898b3100e6045c0328101005a179c25d94bd1666075c05a8717106e1df441c8eeb0fae2d1c3ab83590022187c21e86550b121b4ca598196881703945a583bd004a007c00780a901a603541c88b3500b2044c598807300ca040401584b708d21b4c25c8b3f0bce52f459981d7016a1c5c7d48eeb0fae2d1c59b8fc30816195225cc0a9005a111423486d301ca2d2c25b8025003e003c05480d301aa0e4459a805902262cc403980650a662d1c0f0855f016a1f542cc446981ca2d2c25b8025003e003c05480d301aa028c59d8391166a))) (q (ReplayFast.packedGroup 6 0xcac0054011a8862cfa005c00b1686088c55994c900222cdc03e800b168602c40568b3f00c6037c0718b3505b2088c5598e4900aa003c1f980590e2601dc5a084c51dd2034c59d82f701ce03a43a240e7815a2cfc03b8b41098a397202cc011166e01f40058b43015a2cfc03180df001e01642238ee901a6111459d82f701d1016678d80ad167e13145a0807700b211242f281fa80b3088c559805501be392405880e3166a0b640568b3f098a2d0403b87111dca09dc0688011166e003c0738b3b031a1b4c1ea8b2106b20e0c1cd82551662003402c8196831b037c0718b3505b239241118ab300aa02c40568b3f098a2d0403b87190f0209dc0058b4309922d2c3428313056e03440088b370ca22d1430f853f285d00460058b43016202b459f80df01c62cd416c8223156609dc7248055001e08547d48f910bca3d7c3eb8455167a0fcc65d8201088e2d045a580d10c461a1414f865107661cbc59d400b801602b459f82231566037c0718b3504ee392400885e51cbe2cf401c818d19e21e820c6c0ad167e130400885e5088e0f8c1428b411696003c03183d705e63ba459b8009105e156c5a381db03c22ccc59881c7035100461428b41169602b459f84c1001e018c1eb82f31dd22cdc31180e3166a085405880df05b2088c559827700123c1c3a3874f1e121e7c3c0829f0c9e0e0c34184ed090a119c2ad818d00210f5e1428b4100ee07ec06f80e3166a0b647248285168201dc1118ab300aa02c40568b3f04ee179472f8b3d00723b2a0fdc0b101be038c59a82d904462acc13b8e4900aa07ec41c42f39676079c5a34285815a2cfc65d85e5050a2cec0568b3f0e8a02c406f8e4901c62cd416c853320f2510c5974285815a2cfc1fd84c10162018c06f80e3166a39240078ee9166e1d6465d85e520d22d142a182f2829b088c22a8ab281632d1c25784bd02362d0a056c009001e0a1405880ad029a14cca4a8160850b0a14195cb4529422ccc0b582f3965e07945a3428581c62cd47b98b43050a037c16c8223156609dc7248009001e02b40a6853302c20d6439942858bce046a0a6d4b51ee62d0c06f80e3166a0b6472484b90237002c5a540ad81be038c59a82230159038e07182f91676039e1ec80de81c7018400780e316863bec5a0811b01ce2cfa08dc0e31686018400784c101a600a45a485f906b5039e5a380e31686037c5a4800b168a2d2c07381db03ca2ccc0b58b2e81cf0b741f584b300ee39241118ab300aa002400787130f22039c411843d165e53aca5d40e78bca3e2a071cb4920c23db206fcb391692037c0718b3505da17e408d40e384462acc13c814d16862ce406f806301c6088c559800f05e62cdc78387471e12039c1428b4100fe034c17882ef16962cec25884ee850b0bcc59b8b3901c63c1c3a38f0901ce0a140a68b4301be018c5a482231566003c22d84ab09de2cec17780d310b617c42fa863d1696188c42e40e7842a0a1459c80df01a213142648b4116963d8407342f3829a2d0c59c8b4904462acc14dd0c729910a1614d8b38829b2ce45a4828b001e2d2406f84c1029a2cd40318f7d166e085434a800b1696038c195832505de0adc59d82850e8e1d2c78487d501ce2d043a2853319762d2c2f88ed90ab620a45a3428584460f5c559414d850a0bb42fc903a81bf2d2482b869501be2cd414293e081bf2d2482b869505e62cfc1118ab301be2d040a684511679053624b84ec81bf415c5a4869505e6088c559814d01be2ccc27885a51689053603b905700162d2c1738b3f09762d2434a82f301c60024007839109e22d142d28b471666076c41b814d06b252ea1ebc2791e0d0bae17590748723088c3c742f3967e0a6c0688b4904462acc21a94d885370a2c5a440e384462acc14d8b3501c62cfc170c5e71696002ca6c40e3969217940718b431e7e397c65d84a481c7088c559829b166a179407182e109922d1c5a582e708aa2cf41f98449168a150c1c88b2e85c3088c55985e529cd0ad603180d30052111a14dcb49050a0bb414d843516850a6e2f28f6d05da046a14cceb504d50a3e9998b3a84e301b46e5947c8447399446a411b96920a141118a70816b2d242fb89268017002c5a484cb016a0396785948a816b2d1434784c309e22ce42d29488815b3e6c559400b96921a3c261800f01fa002c2f2872d0bee17d45598b35167e015427684f104f22d142d28b47166637140ed80df08a22cf424b8b41015a01dc597949f00be3dfa005c00f1692130c07e82f101ca2cd42ce868f168a13c42d28b471666076c05a8ab3015a2cbc02f800a81cb0a1481d40b5a99e0a3c6c140ad801e037c7cb8f7f05be426459b400b8016515430a40a98152114459f40a985da29c45a440a385de3a62032cb251ec900461e88b30801703f414d400981522cfca5a8b470056002459a800b05f2028c1ac826900223924a724011815a2cc400580a306b200ac0048b3505f209c408d81191e4a02d459b807500222cbc0f280a9167e14d403281011cc502d637087948147002459a800b05f2004459781e501522cfc29a80ad1662046c08c80650202028c78b807500ee2cdc5a0839b08d22f92051c02b1c9202d40728b388017002459a802b1676028c0058e4916720bb405a80e58bca0b82005cb3b01522cfc0808011165e028c386872b0f2e) (q (ReplayFast.packedGroup 6 0x1914760913e83971aec1a08343034e072a3cac12303751e4e212842b009a128a3c8ca47031224323c7c99f0f0f0de44eb47818f0229843258a648f03190c3228a5e8eff298c534864114cd0156038805501ae3e023bec4c101ee01749ee94811372005c7a78fc08ee315c40f886e88ed3034c33785710ada0fb435b915f0dd2367c31e4753810a390c160474f8cd21bfa3a6c643258a3cd23a5c63b0c6a0bdc33f4747a01e1a1a399c0751e45149e02885268e5f101c478841d1e6a240a393c33306a10a661b8837305f20a62392c45f207e1892390c659277d1c6e19d935e8e330d045ed471582b23afc0fd9313278d088e1d782228e2718fc374470f8fce1da48eb470d8822323a381c5b10d52402431b46fd80e61adc5fe46ed87663caa36cc1d3074a4a6a35ac1930c751ace2d986cb0d6919562bb8e828ca714145cc465184824e7a033c5c100e640a410d804b0592019a327c6730dc1193636587bd0fe2336a301c83f0be31dcc3e386b3071516562b681ac89df121c63244af895e13bc491454382121112277c40d124112e602884fa895f104449040ed81da027a255cf0f1e6912a658786e488d307cc17c83cc88cf12fc23d443d80aa09dc16c8eca887707b410880bd079910d614b9234881704448b343e38b5a13042a643d7827a14ac283850925550f563138ff307110ef619d93c325690e6e5c68eb0872304340d4436582121122195c5130a223952179c2631d66056435d86b90a9611040fd934e85cb4ba44ec42e18af634b216fc57b1f26159216dc3b11bb21dc41f042a5a4e6295214fc02f055a0acc17b90b2853711cc69a428f8b9e01ca142c02b00320922141c4030901096e28185071529096618c944884af05541a0913a84ab197454c4251883e14ba111c2930711088619d8bdb0aaa0e84a2683d2842b1724220860283f7013c022817a83c70e841e941c786763aca0cbc30d236a1e1c344418d89a63fd20a6c96d12ca13544ac411b8bf232ea07ac07f00c20bec8e840e9a3d216e490540e793de115458c40e580e20b5c15c831281c7117c4188ffe81bf0654a2580d280b3018402c40b58a0650a2059c085185d02c63208686815b18fc43240ab8fce2f82054c2a50c7501ce239863a80cf026405e80f11d160aba032c0311c624aca01cc49f094a00ce078809880231b04966400fa4e61b62006c6b906dd002e32085b917b1002617e8f4c800f07c48bf400585e21a4c19440038cee19fc263863a800300041ac8007015a2cd2000c223000a00040058003167203fc16e811a8007001c59a800b017202dc1118ab30012000c59d8ec5043209f41b3800c8007002c07e8b43000e2cd4001800f165e088c5598001016602bc06a82e90f262d2c03386fd05062b02003c00105b20b9416f8b3916762cdc0038b3107363bda003c00f165e0d8400082df166e002c16c8b390006088c55980d51d9a00e459e90c71691000e1118ab3077a00040018b3b05b60ba459c80b516950016000800b01f22ce416c82db166a2cec00280038006001a002c00b1e16088c55980f9167253b400082db16760b5c59b82dd16960b6459a80af0016035405f80b704462acc00486010ea60d9c93d8533295a1c9437e400181620002001c00b043209cc05c80b704462acc00483671cae09ec59e80a91671000600580b9016e088c55980090002001459a800304e6001c1b3827b16720864006c05901522cf2003c2731d8d000e1958001000a2cd4003800f165e002c06a82231566015476580031dde0d640564007801201d40398b3716620884032400587220004006832b000e2ce41c8800f165e002c06a80bf04462acc02a87131d96423478d80050a66095c21b85e50ca500360078b2f001603541118ab300ea01cc0558b37166242843a64007801e2cbc00580d504462acc07c8b3303b23e5a000c00f165e002c06a80bf04462acc02a8b3b03c6000459c80fd1686039c59a836500662d22000c01104462acc000827701c6086459a4001801603541118ab300aa003c5978b3b03c600043898f1b1dea1c3c37e80bf000e2cf40738b3506ca20dc07280df0bca0034229904d167e14cc1b140e7802202b610c800b017a3724134400784462acc01c80ac8003004459d800f165e01d40008007166e086c07180ad0dfa1c8421d40e586ca0952071c00b017a088c559827304ee09a459a40ad8016035411180671565004659d800b017200240088b35015a01d403b8b37168208840718b131679038e00582231566038c59c80fd08aa2d0a071c00b029a3c2ca4340df80162d0c78580fd29f502b60078b2f03c6088c5598359015a1bb459c40598432395a019c0330e263bbc78d800d08aa096c59e84530bca397459f4033801603f45a18223156601d414d8b368023003c1288374801f002c00880fd1686003c1118ab3168a150ca764011801e00441118ab30016114c072400f8012003c0b080df167200cca758b348067016459f822315660b8406f8b3905b2088c559827700b22cfc004800f02c252541ac800b01aa114412c8733167a114c77380ab16923c2c37e80331665037e02c8b3f01ea002a056ce350015016600580bf04462acc5a2816b1fae016485b80fe80b3002400781610016035405f80b904462acc07e8edb16721d64a018f7f05b617241478b348017) (ReplayFast.packedGroup 6 0x79c4418efb23324a4c9538b9105aa09cc02a41918aaa041c0ac801302360e9c16688351b51041e0098555289a3c7c9ff859b023614cc2a68e6907f60b34083414980261554a268f1f0b524ffc2cd811b0a660e8c0c88f830a9a39a44c884c107f640ac31d810716760bbc370859d0d26390489e41079b52366c3e98c5280271554a268f1f0b524ffc0c08f990b36046c29983a30b2606448c6854d1cd2041c26083fb1c2231c481581e1029235a4394872b1daa1f647c1835924d207741e982f905fa34cc0098fc91c2a4144325859683bb1b8485d8e1283230564540871d0dc20f3a083cf1f023614cc1d3918d0a9a130481589cf020e31e40f0855f096a2a243e887d51dca2d0c566816f179e238482e8eb316a60be43b541078a663c7c2a684c12056273c16b8e6908b618ec08d83ab074e0adc0ee81490e461cac78487d91512041c0c88ab501b60b4c5e34191896e118470e829d10560624427410782921c8c77281dd020e06441f384b71c3a20ac00b8025110e21ac0a1812318510f9e0a487230f3e39fc0ee82d7156a2d0c06d8b29178e1b5424e84851bda0f9c23149cf9ae2311c3e9c1e10fa5164e2aa85a90b36046c29983ab139e220c16583d90b251f4e2af84b5212e05222c9cdd31b8e35440f0855f096a164c3e987d51dea2d0c0a48b0902d231824e7c555289a3c7c2d493ff0302166c08d8533056e0f646e981e1139e31842a68e6902920fec3958dc70fb22a262af84b50b25273e5ce816302d22dcc584827b1de5238663c88358abe4a4a2c6c22b046a00c202ac58d00a90fee77d83fb1d020a8431b866d06b51c3674394768daf3b4ca41465181ae3e7a08dc11b0aaa0e8c1d58d9c898b142c2a4411b8a16046c2b7434b823a42fa0c5d3ad2741046e285818b07560e8c27f902f161e15b42a783fb00c6152422d9055074e0d2c5cc811b1b961ae44f08119262619440f8809522e20dd41319123233e131441a84cb0dae3d1477881fd11ad1b5e8b886d6898b0eac1d184ff13c207c41ba8263139e17ec1d384c5074e467c1d5850b161e415408c9313012a1c3426588359626129a386d1030daf0dfc87d88e4898b18fc0c093052246467c2a9864322061e9c41087dd1e2a392434c86971512132c5ed859f065e1b5c1c5891c82370fec26284ff023620d467883748697142c2b683ab074613fc8d185c7290a27840f883750c020b1ca1c418b8a1615b41d583a309fe153c2a483a70316068438691a3205e171c1a594849017347c4058d528e1b0e8c1d5850b031606842b684ff0a9e0fec26283a70e1a20d41a5ce71069520ce7de8f268e1b0eac1d184ff205e142c0c581a10ada153c0318e2d10660e9c8b88dc52216207c41687eb0f721c32419c50b0ada0eac1d184ff0a9e018c0c581a1205e38b45cc845b074e266c41991992542371418e8c850d3e1a643ee84cb0c7e168c7a288e09cbf0ec49f748338a162e641d3899b106615b2716c5bf04622c4c2f1483388b60e8c1d585fb074e4a9c8cc878f046e190c7a289a72809062e285856d07560e8c27f854f098a018c22d85fb20aa0e9c4f086bd0b62398c5cc8e5f133640bc41985bf031638b48b892a70f1e190c8214e63a346171c65d4e5f9cbe37161d391c31b8a466272fc6c30a160e8c1d589e10d7a13fc817881f105a16fc3f587b90e1a442a72ecc850fba1b0420684d12656168c0dc90209c9345ac4cf4e43927e38e61bf89929c6b01140bb4e2d862e1a624c6ca4d149e47f452a48e1931a07f44704d1b89c21a7a2fdc50b0dc233bc68d856d098e13fc2fd854e9bbf4be44b94dcb9dfe0dca6e4c6e503e212a26e2cb451b89273e5a283a7139e46646e2c22b1b89273e1d583a3168a371428583431d6a273c1b94dc58a1641546d0c5531faa41f45a44d9f94a207f44854d9d8a1633bc27f85489b1b41242b64d838eda1c9a290c5211ad73fe43934d359e2a30ba696c4d11cf9346e2858cef0dca1af4678c1f113c1336e2e08ca71985273e27f8cee934f269c4e74c65a1f22a0c6174c5f830215ba617c3b32755045608a94f08a6f13f42c48536981f4b0c36789d897cb15dc8c34bd988be463a5c6c4fd0a8e3ffa5a5d27314912d26097813b00612d1e0a890c0905703ec41549b58d8e26d25a2c46f28b12d0e03a941e964b00ac5924b198d6e2c62234c36d08d12d060229490800b03f40024b3f8b8e508a10fc21f27d12cf62a9941c96770bbc9704b398da64b2a0f7c503283506be0f781ae893b03c424e4b37867649b259ac05d26191ebe36087ae96671b0c7d34b31868a4cd2597c21b26292c9600c935a9633144492747f58d861fd2587c343245d00de607803718bd2b061f983fd0a5d00de01b8d1a956718d431d84c921c927be0278ea8829307740a440e793de039c6ef4a998d720d92544c3931e9129c609e8fd48ac7167c75c8562948f05440bb49b98b6646a48ac91e2935715fc73e493389ae168a42ec57f10b9248e2bd8e7c924319143a3490d89ea443c5e048d58d823ed242ec3bb1e25216e1b7837122a635ea41cc18924c920de3a2849e902b0f6440a4831999a46ec18f482f83e206aa415c4c3001120a635f85b323a520960268f78904715542a64807a2b217523ebc41d24311e962d985e881cf039c6ff47a38a0a48247db47a1a7fe13b42d34797861a)))) (q (q (ReplayFast.packedGroup 6 0x17c62a1860a8237148408d457d87560e9c8de411b87560e9c472919307560e9c47286c30da20eac48186dd11fa0e9c47283a311de0ccc361801311ee1dec08d890b0be20c7448385b30f4a23e428287d3275647040c0857d17fa101c48487951e691f4e47787bb875e0ecc372890e8f4b13f42bb8f6a8f2b10dc36587e50fda1fc43ce87a523f2388208dc3ab11fa0e9c47286c30236451239cc3a7075623941d188ef066616d411189088dbb046c1d588fd074e239436188f10a42240c3d387dd0dba2d5c48546dd8756004c47b83a311de0e9c47286c30f4e20fc376890f105240dc4834593868a3e2208dc3ab11fa0e9c47283a311de1b0c00988f70236164c2f8890b06f20f7c47686dd023e360c36846dd890a214442984d70caa1a3447c88110a0a2d143f382510a5e1cbc9a785c7121117c61d583a711ca464c1d588fd074623bc00988f70c220c7481b869f121e132c36383b31355164e1d588fd074e2394361801311ee208471b859312160f6c7959037121d164e1d583a711ca1b0c47e88f10f4e204426a83df0d1914861d583a70292239208dc3ab11fa0e9c47283a311de0ccc361801311ee241c1bc837f11da236c08d88f909fa15dc7b585b30621046e1d583a711ca1b0c42888530a0a148408d89030afa101c8f38b99121115f6282885110a6333429792b902ce0d0c12e83728a430eac4788829062308dc481411b883a08c495c401387560c44009811b11ea0de47d088ec82370eac009811b11f20c4436184f910361ed42909201120514861d5801302920c421f8ceb91fe9052611b91928027004c08d8311074605244f38a3d031246fc7d08a1b2482048c1f887750ef21ed439e87cd0a3e2b1c40284070916020422d84a514090fc60c493ab185e0ebc3728a5487371ee47fe414982360c441cd91df02360e8c1cd89e506220524091852087370fc40c083110292048c0fe83a3056e06242be87bb0f661cfc3ee81c106f202044d6930f0b4632841cd89db0996135c4fb83c9079642d425184a71cda19640ca87d28afb0524188857982463ff21f8c3a302360c440fe814902461e5439c87b507e23ff44f28c6514910fc61d1811b062207f40a481230f2a1ce43da87351e2a029c9d58ffd13c9052608d83110d860e8c0a48a1713be06241f88fbd27551596362857b0db90fc61d183af266e1b9451541498756046c1888149074e0e8c1f88fa10aca062494945658a0607f42c9811f18ca0de44ec8553025e14a40d688350a96058c64543f186220e8c1bc8fa113590e6e0fe8ca10dca27da189c1891cbd0c4608d83a707560e8c472898b12e606241888313074e0eac009831111ca220c4c743138f8e159435287a686230e9c08d898b0026263c2bd89a10dca1b841d7863f062220441899169133d0c4e1d380130236262c4c7857b13421b941d783ab11ca07f40a4899906221e141f087f30dc218fc2be8579074625cc0c4887110da0adc3418659133616e41cd8273046e45c44168fe90e7a0b5c40b80db06250e6e8cc89131f4209d488185eb0da21ab47f04311874e0e8c4b983ab11ca06243b9838b0d4e1e9a0a4c01302360e9c1d1886b0292263c4c5897303fa06241f885790afa15ec4d086e5206e1b841d7863f0cd2266c1888fa707c21a9c9c4878486230e9c4cf83a312e606240fe887110da0adc9688311060a08dc388917113261c24416839b1e8a1cf422f88170076022a1f8c3a7074605244b9886b0236262c0c48013131e0fc42f888838fba238a1f8c973075e0ecc16ac6e5134105261d1814925f20e8c0a4887f10fa220c16a414985aa046c0a4889b1132220c8cd414990d6004c0a482d507e2229445483791106272216ac1490026046c43583a705aa221c51e8a1b248246fc8cf8189046e098c52592f7075e23821f8c1fd07e1238620893ab1772147a443c2d506fe052408d8887142e24d4290c237147e1044290488790d607f416a814907e31b0c1cd42d586fe046c1d189e513be247411b928913d1052636183ab023621ac1d383a3023e048c443814905aa0ccc1d3859325d605641318375075e0fc2443c11f1fa921ae1d383ab10d623941bf885310a2236c441823711ea3cf448148838a062c3c3ec486b874e0eac47283ab233920d61f98f0d088d1f662818fd50aa62cf45a487d587e614a23e9c3f51edd1f3e22d874e8efb07b4372472b81e63f32394c01727f91b5e22392d2844719a437182232871165e26b90fa8b273f548e144c1831220ca0c5c7cf0f9a1dec422818a88c70ec40ee446187a60bbc8c443fb85fa0f4a1f3c4c10b4d0b560c48a170246262a14ecc8310a5079e016801d0285078633686fe83bb062427c8191a0824fba009c5550026169a0a5c0c326261b5a0a4c8ef12e6048c4ef410786f22392009c3a302360eac02a81ab074e3e6400981070aaa3f8c0a48f830dca327497492a68293056478f854d231a39a480f84c11d664c0c7a7877d26f9041e00983a302360eac02a81ab0aaa166c2998c97020e0d640ac8c3107b20f7c64e8c8b041e3c7c658854d231a39a40f28eb307f6052c17c8cad0e560f4c25a87d9297d041e2aa805500260e8c08d83ab0356325c1ec8f83193901562aa944c8027155408d83ab074e4ffc2d48f1f289a004c0a486e5020e05640b48191059a36a46be8d9b15f6) (q (ReplayFast.packedGroup 6 0x532c18184ad171e0f7c5b844ad84fe011403680bd296e08643bf8a790e56399406a80f706b202bca6582dd060612b40388b4117da33fc08184bb1dde079467d4b4180e209fc10c80450efe0d6403680f701aa39940ec83df1b4e301c25d947a895b05cc243cda307be33e2181c44f090e086413f8f69008a1dfc3958e6500da035405782dd06060f7c5b54487843209fc7b480450efe1cac732806d01aa02bc16e8303095a0d64038844f090e05cc1ef8be702063bbc0f28cde890f0f7c66e4303860605cc2278d8686070d64181844f17110c0e2568071089e32fc60081d928f50b76022827f00da02f4a5b821914f203dc732830305ba121c628906f0bc2113c6254487808a09fc03680bd296e086453c830305ba03dc83785e1090e31dc2278c68890f011413f806d05ba03dc395848707be30e2243c30304fe011403680bd296e086453c906f0bc20b743958685090e113c61983db18b1121e02e804504fe01b405e94b7016e08643bf8a7920de178490c82dd0be603dc05f8f6906ce416c59d84a703a2121c50743039cca0c0c626816d1b210c0e13f872b05ba0f7c61a42dd84fe3994395940b02da3312057cbf9015e0b74171cf5307421d4216ece65188631240b68c56815f0174022821904fe01b405e94b7016e1dfc53c85f317f23d4c19d8b3b07522d042f080f7017639943958f69028a2d0c82d871b1c621d245ff80af05c60b746488b7f1a8a32e46a081b51ece0372057c0af06b23da45c28c5702e615642cd8303172a369c6648d8b181612343a04c579b5a0b5c6ba4bff84fe011410c82b097f30b1c15b827f008a08643bf83591cca1cac7b48b85188631240b68d0307be36b25c2cb8505c60b7465c8b7f1a8e1c040b98bf8970b315c16b8d75170a32f40b9870117fd315e6d68b95199205cc3808c0a989339946218c4905ae315a621ce6505d20b8c16e8c43281634fa632cde5091a2eda629c07b1c7a2cec1c84c47921e23e42c488f69863062494c41e38182078a614c64328092f8e6638b93036a32622a5c54b210a1aec0e24bcf860e0c3c4b64bc78d7e1b0450f48d3861e0c344694b9d9c6214ba0e2d26903892e466e985351b792dce4e0837d125d09a617d826896a72d242964b4f835604725a1c33b06e12cee35e8b298a2614440184acd939a0df449f4ac793ae0ec44f94ab591b60df44764a91808a092c2df93e489df10049e1434b8d6e0d2a243c48709de2d3c2468c6e94f308648668a789513275c1be894694f33dec1d3824a939f251c18689108223044460849918b8207843a548e18a4a39aa461c6e50b5220ac2d348878152131c53c4883931e1c9c4f340ff80d6083c07f486b89ce1a7241ac437114120161ed83af07b2230c5f147d38ea2093c1b742878a260472138c28729a217e40178271017a09aa1ccc1f1073227823ddc1bf063d1e566fa8d5b0c46379a3bfc06d017a09a23b3c36118c5010e02e804328691ce60d08cee8deb11dc2b841058076036c15c8105036e3f2a326c7810efd1896270869f094603bc290457d8d721812290c4a3215e127a188c4fd03121c920e1c31d0c221a620a4c69110c9046e74481c308ad041e32687db0b3d02ae1d580ab11ea004c47b84f712a60eac05588f5074e23942088149120502ae083811b0156088e2ab852881570eac188890b015623c41d388e5074623bc19986c3002623dc27a85050a0e15f411b89030446148448386cb0e5e16cc76b422391e223e419986c31212088c4104521a762503416292e286230eac29089030d06041c05588f1002623dc20784d30622241c30a84371bd6500c6f143118756148448180ab11e2134c18886870c7e103c1d388e50d861bd42ea8fbd0c491bd647286c31ce918961d183ab11de0e9c47285b50e7224244879439076641ea188c3ab074e23943618fbe820f0eac1d388e5020e464a111c4fd0f8a3ffc2c4890f206e446c483410787560e9c47286c310420eac00988f70c4a13f418883a711ca0e8c47783330d863c5408385b10b8e1bd43658906820f0eac08d86250ab61d9c08388ed002623dc27e8311074e23941d188ef06662144429863b05260a8c1c483b3121e088c48387950d96227448147958836108c98447679cb2124a083c3ab074e041a312c3ab023623e431290168e5f16cc8164625875623e41d188ef074e239408f87bb0c4a1d9c39346259e2a4eac0c090c286230eac4848311074e23941d188ef06661b0c00988f70e5e141c1fa856d0c491cbe1d5890906220e9c47283a311de0ccc361801311ee1cbc312c8f909fa189448786c71c9918961d580ab11e20c4422f8795244218923cac3a7075623943618a908e5f02ac11b920908510c462da83108157046c1d5885110a60e9c472801311ee0de41bf88ed11b6155c05586cb0d8e241c48782630c9e1e5420f841726260dbc1e583c901a64aeca2240ab82360e9c1d5855711ca0dfc46d837911da14844288853002623dc4a680ab12121cbc4838795082e1854224926e8e5f098c2e38b310e5e14a4283858c8e5f105c2c640ab8756046c2908903074e23941bf88db0aae2534485837911da12141d188ef06661b0c4288853002623dc2da80ab04c61e5420f84170e5e4c4c3f283730dea13d45a347958a52141c284858c815716d448380ab0fe6447236ec4730dfd) (ReplayFast.packedGroup 6 0x54195440b802a102a582c0151609313600a90be9897005495b42f3802a0bca624c0152795310e00a934a877b00541de40df802a037a12ac01504a9310600a8efa9877005472b4b13802a2c4a004c0150011019600a806498730054a414b11802a2c4261ac015269d2c7600a8b1c986700549f64c23802a511a5aac01516a9307600a920c916300544584af1802a2bc2104c0150411305e00a9316966f005459b4c0b802a4e7a38dc0150e352bde00a8af6980f00549904bff802a4aea5fdc01526252fe600a92aa868f00541a34bf1802a3ba25f6c0151e9d0c5e00a83168ed700543b54ad7802a2b5a5e2c0151ca9034e00a80d2806300540184bb9802a38c25dbc0151c652ebe3fe87f2972300545c84b9585161a725c8c6e50dc215541e3944b15e1209e2e692688ee3209c31d476986820f0c5ed473583fa1f749ea42a18ade4b3c2b8429b802a19647d7847305361cd417a877105420c5c750876885eb1964239829b04520bd47a14b8fa1a248b404f4735802a034405f80cf0e692e260c08570970b005437283cb15ed2dfe2658e2e96eb0fb42b84b719de20f7c65b4b6b8676150a5a0c3af1e852c9e35c833d1e86270c46740eb8b8e03aa58acbb927dd2b7e410882d23f61f143f084070ac52b663a280ea80af015c5f04ac995764b1a3c9c793093d29e66a6830700af015c3f7442f88be10ba413ca790d79074e413811f03ee02040e9438b875e0e2a53ccd2903a127be2e386690c79252e2d9919691bf10543bf48bd811a128a452c3970ae5226621188de8093028480a80490a5d223e612856c91172e64a1386b710f921d600a83a528aa170443a806690fb11cc03993f90ae121d6039842105560e5459d486f8d6e15b431686e0832700540c9485f802a2f4c46186e090a3083c2d54807802a08b495585cd16751cd623b87688a4f4bec40843ef8ce21b8a056c29301590dde33486e086bf105c29440cb84ca1812064c4511a49031e2dc911c817313dc5e6406388a23392030c29722e9017e20885b3100e445202ec64124b500de33d86e0806b156c23d40238c82266a00fc5b318fd00560318035003e032c06480c70172008c00a887506fa217c1d083cd10fa0ec453c89ef08a2114c4a58377006e10dc44785530aaa10ac45286130752420c2788211199d00de030805f00ba008c45e86110c1e149c0bb835f006d0dde030805f15923162031d073003d00d602f805d02f60d5c00fc86f003e017c030916f06ea0ebc869805d02f605f408f81f700c60ddc01a887d07de082c2b7885111323ac40c4945d0e69018e02f806100c645ba00fc05f00c245bc00f80639f624b5a00fc86f006a155c445806306ee21f400f88991ad63ff200fc06100be0ddc86980c700ba007c2b781a70416321c0bb406380be017408f812302ee082c428403580c2017c8698063188a00d253cc06300c2017c53c4ac986c23452548c3a1095129e668b8c5a93df018402f805d15be0d84564435f819602e47d2435d86be0d74620494b80c2017c3b3c7671a3d1ebe20884f70f5d232e55b883d8d6e2e62402cb9118c11dfe35f91468e9314143a4439d8d7a0e749fd470b831248da380c08509a2103c24a44ad895a2c9c9d18e008d0b19346ed44b18c6a18ec17b93fa895b422c58a8b1a8913107456c436b88b6252a181c1a507590b8e079817528e214c216ec10f0a4a27ba13fc3cb0dc909c61e18f4284971554a3641e5a4e64c12057c07b21fd015e3b093ba80770174022821904fe01b43bf80b7017a02fca5b803b04e217fc0f283f326260714222403b8432011413f877f00da02f4a5b80570bee17f401d80af07420114036805d016e0cec59d8b430d7a38c407b80bf1ed24cc4a1681e5207a07e20f2c045011503566f78e05089e385a057c05d008a086413f806d00ae02dc3bf80bd296e17f401d833b038a2cec2fb94e90117178c8374089a6f2048c0e64043900a2d6201dc05d008a086413f877f00da02dc05e94b700ae17f412585f7152200ec20d93088077086413f8f69008a01b407b80bd296e015c12285f7152201743bf80b70bfa022415b83590e56010c01d8bc518ea1c0467e403b808a091415b806d01aa1cac7b480af187633ac5ba810300760794045870b1dea427468241e5890a1224a338cf4815f011412282b71cca3da41ac80af0e020f7c5c940af87be3152021c27f1cca011403680bd296e015c2fb872b008605cc5f883df1811010e02e8045043209fc3bf806d016e02f4a5b80570bfa17dc54880890e5605e40218d011d9e0f6c1b38dd481130dac0ac8b3b29d1015e13f8e650e560c0c02b81731b220f7c6734057895a0c0c16e804504fe3da410c877f1cca01b405e94b714f2532c057835901ee0354395906f2432015c5b68bb7171600040ec93eb0d0a040c4658eee80af12b418182dd015e09fc022806d04321dfc1ac80d50e5601c402b8be919da040c2588eef03ca33a202bc4ad06060b7402b804504fe3da410c877f1cca01b405e94b714f2532c057835901aa07640448c23182e300c258848d007a20f415b82b905c62fea044c1d900e2040c0448eef09623192256c30305ba09fc022806d04321dfc1ac80f71cca1cac7b48d8f175e37fc6728173183a1c0415b82b905c63582181c27f008a01b405e94b714f23da43958e6501ee))) (q (ReplayFast.packedGroup 6 0x13162aa815909893e1658e8bfb20693e069a2841d276645e40258b9d0462026405f80f109063a327bfc27f23561b845ba84c708fa0a847bec02d034d2b263f387fd15923cd27b9c27f0c9e2c7c5ff8f7190a2034a7b7cb4517f537366e68c4d18693db61868f6b89ae32da7b3c3d90d113d9662c82a09ec3047c5e64f5f8b7e183c2f14f5387b24eea4fad345027a27d27a7c241173913362a984cc9e9b15544a64beb8aaa2faa6f8c55511852e462dc864b250d2a460c48e9a8a9b2a440608195206e1b942aa8b911f0637c4a6f854c9e930c5c34e4beb84162faa62fcc5f21f13cfe473869c99fb4d141188cfd28513cb632188aa9e3733447314e578aae14c478d82e31cad3c8e309862511d6346c2638f1f91ce081c4bb4f1b8aae14ac0bf817b0a12081c0b049f5883a10f44fa852e980f101ca194a2388324d724bcc4d112f104fe20d8c06826304fc0988b1c93f3288c39789f88163135c0584f19997610ca500c4d714013c5e21b8d64865b2f4c1964f0f8d861e9a785c6c3269914de36385368197172c0654f0989c2129a470c3f711c12c960168b249b53170c6d4411586d2045221ec5072565072e1a281ca81cb036c07240e181c210f2074c64b01d10ac610d82b0966f1adc59b46b38d7e1aca783c6c3223d031e36580c69e03183c76c4e0789a638ba6f8c5550dca3e0c0f9918c965b37c4703845116592c366e08b0d08a236e2671c31f08fa033c67190c287331aec1cc856e9df71b947c1877d18d134ce0678d329deb13b48444ef38a12141c5fc41e38186078a777c5b507a904ce35d92b302650cf63728555112e230a099c33d026609446034eeb899632da774c63f25393b9e32189b4865b193c370867516090b3e167832c98fb13f42c4883895971b9456586e097a31adc35c811d03e61b924e9c1bf0ae126a64d489d2917319e414841b397a206cc45c8c7c9dcb0a44796867899bf18248d18cde8a9b07cc2a64cdf99be15b2771c18921f93b6e0fe8fa6976f49545db4c8b8672322a4fac50917891e463c889f487330e643724ed98b7e357a76bc0f123893b562a9850306be368262ccc59033612a2769c02107593b3634c8ec51d991dd619c87749d9b1a5c85e86089d972ca40d085729d8f0a5c4a986af1fd1110e33084430c113b0610c826a9d7339b413f855701bd371e2ef8dc69b1b1adc6c686e09d6b0f2ca534eb19d02178a6e5cb311b953aa64328fcf1d4319bc23d4e9d822e0dc2740c5bf20e20fcc6894e7f8d720a62411c159104539d62878caa9cdb0f2495f4e31883638c2735c5091ccd20ee41d89b48c530a5ca2090450c5106765fd803102a204ac0ce4dcb9b96399e11e822f0061398e5dc8e2c9cb34fcc8f44e5782fe3aec2d74e558b123a5a719c893178938c62df84231a2938b65a492069c3b081c0bb4e15859a346a708c4e709be0a52700c5c1260537d638e86989bdb3eac98886369bcf09ac98890249bcb4b841ba4de3821e05ea6edc17902f601ac87a4dcb87e6178a6e3c5230d7937169388eae9b5b108c58e4da98832178a6d3c17b0e5605e26cdcd87094d363e668841d0912178c2e28b489b17154c05a4d8789ca13740694211817e033c1084d8389ee48126bec3b322f535d622f91f29ae3048c5e64d6b9d264c0a2d0c3db0b4135a664d90c3282213fc40e817c9ac3029c7d34d45805e0074124454f8a06153a114c2290c7135060bb94710a5d34ce64493f1218534965dc86bc9a2f141435e4d15977230d2682d1d5107d340e0b58372878305541ba43bf850a14520a0c3bf0782034a099c141026533fe67e852b0a52105c5a44cfd8a0e2ee45a4841f0a6117262e586b70b922d242954cfb8c0215322ffc6b70bfe153a67cc20702f933c60f78cf099eb50642954cf188521332675ceb318924bdc7d8857d00d2197c33192e1009e05da667c45b063d019609b80648e83141466741ad8e820b02086c10d0359339e1078008826704cc0184ce584c6224c11c83bc813b162427e836f06e60ebc0a2809c99bf1adc3024893868a224a0cec19d050d337633a867301a5333e9048f8e999304c45ce4cc782a200c265fc57f19ed073627b8123039a1472286c50d1895180e1dd91130af6062430143d78aae0f5a65ec551099932e623c863499630a5c8834cad8af63c4a64ec13d202d325e149870298ff19ac33680d28eeb0a5c63f448b8d7e3dc215fc5b50eea1ddc3f1875f1002175415f848b0c55322e14b9118990f186434f4c7f88be13f40c48e9d0acd30de203811f186d31e60a88b4e98ef116c2b94ad98cd2171c56c874e98eb50243714c718a6231be2038e769187230c370438784a200c218dc0bd070d0c5618a831b01a531a69fb85aa98cb02f47334c618dce07b485a4c5b8aae084262cd3650dc92c7e1e492f280cb2c7c03249b193620c7a62bc6691c950bbe19482ef05e21ba262ac4a9000e1b92629c1f30a9d096e35b825a8be31adc35d85f085bb03bc04f4015802a0b725cec015173902be00a80ae8a9700542a54c51802a314a59dc01516752ca600a8b28869700541a548c3802a230a0e2c01503892d4e00a8b528fb300543ec458d802a16325a4c0151691052e00a814a968f00545a34ab3802a2aca38ac0150e29072e00a81ca9057005441548e7802a239a35ac0150d690f5e00a83d68657) (q (ReplayFast.packedGroup 6 0x44b41ff83cf0c7a3b740199139205202f407d80f703563fe445085b1207e23cc47f890511d2240436092c08ecb0e84116843f0d0a08e411d8357225a413429583cf0c2a154c5cc82a51bad1a161a98239047608b41d083cf074e2bcc2e382f708e61a144d18dd28d0b3f7c2cac353047208b4692447596160a346eb443f87420ea41d3823b087e0d5c116823906a647dc23a850d8a1a26a44d3450d8cee0f3c3424475874e0e8415983cf075244b4570829d17722e7439b842927ce165423a850d154510fe1d3823b09d208e4116835707420f3c3b28d331a7a44b41ff843e8c7b28846e843ffa0760ffc2e6863c9a7b41342974d3388524f9c60b85cd1a791d9611d8353047208b41ab83a1079e301457985c7225a41ec5ce93e7182e18ec0f087649883129c2528edd01ee31024d1c9a71e7a268a678c0bd227118be0c9862f00fa2b7239bc7371a6643aa570cae119e141ee2ac907aa0fb05840bb507b884a416c6db443f8c2a10946e843ff997640ec1ff843f0e9541d683a89daa0f3042473c927a9aab289c5158f951449294e8968c9f209e3d14533467d8cfa355251cca3914a5355603e83cf118e219c43f88d1119a44b46aa50759366256484a8a0c969b2d344f64d518ab236dc8358d50969b25a452f8a63169a2742839ca27144a192c515506b88223ea2834d30b13ed34c6a198a5e8baf16cc2f48d310bad3ea65138fa913bd41062088a269ba337048208dd0a0ab27a452e89cd12ce415450f5067903e4cac4a987eb0a3141962e6829f853e32d269ec74b01a23fe233fc0bd017e19fa317c677032618bc0618d3ca0bb1e9c73b883f1439373e2e6902285e30bc41944a21851a2c0a4adc6bf12b52866073828d01a905f6035820f02f9001630480050521285607e832893bb11e420249b7943628a426a89fa91e7277450c88f31442285430189b69a77062469d4b0b961636fc2298dce8d0b18543424dd38ab20a946e9505ba0b6417450f4c9fa25a327a6c1c81b22e6360a6cec5551b3928764f48a5b14ba4b7452b49f98d7e26fe40d92791cee1f8c20889f8934726fc1d983b5134526a682289a892b71b04545895b1439360e5138a0d1b0628d264fc9e9139a296419c8c9ea0c32ca42b641dd978e077440d89c70fc640cc50d8a2b137a285c4ef860311e936d682d8d4f9a9a3cd452f4ae1884a13a47118db51a9e2b8482d905d12b50bde31d82f70c6941762068411140d416e207841113f5415e433829710fd41565a68a5896a3278c5a8895e993f27a46b38966972b2e5434b4aa3854a2a8c64f8c13173e06dc47b890f22f623e223ac43d1c2615b423a90ea853b2d9414e5051851a01ac7aa504fa5863f9a826c6b715da2ee26a9cd531afe0ae45d050458b6640fa821ca63149a15fc5195041889e36e281fc6bf231540ee223820119760344114502b8c2240969d885c70cae4ea2811d3250c6936f606680bb06512c2658484511b79407e2fb86368c7b112c9bd863ca02b2f846a68a5e941317646a6841514113e967d28a1ea013299493c8a5a9ffb2d145e980309ff30ab4001431191ea285c4ef89fb0622284a709c4790ad936ee9958a13145623d450b8c7d13bd314e35d8c5292431b144904d7795da071269ec5cd15ba39e433f4cb588e218ea63dc477086517fe2ff8ff2831f375c63d8d3d196a063c6bb4b4b89aa32da4e3c9c714b90a9693982a5169636c62bb8a3a99e325b453289f313ae28a45a68a68997b154465e83f319e12bce6028bd6938f240c51f89e9098227320eeca6703ba275213dc9c704f5077689281dc8e3f2bcc4ea42799cba29420d9c71f04f206ca684ce23141e13445284ca385fa0a523c6c9110f1a24925e1cd0917852bfe7098aff1ae503a6366825301d11c767e1894489bb1a7c34c84e509ba0bf438e947301a52f9e0db8ca296072f9c581845108aa36ea5f3cdb51602114c6d84bd78b8e3fca074c45f01d12286450871f08a22fbc0008be7036a2f5a7f9d12f0a1a00c25f4c45508a636025f3cbe708a22fa270bc2ff01a537be24f8cbb09592cae04784f0964737bc70b845516552c1e3ac8b230d2d03ae32b80ea96072c0c2278b069fc316247284d0988a62ec231ec7450c792bd63a28f4117492bce5338a59121227c47f08a428193032413a8d0915ea2be42278af29fc31afc260463d9e8218f27edce23141e28a49148a509faf4ec443286189a1f431456e4c678d821d4a001c0030c6d0bde17b82ac95bb18dc31c807f03250146028842a938f09d413c89c684f72b7413d8c6695d32ba413a827915f52ba6574827b1a1d34ae7a0840495c3289c2068a0c8193032457041dd9212289c4f881dd148534866f78b2b1f761154a018e1695ff188c70f4aef8d824a5a573c2c323fd2b8e0848e790a852b865738ae1089e2b8a4e3c9c715fe188c5774d0984f20326064845508a63482064c0c91a55319e6848c671a192b96579844f15e92b7656e8ae49f47135c7d14bb78d6e2eda7e5c92f086e250a705ce0b1bf6188c6b24fc9946e29142c48a689f8f190c3a34fc3924a117c49a4fc1881a494422f924a8fe31fc43d8495b93ba0a5c4ad4fbd881a49fa7d4c29712b93e9648189e9139a077451f4fa3a4c21a327cfc40d20453e6e208927722293e2e2698f8a9f27134c7c8c40d02353e2e20684370235) (ReplayFast.packedGroup 6 0x53e513895d13be42544de4129810a437206dcfdb20b637a206bcbc31579001611d80db025200141d083cf074e0ea489680d71e0601a40358261084a053c2f7426189c2129ca378520829f0a3406bc0db0252053c06b83a107520e9c002912d079e098414e844316190a767a094030d2d098606d8129029e0e841d483a7000a44b41e7826109c20a742f2828b0d3a4c643948520853b0e9c1d08475160608e41a984fa84c3053c1d083a7000a2f1c13089f9193d09861d083cf074e036c0028129225a053c212847502062c0c2d2869520b6098206bc3a101b60014094912d079e3d3421285ef07520e841e783a701b604a402a8f4d000a44b40a78555051a109406b8b0d16463b941f384e706320ad20eec2551e7d035e3418273084a1434081847507ce43b482d802f00522e5c58082b311ce194406b8d4b1af21c1416b82b90ded053e1d083a9074e036c0028129225a2f1c1e786112056053c0ee8f0308864ddc7328f090d32416c31f8d4b209e4c720eec3a1079e036c002812907520e9c896814f0c220d4c2218b0d02122c1a0a7c6111e9a416c2128db8825300141d383a104762f1c896814f20aa206c3f181291aaa2d342088ede82530e841d3814f000a0ea406d835704760f3c896829d20aa04a4308822d04724ddc0ee8b451ffa10ac6a88739087e1a6434f86631b0d053e1d083a9074e036c0028357047644b409483cf205611d4116823906a613ec82c863d006612942388031029e0a3473286990c5a37542ac850f1885053e081855902a6143c98d811d18ca22c2094c0db0eca0e841d483a701b60d5c11d8005225a10941e7880b0252053c0bf817b020608446328dc529de11d499f414f87520e9c1d083cf01b600141ab823b084a04a4896880b0ab2053c23a8b031b8a05dc98d823906a6064c2a04129884a0f3c308812888eb32ec81d818f805e373a0a7cbc7193e3cf46aa4129a25a17ba002c0db0cfa0014080d00107ad001609e80db1faa0e841e783a904e600141468e6500761a6434f84c30252040403d807d01862a047fb8b650d02187c896818f190622544264101827a00141d083a90cfa0a341d38f03087a121428b83cf1de62fe4295810102ea44b438f4129827a19f42ca80db000a0e841d4828d1cca1a7c24b8699045a0e9c781841f087a12147ea8517079e198c896829d1de62fe46c3852b02023b2c0ba82a51826334c0948b9e800b0e8406d813d047619f42ca843d1faa0f3c1d383a9000a4b244058ef3026614ac35e822d17f217448968b9911fe053c0b58825023a48e487a414f82ee13fc0a784751dca0c641908d870a4111d61408475093a1a3c5ac8907054a347223ac2a508e923fe24b862d1729202e5408b6502ed001609e867d0b2a10f47ea80db07420f3c1d383a90c2240ac583912d053a3bcc0998bf91d9a19847928291000a239c79d814f207a068408e4595a0b2165233ec0db04760ea41d0867d027a165429880b701822a042ab8c5b02ee1d9673290508e530fd411c842a8e3f30545d0812919a919f63948fb927ce0d4c61d4633894e3c0c6f745efa0b636e22f2c4e1281e32ec581450d85ba4344050869d16060074100401f903e007c6984443847608e4212842b07ea189221fc61104fa110c47343ff8a5e08b411c904c85b3173c31740fb81f6269208bc5b1207d036e08b83a10476036c28641d987ce112a06dc43f06a608e411d822d06ae045c1d083a707520ffc27d80da82072c246db40db879e44b430a8c151b8218f4586803300760a245d08dd51a3e35fc03880db02ea05b416c8cd518c6375c081853503b2429221fc23b022e0e84286843f05ff0d5c1168239209a481a130cccb07be35e209fc423027d045e08b83a707520e8411d823910162f1c17f8261080e10ac5a287650e3d09861d083a9074e045c11d880b05fe08e4130803885ff2f1c82d8e77193d098611d843f10162f1c1d08117074e44b41e783a908b6240433e82610e5a00ec6ce87450c1218fc5294261845a0e841d3843f022e18cc11c83a90476202c22d867d16520f3c8968901097e4ddc1a983571b3a23fc3a28b4509c62fe41308005051617bc17f85e517fd19f65e3871f138e19f483590f2920318f48d19373094d202e1d083a7087e045c31983d68cfb44b473b8a5914b630a452e46338186031433e45959de614ba08bc43f07420f3c1d383a9180a171c11d859506ae08b411c83530d0a2f5c3a2912d11fe0a7c2368bf9085618f4271811704c3098401d80d30bcb053c70e411787420f3c11d859506a608b4602823917ae0e9c3428745075244b42e3835711fe0a7c215863d0066187c2f28273022e0a3414486050c66354c405411787420f3c21f823b0b2a0d4c1168c0504722f5c1d386850e8a0ea489685c706ae23fc14f842b0c7a2fe42368901022e17c40bb8e1d0cda3072480c5c70d7923fe8968745079e109431e93f7097e13b47ce80f702ee13fc0b093f5005a50022cacc050b8e1652479c3530d791a162e381e11a2218ea21fc3a704761a141d0822d05660f3c896843f12b6415440f8e770fd62f84820443f84760e84116843f1fbe08e41ab8b9d1772101c295912d1daa39dc52d8a5d1496484496184d7135523a64f4829712cd1d968f38c9e8d0b10fc1a98239047608b41ab83a707520e84342876509f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bda434ca7107cf21a413c823b15620f9c35f8c1b0f4e2ce43f9840f141628343d489fc983728444148a62969b1bb451a4b0ba0b62ac24adc28112b52ac660983e788520f9a4dfc615156241724d3d2e118d20f4a434c2790476269c4348bc7023e416c6dd486984f2001419d8239134e08ec5e38b0b137e1adc0c98151112621a47c44b0b91a221fc4488d7d113526fe4df8279000a08b419d83a72046414c23d84670cb62e52565d05b1ced26fe4d38279047626de5e387a7103e417441f87eb28fe353450e49a784f204f41f747398b123a42214d11714b90ffe12e825f1ff10fbe1d3823b045a08e41ff89a71a6509e61d383ef0bf609e461f84290476327c5e389be885310a419d83ef206a16c47cc873904f230fc08f823b193e1afc416881f0e7a1fac8168a0511e2276ca3289fe8e730fbc2818279187e08ec214833b045a1ce2214c279187e10a246fce2325b1208e47a91fb11f110a611d8b4d193d09e611d842907de29c421284e90c2a416c6f58e23136e242c13c8a0e88530fbc2148b0b15963c34411442987de3bec11d8f990676209c69484472252237c5fc43ef874e0fbc09e8429027208ec60d833b18c5306e5e38b4d178510a61d383ef027210a460d884d07de04f477d823b01b52ea64f6890714820c4c4e84b5b948a242c507896d13e602140c48b5a88530fbc09e823b021a50ac212905b187e10a25d0c9e907622732214c6151752017c65281b519c205c40b78d2087df0e9c1f7842906761f4c11c823b18fe1cdc5d04cb994b2296c52b88e92469327e5038a5913d2240c51f88e90312117c8744c7f87de10a419d8239045a31fc1d3823b18c71f4c5d0c36509f6416c5d08c62990709fc0ca88e701a6139c07f4c7f84760e9c43d86f6978729644f489cd1706259a214c3ef085208ec39b8bc7074e109482d8bc30ab24ddc6ac8fa920ce23a64748a5897870fbc214823b0e6e416c2128bc3074e2f4c116823926ee2ca42b6845b27be318c6da87e50fda3c543d69075091e132c2d58b95041e081c5784b9f829e494451a8b9f1381318e52c89e912ce28c452b8297086e355a5e1c3ef085208ec39b8efb01b52e7e4af909513c51dc65038a5913d2240c4e68a3f12ce1dd4518442987de0e9c214823b178e1acc5cf88211e2a1fec83a8bc30ee210548a389ed062629023b8ca5913d242544b34311944a16e4188442987de0e9c43d83d704762d343b843ef885208e41f78c1b987e12721f7c3a7085230fc205823b07de08e40508c1a91bf2234460888511be22d260dc4250c2a416c02f8c1b194a06dc5d443ef84720cec1f78c631a2d0fbe19d83ee934b2694018442998fe08ec214884d01b710942ac84e901b531fe4268efa80bf241c47b88f500be240a214c23b08520bfc1d3823b0ee231d673b903f081e16cc5054771940e27a448189cd149628fc4b380851a750fbe1d3822d04720fbc3b88c638d6e17348054c158c7618d43388d1090f7231c429887f10ce221443d889a98271afc00f4bef886e382a5aecb5d104110a62828e13191208e42144bdf95ba3a8431d4bd797de2f7c0004bc3935a27344aa89c51ff62752359c9bd142e284c5128a1f13be053c95e83390ef61aca5d0c6bf1b052e7e484927912051cde39b8c88972f299450789d7146e25b44858a450eea27ca5acc89718e92d3635f86d1103e1dec3f59075205a1cbc2da8a5e829b053477889648e6f1cdc18f4b0da30a16aa127ce4b049e1b8a585cacb0dca033c7c143ef855a270c1f7440b954206aa085c0310816042c2a44b099d9e427a583c3210a41137609e822d087a08e41d4833b17722fe40a88f89160e139487a817700760a2414684dd06e92c1e5ca93190a4243d42638177051a3d72580c27f15e10c66579826106420c62579c09901de0c62570d00109c239b413f81951ee1256e12f827d1d6e256a569c33b06de078c8304ac982ee371434f4abd83c62ca443e4aa38aaa4bfa529c239067608b46bb86b7144311d462249f9a662026208ed0d3023a20be417837493bb08e4116833b1aee0dcc1b785cd02ba078c5fc49c791fe224c45849ab84aa18da4d4cd1b0d3e23fc2ac8d8702aa05ea4d3c42927ce305c6e74895867630f40e38159112a097c096850f023a0e848b649a5965227724d1c239045a2154594887d260e202a4adc27d05021a62482c4ff0add2406348863691ff00a421590589163064c14f8030912b08e419d8c3d038e078c12e8193038921f68b6856e88f300c423c86b490df2b7403e8193197200c2426cc3f000920962e89034901b0f24798480b845a2ca47098bf88ecb064c01890530c6a18ec33882ac8e731af429783f90ba11ca67fb85051c2600c45cc93e68def3bcc5ce86f70d791c7e8dc856c8e0b3fdc68b8c890def3a4c61d467d867608e411683a905fe3f7c31ecbb9173a30ec0a8862d9f120dc41e581aa8bdf1aa481f45e598fe18da17bc473045a20f417b45418c8a496a28bc5c728a5127624e85008a1b132c56445018dca09fc37083c9101a2dd224ec33b17a621bc1168b3a887f397c21f8dd888ab14147098ff70b8e345c19f8bf8888721bc43e86e487d30fa4280443f8526060437e43e794b2281c52b8a5d1da228fa18cd31910d50b5e4849223149d0ad665d831e80c72b4c66b845500c50a762948cf51e71) (q (ReplayFast.packedGroup 6 0x2fe20a7cbc715b21b443bd881b0fc62f0c0a782f720662754484831314850bde41687b9222a278a16cc01f000a0e9c56c823b206e0f5c433887f116a233494688c680870ca40214287874e007c0028377050e0ea416c42878c9e0a1a16cc01f000a0ddc43d83d704762f1c368882d0ef61ee45cf9074853f1afc7fa943309a62832143cdc90541018e03183df05032be413ecbe915c909e60fe82da803f0e8400f415b97fe128a00fc3a9003d040640d90090fc64054080411d876632c2080c9e914ae259c52c830d001501864f9896d158e359c532401f803e018400283a7067604040ad811d047608b411c8d6b11fe19f208ec061000a056c08e83a714a5056e1ab815b0202007c08e8061000a0e9c19d823b045a08e45e388ff063209e47fe8b29120a0a1c2ac8dda84f3208471b82a5131a3a0c2658b952632026429084c72079056e1ab8101003e04740308005074e08ec1168239138e097c13e8281007626a2080c35702b6047400f8595080e04040308005074e007c11d811d09ba304c45a415b827a007c11d8595045a08e43948061000a08b411c904d003e1654203823b074e0cec0ad88b11cee22d208ec357023a018411d8279178e206c41087e31c6e405450e4279823a018411d864d0cee007c2ca8407137d047600f8061074e0474096813905b22bb414f8bf8823b0e9c00f82f700c2001411c822d0676047435b862f02b7056c63c411d800a007c19d83a715da0ffc14f8bf902a204720adc15b28e901861d3806084c319647d78d871e7d01861ab82610676203400f8061047608b411c847704f209fc34d8d6b0cfa00a441288fe8d3719647d78d87172911de17a8b450e0a174447f8b3a84f3098411c806104760cec00f840b187e09e423b855909f60d9450c803322f2414c252447795c2007a13cc33b06ca09e437b80791122214c4608b65106909e6080801e84c309842fd835700c208ec13c8261081611dc5e38bc3109a104434d447788ee3ebc5938827119e2fe435b8e2684f329c4130c26104f2018400f86b305ea08ec4268bc717862d142ac841104724ddc2158822909b2f1c4ef89bd1f522d72411cd5920ce3ea2359c27904c2018411d884d0d660bfe727920305fd1c2e60c8ba717ce208a13cc01f00c227d409e827905ea3fdc099822d0e0909e600f8061027a165420389f504c230fc13c84cb182627a44818a3f14621c2c5254279803e27d4030813d187e1654203843d08924ddc5ca8665207a3c0c609827884c3007c03084e120020f5c11d85ab041e08e472d826090d326542d5471f890625dc068866518c11a6e35f881f0da21fac3bd8edf175101861d380608c6727a44818a3f14961c7c541946485ff28fc518895b0aee292a030c01f00c229c4319833b2062071c11c825d05fe047c096823b178e19f44468fb5113519f60e28031116246e41fc803885ff30f41e581590472071c19d801f14e208ec01d828109f641640bb8def05fe3aba319c06114e208ec5e385fb093b207c36887eb0ef621a217fc3d704fe08e419d880d003e08ec5ff861509f618ca030c2ff04721274030410d912202e4446406185fe0cec030810d027a08ec33e406185fe0cec11d840b00c219f65e3881f10361fac3da8a010cfa35345199115144919f64818a57147e28c40c4861506ca1a6a030c22d067608ec11c801f0b2a19f431e8407118e219c460887f116a2334320806085ff0d5c00f82ff0476268c4ee8a6b978e207c3f58a010da21dec5358a931a9a2982549cd4d120e27444b48a4d07620c3476d4a6b939a10fc5e14a0193da35344f449dd9346007c17f8b450476322430a8449136f101c73b890314ae296c5188a4b086e2aac2cb49a385fe08ec00f8c9d08862f1c40f86d10fd620043bd8cb9029e10446a742ff85fe08ec4374869975221a46a6890292b72e847d2486f80be2f1c40f86d10fd61dec434cba91a9a1c7e4f489cd062628fa17fc23b027a0bfc30a801f087a11242ca84071cee240c52d871f14962e840d581f1154a165a17fc3d705fe2d62405cb75154215c2403ce4f0a3d1cde4858a3713e62b1c51489d70e6e29123cac95512ae23744ae895f12c20ec439bce8903122c5238fc9e91206295c51f8a3103121a6e21b8ca888ef30fc12744538dc21b9433383cd03da25da00fc3a9003d0fbe17e887c84f323a413c8bc287cf134c5004279952629ac2298a8e803f0e8413c83e7003e001419d93970a1608b411d871f000a3f6411c822d06762774403825f02ba2af41b8401f84f20f9c00283a7047202841f7823b084a416c5e38477025a1cdc1169377003e15b42888b290d3639e406188c705021a043ca473788ee04b413c83a707ce0fbc11d8239045a26dc437863f0cba344423c8891118222d486784370bad11de13c8005074e0f9c1f7823b178e416c11c80a1045a26dc23b937712b6007c569469b9652078c97a401fa7be007c4344477800a08b411c833b10aa202c5948f8902a211dc9e9869b112511de00288550472202c19d822d16523e240d08151074e408c23b88e70e6e097c01d828101a61a7c2738ac88e6f00144d183750cba428c31b43ef87ce09e409e83ef04761cda44aca13086e2892434ca071206259c5188a5711d2021421b8b8087cf09e400283e710d208ec44a8b0a8def0cec116823b0472) (ReplayFast.packedGroup 6 0x24ba030c005050a018406d861902021414644856d092e1a7c7ab8f511cca3a6483e41018c3213ec566862f24f211da06dc00521aa053c61f847f156a0f5c1ff84dc80c300146a2861701b6112403089b7191101866a284490c2e0c9486a806115d63f3405e83250c2e01845758f03136e310206dc005029e036c0d786bf0201053e002829e81b7185c1928d45050a43540308aeb008a43141248027029d018624d893e801708e400282330486002c03085591b4e2a0427f80db165215ba17fcf691ef205fa06dc00506521c12030c00b048608cc11c800521aa27d49d991f7089201849bb869b0c660c641eb83ff156901867d785c1119e2e7415685e128d1002e11c800501b627d417f8329052a002c4f989d714520ce4360806080170c3c1be895513a226b400589d486532ad45b982f706fa32144e4873513890bfe194829508c50b6e192830f156a0df417f89bd136607f457740db81b608e400284010ab2369c27f86b326d60b6a200c0db0633326c6e38c8881b700141218239064a186c06d832906322e5a06dccc319b64ecc06d423988aa1c7c22984550e3e00146a28239187e1a6c405423988aa1c7c00290d5187e11fc1eb84dd1cae2f1c20082388e3f00146a290d5064a185c77d871f202e110c1948aeb1e06449c7e684e3094d1c7e0028e5710dd126e35f849c88ab090c22a849b09c2400439b875b0e3e0cac2d5846b0e5215ba38fcc3f0e3d1d6e27083f51e123de42d54737a81e1784312449b800a395c24d8bd30656363461f856f0ada36cc653869b005a20740d3817701763bf224dc49b000a395c86a8c3f08fe0f5c20088f50d8208e224dc0051cae126c27090010e0a0cac2d5856f22c61ca61078e5b015e129c2f08f568e0b001461f8945128624bc48b8911123a24a42dc86cb067242543608e4f1f59126e00291f709362f4c1958c3f0ada4ddc9ef86338c66236a24dc005187e13744884455800a435419284550936186c575872b1f9a138c2d5449b8936001472b870517a60cac6c682db0ad91c165cb83d7061e0df423b89d1001626b224dc0051cae1704661870519860c9472b90d50e52186c69c8aeb080e126c3958fcd0e6e1e5405d830903562f8c55a47299cae330c2e082da88ab001422a83298652251a22ac0051cae170466184550e0b110c16d44559986116c0028e570c3634e420384548def03f427546b389fe15c234dd3b908f919f61be89c886970d2c48842ff92ca272452682ff140918ce4a28911123a24947e58297010a2e02317c935127224fc46d892f0d7e17ee0fe917c8b2b186427dc6590f321a5c07e93831e85118e49a8939125e15dc23143ff860e0ffc23b93bb052e1d6c3e28f1520ea376497789c9201a270226ec935128a236c4978917123a1dd4492447786fa2752231c9351252236c48b84631239115649a892911b62a4448e423991f223c447b88ef120e23b448492bd08be1b2c11c440187ae0c1c17b83ff06fa26cc4e289d5081a3b8a1ffc9ed135a27944ed89f104a6117c0428d0d05ba2df21ebd3a712210d2e4a28929122e247414b86c116b90c662748e2306310ca64a28943122224744e7800a86330c3c6d243119772481a17fc253010a2dda17bc9bd06fa24a216dc61b194d0ac61428d0e853f4ac4644429588e6330a11dc311144d08e62dc8c8a845b15dc728414f83262f7a0a6c69d1e763bdc253805315b9036e75482b122aa1b9a021d3b31a89007e30d80058742001400f8263038e010a002c3a9000a010c2fd83a9074e053406d814f027a047c11d829f0c65053e0028377003d0536002833d0085036e0028043003e1b947c1889703e607c406d833f18a611045fc40db803e08b411c80da82671b9467781f11f05036e1a58ff28087007c099801f206e05340a78043052a007c13188930476036a14ac01f0a0a3fdc672414d874e053414a823b178e2f0c14fcf3d109905361d48043027a322420383a70476053c00f814d206e39dc0d7c90314b6259c4748a4b13d227340fe830d05b505360218455003d010e00f80430267001419d826306e60dbc0aa81e307a6339406882fd0be1010e00f90370086007c1318893026608ec0a780db81b608b411c83a906760e9c00f855909f62b8c7ef8a1919ca00c40198401094904ce021823907520cec1d3814f003e04f481b822d0c7a30147ef887a80870ea41d38043029e0a5411d82ff1099010e1d4813d074e007c0a79037026601ec03c80b70186225c4298b65008504ce0a7813d035e08ec1d3801f206e0a7c0998b970ee2388c35f8cb7061a0f7c0a6429f827a3bcc00f86bd047231342058bd109510a5656c801e835f007c1d38ad8829f007c0a7833b04c60dbc0d783a90472224c14381e3045a2ca46e6428797a61b847b986691efd06be00f814f0676098c1b7837303e608e444981af03c60f4c5fc8c4d05fa042430541af803e40dc0a783a7003e0cec131837306de0a1c44982d90fa6193c4068239075206bc11d829f052a02dc429886710fe231c44d88cd024e062414b830d19210a560f9829517fe214214fcbc704c621ec0508dcd189a14541fb83fd0c16416c31f8b5b1fe20a7c4b342d98b8e19a47e8860b07fa1452143c23b07ae155c09e8c711169053e1d48287003e00141d3823b05b2053c5e98b450dca12a40f8856f0a26))) (q (ReplayFast.packedGroup 6 0x22e002813e80870e9c1ab808b0086007c005833b000a1b8479285fd0c0219a494280db077e010c00f800b067600ec3708f25011617f43008669250a036c31784f50ce618fc1338751000a3ad40d585e30212101c0a88b4302ee0ebc0fb8c1d1cb6339c81e8953064a10ec1ff819712b9036e01d80050a12141c06d94af0096014c25285310aae11fa06dc005178a178c12189f51b8e1ca2045c043003e17dc370404386ae002c449801f0676001404580430212351428a80db002e19c206dc00b0676007c4498043000a022c0848d450a2a48bc59f832518962cd461d804b15d645e406d41098b7e177c2f140438116007c0028043004e005c83785bf1d61010e002800b0676010c00f808b1126344c35b85cb187614ba045c01f00160cec002808b0212009c00b862f1fda41ba084c0050c3a007c005833b06e60dbc449808b05b20f246888005064a3ad40d58bc50486177c277810922b619cc112855905fe129421d830f07fd089631f81ab19ce16ac2658325065209bc1ff408b80160cec00283250116009c00b80b7018a41bc2f089f50a8601b429884ed1a06018a045c0050016010c719861c803f002c0029381000a153400f405f844a2c74061826a803f002c19d837300be058c0b38005074e0c9400f8dab07be340202fc00b06763ad444981a706de0dcc00283a70cfa022c30b8d4500be0cf41b0805308a50d862158360867b351419286e10a021bd442f844317a653cc673816d23ee10b457588a1095e23644698d8880bf001400583a70116351430b867d06760dbc1e48d111d6a224c0d385150ce2060c022804b00a60cf424b8d031142017a38fcb1d1675041603c81048117002c045833b11260e9c11982430d661402045c00b0676224c119824320f219f400285df0e3e186c1218233000a022c58e90590e53031405b806d1de91c7e005833b112619f42ef83a7000a0c941b98d0302da186c382c2430466174c1d3800515d6022c58e884b10ad177e2ef8b088d6751543b2467d80160e9c19d80050cfa345c3d185df191119f6005833b000a0e9c1928eb51126069c33e86170d660114025805315d614c468183651142236a359c6e10016001419d8eb506de0f241d3867d0d6619c430b8043064a344444981a706e60d34a79867b017e130c04c81050de705b429184ac8dab41bc01386cf8aae230a359c00b0cfa00148378027074e19c430b833b00860c941b783c91a223ad444981a7069a0ac4189833d0d661b3c17f81048d9f185c1b9816d0a462bac1eb8b2c8d67155c9ff467d800a002c19d83a70086224c7198233048627d405b80c520f213b430d806d2112371c256426f84de4502338c0051f6d18ce0488b108c5f00940148514820b36ac6158d73196604145e4454d9d861b921dfcd45077d13ee334886489bb5154189449d97fe0f24372449b8c321a6224bcfbb06b62c8a23fc4e9095911de26186e688c7236c49280851221002e1d0800a88ab281c51f845f14b1114e30b836088772494494894712720f5c3609012881704b409c803085b7251416d903f127d0f5e49a892f0aee24e219ed3df06790d86224855906c20ec637980d486c3156469043558e3a24bc4a184371bed0d2e36a8ed709590cf6a798638830739c40c1430f89d2388c1878da286330c944a28911123a273c18c43138ce219bc06942cf852e09e66b390051fd109be3fe87a70d821a8c5138fa90c4d093e02582ce82670df44e8400b8752002a080c6c1196d002e0998005001629c4080854d074e0bdc360827906964e9c55a81fd04730c1c6b04133987e040608080051511040611c8005001604cc137810114e22f1c18986d10ef6093c1be92791399093e48b824f2366397a137c5c70cd20d84a1f4239876204cc005800504de0f5c19e8355074e0c3c55a823906fa1b04200c59713910d562df8abf06aa40d21ebc26f067a0e9c1878005064a0f5a19ec33d001509be1d8800508020e9c1374401801600147cc83a706950ec61bb813286c319a49f1943882670e9c0028a89000a04cc137800b274e0c2413c8ab514e20bdc0fe86c11f4e40147f8426f864a24e448b891d11b6273c1d881fd1f4e2a1421d8a9682670014544800500163e6409982f70d821b947c181f308161b84137863f06c23fc49d34361864a245c48e88db139e24d40c48c2d06c23232005c3a70015093e48b824f11b50c4e23b8944849f0c4c49a400b801640dc1274319852e351a127c0050016193c127839917a61b9425481f10a8615bc195861d176d093e1bb824f064a102c19483ff156a4e9c184837d13aa26b418c89c487ff25b44f9890b14ca291414b8189060e324209fc13d19121e8c7fb85bf027e345a1ebc4e911bd0ca61928911128a247446d89cf126a0c6614b818919210b6e2da85b91275002e1d3800a853f13f444e42798cfa24e20d7c1af13821b2c4e841af8d9a1b3c519414f98e63e02005c353029e06bc00542399436277c4de8fa904f106be002811f16e606bc1be80b9137906be05c8928829f04f400540db925224944e7891118ce236a030ca4b03fa240a005c0050472002c0308bc701b630fc1a58bc306fa25544e889ad14f2275206dcbc7000a036c535849c820324741be89ac81b72f1c86a91f7103e1fac06d82db1452282452d40db925224944a1893f1372) (q (ReplayFast.packedGroup 6 0x3dc25341aba31a3aca0a5c14b0dad05ee0d5817a83df07bc62482650fb1233e1af85c91a26099467f449d84fe127236bc3d3019e1b5a465c031177218b2455c893006120964128f6f101a3ad4069462d868a0544097862c914b13bca0648979d860dca305c5d30c390fee1b9836f0c1605541fd487b8aaa0564720854890df38442d7485d8a2e19b433580fe862b098c102864f163e03fe5ff80d3062a024407f485b819a033c340485782aa3872428c55905b23714108844b1431213613188930b19212e06882fd222120d6131878325ea0d0c71643878a0a2d145878b49070d11fe7368c3f040a224c5888d87045608d41698031017e515c81e43cb882e42cc2388d2a8593173420b8471041b0b24252420587960f02057c0f9015d073e102820d039d077603d80290186031423f9058839f073c251807f08da0772413c24d04362a1a23fc47f085514363218cd91f8e143441f48258a0a458a114c0d108da08a423684c3093d208e14b9290903b42cc31b82ab0061202e239819b0ae10b4637c82d08f2b0c4ca284791875e35b23bac5570b5d1dc60c48fdc84eb09d469b474b9b82179c68f46b58d7e391221fc43f156e1dec31f874a85a33a2c26586870c7e232a04ac09508550b2e80084e108e63a2c251804d01220b44165869d0dfa1ad40d0825485370a6c4458f42839b0cc40e647658c7e1bfa312c4730c3218923adcfb927891d2e423916482bf097475940db898a155435d86b902be036c799473780260eb22efc5890bbd088661e822105f2071a39accbd167919a633482630a2d1ca631f94388e3f0ecc64b470b8fc63532382c08508be2efa37ac5b108a51bce31f85168dab13f441c46b38b6623ea33ec0f709d9088600582208a6714cc60745cd8b9a32d21afc50706bd19ce3608ec68ce31aec628463d8d8e2172317c6711f1d1806068899085c705bc17145fd9efa46b22efc4fd25011656a2d90528b0f0b74868869e8a9b2cf42fc8eb28a870d041e183a51a2e216a29fcff70a0a33345878e308a033fdc2828c34826b02fc09a85f087930f2412f92f6895f106c2118ff717f62c9458e8d1688ff005c1048d1888d31b842c385aa88a722ac93a863f277d10ee5a48c88885b140c2a98b5287ff2c04370405f8d720dbc1b0815100bd0f5e0ac855502f50aa615489aa82631adc098852e877f1e4451c43618d6e39fa1aac5b91fd50cf62818cab0653108c20d8f8486330c7c64d8ccd07ea338a187c41b0a5108ee282823b1a2d0b6e0878c1085b305fca3c8176808f05640bd8f33008e247a151c1590aaa39a2137c65910c9092692491e4847727842b7423988e602a43a580cf16e908962398073054600c4594857302321af20fdc207041e09520f5c479182e2ca4452416182fe05ec0f58160835751c40798178832f11cc55b874b0cfe130c290409f813e4c645c74191992e0e220a4d38d029104fe4fd808512b904261be89d881d71d1407540df877606240c840db9cc22aca021c3071a7d007e5e789ce80170ea41d0801f206e002c0218061800a4e02021c01f206e0e9c005804306760014084801f01b639b4760837301be1e8c5e38060821330fc00f406185b6207c3f5901500c208e44b340df987e217c7bf816b12ed036e021801f00160cec00282851a8a036c28a85950305036e06d801f0086002c19d80051cda344475a813d0a561adc46785310dc2065402992850492009c06980df1d76533c64340df8a62101c0bf8e5b247239dc64f40db803e010c06d800b067600147368ec106e63514142816d0dc21964a7981830a2a148c30c86f3165a167457583d681b700146a2828500160cec61f81830a2a3ae400b86d48087002c00f8e6d000a3b04449804300160cec12182330e3e01fc75a8b748087010c005833b003e08cc12180051cda3b0444986b320f20dcc75a86e10c7e4a1406d80df0bbe0d5c084410d9f761a3c0734109834e00140848f0302d212947818b610e1608ec20688f082133b040bf8e991cb61294574835481bf08cc1218005027a14ac5dc80b716ca3f340bf40db8016007c19d819506e6059c681816d0ab20cec1198243000a27d431e8dc7016e4e6c275806280870d5c005833b003e08cc12180051cda3b0444990791d6a010c06d80df10be02dc31785df0d7a17747e68fba81b7002c19d801f032a3ad40028e6d1d82224c0d3824304661acc68180db020b25dc15040db80160cec002801f1cda3b0468180431126177c06d91e10b55036e19d837302da340c4498b0d0e09010e005833b0486001400f8e6d1d82224c11986b31d7232744fa887a803f0e9c00f80430016071c0ac808b04ca0cec00280db0076092409c805303f605dc108914f0c3a12b429f8efe81b7002c19d801f0086071c0ac808b14e23fb427a803b166e2d940bb811f179a2232045c6e10aaa33ea021c3a7000a0424021803b01b63dec09c8053011605ec7dd8469265a1b8a021c1090016007c002832506760dbc1b98b3f1d0a010c0b3816515d60c62021c005021a3514005833b1d6a224c0d3801f02122cfc1b78e8500860c941a6808b020a0c645758b191669022e00f800b0086022c1438558821b002c19d801f0212010c58c8fec8213001430e80db8016007c021808b050e0cec0028fed04860cac2ac80b716ca01b40bf811f0219) (ReplayFast.packedGroup 6 0x49e48c182d6811f12344268471041a1732032c135008e04ec0978c4d047626dc1318065063a40dc3088539152a181c9ce87d480cb001c09a8047027604bc626823b136e098c35f8065103e1fac04782df11f619b216fc12f040a069c861423b868208ac692408f8d7e207c3f582630a72023c16f921f0cd9023e18c823b02ce033443e837480cb26dc09d812f189a098c35f85170cd219ac1e08065074626dc3348263078220843e28e370a2e18fc29c8529054a059c1df929506e90196002905f07462cbc31d4047826a001c2e98065011e16341d18047087a08d461f847f17f609742e88d171195011e09a808f0b1a011c00383a30d7e31bc64489050cdb27f450288f113b627fc2bb86d4811f001c03281350ba6023c21e82350cda21341d181830456232a0c1c23517f614140c1466d846a0e8c11588cb17722e62047c0070d7e023c33680470eb650cc203840f1912209a3adca4f1212165c532466d80ca001c35f82632862081444981a7103e430c3f5866d15aa23ec413408f80ca1afc3ad804718de32240478829104d1d6e7d0866885bf293c5338909146a290c4f881fd09fa062416f458d863a098c308889316ce1634035843d1ea9019609a806518de10f429785090b1901963ad80470d7e01942038c891045019635f882d228e1f840328a4c8eb704d435f82631126207c3f5866d0a5e1b66283858c8cdb101c2ec43c18a0a171c28b83a3047619b443e83c08a87001481b83ad06820f0c7a190db06e2150c12e8cff0ba2059c21e45efa4f223fc4cd448d8276105c2928bfb091904d6003813523561b62246cb471c7d0d9640f87eb080e353a179c151105e164a09ac007091a0bcc09a8fa10d7e0a9440f87eb1a9a241c9128a4c85e704d44c8821f823e00143c14203a76e298a09ac00505e604d4308825b101a10f4297821f152904d61318893070e0bcc15280050406047c09d8365068247ac6e685070a4a17bc09a838f22f117be1d78c4d0d7e208471b8005103a18fc47f86df13410d9635f88211c6e23fc1b2420384c6224c1c382f3054a001436c91eb1f62080c2f746d9800a0eb2246c007091a31d43ad812f027631344db9037000a1b644d449b782be2cf42208b4893531afc48288268db304ec36c475b8eb631d24d1c9fd086e282a3add03704c650c44498205034e430c35f875b120a2b5441349058d7e207c3f588fb881e1762413c9fd141e28144ff8e230ca91d6e00285d30eb51e0e35f881f0fd6353447f8998891b12343c18c75101b04bc09d80050ba60bcc3088c4d152a00bc1264783800a1e0c4068827008f057c281855315aa39d402348278d7e208e822808f811e2932406c5d313511e0e2e9800505e626dc152875b0bdd123600385d3000a123408f87830c2a26dc7d084e9054a386471188ff133d1e0e097813b023e174c00286bf05e6313436c82a5049a0d0c3c183af207e23fc3548f1313411b662828501234e0eb2246c4e9000e174c00286bf0eb647dc56a8c89054a207c3f586d90c2a176470c8bcb1a9a123450546d999122b5415285ef8d7e206c3e08ad50a5e13d42f789a2877f0efc487859714a914e628381f485e7154c17943659342263c4c386ed12e5080e35f881f0fd60ebc20385d50b621aa47e88f130a46247c4d040078756001a047ca41141628cc268865480cb282c821920e800f001435f85d306ca001c4b280650e822582032ce7312be13f42bb86551036135c3e0896d1d5a01944b44007874a001c2e9813706ca094435d880d1d6a13d40028741087a39cc4138c6f0a62080c12e90d31a06051436c8081011e208c47d853914a2279c9468a4e8a7349e429c899a91f7361c5788b948a731afc40d8951207e1f0451a86a90aee14e2411c9e51046290a413cd110d6e04dc60a863708da0c4c104808f0db10946128862e883f279c9d5898e87a327949d5898a800f0e941b289b9139e001409b843d1ce61afc2e982a5000e31bc101825d25ea434c0aa83d301a2120c24f84cb1d0649e45274203a1de45e20fac6bb0d6e098c720878310964f32003c6b7000a107c1148827000e097410d92f513ba434a003c229026e14c428486b7000a43bc25388fb09ca001c1e889ab17e2241436c40078406001c71e81f491f733c47fc48278d6e04dc21e8e7311f5107e28486bb0d6e107c9e28059104e086c97a90d308da277631b93311945273e09b8c6f0a5d271e26b84f2937f299c5a689f0937304dc4c8cc6f19110d964c88365187e49e44dc8e7686cb04dc63881371ce600142e9875b09d248cc35d8eb5101a26fc30a8365095a05d402086d8937f49e4a188d111cee50dc4dcc40f141926de00285d30e81264673980050d7e174c4db82a525f640fc73b87bf0d521abc2d984072466268c4c849b7826e26a63ad8c8893471aec7208783028a0ebc29c8f13147526462078a0a931b30dc47f495b809e093248fce77255a23fa482c17102d610f41ba8bc104be097412885931cf2034a193c0fd01a6137c19348ff8d7e4772387c7e70e1e484c2ec48358c7e3fc20afc34302bd172e2ab8cff04ba0d0c1af88350b920dcc425815517fe169a075c0eb2819019609b843d04c6184412d8a951126172c03248fb8d76098c72087830cd2237e0aa884b1a452366308914291a72fec1b7837104ca331a36bcf691f9a)))) (q (q (ReplayFast.packedGroup 6 0x1c8c9837f0d7e1b4439f8007123a14e449a8561023e26422b0c50518bd14e635f882d0f9a06247a5933b0957154c255451791b624a42e8892e8a1b174c003824689b323fc975837f0246236a267c95d02462372255c98d1ced11c64bd8ab7131511b637d87b088d733cc1ed8ea688830cec44b8b42878310541e042758c8a1c2c40982750d1110ae36286c71259105e14985b126e90fbe0c493aa871739dc81f85b321910c567b78b3a85e311ac5ba42bf817e11b426d8520853f171c2208471082e10120eec2631f620dcc1ba90d307de15f20eac6431d2107263638738814b21043f487a881370f6c650402589ae2dc2003c007004a026c0529001110a20a446040a5804a001c04d88c1000a21cc06288cd014a21fc1998aa3118222443658029018a11342d9807f00f61afc2e98615086e32a46fd8bd30ac2226a04dc09b2002163444288c702df103ca19409b90f622440028873119a05bc04d887e82df51848f588d1075e3014363943b118d026e35f85d30666026c44684f71ae2481442981dd1109026e7fb85451136214c63e81891042234478a838b0dc90096003809b004a001c4608005112222a44398017004e174c0b783a3049905be36585b30d7e21fc19987a511363fdc3d7888c804b00a40128017004e418c59e8f3d1119029603e807b068251841cf879111a10276365829e8137098c06180c10136184404e8eb303924bdc2be865f07a50276448861104c6031403f802900f640dc2228d1311a2029435b809d28bd026e13180c3018201fc03e809b03924bdc1e989ef24f2231a04dc891119a22a406280b70052005c35f85d309e2135c32a889b1fee2234215855908220bc2003c09b235619f404d83a302de001c2e981d50b1a19fc82d83c10d7e479c51341d5813647ac1d7826302de21ec0038f3d145628a44ae8a130d8e175ca1d85a0813719f415f816f000e00142e982631126075418e86110cfe40dc34c8539046a109482d86610cc601ac0698155040e0dd48b683ab0136050c5eb80aa83ab05bc15f80070ba6075418a8aca83ab001c0b782bf1e7a098c43d86bf0ba628ac51489df14264cdc36381d520b614342d08fe683ab284c36381d5144e0c162558cd883ab284c363800513020ccc44482b70c3e145c31f87470db6134c26c84cf107e210c4fd87e70ee61be442e85d525da1a240ea85b7060a1cca15fc16f000e17bc15f827f1cda065464188e701a602040788bd51e7a25747d49291144d1ace79e8980857f001c0b785ef0cda00142e9887b0cfe416c15f8981247a261a33fc61111d6346c3308f1e857f40ac3088f3d145625744ef8fa9144e0ecc19985b507aa3f1431f82bf11d627ea2f7c5ef0cfb001c336cf3d208a28922f7c16f10f617bc0038f3d145225744ef928d15b2289a2f7c0070bde3cf45158a251452277c1d98d6c8bdf001c0b7887b04c63cf45158a29142625744ef93370d8e4a3451386f30baf403c92d45d189ee35c22d0c6f3144d115e68289b482df3cf40b7426182b2098c3088cea82df05bc00380051302115c736819504fe239c069806b0a72289441489fb04c2254451345398c222d9a22bc00702de286c22b8a2b002617440ac8539144a16846a686c51e2117461d78719266d16862bd9031142d14e613186110b1a3ec471f93530c0a289c4ef93371f520cbc31f8eee88af115c208800702de284c29c9037144a10dc36592210bad14e629c8a1a88af0f0422b458d84c6236222bc00702de284c2c69037144a10dc3658d4d0bae1fb431f879d08ae132c5ca458d9436284c29cc6bf03ea28aa12fc6b30fee1fa4421881304bd0c463ee883f07f102c618880b0845340a41148b2b1d1500ce02580328a4f13dc8fa80b889631b14322881f102a3f9a249c6451fe9123627b882d104235c43f08e3707f2243a0b7c16f000e123420886bf1436124c4ae83ab0b2e23d2249ca1b09ae149c717448d882228a21fcc57f0b423caa12fc64504bd087e23984b083eb1b1c2bf9267234905be003816f07f2087c00383c11436135c4c1895d0026286c35f8a130caa285ca198a27074619a45cc851103e911fe21e83af07662f6c1a089f2887b29842b2903114890fe60038a2907831afc83343bf8c8a20ea188d257018d0bc626b8de884bf3d9c880421f8ba6001c565418385763ea420a8a0d2776276a0b7c6bf103e206c3f587b51dbe323c5124135874a3d1a047c67f05e1001e0038135243a001c09a8557011e0e1c0b7825f289a060a0b7c31d043e08ac148806902de0c421c3c4df0925087e308822b046a087c18842df82aa33e20c1d3ff01a505be2ab816f0b5104d6003813503060b5e2ab822b19fd060e0c186cf000d08ee0b7867d0b5d060e00381350306155c35f8091027608ac5a48bb90a52101c1fc882d0f4e451ca1987ad1022282c530845314bd060e2ab887b04c617244498183027608ec29c8c6f0a51060e36c9206826b001c0478135043e024209ac55719fe057c2e5408f800e155c461800718ea024408f808f0ba6024409d811f026a0ebc0c1420d87ea12c20c1c0050d7e208471b85d3049a086c81f88ff0e06268209ac26325ea18ba048c55718e1023e00285ee808f3a544414007808e001c10f4065904a060c0489456800f001c023812f00ca0e1c09a813b189a08ec08f86bf011e) (q (ReplayFast.packedGroup 6 0x22c414584e9153507fe26c894f09ae38bc40c87e110261fa43e0879b133200944c386a10d461a9421b8ead0b4611642f685e90a7616040ff82e71f2d136636180248957000c25544938006136424985638c1e16fc1318dcb0c0d124e26b84930d421a8c36189a11332253c71789210c8a204c1d783b30fd225cc2f583411f65124e26b8493247e25a229cc2931c49124e26b8493247e25ba26cc4d7095745c491f89668927135c249449b86be39aca1444678b822ada209c4131d2d0bb62bf82ec88573efc93544138f82101c3e387df0ac50fe61fc84098d8212c21fcc97d07171b0c258436595324b242f143618b72149a10bcda91732144c733409b813632b206ec4f71ae21b1c1868953103e149c05c841308121d7c0908e250582085c375870701ba32da176d13321020ac642287c10fbe0fe2098cdad0261052e10c8dec80330064016815d0a1e052c61c42218bc6014c0e241838b8e1d4480f411d9142235a02bc941127a24ec49591811261003620c842117f5001e36086c312fd000e2e9800700ae000c013801720d9000e02b83610442015c1d3800306c2015c003800d0ba6047400586bf06ae060c9588f5b20b6360a0c1c35707424874048c4e11a8a449c25386d70096215c23088d2801b047400f832507420d5c00680910d7e207c3af8e7724f2060c4b5400d8ba600349bb85d31a8a18748938d4920d6362208ec11d074203aa08ec5d31a8a0a1419d85c70d7a0e84342811d0562174c56542b1993a155c23385a6823b11cc28a800d8aae1874467400380ae0e9c02b835700ae0ea400580070ba6000c26c800d09363cec176400d8ba6001c02b800b06c20e8400184d9001a0ac405e811d177a18647e68aea85db174c003805700160d841d0800309b2003415880d1019a351435f849b1e8e4bd490382ed0ada11f41b28f0885db174c26c838b09c240f2158c42b0936216c34083d309860dd42d5811782d6169a006c21905d9000e02b83a10016001c2e9811700060ac4066865d09363d1c00693908563002c1d081170325084e4bb847a83270cec9e784408007001c02b800b07520e8408b861f0ba60a1430b801f064a12ac6048aeb1e0601145c9906f218a064c15882130006352417e80cd1afe069c7478c98822f086408b8dec823b0474488442ba6fe478430c8f5c85db4c4413582ed093504764a489430856251448e864b0239136630b8417803e0c9413a436180ae0e9c02b800b000e174c6a28361187a071c03082190076102c1d0836c86c3015c1b09279082e0e8402b800b25f620fc07584d8882f015c1d4800700160e8493c84ab0a724bec81f883f0d5216cc26c8a6320860c1c20b453991ba25944b7895f1a16255a286c96512de257c235895c895741144a1436180ae001c2e984ab074e30f40e382f902b20cec005801f064a0e843a892e106c2099495185ff081638d21b0c61706c2000c13a44ab80ae0ea402b83a7095509d633b82748957015c1ab85d3000e12ac6a2805700160cec1d0850d0a7201141b6837303e60f4c06882fd0c3a48ea1b6c26706da4d0229cc2851a8a3dec626837303e6212c1e9450d80ae0cec1d085d3000e007c1928b4306de13fc7bd87510096182c5c98c091a9235fc64c8385036e23ba26cc9bf149d12ae35f881f207e1be42d98a4d14c248c44b442758c9a36ba02bc007116e015a12fd42b02fd015e02b825f04ea12ac6f889870a8a3e6c4c044ab84be09d402b8df1000e4cec2a28f9b25d509d602b825f04ea1b3c3594275800e464c00384ab00ae1b3c12fc25f0d66143413a805704be268435f85d30aae0e8c4b9921d07661cd44d8898722f6262a13ac00700ae097c4d089130d7e174c30e899f25a209d44cc92db12f614e4359425f89b20eac00384d900ae1514975825f07821f2212fc05709b2097c2a28beb074a001c4a8866d01d6448a12fc007260a174c8b5861d04be3cf4975425f86fe015c00386bf04be1f24269840f105a207c3a6848b0f5a1be437a912284bf001c29c8fa11286097c99d45398aae07bc46744d9800e464c25580570aae247a255c5b725d511c614b8e4507b2359a138c33316a102ce12a869680af001c2be80b300ae0e8c138418b876615ec3b88189031509c6003919f0a724c14138801300ad09c64b983b30d7e4a3c4c340b3987e49e48914057800e467c2be82711226253c18380b308e20e94489894f060e25cc02b8c3f133511c6472927925f607f44cd878516820f82059c913129e4c1405983a508e1105e35f903f1c8a105c7484471860e1afc4b983b300ae266c97d903f1c8a20fc64b427184e20e942be84ab000e11c426c8561987e448a26cc00717c21f9478a837f123a0ccc02b829707b20e22255c271074a001c2558951224512ae0039305000e1afc97d88ff0da240fc41f834f0ef60dfc2b04271800e11c42be927922460eb42558271260912ae8cf92fb107e49e489186bf11fe39dc416903f09b2047c20387cd0b621aa435784ab1912003c31f86350c6e116c149901d0d6a0c1c49a447186fe2442059c94f131e1afc4729279105a40fc4cd87cd0b621abc2d98999281a4ec432b845b0526407405984708b6f048c47f45a1874625ca2bec539131e001c968899f0d7e3daa2b0c91d0e3e4bb229cc50d075614e400384d88a73001c8cf850d0746) (ReplayFast.packedGroup 6 0x4ac10b86c3001e29a40ee88211c6e11fa10bc12b001e0cf4309821724320c461318e80842f04ac007833d00420f243618217056620b4188873d142623dc4fe81fd10b10c4636187a7091a0c4451542b38c2608bc11e8da9165246bc01842178c260d9411782170566111c22cca3b1466278c9978a34888f1564223931d1ac6298a223c5590afe386a21cc85b01e9085e309821726a90f26267850c867b1b0c53481f5146d0ca604d812b065207fe2a981fe8653026c095828b0a0a1b0c00783290c26008411e8cd1045e2fec018843b1fda101c8bb833d063e116c1e4895f13fa1cec47b43c9a19e0f242bf890f239a284219ec021067a0f462688e82879325bc4ab89590afe0ecc69643298d8629a41948a368517141420e822f191248cc21d813b05150ca668489628257000c0078a5b14ba1b0c0958a1f065228c41308a57079229641588f9506824aba1e4c0030a160f241a08bdb1116281c72e8b5f12050f261308a2086531b0c0fa42b191d229642dc864b1fd109c6899882c82571b0c7d0800314ba07d4518409b801e026c489899f0256000c4c98e6d0c26262c138898104fe065447391cb0f32361c4cd924d12f509c60018993206e2664309822f131608f46688bb900622fec35e83c90b82261c4cd85770d9610dc5c6843d12f504ae4c580031326008447281fd134232843ee812b22061e9a095c0031326008447281fd134232843ed8e370af6184c117823d19a22ee40188bfb025638040ae899b1c7e47f44cc412b9342000c4c98987048e3fb44cc409b8256026c0078947122224d481b86c304e20ac43b4891d0ac20b9e19986c308e10ac64a18935125e15642bb8437032a112c7014271928609c47d0892e84e315dc27e927d1d5904ae04d800f05620b9c309822f1cda40dc361812b12c2290413883290ed209fc0ca82ad13ca239c1378699148618fc1aa4329942e29043618a2d0d9644aa138c613045e08f46688bb900622d245fd81510b260dc48d5882103020ebc78a83d08257026c00782b105ce08bc73686c30652111c138827f032a034c104823d00d60b6408f812b00622c74934832f087109c630990370d864d642ac836508b2122437291ab0dc20ebc4f1865904e112262bb8ea324de13645054459944a284c365843717c9111e30984470ed21cda223d03726b215641b2844708b235c447b4459a4de1222223ca25210e284a194c613045e08f46688bb9006246ac194862c87930654223912885cf003c1588a450d86116451484f905ce1da41e4815f055a13ec29cd25f141d13ee4f9896d06661b0c2388a651c02173473344d989f22b7a173ca370aee3a8c507841305ce2982209c57709f21b2c756843708261efa22cc459026e39cc9d98a370aee13f493e8ead14c212ae30789ca88b3367c48593a5141e362c2fd8a368563000c51f8a5b000639b41588a1f09f212ac481827f032a034c104806b1ec20b62158c0030d860ac41d28e7313d240dc518833314ae15dc27e8ead0f4a1efc2d885b90f8e29643908e288563000c481854303fa4e94503409b801e000c04d8947127e24d44a4802111b607f42bd86c311c64e943ee89250f660ac42bc8928856310746c59219125e091c4a1409b8d86003c04d86c305620084309822f08b2292448781fd274a284421e8a2b095713e46b844938d8a33da22cc613045e008436187a70fba116447c81f517ba28b44ff815903ba08f46d48a41006230e470083af1f2a290a22cc6c30f4e20fc3ee8613045e00842bd920f067a08f46d48bfb0062054471f843d08b2380461c83af1e261b7c2b286ab20e612266b8890688b3156470d443d9b522d24244433da44a23c2158c6c314d229142bd87a7202207d441f83db146e077421e405d8b8201743078d5e8137000c51f800314ba003c04d8a5a848f4c043e182b08137000c3d381f50fba28c404d8261232901766c5805c83ff0cf4666400f801e09cc8cf84d703fe440c00782730d06007c65b41ff801e09cc8cf800f04e61a0c26b81ff064a007c97e83cb0c364b64274824707f3141422c42479b161a34408875d048e09cc20e8ebf24860b04149808109f645e21e5ca9f196d091e1528a9d196d07fe1398246801f07fc007919e80bb170420e822f047a2ee45ce83cb1691003e0ff80031496263c007815f0fb2077402e8a4c83bb183c131823d189101764b2898f0d861e9c408800f02be000c52583f900ba3fc452a8a4f0c7e1da41e485c1055a18da007c9650d86000c525800f03ba286c249943122a2315c27d89e7149e0ccc2384493861a28bc24984f7149a497c502830d0d86254c65b8ff1080e132c3208e8b149d124e27b86c3147a47ec368925f080e1d8450282c101023bac25341dd945e1b0c0018a4b0d060774526860f22a23b6431f8d091fc9077636186d10ec21e9c40887f3018e496c527863f0b8214e431b400f945e1b0c45388a30006292c52a80dd0f4e286c41f800f0716293430785bf04c614fc0ee9071152a059c560400f945e295436382a5001e44fc31f9151149911669048ada83ff07fc26c8912865304dc5dc93b3173a14ac5fd8dc685cf183c2df8da915290a2e237803883ff135c24984ab0ac6135c25584d91332253c1868e2f10221ff40ff87a70ed2440c281894f0d0625cc21a899b1c0239c4194823d1a72))) (q (ReplayFast.packedGroup 6 0x82c50f84f712a625dc82d426f89ee162429b8e970f7e101c82d87c72552503a12ec0031462259c52d825d04de50c433489e905ce2962137c003115e22cc06e8a5c808f000c023425d8006296c52b86cb04be0972130c49d0b55097e9108ff084bb000c52e86450bae0e942144247801e1514110c0030442264c5188903048e000c4818a3112ce45c400785571d72487452e8a07010a1b4439f825d0382047c64d8753147e0f648bd425d83ee16a2110c0030442095e4c98a311206091e2e88a1e8443000c007917112ce296c18682210b96091a110c00f0006155c52d8967061a28c48b88a570c2a10dc1108247a5b6281a110c27306b20d7c67f844904ba365469782891e76086c58d8bb51aca3e1c328418d920e242c48788f10c8a063210fc5c1032d080e3269103134228ec5318a2b13ee299c10190cf09ee0ccc2dc8742842f1ef429d42098aee404a0cec5c108e630520aecf0301da097a050c6c306660a5c6b390050c4d026e533931d0412298a023c3af23d610a200cd2c9093d003e0078003013629445258965003239b481b8a4d233e184c11780a104c209fc0ca81590ed2293c06988e713ce16e403591cb0d320a5c60e863f0c4e05dc3ff811f008d028604d800f14a2000c5258019206e293451786cb1cda263c4b286c3045e09841578a4f0b7202840ce815c8143000c5259037149a293c2dc8613045e28bc21b86cb0d8602840aec5271435028651e8a4f206e0d94668843d2356281424089e708be0d2200cc09b001e2944050919f042e057400180191495085e0018a4b243218340298217043a4f1a10bc263275e2fec4c48e6682bb467c52680031496008452a898f0d86184c1178fa102ba0d045ed8221075e170499c415d91fa263c50d8123147a29544f383b30312107c1cd87788143026c0078a510006292c06580a102ba467a0ffcbaf0c4d057652a8a2f0d8e263c36180031496184c0ae912b14350576309822f14aa1b0c282823d19a22d24018859322ee06044f3812b9a6a2082065d2190c1a0c440ae40a1813628bc0078a51149a10dc8cf82a50006292c010861306ca02842ac8e028143184c11788fd12ca08f421e80a1140a02145d9409b801e026c139812b03fe253c4cf90371332032c61f86e11f4246ac89193290c7e440c104c5b91fd1032e04d81ff0256003c4cf90371332032c0ca894f130e112c21b8307041215647028d91041b1a44370420984e60fe2095c0cb013609cc007800303fe264c4cf82090a1604ac065809b03fe003c4cf82090a16253c0018993004223944d0827302b23e840fe829922064e94197834112f625cc10b83b31ace448a104c0031326008447289a104e6261c363857f02ba266405281fd11c6448c67b87df075e1f044868ead17321a940c787c882bb48643068e8100a64f02052c6c7014904ae306821d1fd9029605291fc8197026c139800f019604ac0ff894f133e262c736903713320c1c0ae898704fe06543b48fa101a6440c4c0820911ca30fc89193290b724934613897b08b6139480c420983fa35820aec57709fa3ab43df87c10f8e1f7c714859f241e116c265897b08263a34975412b800638e2065c12b02ba00840ff898b11ca26842bd80cb22064892065cfa11342262c01088e5130e1b1c0fe824705c2266431f92190c1a032c71841ff86fe026a0eec04b132905760018e39013504ae007809b04e6392204dc00f0006026c09589931226253c4cf822f02ba40dc1308999133616e437086e5235618fc1d7897326523fa435383d4833b184c117823d19a20a2c106415d8c2608bc01088e5033a142c0ee89811cba25ec11e8da91ede00c47f6815d205d0776309823d19a23e14605815d0b7e0ad42a7419d9342261c2bf819d220609c44c0419d845e253c668828b087625ec20384d1241e31745b1412b8136003c361812b033a251c4889037128630fc37091ab128a18fc1aa891c833b07740ce850b206e3c64622419d83ba07fc7368195043e184c117826104ae0e94104819d27263094972857301a6412c03582d8833b184c117823d1b52067212bc1dd1cda07fc10f822f032a40dc1d683410786095c1b888e701a605448e5806b182230ec272885084c33d0c13783c31385087e81b86c3000628c452b8a1f0d9630fc1b08a5883ff3e843a08613047a0a2c0ff8cd1045e0836861843b006212bc18141dd801e000c52d820d03ba40c2106c00f0d8625b41068a29146e087c53282e7017227cc1d29104843f28dc2ac8a290006296c2e0866914c22bd421b821f074a098468484e91bfd098627b92590451087e88282db183d08367d08505001e000c52d828b1a1207fc7788d9f095e48ca0ffc5050b8219a47388d1711322bd41a2834117f608344d2412b8d86026c00780030256251c49f802111b607fc49485170a163974492821f068246447f69370843f2444361891d042e251414b88211ae229b43fd86af030231dc31542178b82087a0ffc003127e003c4a3809b03fe000c49f8021129224bc2bf818f124a107490c8c89128604ec033803906d6448a0c7c4d112c504ae04d812b0652085c19e82610033063c309822f0a1600641a082210b8606fc2b981a51ccd006600c823d0c2608bc2858b1d0062178c1f98c44831f184c11785c11c0234e411e939718162c4c1a0818e867b) (q (ReplayFast.packedGroup 6 0xe8c21440ed8b8209041124047801208dc02340d788363452023c04701ae000c5188a1f09ee026692f8a06808f000c04c8557008e230c52e40478132035c2ab8003146203b400186d322e2011c8bd89b1147d03b65188a5b0c2a295c21b86451c0a3d0470f409980120eac04c408f94b6023c52540998006035c8b88a5b14960f9c04c40d781da035c001825681af002416b80d681db0eac00440d780120eac00191711496296c26b8099a1f6240a049ce9d0d79023e8ca8a071462295c26a857f229901a67368c828033155c7318bb9061d003e2ab849a8013003c004801904fe2bdc034800f011e1f2400480190a8a4bac6f8933d0416007c72486e10b5618fc26592510d161eda047c00f0012088400cc069001e02640048069001e4cf400c854501ad0066034800f011e00240108019003e392407691031dd500660078069267a023c00480ed25d6008400c85bf22064c1404980f51d7a288c5fd8c351676099486988df06dd03d627b858923f62aec72840ed826e10747ad40199c92007c30d80191b1e440c9758eeb0c36007c19280ed080e47ec75e827508e64c8a06ed251081a092206dd1230f923f0c22f837f1315002606e8069001e0264004808f019601a48de92fd064a007c72480db0f92021426992d921a229d496d40db80d2003c04792fd1c92007c192933d001216fc07a8ebf0dae043426584db09c61a34408875d190a0b0415d92eb01020a4c2ab853f094a0b7c06d410d906e0a0207ac407083a48f497540ed8dae0a02004c00f00d2002404cc5550e290026034800f011e4cf48de92fd0012026407684cb09c21f2428d92eb081a49449248b6281db4cf44bb877501af1f240be92ea813302642658e49003e0c9430d83ca81334cf49828b390b5e186c2ab910325d644ac09a400980d2003c04791bd25fa026400484cb09c21f2406b91031f3e4baa06bc20f040e137c06985a5075a0d040a080d7106203b46bd837525ea058c90340ed8e920e4490340d78b820aa2004c08f001e01a404c820f040e46f497e800901da1f2404280f526fe4e0c7bb837502d605a422580d681eb46f404281f7267a4c1434e8f4103f6043489192eb01ea103408b84f72071045e0918307130e266421b8b8a821b1a7c34e855705c6178408640f5967224bc48989430f523c3c3f94009841e081c004937f27063ddc08b4009841e1484103869d2242002407a8117822e0dd204cc325003e392430d809909960f2a04cd2fd003e0c9410791bd0c36026407687c9010a2e4a04cd1bd1b1e026488192eb094e101c41687b91d124de44c340db8bca120a063c92f1292249449a85df128902660258098811f01a40018e4280d3023c0078df101b6031c117808f001e00842aa82a31cea01a2063c00f01b6023c0af855502b20a8c73a80c700d2082c9eb817907c608ea034c7d902b2155460883d700d200c42a583f3051a178a063c15f0fb21554063941527ae082c60840c780d200c41468da8816b154405a408f81b6003c047815d0196031a0aec27f032a39b406988e709ce472a063c0db011e031c007910300423c8c0ae8203130e05f44bd4203a20605740108613184a080c4af89fd11ee10340428123105a473484d87b908b606042b988068407440c0ae86132206433c895415d8042184c2c38c2506ca2574509889511ea28ac4fd813f0da21cfc0ae8b6d07be1d4a0aec8f503ee06f45d981810b1215bc50b408f81b6158c0639103011e253c4cf825f011e031c4c081359342267c2048998811f031c007808f026a28dc51484f701ba088429c4135811e031c007910302ba088410181351466282c0bec4f724bd051e2658fe4826b04d44af817d13f904d612f8134824310dc3658bcd0a4e206c09281210b7a16ec3e086ef210214ec391858b028d088610582608407097c4ae415d81ba023a09acf8b12b103768d583ac811f031c00780db2206023c06e820b146e28a427b8a61086e433c10185390032057433b864d19da0f7c1ed8d971b8636f409a4203946e28a427b8fc9230d037651b8a2909ee35c4485408fa206023c4b48a33144a22fc45d80dd14c5023e047838b1475023e0478202843f4f7c22483fd0ad9080e21b838b14563e4c50841c589a6046a047c1c52206087c1058019061a433c21b808f044205741d28202844328ac52491fb0da232dc2038761099626bc253408f861a19142eb83db19da023c660421f8442087c3268ff084434d64258890f1ae228aa0e2c38b12dd05762e0847300e618048738d1080334f7ca018018818f036c00780c70c2608f41178f1a818f003c06d81c5001e05744a7899f061a261c06d89990aae126c4bd854509a6239471780851022204c3ae878b0fd20af424880c70526116c7e7899a82bb003c06d815d038b098c3078e8104b6088a0c6c75f1c49057600786cf001e036c2ab849b0a8a1b0c0ae8a6912de05f4508415d8d8606340ae838b146d06364b48a61141605f618692da82bb1b0c0c6815d0d86207c3fb838b12da283c042843716721ea45328af51761036e007822122e2000c2628a3f02be1f6450f84f90aaa05640be887b14ae091c7a683ff140e416c52e882d1aea1ee452c851f1cd2047c06d83d700d20712123c00310f6295c52d84b11be22972110c003001e088412380071326000c5188a1f04ba) (ReplayFast.packedGroup 6 0x6c10c836f03264cc4632806d02fd017e09e82510d6e001422087a30c2e000c291816d00be2bac49f405f9a8a3dec0a5804b22f1011e0478a5c8063240c4f48a3f08aa23a40c48c92801b292c52b8a5d14620efc52d400980120eac018805f001a15540ac8047011606aa023c00d00be00240018031008e390c03280a50c1a011c018800d0012000c721805f00ca02943e4930501323922052c1590aaa16fc0f780d50bc5026626980470006390c2df809922064bac4168ff50f4e10343d686431022114c89140998fb20d0c2a6406582b2155405a82410462369c0f3810a801b011c018933d00be019497584f7001a09fc58f864f01a6083c0528bff0b550036023933d00be019497584f7260a02640528003008e390c2df80090bc6101c12082310d8e36a4006806b1676054475e83710b1242a41d7846c814b497c3e44099808e4cf40018e430bc2000c0238e4300be16fc004806525d613dc982925f0f9209048818231021a116c04c83151d79026627b8fe080cb000c01880471c86002412082310031017e018804700be15540ac8fa11cea30446d3405f80be011c018806525d64d8c99e86cb086e002404c827f032a30fc736831701a6448c107886b0b7225dc31f87c90bd21fc4928409980be00c4023933d00ca4bac9b1843700120e8c04c89770f9210348ae811a813300c41078207008e4c149b186cb086e02643e4840d24a2046c3db84cb0fee11842d387a902d6448c9e983751f5626aa04cc031129a00c41038009008e1384230820f260a4d8c365816b27a60dd47d589ab22461ea43fc87c326023af45ba82f108723d2202fc04700ca4bac9b1933d086e000c72180091c92186c02f8231080e03fc0e287c880cb000c01880471c8600242ab80651d7202941d185a900ca155c9b181d90131029602f82310846006204cc20705c64c1499e8437014a3af404c83d316420bf47eb91370c96448a052c5571ad10266982933d1d7a16241c383171b260f646df40658c3609041188f1a80c719ac432405f846202642f1936d0482017a018c00907560024009804700c602ac99e919f00624bac0329037243218342df9305080e15fc36384571dd23a5a032c063001208c4055804700c64cf40189363014a1b2c21b92eb0ab2467c00480d700ca1f242688f9080cb39b4135820500c9035e27b840701fe3a2406a87b1028a085a052d2eb233e0bb4982403180c602ac0048031243216fc118824101ad00c603180090462011c055800900620e8c7368063267a467c1358893040a069c05287c909a230fc8618ebd01b6463a052c41d00c900c603180090462011c031919f267a4c142bf93630d9610dc004803119fa1f24268920f1cfa1f7c3ed83af0f8238dc29e91fd028a448c6f3837480cb18cc6cd40318012018c0328047014a33445a48241006205441d180e5822e0392052c0090746018c023919f26c64c1400480e70bc2177412087c909a2019408b80f301ea448c052857f267903d6018919f15ea26942028ebd08b6463c99e40f3805a04bc0a8843b02ee00ec17940e7a60a10741208f4f025e2d241649123014a3ff40f240a5814a4cf2055c00900c608c405540d58e1a05ea055c0090026018c06a85bf008e002407a80fb233e04dc07387c909d202ac079922925d503ce0f3801d09d21f248cf8e4909ae07e41fa817b0e9e38340aa912308be072c75e40e78b7e090408785e301e6081444981430dae0b6463282110ed6453c250874501cd03ce13385f90076039c0a081431b4e03cc16c410f883200c40a8810f02f505060a88de281f7156407ac04700c60024032919f01aa16fc12080f50bc604dc68a8fed234e050410289e1267a03ec2bb90c31d7903ee07d8e48828317dc1b386e881f7135c7d180fb1d0504de023919f260a392426b933d0afe258c7d180fb8d864b4207ac5bf01ad03ce10880fa8133178c2e1809881ab00240098009008e018c07a919f0c3615641b280d51c92135c09b90cb076251c475d80f3090d04de8448fbb01fe13a206ac0bd01a213c406a9471211104d621b9420822f31940b5826b1bc9043616984a480d32fec03440ff88320034210806881eb019430d824119a200c45fd8151053103960bb8d4100764cc41ba40ab80c60b6c0048047048200c40a88da681330904455406b846209040184069806205449b7889280cb09045dc40638006390c023c0090026002411b80470012019418e809904fe39b40ca8eb900d240dc588844b01fe1dac273806b084a018a04cc0470006264c0048065146229740558a5901ca287c27b809909ee1b1c00183ab0cfe240c52b81230f521fc428e40e5800608ac07a40ab8006011c51886c71326002403288af063a1a0c139822b0b1a295c21b80f5143e09bc27b8a3f0596087c503905b084a494474b8d810f620e8c2c8858f07b20f7c78a80ab13d23f1409180e51d3d03d62ab8545074633fc481911713d226c46188a3e80cb002411b8003149645c40048065140e20b43f08bdd0756240a032c003008e28c40048a4b01ea297481b8a570d96264c8b8831d075630fc4818a59086e16e40328a1f214e048c2658d430d3a1edc31f91d880cb000c81b8a57187e29642dc8235074627a419987a500ca28fa07ac003001228c40018a4b0afe1b1c369800314960eac48181fd19ee))))) (q (q (q (ReplayFast.packedGroup 6 0x3600488b702b2030c060800d004a098c81b8fb128c500960068fa12206002400188b528aa22dc11b861310e6231c46088670b72207c400802528c2028443f402591522304a2a88c7018a030c340802111a22d94429864b03fa341a006c0091f42440c46680251151001e0048003116a22dc00382370196002400188b5116e001c11b861328aa0034a3080c50052113403e88c11122011c78b400d801222dc0628003116a184ca2a80c30d020314014844d00fe01f446388c117de2242003c009116e000c45a8029095600240038359001a2f4c881806f109221cc4608891111a4d64090889a801b002400188b50aae4d1400480c50f41001e0048007116e002400188b5046e032c0048003116a515411b8613001a00dca30807d0ab235cc023d057118d00de004800d000622d4a2a8613018a030c340945500fe01e403e807b0ab2008457f8cb317922d9442781b51a0100360048003116a515411b9345001a518437283af10fe21cc463886700631b0c9a1400d8012031405b84eb000622d4309945501861a0434b4007801222dc0048029000e098c023800c800f002400394550061001e00480370006227c4568007004900de0048029000600dc13188b5008f16fc3078d12806f002406280c3001a51549a28037008d00c601888c0808f00247fb88810063231c44888cd016222a2006c009000622d2004c00d00120cec01892a3187a071c132840b0742002c0234031801a0184004400d801a00c42df80090676015c90c805304662cec0058fed1876238459880930742011e01d836c80630024006804b025a04e46268047006200bc7c640318012012c09e833b097200c2025c0470012001402b800b06760e841d3804b06e60dbc0aa933108c24e146fa404b80120cec0068057074e011c1d090250fa600146a2800312ce0a1400583a904ce52bc02c803b00960db45a1815509fe366c34d80d5120624fc52e8a1f060e02aa023c057001a0024005833b0122047c09c812d027a011c62684b9006200bc132837306de059c0b1884b10dd00c6004800d00ae04b409c83bd189a04f400583a9023e011c19d840b167619c445284ef281e0cec00183a1074e1f4c018409180ae00340048003000a0ea4005833b07420e9c07587d3050a351406b837306de055427f846107a61d64347872d01a2212c76485f1189a30ec025852f01b6319404887570ade00c206dc11d0366240a06bc003001200140068057074e0cec6a28285074203ac3e9800b0752099ca5785f30076016402586bd06da2d0c0aa84ff1b361a6c06a8b750a2903563d1803080af00241ab80090016002419d8057048608cc1d0800d0b7e03545988ae307f50356006805700120cec2df86bd06560e84121823317720e9c1d4803b06da2d0c0498c3b15c6178c06a91f701ae0014192801f0de22bea06bc00522a60c940b5801f114209f4002801f011e040448540d584860e841d485bf074e17840c180d509de00e206ac33b0d7a0cac12183a107520e9c5e2917913f2024a02bc009074e000c004800500ae24fc192833b0c3a035c06a837281af04e40028f7a80af0024005800906760e84006805706e60dbc0aa83d301a20bf4002861d16d6182202bc009000a0e9c1d0800d295e00ec3a8804b06da00141d383a10006259c192861d00ad003600483a9001903560b28aea818f250c4a285b9018d02665158a13142e162483f400d801a0d5c00440699252252448e8943268e2512032ce910135017e47a88951f5204fc5c0400d80120034005805f00ca01a41198243000a0e9c1d091f70032022c04c80a5814a035451d817d14210356360882d0f720c1c05588f724a223c2055c6c1103e1d7c16086d10f121d4c4fe89db01720ecc0dc83e0814b257c0be8958813328ac47a89fb266e257409f83070ea629dc9c28a74811f228447a408b924a24a40be892e80d3090c11983a1074e001407f940f1e122bcc0ee8295057e4194109406580be00340048233048600641d383a10016001430d806919b60192034c00d0012001430d8233048636a403440658c36105a02fc05f001a002419d80051b4e05445e28243163a05541d382ff001608cc1d08c3b20a6178c252861b00ca0dbc0c993311e0a1182032cec31d82249c6328cc480bf0024006800b0ab2090c11983a1000a2ee49d9852b01ca05445e2400d80120e9c0064047800629745188a1f08d6292a006c003001200144b3805f001a002c1d08047127e0a145e3890314ae297451889e9060e1d4c1588a0709c218940a68a3f0c7e3c8202fc00d0012002c00283a1027a0e9c023921d25623d6a023c00312ce011c4818a5d146210a452583071e5607f483b4047925624dc46b8941123624ec2bf81fd0766124a006c009074e0024002861700060c94023800d027224fc7bd8aeb02ca1102006c0051a8a000c30b800b0742003402f8065224e11246d38fbb02d23f3407b85ae80cb351400183250c2e449c49f8aeb02da1b5c7e68375017a269a02fc00300160e840028967064a185c7d58f7b1d86012c02bc4291aa500365e3800b0019011e004833b027a00146a2828507420c9430b800b000611240238c9d240e3d6c35b8c3b00b2014c10d836f03264cc417e806d0c6e2bac02b40478012002c0018047001204f41d08005064a002c19d805f19fe) (q (ReplayFast.packedGroup 6 0x27341d38955074244b41e789ad060e00dc4ea82971c8a2a5c9cc8a8a806f000c48b83a712aa0c1c1d0800b079e44b42e08233006e1b0454b89bd064a27d4811814900cd00de0018917074e2554183800b13b20e844d683a911da44b44aa887904860d5c1a98753136627d44588037137a27140c5818913924a644e081530a1e01545a74093800625c404980030d7e002c48b83a911da3cf44de813d074244b41838fa71cee07f42038f5b1391051601b89c482870cc42068088828335d44cd413980061e3a09bc6bf1ca100be21b88f6803b00bc00e824c819f16e432580ce82672b5c096c6e105fa1b92067c2970672033a095c00321a904862ad8482823b0864134411b8d7e208208cc003225902861d980a0822f44144cf410b8006231408580051285044e0d28478821f13f43fa410d8d920eec656410b800604ca080c003159903fe36686c513b1039e073887881f717dc17d8ec081eb000c8e140f391da048c4de40ed80063f4a075c003130e0de44e0407580ea2fda073c35d0ecd0396267894e81b71b040fa40d580060f3a067c3bb07a902fe17c884a817b1a44161886480cf01fc05e915700ce120423d80bf019e02ca033c0bd0d3e455c03f80d50ad6019c90c85bf00a630d476280db0cae181206dc47d098e337a033c0bd00ce1a5c8248ca680cf03542b5915700fe4824033834723622c7435e406781aa019c05e807f0d2e3d5c26386811cca3d5c77b920901b611e4a0881a10226034c07c817681b70b341198ed281af000c8cc40d5a6d6430c65340d1868e0e7a062c0bd00fe1a7c34b8f57098e41242f1905f00a60314057c0af0b55031616685ab0ade3a641178b2881870eb410e839e81830cac62140bd816a34e425f905f0b82519c28290c30d7a39c408c8b12816b46b48dd898480cf3d0c03340ab8e5a399434e406780ce0fd420185e3012f184c048c00300fb002c8cc406788fa131c373406184020d6c34b405980b2001410d82eb07420ab49bb865d0d39016605e83a11a21013e10d824d000a431201bc04f139200dc4eb805905362764239940d13a2194c4de8061139a024405a4061806e275c239940d13a216cc208848a80b300dc4eb83a500b20eac17a4059875225c41d289ad066611cc01b89d7281a274401089cd13b21b1444e84f51731013e239803713ae50344e88c950596503c03e89c1035e0ea42038545074a25c44de89ad05ea13dc01089cd1dbe16cc78587e4806f00dc027868300b2018201bc04f006e101c4e686bf08e61d3c8a389d0806f1a0c027805911da019c239803680cf013c4e684730d0601644768e8b099632542a289c1137a10442ec87ed0fce1e744088e210d0e1d944e8404f8d0611cc060804f00ce025c1d280aa809f0304027806191da0e94030404f883a26f4360804f0801030606088ed01860e9423980970339030e00589710d86119c31f8879083203b47f88954818332544e084730e9e2744005897108ce19bc0d8804f1732019c282851306c626f46088559221901664eb8473139a01644ec800b0e9e32545cc897113a2270428289bd02461dfc6a1840705a21eda02cc04f1392016405acb990a0a142c4de89c10afe26d422b8845080e1f8458b8e8a809f02d4239940d009e275a05ac1b1088601f441e8239032d01f623984e10596503c251804d10d1013e027807d139a1afc1bb89d907460b9436889ad0ef602d44b88c2f1f8a06040c482930dfa271205ac3a7009f255418685c7009e273435f8e45052620d431b404f80fa255405a804f138a0e8400589d90d0600141928955061a171c43c906505ca0f3c5e28a9722f60cfc89789c0816b25c48cc8f010c1e26f469c8123080e4caa03ec23700f902c6358819081431b0c3218c290f4e208441f8f150dbe157c617406193b20ea44b88061135a27644d983a912e21b0c05089bd10423c54617818119de05f44e040a192e21b0c86181810255013e00580a113b2013c1d089ac8143001434182b7064a0ea447689170612002c1d083cf05ca02844d991f7010a2e1a050c2b70d0611cc055404f93aa0a5c32180a11366030402789bd0d820fc4627404f818627540608643052e23244e680b1014226cc1c182b70a8a02d40a79377009e00e422d8745189e2a3c351844f18d9030632182971192273405089b3080e107406089bc8187275406089bd052e190c3418383056e1b4c46489cd014226cc9bb841d151a35746ad842b0cee183c48b40c18c8619ca058c2970c86272426b86870c86204440787730ffa38dca098d991dce1ac42bd89c1071a46cc4e240ab9f9e180468840a18c860a5c050829708b6117c4e2831f137a1b047f486d10d621dec5c4838c81432eec3fe88111e59024e1d38954812318fc325846713a901f61d3919880c326b402c807d107e018497389d5192a4b0a03ec3330ee61ff461792ed03020a4c37e89d50c5201be1d5895480c30e944d692e925ce411c96140598c7e190c32289d50dba274202bc333052e3cd43f287ef1e2a1d847a98388809702f405d83cc808f17d47a0404388e6019c01bc3a5012e08a2012c91512310026a6185aa800f414c8d640038012001c00283a10016078c00188b528aa0e9c9cd807d10c6234443f8867008e0ecc021400d80fe01f4431827b118d001e003800d001222dc43d80c51545) (ReplayFast.packedGroup 6 0x3ca48f4407d80ee00a4306810b0c2600640198925141a01f41a680370113192c5c88ef922c901f60228019005227ec36089ff09f2183408580770066283432585b90c262494362897b000626cc12983310ea901de014861300ee01e64a48003021101de04b802880e31b14325810280db01b425a84bd1bf901b66fc84b71c11017e0388077175a0b4c6574045801a146a020c00304d900ee48488f908be23c2017d293253e117c8844029805e00640208557184a00a435e835301ad00a602085550032155c612802f007600342f18e87000a4e1c2138029182205dc02f8237080e1af41978019001a00cc2d584cb008a026404480f480bf1b9408a86bc805300a41d28021170a4d82017c03b006617142df80af005e2dbc1d5802107521b8433382450b3a000c45c402f80760034036805f005d01b602080190d72155c05781f90b7e155454c8033050616c4020811f0aae00642aa803b0066042c9ac806d069a12b426580f5069a14743db87b10f563c1c0019293253e3ef44ea406d821601042ab8555003200cc1ab899b131625ec4c0898708be103421b8ddc805f01042ab8019015e1ae40fc85bf0aaa2a64019828300760034085834b1142023c48488f911e200bc22f840d1bb9017e8a98176808b311c02f4041801a16a201dc079003200340198e65007601149a886990d3e18fc26584e700da001411b80410b524e742aa8557000601f404c80a313fa27ec0e689b281474d6400180a5014627140a18a16814b000c513814313a9028e22f8f751c761c943e585b10f56178c203927e8133266c4c5897b129e26044c3845f01b901f634f84cb003200cc03e890911f223d44788fc111ed01f600183a518aa008203cc00d0e5a16aa034d1e10d2d017e478890911ee038c47c40479336192c4d0402d81e625c200cc977001b00642f0800d1cb63c22006c0190c261cac3068033005a137c27386950d1e000c8cc807d21aa081c11f83a1001a4ddc1e78e16805b006430980910032184c06b802d0032183434e803310b60e84230861301f61cac2f08353008e2c0c064802580060092023c0471e6e42ea016c0190c2618340198ae701f21a4412782cd1ea2028c9bf85a70dce008462d85550896022c06b83a1014a017a00cc02d0032169434f80f90d2e3d5c01980030416081c0ba85570aaa3cec0698af10992198426381af0216128c61282cd0ada4dfc04c80050d8203ac89580ba805b00642d2869f006601e403f900117a60b341058068803300cc4a685a7016a034400c802d1056082c72d803300d208dc1d388b680d3219c42988c7110a1c1444d402d8b4e006426f93ff0d320b345f69383000a03b200cc003040e082c019894d0b4e034426f80c50dce1a645738e65059a031c9cd80c30466090c1ab83a1003201a40168e872432125a034c243046600641a68bc502c2085402c80688187030c3b181a8818f00147e988e6818b082c019894d0b4e034410380c527fe031c00280e71fa6308a073c03327fe253406285a701a2082c10380c7047a08bc002869327a20a440b480e70066042c103894d15e2006488180bb01820de44ea89c51aea26ca063cb550d2618fc7e6811d15d6245c4a288631f86308c578855d018e454c0b180131faa030c1d0806881a320c406841038b7207fc2f440ef8d8a1b2c51d40d1816a223a060c0b3134102f600189d8817725ec4d08141131502ce00192a48127000c4ea406780064a7a019d4550066138406080930176030407c80330b8213849de94551d32001490a8613047a50940e784190166019c1d681ed03d202f2060c977006502f631880d0817700cc2e08e15058a2402019c033015f08f412180d6815323d447b88f1005e3e4202cc37d006d013e30983a701ad00ce027945500661a3c0fd85aa8067013c30980330b823fbc4328ba500b211ec0e882c711e63afa02cc5c110ca013c30994551b0a0b1c02c409383f61a7202cc0c11eb1013e2e080c50c76330c10d83950d7a41346124033809e00cc02ac61301ad013e1d080330d223bdc4324033818a1704a2a863b174a196c3488693058600cc4738059264500ce2e0863b05864e4405d8323281a2e942e086910c763bdc00280330b82178c029840704361964a2a800300323a1c8e192a7118a03ac0f58b39086e395494940338b825154019804f00aa024c5d280a90cb61a4434993230496239a049c5c100aa4e440279455012633bc0d18c7b074602bc47383268127015402780330b82024c26f88870cb650949bf409388f6471c05e915680ab013c01985c11fde015404980ef22c211ea077c5c128aa33bc0d1839713550156a2a8ba5012609547cc80550d1e30942aa81570a9101560198054812700cc2738055a396035a027cc3f00421cdc019c3a1047e4c9c00280c50aaa00cc396872b0b5d00ce61f8005074200cc11f85c128aa1c6c23a9327079e03142f08555009e0094081404f800a0e8411f85c10066052c99380c5046605242aa8ae880674e3c803401d87420e9406b83a107460154239809310ea013c00e920900661e4a02ac3a3074203bc00e81bf0f76274c1c986e50066019c30880548067449c01984a481df2f4c159409388e6215437e828f0c72044c0d1865d04aa361c45e4067960e1a7a02ac4a30a4203bc98f4037800625c448b800b0126))) (q (ReplayFast.packedGroup 6 0x51a4017863f001601e404980010006032448b8939015a0ed48b28847108a1e243f083e106021a7c26585a280c3018436080030216002c03c80c9128a3d8c48b40618006435c17b80030016042c07f8cd1074201841e7912d0e962a947f3809a80d30eac00a402f80d21a6200acc3f001602f400a8195272610cc61f8001000602f40058195272600bc05b889b10f2231c4548873110a13ac1bd845f09a2218c3098e0e805f0054281800b1ce200bc3b18ebf186610b2017d0370006184c12c8cd1005e0c8434f80f7117100be0ca86e501a607cc4f586e0802b000401780970d3e02f47aa80f7016e1a64333865f032a39ec66880911cce005452388b8805f083405e8c3f19a2065423e831f005d00566688b490b8a00542f1402f817a00040ca86f70d2e197c61f810b0016000c01740bd883a02f424f84a509ca03942979233071d039635b91851abd02f6005841d187e06fc1d692330a0a06549ca402f807e03ac01780bd00bd014e738805312b614b202cc0591dc1038e02c871081c3016438b406b8c2601aa06ec6430c8a266c068d4390215033626b897881930df41bf8273006d031e19982ce80e7171c03940c58d821b42061c97b11ca02144a740bd8aee38ac27e86cb086e151a05dc6bf0da1016605d837910e2001402c88608177000c43b40b5800a04e2058c00b007d01b60368992815f08dc06b40ad91b607f449c40aba58614cc51d40a9841e138c3ba40a58efa16aa029c0530c5d028e26b8962813f15ec929409987764912049c00b0041023e00188ec80b30dfc02c400fa68a003a044c503053d01f60018b7280ef000c55a4071800646fa036c003221501ae9a28d8e80bf000c9494055876602c2025c45b1cdd011637c87ab0fd640b420786f480833894056925a807f000c95040338d8620b2004c139069a001402c8946800f217c2ab80070016440c00486e10c7e1b94327903717a6339c14385ab09963fd43c74007807e002437086750dca193c5e992d5065a04cc1d280070d7615bc9ab8c5901a60da407b8176800f00fc0048bd3074a0cb40198007093a126462a4007806600241968377000d00ce1d292d5006615c201fc0030dca00fc2b881f1008100fe42f81710b56155c001800b007e13d408f8bcd01e900fe00580090dc219d41bb86e510be2f4c2b781f109522ffc5af80548067000c62c40098dc200fc2d5805f00d6033400493f70cf6202c019400980d647bc0259017007e16ac02f8c3f12ee01140cd800880d72f4c01f85ab1be2012c02f86e5025a034c07b8003079a46c483e405f89861b82025c00b009600fc2d494110aae304202ad1ad0aae079a025c6e5009607c40cf80030951012e37283a500aa000c02540558ae21b8401f812d0b56130c022846908e635ba022cc3f020900fe00186e10dca00fc5e9866519cd00fe372803f008a2f4c37082fd1056169c00581750c2a22e406b404581f20bbc37283a315f900fe01f857103d21b94020c393095100fe3708001098e04b433d820f040e1372019c44312ee19ea014c7270047000c4d640198046267a006c4d1092a409c397400989be0a84004944d09be0a8400481f10dce1a4c3478001084a169482d8db91b120f7467040098bfa0fb2000c033001a0064014807700fa00042d58d8d1efe0e6426f868f01564e5c15086e71b660e4c0f8904b02ed000603e860d0c2600240008040801300347f1807d0c1a184c01f8009112a1b0406b803300fa183408583a1086e1162004c07d003201dc01980290c1a042c004821f0c2601141d383a1013e022c02a806b00be289c0be8a3480d725bc98e808517020c1c9cc8b8a80bf16e4077864b00e217a47d48c850fe5015650689fb14224d1c4ed404580aa01f201fc02900fa18340858613007e10dc7e58c9d06fe261a01fc07d0c2600fc02283a726090116019807d007e00645088613129200a403b860d0216002410f809f12de02145bd8253017900fe0198019005201dc03e860d0216002410f8613007e28344a28045013e25ac0428b7b04a6024a022c0770052006401983a30aae0c6201fc07d0c1a042c07785b90c9617a43f987fd0052000472c400981de23c4484890f11ee1ea43f987b30ffa49448f48ccf11e9000604780290a0a01dc00c800900020b4c8fb400986ae0442000c019005201dc03e86130bc2144402286bb001a142c00485050a261834085857100f60604035832b0b56132c34786950e5a02a404c8001007e03940528ba31756179c5bc403f81123004561827717e50006051805f00da00fc0008c0317ea2b1413b8462807f039401f80a517162dec55c8b6d03b60382052c13f010a513a04cc09901462ecc67481b91841028e44a840d134502666938df30bce3782047c07d0c1a184c095407d811e00a400c807d0ad9023e8ab804481131e3446d407780ee008203ec505184901de014803300322c941d2800d0b562f4c26f8b851ec9011600c800d006646b42d5403b9cce035a014c0450052183400c8033021601dc369802100fa242447888f511f200ec20691e924c61ffa03ec02900ee011400c860d021600cc309807d000602245219247144d02260448a17125203a44de4089881a026404780891389023e32585b908be023a04cc64b0b721c7449a808fa3d24a0c0478803036e4722047c45f2792) (q (ReplayFast.packedGroup 6 0x1d7c03a8095022226040a7805f028a13d435d81bf179a04e40db91b515a20ebc149839e812b05544a7803f02ae1e9c41f800d134215ec878811280eb0554472803f03fa1b4439f881f0f5606044bd80c3038204a401f8111022e02540a5845b00e9045e01f8987252e469408b4129807e0554061897b0f4e207c3d587dd0251045e4d0800d022d04a647280750abe238a03ac4d1092101ce472803f03fa05544a7886d07061e9c40d86d10f0a20fc3f1873f0ef604a44d083b30dda3e9c0018987061625c43648dd906723a948b28f270526176c15c85830b0a18fc03a8181030e01cc02a81c110ca25ec726806d0a3215ec04a814b08b60fa48e64129870600fc0fe800d009e04e44bd91b5061a04a41c28eec82b7193c3a780358b2a00d20aac04502aa003409c815991ca1e9c01f81fd0fba24ca0aac045074625cc47280fb03121b443bd8e5f0225017e2b7805e829f15c402f414b8aea017a0a2c47300bd0406237805e8147067c02f40958a16017a02ed45500b901461fb8050811303241c0404d8d820722023caed103901161d189a1015e45c44b98045007e01341d98f130afe0222022c08912e602bc8b889a1008e208478a87a7107e01541d9917b00be011409c82cb12f602bc8b8881f0fd640b40364047808a04e404a863f008e042c0e180d6812b0134057917113420e8c4b983b31fcd01360a789a0808b2684341804501c602bc8b880a2808b26840579171103e040403681450b8e01144bd814b074611cc5a28ff512e6132ca1e8e8b094602544b8804d0a0105164d080af22e21e9c41f814482032684057917100be04048bd808881471e9c1d180a2829f1b24089414b8d06268431f864501c61b7408541458216040488040a3907e0512044c013130d010e01f804300e715ec2bf805f192a261a021c139007e01cc20e804300be052c4a789c702163e8c7808309122501ce09c803f22e201cc00980a3130d01ce09c803f09ae13cc08585c70112017c23980730a0a07841ce8bfc8113135c279810b22e219547fa898701260224281822710e619546d08986809f05540a7815710e645c488185c100ba013a0abc1391eda00fa0aac14f286e0a4c09c803f246220443ae8e24829f04e415b85db12e6053c6ec8112829f06343bb40cb828225cc4d08c8102250196000800d13ee0d3436180cb269241a459c806480430034010414b82260eac47283a30c0625ca0a2c9730132044e001897082030ecc2d040f78d86030c53d40c7869a03d205ec1812445025e2ab8cfe8123001403b402f91ca00761bc808e802b032448e400d800600341d280c6801b032400180c7002a00740178097001a024400589130c26040204bc00b12f5003600580bd005e00fc00180c7002a007404b815501860032017c003012240dc07b8613005d03de05e8003018e005400e809702aa002c03691b70e5e1fb43d6803f06f2044c380808e812f40dc08540158122025c00a840700da30fca198140802b1b840058003018e19640df863f0cb202443478015012e01b200ac01500be002c0a240158282017c0aa800b002a127c0368067081e10ba048c0910006031a048c09101ee46ac005869f1fa60c8437086e5078e2bc207bc00301ee0f1481b867881ef47bc07b814f01fa052a0a7c14f02ad03de0a780f702af2bc4370414fa8c2002c7e9414b85220242063c0c702950426089894e818f05540058157018e45c40848333029e11c44aa414f86f2042600580c722e2055c0aa814f12e1031e0ab8155206e042c2dc861f0016005488180c712e2253c2ed8108818f005408990370216002c88180c682af002c6ef4155a06e024411b815100d9054e199833113590546822810a829f2e0c4a741498192244a05ec0bd0292053c005897b110a0de475c89b2829f05244fd800100da30fc0a0800b12f6053c4dd88f0829f0524005897b029b000400341498292052e61f8140829300040b7806c817b1b84333819509c2029405e41458ba6440c40d87b500da4a2c07a4143819224a20a0c00313aa03241bc8945000a266a006c40f0019038e4d080e3027104fe96a805e8267141402f406980d20082096cc8900bd02562518095093d04ae22487452819047622d81158ada017a088d0c300bd02d605a894682130ce413c400784160e942a280070b520d342aa8109022203aa089c0032435044603680f509ee48144bb806682130d3403681090271001e1a6854501ea01b4003928900bd0426001912d069a03042ab855501ea03ac055817d0822019c18291fb06f2026a080c993000a0402082c6c31041040e677805e80db0404002806c81ff001403c40518a4a014207dc00700bd03e6855862e81c7190c4cd40d18f3e038a049c63f0c8a034202fc05f000a032449a402b8aae33fc2e7802b0036513405487950626024c06940ed882a122a074c9f713e6190c4f840cd819a00fa073c199083a186c11e822f1992399a072c3a7015d031e2dc80c6819f2ffc8488b04817b13848008007187e16ac3b5873102b502de0058138813705144ea4093854e2b72027c61b1abd00be06b8001021600140058949122e0ed40178021009e02b44888093126a0e841e7891d019e25142e0843f1e3a118c8fb8b9b1b8a2da2049c00511b6002c4a489390c0601861d0891c805f0e9c00280610b82) (ReplayFast.packedGroup 6 0x184881815500ef048c00e4061800a0d3400680c9006e24a44a486c9076a1b041d3891100c22494062877b1fce18fc1d48077010e24740af808a810f1b0484a941702820a4c31c886508b6473c03640618752001406483a7122200344a489290d820d3401b83b500ee1b443bd8061067220cc9c584c1030202540a0404b82460452018c031016e05c426a804b00a6166c005800d09d2021c4398987015e04cc058845b0e8a03643ee8b5721c607f44728111027e48cc2038e6f154e14d41fa917114fe108c6d981311869036626a878b0f4e20245568aa7080e1144096817314dd02c60258031001602dc0b88053010e261c03980af89aa08245ec857709fa463c350814121c6116c3ef874f0f823aac0854087806202dc0b886c3169600c40b886c3016e0f7c94b404b801600c488180b7009625ec4c0815d248e103427a811d1cdd012e07b800b220600c42cd86d3016e0034684804b0282019c07a88211e2a206c3da881f0f56491c206929720264cac9bc8e6f092a3a244a981db01b2049422d845d0b3213d43e8814b0e120604a2080868097002c033800b220600c405b80f7070602c42e080f5015e10340258c14816300c42cd800d1a1213a40059103016e109482d8deb1cde1f3c30a4031801a002c09c803101fa02c40a0811700da05c407d845f24423d1208bc00b015d00c607e800b007e002c0848117028203ec07b8297001643840188801075e1c4c7238066822f03ec07b8383001605044a7897b0bb6117c874818911ca002c10585452206045a07ec0b101fa049c07b809d80da03ec001800b06ee042c067833302c2027407540cf801a002c0674127801603f48b8806d016203ec00180f70756055419983770026042c0d7894b01d503f600580fd01ae002c11b810881fb515405880fb0016000c07b8383056e03f40ad810b00ce03d46f8840d01d6134c09a40fd81ee0e0c0058545075903de07b800b024e03f4472412781ee007407ec3a502e903de001800b02de06c40068177129e04e4061830d02f2032c07b82dd21a22a6a07bc00d001629d407b80fd024e11dc2764179801606c4008417782de00343618379136625544eb830d0ea505d6005816c816f003405b41718016019a0b7c00b074605b64b9816b80064be20b4c6bf1fce1aac4ba415f874a057a0b3c981028700140a141658d62122a0b1c08511f9057e001805302be0de44de834d005a1b0c40d87b51d2a265a0b0c37910f237c20afc3a100a604f6881801080a7004c538813d0a06154c0294147807e135c09c413d8aa63034266841b025e04f400181471fa6399a0a3c13d01ad039e27a822d0265033e4a786bf04be04e2052c94f0706013c09c887301ce440c37086e50c7e0bf400880cf028e0292073c94f0706013c4398f99130e057c832837701ce0eb20afc1390282057c08586cb086e006421a85b923e1057e780814880eb268440f87eb10423c5471b848500ea00040368011074a25cc0af80550ba9057e8ed814082bb497c4c040cd9302440c40d87b5103e1eac4108f151c6e1a0c242815d028249744d080fb007e03340518103029e261c22d8d4303a63bc2051c1810146397c4b9415da206208478a83a512e637641498e3702ba2684049916482bb260488188211e2a03ec01f83a512e6397c0c0814f08b610347374159807e15dc0754015800a0052076c6a900da03b407a40b5816a270203fc07f0295010e02189a082af259426b896c813f15ec89a809f25e2116c3b2410f9366043c4fe411589ee147a089cba5028103860648949000a030206ec8ed07de26b2065c13909a625ea05dca511c5628da05ad2271475029e36188e5018607f45394089a45636c452a407592f60004207806c80e704cc08a401182aa253c008897b018601cc09c830d1042437471b8293000625c403a89a10dc218fc2698fe480eb04e48b2863f01b901ce03a815500e600040368011018625ec0fb840f22ba408203ac073000201b40aa894f002225ec472800d134202ec40f87ab0e7e4bec41f80c3037a0604001897121e2103c8f2845b0abe053a008c073002204e40068977000226840fb806d25f61e1441f800312e20ed48b283e10c7e0c04797401180e605544a780110f4e1e149108fe5099616ac0fb80a7236900460aa894f061a1a0c008818111ca21b44d086d110421e2471b8075030a02d407186470c92024c14990dd036a020c8da80e1076a1dbc04440b5a2ca044a03ac9a1104238dc40f88010d06253c04a814f016a04a44cd845b019625c44ce8c4f075e0a4c8f6401180e601d400880fb104238dc0948112816b268409c863f01c6191405a4129934204e48b2908f0c7e038c05ac10b028a1bfa008c07300ea04e405a81f70022146c4c0401182aa253c0398075027202d40fb811713420c340088589130e155477585ac822f16ac26592211fc902d60aa87a70f0a253c8da83af000625c41da82d480eb01cc0aa88e5001a25dc27089a103ee1b44410873f0f8a06f40dd8081023e3c24251840708b60eb40948e9b0ad22604801898680e7239401f81fd00e625cc03a81170f4e1b443ee873f0192205c0408159016a00344d08ca1007e04a487b84a2825305140df411791ca00fc0aa894f242e25ea04ac145029d01d60c0807312e6239401f81fd02aa253c3d3881f0f0a)))) (q (q (ReplayFast.packedGroup 6 0x4ac06a8dbe807b004c1d4804280570e94003802b069a006c0098053000603ac01f912d007900ae1a6802a807b01b436380130d7e3cac656883f02661c3a01ace530281008e01a83a5003601b435f8013000600f41d48545004500f60098035074a006c001912d00a601b41a68007018203ac01f8f2b25f620fa01ac013003600940368037006a04cc060805301d61afc020803f0afe00f480d85b50282007c1e88066807b01b435f801b004a03040098431005205b41d181090f4e20fc02980eb006e00d40998041007e3cac4da82e909761b4439f801d00b61ac419b8335069e122c8a583e5007a0ee4041805880831afc40d8e950aae481c294811f080e05941a8403780da1afc00840358026014c00d802501d603042c484fd086200a40b683a30212000c055806d003a016c35f92651e26207c09b8e9103be0f641db875f07d612cc35a87530582188c232808301a100a600980530036009407580c100060e0c8968029006a30c400e40298006006c1c183cf225a004c029802501d60304055806d0052155c08884ff100900a6009805301d61afc8d0803e804b004c02980030156032400283a100fa252448e8025005204cc96f80ad197e24e2015c01b018100a60098053125e30c446d401b80da054401483ab0036004c036805315b200844a881408053006c009805300522b640a0801b00422544036402980da002c01586bf02aa000c0388379005100ae01880130152155c1af802b028200dc6039058806f193c2ab944d00a633742e480d3017e1b8a015cc0500550086018800d001600844b9401b8746006a014c00d13ae165c476401b80da004c01b81330a0e006c2ab85230052010400680310dc2127c25280f1212500a635b8031001a00a4023845b094a18d424f808d0cde13c2023c01302661afc00584f500a605647284029801600c41d2801300a603ac35f803908b6039c01f401b802600dc09985090d6e0034018806d0d7e014c0258aed005633fc00d82ab1042011c31d87c50c7e116c05d8ff10051012e009806d0282012c60385308097004c01b8031074a04ec0288507026600e4020c121098e1b8201bc0f9002500d627e89a112e623944b8858901bd008e00980530046261a016c01300a628444fe8963140900a60ab8ff48047268401f89710c7a25ca00fc14500e5005621b946a8027004c004801500461b0c016801f07461b441bc876d00ee00a200fc035005a005401186c3069a007c30f800306f20074060810901e6206c18687531d2a39144d980290526026c0af8093009a03aa01ac01f0c3e000c018802306f2026c00a80f311aa00b6063802382ce008c00580050d82007c01a86d10ef6032401b8949123a50f4960802d1bb100d61d080238d820054008401f803e0054005813d003e002c07a801f002a002c881802309ee13e407d8035003a03ac03880bd020500d600a80768047005403b8bcc803f00d400a801f0082008c04888e48047004c00a8035003e01040a086c10046190c07f80e28047008c07f89a080471e9c41f916500461b443bd83b318523f9c22d86ad274206040c4814e80831b040a086d10ef6010405986430d821e9c41f811902460d34360882d0f723f9c88086ab0216147c20380d71ebe05a403640418282243c47783b3185e0284614818108b6053a00fc015003e0014017801f000a00d402080150d821e9c41f815f00964594008815f024602e400189c0809728ec2e889a0808300140a086430181007e0a0801f0c8601e200fc013006a1b041d187a71022007c3444035828603d200ac0030029008600580cf014a01b200ac3a5002a0d3401080f4805b0a4c394810a8043004c00a834d027200540a98021005a44b41d586c306f227644aa830d1ace050440d87a71042207c5998e95107e1f1478a875f2742075c01a84850136027c0d68028806b008400a834d02a600b489683ab06f2276436189551ace208478a93a103024bb414987a7107e4b74085814113660104055810301da3f3c031803480831b0c0628fe70ef618fc7e2829310ca0f04036402d802a004c3c380150d86008440f875f005a0eac1bc8955052e3892016c0150d86207c3af814106f200b41498e2500dd00b6361881f0ebe1e9c40894370216411403683ab00822552010d2f9002b00841d2801512e500861d483ab12e2004c09c910310423c546ec82930f4e20fc1c1894f0bb6008401680e101260262016c031014a0272010c383002600fc01080c1009e00c2010c13922061b4c0868129019a25ea009c00d00c2440c0258013134200fc3d38821107e3c5409e83a512e61bb44c3800312e2043405181028027000c00980612206015c368876d06f200b4393401380c2440c02b88211e2a43843f58f0f107e004c045800d0182042402a802080af012c030800d02d6057c06080f500e2036c07540138756004c043404b80c203d403091030096015c4bd84e116de004202bc00d00e9015602b85d500aa0502025c061001a0304025808b00c2440c0a68105105a3c543dc8c2f030201dc28f93c909ea017a025c001000e022c0309103105a0de43dc8003011e26b4025815f1381022e03080f501161044010c02100d9022e043806122060044416881b0f723a5403b8996810f018407a401380c2440c40d87b5010e350c00980ea810f) (q (ReplayFast.packedGroup 5 0x1a4557801080070034007801300a603ac361881f0df200c4002801300a6000c2c48089142200047038a68800713f4361881f0df204143e28e37103600c4728845b0006496c86c8a691422503401a400388b6001400980530c7e2e940a08fff0c42000c087400f80620014009805312be253c4ac896f09fa1b0c2c486c71d223944729863f08b6044a006c007001a003c084400d874a00140098053001a00043eb806b0112042c07781490d8604143d387bd0fba005451788e311ed003e00780170011003e40f86c30026014c4c380050192244c780805d001e042c01f8159028e10dc00c8106802f0c3400280130ebe1be41608e2f0102132c9da40078212005c002801300a605b4003800d000228ec4d0808900d213f43618839121d001e00b80c100620084003845b21c21be400d8138800f00840b6801300a603ac01987cd09fa38ac2b38189000e007200dc00500262dfc7464017800a004c02986d3002e278c4b986c709fa16243618e911ca23c4c31f845b225a2e9403280e8802f004c02980eb0766001400986c7186235f436188e500d2001c09c84d71245001e0098545007d00160098053000e006c0028089004601b435f80030156206c05a87c128d5001600b806d000a0e844828066800b0014012802901ad00961d480d7000b001400b806d004e0094016810b1052019a016c0230036004c029858d281a184489683cf0e8a3702013c007002e006c03686bf00263424416802d0f5a103c247845b00e5009600b806d028250cc2078066800f001c1d280250006009c01b402b810a0422013c06d002e24148db40258742001e00d8007003f0ea401240078026151401b8017003601b435f801300a6001c06080eb003a009c0b6855718fa04cc14e40178056006c0608013002e01b435f8053007e007c8d280ea803f007c00b803d007e07f400e403d802e007c009801b00da1afc029803f11ca26844c381fd234900ae00f80298036009200bc01f0026014c00b83a300560d3401480730e8a009a015c0170036007c01280448053006c00f8017074601b408d8f1500060de489680dc804f00a40b64017803e006c012802b004e005c126402b80da004c2ab835f003e006c02980970006030407580ab006e00ac15f85cf088a00a40b682ab0c76116c0a284fd0b1204da015c0130d7e01040a0801300a603ac2ab81330b1207544a68138803f007c2a28012803f006c1d2802b0086007c1d480230036004c02989a1130e25cc01f85db0dda15fc41f88410ee61f0456792ec803f006c0158043002600f400f4043874e011201ec01300a6006c044802b007a0e9408c802320ca) (ReplayFast.packedGroup 3 0x107491980050026000c0998c6b268a107406b812f0276399c080803880070034018800f000a004c0298003021603bc00380110d86041440f87c50df2005451b8a6914061624748845b0c7e2e943c04015821600c42a08e2f09a62842008c01300a6261c4d081390b121e5a003c01300a603ac00383a5001a003c001801100ce004c0298031000a0004044810b002a437c0a04015800a0004085801300a62bd48fb843715522ecc0c78162802300c400280011342295448786c30bf5000e006800f0062001c00980530006261c4d08589002204e418683a50196030c8fb8a7d196d00460098053130e26842c480050c1a))) (q (ReplayFast.packedGroup 2 0x4009800302660034024875314f629d418d8a14801f001c01880c10006001c006801302660124029800f130e25ec01f80c309a2063c0538dc514f5003e36180070026014c0758067031e00fa006c013000604cc002800d083648ca006c003027e004c0028003026600ec03d807e800f004c0018133000a) (q (ReplayFast.packedGroup 1 0x6002800f0002000c00384d30011001e00380668007001c033800d0056000a006c00d005d000e0848005001e0004001830d0011000e0038005001e) (ReplayFast.packedGroup 0 0xa0394000800b003d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39607 : (runProg 6 (evenMask 217) (s39607,get4 s39607 0) p39607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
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
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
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
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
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
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [57] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 46] [57] 0 0 (by decide))
  have Z6213 := (m.poolC false [10, 39] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 36] [57] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6325 := (m.poolC false [15, 36] [57] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 36] [57] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 33] [57] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 34] [57] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 36] [57] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 39] [57] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 46] [57] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6509 := (m.poolC false [23, 36] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 36] [57] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6593 := (m.poolC false [30, 51] [57] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6641 := (m.poolC false [34, 46] [57] 0 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [57] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6701 := (m.poolC false [46, 51] [57] 0 0 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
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
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h44 h46 h52 h54 h60 h61 h64 h76 h82 h94 h96 h100 h111 h123 h124
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u18 := (R u82 Z864 82)
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have good : Claims4 f s39607 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3806,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z780 u12 12),Z5732,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R u65 Z1703 65),Z7120,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2658,(R Z7825 u52 52),Z2658,Z2658⟩⟩,⟨⟨Z247,Z4536,Z247,Z247⟩,⟨(R u82 Z1000 82),Z6257,(R u82 Z1000 82),(R u82 Z1000 82)⟩,⟨Z1922,Z7296,Z1922,Z1922⟩,Z2877⟩,⟨⟨Z387,Z5044,Z387,Z387⟩,⟨Z1182,Z6848,Z1182,Z1182⟩,⟨Z2105,(R (R Z7484 u44 44) u52 52),Z2105,Z2105⟩,Z3353⟩,⟨⟨Z599,(R (R Z5380 u60 60) u124 124),Z599,Z599⟩,⟨(R (R u28 (R Z1418 u12 12) 28) u60 60),Z6975,(R (R u28 (R Z1418 u12 12) 28) u60 60),(R (R u28 (R Z1418 u12 12) 28) u60 60)⟩,⟨Z2408,Z7705,Z2408,Z2408⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z849 65),Z5778,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1757,(R Z7155 u111 111),Z1757,Z1757⟩,Z2731⟩,⟨⟨Z298,Z4656,Z298,Z298⟩,⟨Z1053,Z6577,Z1053,Z1053⟩,⟨(R Z1973 u118 118),Z7371,(R Z1973 u118 118),(R Z1973 u118 118)⟩,(R u57 Z2933 57)⟩,⟨⟨Z450,Z5138,Z450,Z450⟩,⟨Z1227,(R Z6872 u52 52),Z1227,Z1227⟩,⟨(R (R Z2162 u44 44) u46 46),Z7605,(R (R Z2162 u44 44) u46 46),(R (R Z2162 u44 44) u46 46)⟩,Z3422⟩,⟨⟨Z638,(R (R Z5417 u60 60) u124 124),Z638,Z638⟩,⟨(R u126 (R u94 Z1533 94) 126),(R Z7007 u52 52),(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2477 u44 44) u46 46) u64 64),Z7722,(R (R (R Z2477 u44 44) u46 46) u64 64),(R (R (R Z2477 u44 44) u46 46) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3883,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u82 Z909 82),(R (R Z5830 u60 60) u124 124),(R u82 Z909 82),(R u82 Z909 82)⟩,⟨Z1805,(R Z7225 u52 52),Z1805,Z1805⟩,Z2826⟩,⟨⟨(R u71 Z324 71),(R (R Z4704 u60 60) u124 124),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R (R Z1102 u18 18) u30 30) u54 54),Z6733,(R (R (R Z1102 u18 18) u30 30) u54 54),(R (R (R Z1102 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2010 71),Z7437,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u62 (R u57 Z2971 57) 62)⟩,⟨⟨Z486,Z5182,Z486,Z486⟩,⟨(R u121 Z1274 121),Z6895,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2219,Z7635,Z2219,Z2219⟩,Z3470⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z5479 u60 60) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1591,Z7026,Z1591,Z1591⟩,⟨(R u121 Z2538 121),(R Z7780 u52 52),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3719⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4183 u60 60) u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z950,(R (R Z5866 u60 60) u124 124),Z950,Z950⟩,⟨Z1885,(R Z7261 u44 44),Z1885,Z1885⟩,Z2857⟩,⟨⟨(R u7 Z340 7),Z4946,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1143 7),Z6810,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2070,(R Z7466 u52 52),Z2070,Z2070⟩,(R (R (R (R Z3258 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨Z545,(R (R Z5290 u60 60) u124 124),Z545,Z545⟩,⟨(R u28 Z1349 28),(R Z6928 u44 44),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2313,Z7668,Z2313,Z2313⟩,Z3534⟩,⟨⟨(R u7 Z720 7),Z5550,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R u32 (R Z1630 u30 30) 32) u64 64),Z7070,(R (R u32 (R Z1630 u30 30) 32) u64 64),(R (R u32 (R Z1630 u30 30) 32) u64 64)⟩,⟨(R u82 Z2602 82),(R Z7800 u111 111),(R u82 Z2602 82),(R u82 Z2602 82)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3823,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z795 76),Z5744,(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u36 Z1714 36),(R Z7126 u52 52),(R u36 Z1714 36),(R u36 Z1714 36)⟩,⟨(R Z2664 u123 123),(R Z7831 u111 111),(R Z2664 u123 123),(R Z2664 u123 123)⟩⟩,⟨⟨Z269,(R (R Z4581 u60 60) u124 124),Z269,Z269⟩,⟨(R u82 Z1008 82),Z6425,(R u82 Z1008 82),(R u82 Z1008 82)⟩,⟨Z1928,Z7301,Z1928,Z1928⟩,(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨⟨(R u1 Z405 1),(R (R Z5052 u60 60) u124 124),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1195,(R Z6852 u44 44),Z1195,Z1195⟩,⟨(R u121 Z2119 121),Z7567,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3373⟩,⟨⟨Z609,Z5391,Z609,Z609⟩,⟨(R (R Z1469 u30 30) u61 61),Z6984,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2413,(R Z7710 u52 52),Z2413,Z2413⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3866,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z856 65),(R (R Z5786 u60 60) u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1761 u100 100),(R (R Z7167 u44 44) u111 111),(R Z1761 u100 100),(R Z1761 u100 100)⟩,(R (R Z2743 u54 54) u61 61)⟩,⟨⟨(R u7 Z306 7),(R (R Z4668 u60 60) u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1064,(R Z6641 u111 111),Z1064,Z1064⟩,⟨Z1977,(R Z7381 u52 52),Z1977,Z1977⟩,(R u57 Z2939 57)⟩,⟨⟨(R Z462 u12 12),(R (R Z5155 u60 60) u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R Z1232 u96 96),(R (R Z6878 u44 44) u111 111),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R (R Z2183 u110 110) u122 122),Z7612,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,Z3428⟩,⟨⟨Z647,Z5426,Z647,Z647⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z7014 u52 52),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R Z7727 u44 44) u111 111),(R (R (R Z2503 u110 110) u111 111) u128 128),(R (R (R Z2503 u110 110) u111 111) u128 128)⟩,Z3674⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z3966 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z913 82),(R (R Z5837 u60 60) u124 124),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R Z1815 u100 100),Z7237,(R Z1815 u100 100),(R Z1815 u100 100)⟩,Z2834⟩,⟨⟨(R u71 Z328 71),(R (R Z4722 u60 60) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u82 Z1108 82),Z6755,(R u82 Z1108 82),(R u82 Z1108 82)⟩,⟨(R u71 Z2022 71),Z7443,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u57 Z3031 57)⟩,⟨⟨(R Z515 u12 12),(R (R Z5192 u60 60) u124 124),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u121 Z1280 121),(R Z6899 u52 52),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2238 u111 111) u123 123),(R Z7641 u52 52),(R (R Z2238 u111 111) u123 123),(R (R Z2238 u111 111) u123 123)⟩,Z3501⟩,⟨⟨Z683,(R (R Z5492 u60 60) u124 124),Z683,Z683⟩,⟨Z1597,(R (R Z7032 u44 44) u52 52),Z1597,Z1597⟩,⟨(R u121 Z2547 121),(R Z7784 u111 111),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3737⟩⟩,⟨⟨⟨(R u76 Z181 76),Z4276,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z964,(R (R Z5872 u60 60) u124 124),Z964,Z964⟩,⟨Z1897,Z7271,Z1897,Z1897⟩,Z2862⟩,⟨⟨(R u7 Z344 7),Z4960,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u7 Z1149 7),(R Z6814 u44 44),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R Z2077 u100 100),(R Z7471 u111 111),(R Z2077 u100 100),(R Z2077 u100 100)⟩,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨(R u76 Z577 76),(R (R Z5305 u60 60) u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1379,Z6937,Z1379,Z1379⟩,⟨(R Z2321 u61 61),(R Z7674 u44 44),(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3564⟩,⟨⟨(R u71 Z733 71),(R (R Z5575 u60 60) u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1668 1),Z7075,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2634 u52 52),(R Z7808 u44 44),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3827,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z808 u96 96),(R (R Z5752 u60 60) u124 124),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u36 Z1726 36),(R Z7141 u44 44),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2699,(R (R Z7837 u44 44) u111 111),Z2699,Z2699⟩⟩,⟨⟨Z289,(R (R Z4616 u60 60) u124 124),Z289,Z289⟩,⟨(R Z1021 u92 92),Z6469,(R Z1021 u92 92),(R Z1021 u92 92)⟩,⟨(R (R Z1948 u46 46) u54 54),Z7332,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,Z2911⟩,⟨⟨(R u65 Z422 65),(R (R Z5071 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 Z1202 32),(R Z6859 u44 44),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨(R u121 Z2126 121),(R Z7586 u52 52),(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3384⟩,⟨⟨Z621,Z5404,Z621,Z621⟩,⟨(R u94 Z1475 94),(R Z6988 u44 44),(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨Z2420,(R Z7714 u44 44),Z2420,Z2420⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3875,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u82 Z897 82),(R (R Z5805 u60 60) u124 124),(R u82 Z897 82),(R u82 Z897 82)⟩,⟨Z1765,(R Z7184 u44 44),Z1765,Z1765⟩,Z2761⟩,⟨⟨(R u7 Z315 7),(R (R Z4686 u60 60) u124 124),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1073,(R Z6709 u52 52),Z1073,Z1073⟩,⟨(R u7 Z1987 7),(R (R Z7392 u44 44) u111 111),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2946 57)⟩,⟨⟨Z473,Z5166,Z473,Z473⟩,⟨(R u57 Z1239 57),Z6885,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2188 u110 110) u122 122),Z7618,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,Z3445⟩,⟨⟨Z652,Z5460,Z652,Z652⟩,⟨(R u32 Z1554 32),(R Z7018 u44 44),(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2507,Z7769,Z2507,Z2507⟩,Z3707⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4114 u60 60) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z917,(R (R Z5850 u60 60) u124 124),Z917,Z917⟩,⟨(R u36 Z1822 36),Z7243,(R u36 Z1822 36),(R u36 Z1822 36)⟩,Z2849⟩,⟨⟨(R u71 Z332 71),(R (R Z4732 u60 60) u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u94 Z1116 94),Z6773,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨(R u36 Z2041 36),(R Z7457 u44 44),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,⟨⟨(R u76 Z522 76),Z5216,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R (R Z1313 u18 18) u30 30),Z6912,(R (R Z1313 u18 18) u30 30),(R (R Z1313 u18 18) u30 30)⟩,⟨Z2269,(R Z7656 u44 44),Z2269,Z2269⟩,Z3517⟩,⟨⟨(R u94 Z695 94),(R (R Z5501 u60 60) u124 124),(R u94 Z695 94),(R u94 Z695 94)⟩,⟨(R Z1602 u96 96),Z7055,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨Z2556,(R Z7789 u52 52),Z2556,Z2556⟩,Z3752⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4307 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z969,Z6029,Z969,Z969⟩,⟨Z1903,(R Z7279 u44 44),Z1903,Z1903⟩,Z2866⟩,⟨⟨(R u71 Z364 71),(R (R Z5010 u60 60) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1165 71),Z6823,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2081 u100 100),(R Z7475 u44 44),(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3321⟩,⟨⟨(R u76 Z585 76),(R (R Z5325 u60 60) u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R Z1390 u92 92) u123 123),Z6941,(R (R Z1390 u92 92) u123 123),(R (R Z1390 u92 92) u123 123)⟩,⟨(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R Z7682 u44 44) u111 111),(R (R (R Z2345 u110 110) u111 111) u125 125),(R (R (R Z2345 u110 110) u111 111) u125 125)⟩,Z3589⟩,⟨⟨(R u71 Z745 71),(R (R Z5582 u60 60) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1680,(R Z7080 u52 52),Z1680,Z1680⟩,⟨Z2642,(R (R Z7815 u52 52) u111 111),Z2642,Z2642⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3831,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 (R u65 Z840 65) 82),Z5768,(R u82 (R u65 Z840 65) 82),(R u82 (R u65 Z840 65) 82)⟩,⟨Z1744,(R Z7148 u44 44),Z1744,Z1744⟩,⟨(R (R Z2716 u100 100) u124 124),(R (R Z7846 u52 52) u111 111),(R (R Z2716 u100 100) u124 124),(R (R Z2716 u100 100) u124 124)⟩⟩,⟨⟨Z294,(R (R Z4642 u60 60) u124 124),Z294,Z294⟩,⟨Z1044,Z6509,Z1044,Z1044⟩,⟨Z1954,(R Z7351 u52 52),Z1954,Z1954⟩,(R (R Z2926 u118 118) u128 128)⟩,⟨⟨(R u65 Z430 65),Z5101,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1215,(R Z6865 u44 44),Z1215,Z1215⟩,⟨Z2145,Z7599,Z2145,Z2145⟩,Z3390⟩,⟨⟨Z626,(R (R Z5410 u60 60) u124 124),Z626,Z626⟩,⟨Z1485,Z7003,Z1485,Z1485⟩,⟨Z2427,Z7718,Z2427,Z2427⟩,Z3653⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u82 Z904 82),Z5815,(R u82 Z904 82),(R u82 Z904 82)⟩,⟨Z1777,Z7197,Z1777,Z1777⟩,(R (R Z2769 u118 118) u125 125)⟩,⟨⟨(R u71 Z319 71),Z4700,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1079,Z6724,Z1079,Z1079⟩,⟨(R u7 Z1995 7),Z7423,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z480 76),(R (R Z5176 u60 60) u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u57 Z1248 57),Z6890,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2212 u44 44),Z7622,(R Z2212 u44 44),(R Z2212 u44 44)⟩,Z3454⟩,⟨⟨Z663,Z5468,Z663,Z663⟩,⟨(R u32 Z1563 32),Z7022,(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u57 Z2518 57),(R Z7774 u52 52),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3713⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4168,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z942,(R (R Z5858 u60 60) u124 124),Z942,Z942⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z7257,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,Z2853⟩,⟨⟨(R u7 Z336 7),Z4918,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1135 7),Z6788,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u36 Z2049 36),Z7462,(R u36 Z2049 36),(R u36 Z2049 36)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨(R u76 Z529 76),(R (R Z5266 u60 60) u124 124),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨Z1341,Z6923,Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u124 124),(R Z7663 u44 44),(R (R Z2289 u100 100) u124 124),(R (R Z2289 u100 100) u124 124)⟩,Z3524⟩,⟨⟨(R u7 Z710 7),(R (R Z5508 u60 60) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7061,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R (R (R Z2586 u18 18) u52 52) u54 54),(R Z7795 u111 111),(R (R (R Z2586 u18 18) u52 52) u54 54),(R (R (R Z2586 u18 18) u52 52) u54 54)⟩,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4364 u60 60) u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u28 Z978 28),Z6077,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1914,(R (R Z7287 u44 44) u111 111),Z1914,Z1914⟩,Z2873⟩,⟨⟨(R u71 Z368 71),(R (R Z5034 u60 60) u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1172 71),Z6834,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2089 57),(R Z7479 u44 44),(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3335⟩,⟨⟨(R (R u76 Z595 76) u92 92),Z5370,(R (R u76 Z595 76) u92 92),(R (R u76 Z595 76) u92 92)⟩,⟨(R u32 (R u28 Z1395 28) 32),Z6963,(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2403,Z7697,Z2403,Z2403⟩,Z3595⟩,⟨⟨(R u32 Z772 32),Z5713,(R u32 Z772 32),(R u32 Z772 32)⟩,⟨(R u65 Z1695 65),Z7107,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2649,(R Z7820 u111 111),Z2649,Z2649⟩,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3808,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u76 Z785 76),Z5734,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u65 Z1704 65),Z7121,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2660 u123 123),(R (R Z7827 u44 44) u111 111),(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z261,(R (R Z4546 u60 60) u124 124),Z261,Z261⟩,⟨Z1002,Z6269,Z1002,Z1002⟩,⟨Z1923,Z7298,Z1923,Z1923⟩,Z2878⟩,⟨⟨(R u1 Z389 1),(R (R Z5045 u60 60) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u32 Z1184 32),Z6849,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨(R u121 Z2112 121),(R Z7485 u44 44),(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3355⟩,⟨⟨Z602,Z5384,Z602,Z602⟩,⟨Z1447,Z6976,Z1447,Z1447⟩,⟨Z2409,Z7706,Z2409,Z2409⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z851 65),Z5779,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1758,Z7157,Z1758,Z1758⟩,Z2735⟩,⟨⟨(R u7 Z302 7),(R (R Z4665 u60 60) u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1056,(R Z6589 u111 111),Z1056,Z1056⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7373 u44 44),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R u57 Z2935 57)⟩,⟨⟨Z459,Z5142,Z459,Z459⟩,⟨(R Z1229 u96 96),Z6873,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2164,Z7606,Z2164,Z2164⟩,Z3424⟩,⟨⟨Z641,Z5421,Z641,Z641⟩,⟨(R u126 (R u94 Z1535 94) 126),Z7009,(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨(R (R (R Z2480 u44 44) u46 46) u64 64),(R Z7723 u44 44),(R (R (R Z2480 u44 44) u46 46) u64 64),(R (R (R Z2480 u44 44) u46 46) u64 64)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3884,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u82 Z910 82),(R (R Z5833 u60 60) u124 124),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1808,Z7227,Z1808,Z1808⟩,Z2827⟩,⟨⟨(R u71 Z325 71),Z4708,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u82 Z1103 82),Z6740,(R u82 Z1103 82),(R u82 Z1103 82)⟩,⟨(R u71 Z2013 71),Z7438,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u62 (R u57 Z2972 57) 62)⟩,⟨⟨Z491,(R (R Z5185 u60 60) u124 124),Z491,Z491⟩,⟨(R u121 Z1276 121),Z6896,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z7637,Z2224,Z2224⟩,Z3472⟩,⟨⟨Z679,Z5484,Z679,Z679⟩,⟨Z1592,(R Z7027 u44 44),Z1592,Z1592⟩,⟨(R u121 Z2541 121),Z7781,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3722⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4184 u60 60) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z952,(R (R Z5868 u60 60) u124 124),Z952,Z952⟩,⟨Z1893,(R Z7263 u52 52),Z1893,Z1893⟩,Z2858⟩,⟨⟨(R u7 Z341 7),Z4948,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1145 7),Z6811,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2071,Z7468,Z2071,Z2071⟩,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u76 Z573 76),Z5294,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u28 Z1350 28),Z6933,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7669 u44 44),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3545⟩,⟨⟨(R u7 Z722 7),(R (R Z5557 u60 60) u124 124),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1659,Z7071,Z1659,Z1659⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z7801 u52 52),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3824,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u76 Z797 76),(R (R Z5745 u60 60) u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1717,Z7127,Z1717,Z1717⟩,⟨(R Z2665 u123 123),(R Z7832 u52 52),(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z270,(R (R Z4582 u60 60) u124 124),Z270,Z270⟩,⟨(R u82 Z1009 82),Z6457,(R u82 Z1009 82),(R u82 Z1009 82)⟩,⟨Z1931,(R Z7303 u44 44),Z1931,Z1931⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨(R u65 Z415 65),(R (R Z5054 u60 60) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u32 Z1196 32),(R Z6853 u111 111),(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u121 Z2121 121),Z7572,(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3375⟩,⟨⟨Z611,(R (R Z5395 u60 60) u124 124),Z611,Z611⟩,⟨(R (R Z1470 u30 30) u61 61),Z6985,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2414,Z7711,Z2414,Z2414⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3868,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u82 Z891 82),(R (R Z5788 u60 60) u124 124),(R u82 Z891 82),(R u82 Z891 82)⟩,⟨(R Z1762 u100 100),(R (R Z7168 u44 44) u52 52),(R Z1762 u100 100),(R Z1762 u100 100)⟩,(R (R Z2744 u54 54) u61 61)⟩,⟨⟨(R u7 Z308 7),Z4672,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1067,(R Z6645 u52 52),Z1067,Z1067⟩,⟨(R u7 Z1981 7),Z7383,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u76 Z467 76),Z5159,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R Z1233 u96 96),(R (R Z6879 u44 44) u52 52),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R (R Z2185 u110 110) u122 122),Z7613,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,Z3430⟩,⟨⟨Z649,Z5427,Z649,Z649⟩,⟨(R u126 (R u94 Z1546 94) 126),Z7015,(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R Z7728 u44 44) u52 52),(R (R (R Z2504 u110 110) u111 111) u128 128),(R (R (R Z2504 u110 110) u111 111) u128 128)⟩,Z3675⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z4052,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z914 82),(R (R Z5841 u60 60) u124 124),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨(R Z1816 u100 100),Z7240,(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2836⟩,⟨⟨(R u71 Z329 71),(R (R Z4723 u60 60) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u94 Z1110 94),Z6758,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2030,Z7453,Z2030,Z2030⟩,(R u57 Z3032 57)⟩,⟨⟨(R Z518 u12 12),Z5202,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1282,Z6900,Z1282,Z1282⟩,⟨(R Z2239 u123 123),Z7652,(R Z2239 u123 123),(R Z2239 u123 123)⟩,Z3503⟩,⟨⟨(R u94 Z684 94),Z5495,(R u94 Z684 94),(R u94 Z684 94)⟩,⟨Z1598,(R (R Z7034 u52 52) u111 111),Z1598,Z1598⟩,⟨(R u121 Z2548 121),(R Z7785 u52 52),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3738⟩⟩,⟨⟨⟨(R u76 Z184 76),Z4284,(R u76 Z184 76),(R u76 Z184 76)⟩,⟨Z966,Z5981,Z966,Z966⟩,⟨Z1899,Z7272,Z1899,Z1899⟩,Z2863⟩,⟨⟨(R u71 Z361 71),Z4962,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1158 71),(R Z6816 u52 52),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2078 u100 100),(R Z7472 u52 52),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3317⟩,⟨⟨(R u76 Z579 76),(R (R Z5308 u60 60) u124 124),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1381,Z6938,Z1381,Z1381⟩,⟨Z2339,(R Z7675 u111 111),Z2339,Z2339⟩,Z3566⟩,⟨⟨(R u71 Z736 71),Z5576,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1672 1),Z7076,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2635 u52 52),(R Z7810 u52 52),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3828,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z811,(R (R Z5759 u60 60) u124 124),Z811,Z811⟩,⟨(R u36 Z1727 36),(R Z7142 u111 111),(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨Z2705,(R (R Z7838 u44 44) u52 52),Z2705,Z2705⟩⟩,⟨⟨Z291,Z4620,Z291,Z291⟩,⟨Z1023,Z6473,Z1023,Z1023⟩,⟨(R (R Z1949 u46 46) u54 54),Z7337,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z2914⟩,⟨⟨(R u65 Z424 65),(R (R Z5086 u60 60) u124 124),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1205,(R Z6860 u111 111),Z1205,Z1205⟩,⟨(R u121 Z2128 121),Z7587,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3385⟩,⟨⟨Z623,(R (R Z5406 u60 60) u124 124),Z623,Z623⟩,⟨(R u94 Z1476 94),(R Z6990 u52 52),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2423,(R Z7715 u111 111),Z2423,Z2423⟩,Z3647⟩⟩,⟨⟨⟨Z35,Z3876,Z35,Z35⟩,⟨(R u82 Z899 82),(R (R Z5809 u60 60) u124 124),(R u82 Z899 82),(R u82 Z899 82)⟩,⟨(R u36 Z1768 36),Z7194,(R u36 Z1768 36),(R u36 Z1768 36)⟩,Z2764⟩,⟨⟨(R u7 Z316 7),(R (R Z4687 u60 60) u124 124),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1074,Z6713,Z1074,Z1074⟩,⟨(R u7 Z1990 7),(R (R Z7393 u44 44) u52 52),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2947 57)⟩,⟨⟨Z476,Z5167,Z476,Z476⟩,⟨(R u57 Z1242 57),Z6886,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2189,(R Z7619 u44 44),Z2189,Z2189⟩,Z3446⟩,⟨⟨Z653,(R (R Z5462 u60 60) u124 124),Z653,Z653⟩,⟨(R u32 Z1557 32),(R Z7019 u111 111),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u57 Z2509 57),Z7770,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3708⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),(R (R Z4116 u60 60) u124 124),(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨Z926,Z5851,Z926,Z926⟩,⟨(R u36 Z1825 36),(R Z7244 u44 44),(R u36 Z1825 36),(R u36 Z1825 36)⟩,Z2850⟩,⟨⟨(R u71 Z333 71),Z4904,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u94 (R u82 Z1119 82) 94),Z6785,(R u94 (R u82 Z1119 82) 94),(R u94 (R u82 Z1119 82) 94)⟩,⟨(R u36 Z2042 36),(R Z7458 u111 111),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3211⟩,⟨⟨(R u76 Z523 76),Z5218,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u94 (R u82 Z1319 82) 94),(R Z6913 u44 44),(R u94 (R u82 Z1319 82) 94),(R u94 (R u82 Z1319 82) 94)⟩,⟨(R u76 Z2272 76),(R Z7658 u52 52),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3519⟩,⟨⟨(R Z700 u110 110),Z5502,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1603 u96 96),Z7056,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2560,(R (R Z7791 u44 44) u111 111),Z2560,Z2560⟩,Z3753⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4308 u60 60) u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z970,Z6041,Z970,Z970⟩,⟨Z1905,(R Z7281 u52 52),Z1905,Z1905⟩,Z2868⟩,⟨⟨(R u71 Z365 71),Z5015,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1167 71),Z6831,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2082 u100 100),(R Z7476 u111 111),(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3322⟩,⟨⟨(R u76 Z587 76),(R (R Z5338 u60 60) u124 124),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R Z1391 u92 92) u123 123),(R Z6942 u44 44),(R (R Z1391 u92 92) u123 123),(R (R Z1391 u92 92) u123 123)⟩,⟨(R (R Z2346 u110 110) u125 125),(R (R Z7683 u44 44) u52 52),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3591⟩,⟨⟨(R u71 Z748 71),(R (R Z5584 u60 60) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1689 65),Z7099,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,(R Z7816 u111 111),Z2643,Z2643⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 (R u65 Z843 65) 82),(R (R Z5772 u60 60) u124 124),(R u82 (R u65 Z843 65) 82),(R u82 (R u65 Z843 65) 82)⟩,⟨Z1746,(R Z7150 u52 52),Z1746,Z1746⟩,⟨(R (R Z2717 u100 100) u124 124),(R (R (R Z7849 u44 44) u52 52) u111 111),(R (R Z2717 u100 100) u124 124),(R (R Z2717 u100 100) u124 124)⟩⟩,⟨⟨Z295,(R (R Z4644 u60 60) u124 124),Z295,Z295⟩,⟨Z1046,Z6513,Z1046,Z1046⟩,⟨Z1957,Z7364,Z1957,Z1957⟩,(R Z2927 u118 118)⟩,⟨⟨(R u65 Z431 65),Z5109,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1220,(R Z6867 u52 52),Z1220,Z1220⟩,⟨(R (R Z2157 u44 44) u46 46),Z7600,(R (R Z2157 u44 44) u46 46),(R (R Z2157 u44 44) u46 46)⟩,Z3412⟩,⟨⟨Z629,(R (R Z5413 u60 60) u124 124),Z629,Z629⟩,⟨Z1487,Z7004,Z1487,Z1487⟩,⟨Z2454,(R Z7719 u44 44),Z2454,Z2454⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3880,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u82 Z905 82),(R (R Z5816 u60 60) u124 124),(R u82 Z905 82),(R u82 Z905 82)⟩,⟨Z1782,(R Z7200 u52 52),Z1782,Z1782⟩,(R (R Z2770 u118 118) u125 125)⟩,⟨⟨(R u71 Z320 71),(R (R Z4701 u60 60) u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R (R Z1098 u18 18) u30 30) u54 54),Z6725,(R (R (R Z1098 u18 18) u30 30) u54 54),(R (R (R Z1098 u18 18) u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z7428,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z481 76),Z5178,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u121 Z1265 121),Z6892,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2213 u44 44),(R (R Z7627 u44 44) u111 111),(R Z2213 u44 44),(R Z2213 u44 44)⟩,Z3455⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z5469,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1566,(R Z7023 u44 44),Z1566,Z1566⟩,⟨(R u57 Z2521 57),Z7777,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3715⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4172,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z943,(R (R Z5860 u60 60) u124 124),Z943,Z943⟩,⟨Z1871,Z7258,Z1871,Z1871⟩,Z2854⟩,⟨⟨(R u7 Z337 7),(R (R Z4919 u60 60) u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1137 7),(R Z6790 u111 111),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2058,Z7463,Z2058,Z2058⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨Z531,Z5271,Z531,Z531⟩,⟨(R u28 Z1343 28),Z6924,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2295,(R Z7665 u52 52),Z2295,Z2295⟩,Z3527⟩,⟨⟨(R u7 Z714 7),(R (R Z5540 u60 60) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7062,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2589,(R Z7796 u52 52),Z2589,Z2589⟩,Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4408,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u28 Z987 28),Z6081,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z1919,(R (R Z7290 u52 52) u111 111),Z1919,Z1919⟩,Z2874⟩,⟨⟨(R u71 Z369 71),Z5038,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1174 71),(R Z6835 u44 44),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2091 57),(R Z7480 u111 111),(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3341⟩,⟨⟨(R (R u76 Z596 76) u92 92),(R (R Z5371 u60 60) u124 124),(R (R u76 Z596 76) u92 92),(R (R u76 Z596 76) u92 92)⟩,⟨(R u28 Z1396 28),Z6964,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2404,Z7699,Z2404,Z2404⟩,Z3596⟩,⟨⟨Z773,(R (R Z5715 u60 60) u124 124),Z773,Z773⟩,⟨(R u65 Z1698 65),Z7111,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2651,(R Z7821 u52 52),Z2651,Z2651⟩,Z3801⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3821,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z788,(R (R Z5736 u60 60) u124 124),Z788,Z788⟩,⟨Z1706,Z7122,Z1706,Z1706⟩,⟨(R Z2661 u123 123),(R (R Z7828 u44 44) u52 52),(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z267,(R (R Z4548 u60 60) u124 124),Z267,Z267⟩,⟨Z1003,Z6305,Z1003,Z1003⟩,⟨Z1924,Z7299,Z1924,Z1924⟩,Z2888⟩,⟨⟨(R u1 Z392 1),Z5046,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u32 Z1191 32),Z6850,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u121 Z2115 121),(R (R Z7486 u52 52) u111 111),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3357⟩,⟨⟨Z603,Z5386,Z603,Z603⟩,⟨Z1461,Z6981,Z1461,Z1461⟩,⟨Z2411,Z7707,Z2411,Z2411⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z853 65),(R (R Z5781 u60 60) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1759 u100 100),(R Z7159 u44 44),(R Z1759 u100 100),(R Z1759 u100 100)⟩,(R (R Z2740 u54 54) u61 61)⟩,⟨⟨(R u7 Z304 7),(R (R Z4666 u60 60) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1058,(R Z6593 u52 52),Z1058,Z1058⟩,⟨(R (R Z1975 u110 110) u118 118),(R Z7375 u52 52),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,(R u57 Z2936 57)⟩,⟨⟨Z460,(R (R Z5146 u60 60) u124 124),Z460,Z460⟩,⟨(R Z1230 u96 96),(R Z6874 u44 44),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2171,Z7607,Z2171,Z2171⟩,Z3425⟩,⟨⟨Z644,Z5423,Z644,Z644⟩,⟨(R u126 (R u94 Z1536 94) 126),Z7010,(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2498,(R Z7725 u52 52),Z2498,Z2498⟩,Z3670⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3885,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z911 82),(R (R Z5835 u60 60) u124 124),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R Z1813 u100 100),Z7232,(R Z1813 u100 100),(R Z1813 u100 100)⟩,Z2830⟩,⟨⟨(R u71 Z326 71),(R (R Z4714 u60 60) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u94 Z1104 94),Z6741,(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨(R u71 Z2016 71),(R Z7440 u44 44),(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z3029 57)⟩,⟨⟨Z493,(R (R Z5188 u60 60) u124 124),Z493,Z493⟩,⟨(R u121 Z1277 121),(R Z6897 u44 44),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2230,Z7638,Z2230,Z2230⟩,Z3498⟩,⟨⟨Z680,(R (R Z5486 u60 60) u124 124),Z680,Z680⟩,⟨Z1594,(R Z7029 u52 52),Z1594,Z1594⟩,⟨(R u121 Z2542 121),Z7782,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3733⟩⟩,⟨⟨⟨(R u36 Z160 36),(R (R Z4246 u60 60) u124 124),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z958,(R (R Z5869 u60 60) u124 124),Z958,Z958⟩,⟨Z1894,Z7266,Z1894,Z1894⟩,Z2859⟩,⟨⟨(R u7 Z342 7),(R (R Z4950 u60 60) u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1146 7),Z6812,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2072,Z7469,Z2072,Z2072⟩,(R (R (R (R Z3260 u111 111) u123 123) u125 125) u128 128)⟩,⟨⟨(R u76 Z574 76),(R (R Z5296 u60 60) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1358,Z6934,Z1358,Z1358⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7671 u52 52),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3550⟩,⟨⟨(R u7 Z723 7),(R (R Z5564 u60 60) u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1663 1),Z7073,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2613,Z7802,Z2613,Z2613⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3825,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,(R (R Z5748 u60 60) u124 124),Z799,Z799⟩,⟨(R u36 Z1723 36),Z7139,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2693,(R Z7833 u44 44),Z2693,Z2693⟩⟩,⟨⟨Z286,(R (R Z4584 u60 60) u124 124),Z286,Z286⟩,⟨(R u82 Z1012 82),Z6461,(R u82 Z1012 82),(R u82 Z1012 82)⟩,⟨Z1937,Z7321,Z1937,Z1937⟩,(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨⟨(R u65 Z418 65),Z5055,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 Z1197 32),(R Z6854 u52 52),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u121 Z2123 121),Z7582,(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3378⟩,⟨⟨Z615,Z5397,Z615,Z615⟩,⟨(R (R Z1472 u30 30) u61 61),Z6986,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2415,Z7712,Z2415,Z2415⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3873,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u82 Z892 82),(R (R Z5794 u60 60) u124 124),(R u82 Z892 82),(R u82 Z892 82)⟩,⟨Z1763,Z7177,Z1763,Z1763⟩,Z2757⟩,⟨⟨(R u7 Z309 7),Z4684,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1070,(R Z6673 u44 44),Z1070,Z1070⟩,⟨(R u7 Z1984 7),(R Z7384 u44 44),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u76 Z469 76),Z5160,(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R Z1234 u96 96),(R (R Z6881 u52 52) u111 111),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2186 u122 122),(R Z7615 u111 111),(R Z2186 u122 122),(R Z2186 u122 122)⟩,Z3441⟩,⟨⟨Z650,(R (R Z5429 u60 60) u124 124),Z650,Z650⟩,⟨(R (R u94 Z1547 94) u96 96),Z7016,(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2505 u111 111) u128 128),(R Z7729 u44 44),(R (R Z2505 u111 111) u128 128),(R (R Z2505 u111 111) u128 128)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4088,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z915 82),(R (R Z5845 u60 60) u124 124),(R u82 Z915 82),(R u82 Z915 82)⟩,⟨Z1817,Z7241,Z1817,Z1817⟩,Z2839⟩,⟨⟨(R u71 Z330 71),(R (R Z4724 u60 60) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 (R u82 Z1113 82) 94),(R Z6760 u44 44),(R u94 (R u82 Z1113 82) 94),(R u94 (R u82 Z1113 82) 94)⟩,⟨Z2032,Z7455,Z2032,Z2032⟩,(R u57 Z3033 57)⟩,⟨⟨Z519,Z5204,Z519,Z519⟩,⟨Z1288,Z6909,Z1288,Z1288⟩,⟨(R (R Z2240 u111 111) u123 123),Z7654,(R (R Z2240 u111 111) u123 123),(R (R Z2240 u111 111) u123 123)⟩,Z3505⟩,⟨⟨Z689,(R (R Z5497 u60 60) u124 124),Z689,Z689⟩,⟨(R Z1600 u96 96),Z7047,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u121 Z2550 121),Z7786,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3739⟩⟩,⟨⟨⟨(R Z190 u100 100),(R (R Z4305 u60 60) u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z967,Z6005,Z967,Z967⟩,⟨Z1900,(R Z7275 u111 111),Z1900,Z1900⟩,Z2864⟩,⟨⟨(R u71 Z362 71),(R (R Z4964 u60 60) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1161 71),Z6817,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2079 u100 100),Z7473,(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3318⟩,⟨⟨(R u76 Z581 76),(R (R Z5310 u60 60) u124 124),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1384,Z6939,Z1384,Z1384⟩,⟨(R (R (R Z2342 u110 110) u111 111) u125 125),(R Z7676 u52 52),(R (R (R Z2342 u110 110) u111 111) u125 125),(R (R (R Z2342 u110 110) u111 111) u125 125)⟩,Z3570⟩,⟨⟨(R u71 Z739 71),(R (R Z5579 u60 60) u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1674 1),Z7077,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2637 u52 52),(R (R Z7812 u44 44) u111 111),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3829,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u1 Z823 1),Z5762,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1729,(R Z7143 u52 52),Z1729,Z1729⟩,⟨(R (R Z2713 u100 100) u124 124),(R Z7839 u44 44),(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩⟩,⟨⟨Z292,Z4624,Z292,Z292⟩,⟨Z1025,(R Z6481 u111 111),Z1025,Z1025⟩,⟨(R (R Z1950 u46 46) u54 54),Z7347,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z2923⟩,⟨⟨(R u65 Z427 65),Z5088,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1209,(R Z6861 u52 52),Z1209,Z1209⟩,⟨Z2131,Z7597,Z2131,Z2131⟩,Z3386⟩,⟨⟨Z624,Z5407,Z624,Z624⟩,⟨(R u94 Z1478 94),Z6991,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2425,(R Z7716 u52 52),Z2425,Z2425⟩,Z3649⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3877,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u82 Z902 82),(R (R Z5812 u60 60) u124 124),(R u82 Z902 82),(R u82 Z902 82)⟩,⟨(R u36 Z1771 36),Z7195,(R u36 Z1771 36),(R u36 Z1771 36)⟩,(R (R Z2766 u118 118) u125 125)⟩,⟨⟨(R u7 Z317 7),(R (R Z4688 u60 60) u124 124),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1075,Z6715,Z1075,Z1075⟩,⟨(R u7 Z1992 7),(R (R Z7395 u52 52) u111 111),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R u57 Z2948 57) u61 61)⟩,⟨⟨(R u76 Z478 76),(R (R Z5170 u60 60) u124 124),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u57 Z1244 57),Z6888,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2207,(R Z7620 u111 111),Z2207,Z2207⟩,Z3451⟩,⟨⟨Z654,Z5464,Z654,Z654⟩,⟨(R u32 Z1560 32),(R Z7020 u52 52),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u57 Z2512 57),Z7771,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3710⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4124,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z938,(R (R Z5852 u60 60) u124 124),Z938,Z938⟩,⟨(R u36 Z1831 36),(R Z7246 u52 52),(R u36 Z1831 36),(R u36 Z1831 36)⟩,Z2851⟩,⟨⟨Z334,Z4907,Z334,Z334⟩,⟨Z1129,Z6786,Z1129,Z1129⟩,⟨Z2044,(R Z7459 u52 52),Z2044,Z2044⟩,Z3228⟩,⟨⟨(R u76 Z525 76),(R (R Z5220 u60 60) u124 124),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u82 Z1322 82),Z6919,(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨(R u76 Z2275 76),Z7659,(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3521⟩,⟨⟨Z705,(R (R Z5504 u60 60) u124 124),Z705,Z705⟩,⟨(R Z1604 u96 96),Z7059,(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R Z2581 u52 52) u54 54),(R (R Z7792 u44 44) u52 52),(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z3754⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4362 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z975 28),Z6057,(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1908,(R Z7285 u52 52),Z1908,Z1908⟩,Z2869⟩,⟨⟨(R u71 Z366 71),(R (R Z5019 u60 60) u124 124),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1169 71),Z6832,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2083,(R Z7477 u52 52),Z2083,Z2083⟩,Z3325⟩,⟨⟨(R u76 Z590 76),Z5367,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1392 u92 92) u123 123),(R Z6944 u52 52),(R (R Z1392 u92 92) u123 123),(R (R Z1392 u92 92) u123 123)⟩,⟨(R (R Z2347 u111 111) u125 125),(R Z7684 u44 44),(R (R Z2347 u111 111) u125 125),(R (R Z2347 u111 111) u125 125)⟩,Z3593⟩,⟨⟨(R Z754 u111 111),Z5585,(R Z754 u111 111),(R Z754 u111 111)⟩,⟨(R u65 Z1692 65),Z7100,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,(R Z7817 u52 52),Z2645,Z2645⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 (R u65 Z845 65) 82),Z5775,(R u82 (R u65 Z845 65) 82),(R u82 (R u65 Z845 65) 82)⟩,⟨Z1755,Z7153,Z1755,Z1755⟩,⟨(R (R Z2718 u100 100) u124 124),(R (R Z7850 u44 44) u111 111),(R (R Z2718 u100 100) u124 124),(R (R Z2718 u100 100) u124 124)⟩⟩,⟨⟨Z296,Z4648,Z296,Z296⟩,⟨Z1047,(R Z6521 u111 111),Z1047,Z1047⟩,⟨Z1963,(R Z7366 u44 44),Z1963,Z1963⟩,(R (R Z2928 u118 118) u128 128)⟩,⟨⟨Z436,(R (R Z5113 u60 60) u124 124),Z436,Z436⟩,⟨Z1221,Z6869,Z1221,Z1221⟩,⟨(R (R Z2159 u44 44) u46 46),(R Z7602 u111 111),(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,Z3413⟩,⟨⟨Z632,Z5414,Z632,Z632⟩,⟨Z1490,(R Z7005 u44 44),Z1490,Z1490⟩,⟨Z2463,(R Z7720 u111 111),Z2463,Z2463⟩,Z3658⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3881,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u82 Z906 82),(R (R Z5821 u60 60) u124 124),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨Z1791,Z7221,Z1791,Z1791⟩,(R Z2771 u125 125)⟩,⟨⟨(R u71 Z321 71),(R (R Z4702 u60 60) u124 124),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z6727 u44 44),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z7433,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u76 Z482 76),Z5179,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R u121 Z1270 121),Z6893,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2214 u44 44),(R (R Z7630 u52 52) u111 111),(R Z2214 u44 44),(R Z2214 u44 44)⟩,Z3456⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R (R Z5471 u60 60) u124 124),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1579,(R Z7024 u111 111),Z1579,Z1579⟩,⟨(R u57 Z2522 57),(R Z7778 u44 44),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3716⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4176,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z945,(R (R Z5862 u60 60) u124 124),Z945,Z945⟩,⟨Z1874,Z7259,Z1874,Z1874⟩,Z2855⟩,⟨⟨(R u7 Z338 7),(R (R Z4935 u60 60) u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1139 7),Z6806,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2059,(R Z7464 u44 44),Z2059,Z2059⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨Z535,(R (R Z5275 u60 60) u124 124),Z535,Z535⟩,⟨(R u28 Z1346 28),Z6925,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2308,Z7666,Z2308,Z2308⟩,Z3528⟩,⟨⟨(R u7 Z716 7),Z5545,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u32 Z1614 32),(R Z7064 u44 44),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u82 Z2590 82),Z7797,(R u82 Z2590 82),(R u82 Z2590 82)⟩,Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4414 u60 60) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u82 Z997 82),(R Z6089 u111 111),(R u82 Z997 82),(R u82 Z997 82)⟩,⟨Z1920,Z7294,Z1920,Z1920⟩,Z2875⟩,⟨⟨(R u71 Z370 71),(R (R Z5040 u60 60) u124 124),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1175 71),(R Z6837 u52 52),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2095 57),(R Z7481 u52 52),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3351⟩,⟨⟨(R (R u76 Z597 76) u92 92),Z5375,(R (R u76 Z597 76) u92 92),(R (R u76 Z597 76) u92 92)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z6965,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2405,(R Z7701 u44 44),Z2405,Z2405⟩,Z3608⟩,⟨⟨(R u32 Z774 32),(R (R Z5723 u60 60) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u65 Z1700 65),Z7112,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z7822,Z2652,Z2652⟩,Z3803⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3822,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z791 76),(R (R Z5741 u60 60) u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1712,Z7123,Z1712,Z1712⟩,⟨(R Z2663 u123 123),(R (R Z7830 u52 52) u111 111),(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨Z268,Z4560,Z268,Z268⟩,⟨Z1006,Z6325,Z1006,Z1006⟩,⟨Z1925,Z7300,Z1925,Z1925⟩,(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨⟨(R u1 Z398 1),(R (R Z5049 u60 60) u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u32 Z1193 32),Z6851,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2117 121),(R Z7488 u52 52),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3372⟩,⟨⟨Z605,(R (R Z5388 u60 60) u124 124),Z605,Z605⟩,⟨Z1464,Z6983,Z1464,Z1464⟩,⟨Z2412,(R Z7708 u44 44),Z2412,Z2412⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3861,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z854 65),(R (R Z5784 u60 60) u124 124),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1760 u100 100),(R Z7161 u52 52),(R Z1760 u100 100),(R Z1760 u100 100)⟩,(R (R Z2741 u54 54) u61 61)⟩,⟨⟨(R u7 Z305 7),(R (R Z4667 u60 60) u124 124),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1062,Z6633,Z1062,Z1062⟩,⟨(R (R Z1976 u110 110) u118 118),Z7377,(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R u57 Z2937 57)⟩,⟨⟨(R Z461 u12 12),Z5151,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨Z1231,(R Z6876 u52 52),Z1231,Z1231⟩,⟨Z2177,(R Z7609 u111 111),Z2177,Z2177⟩,Z3427⟩,⟨⟨Z646,Z5425,Z646,Z646⟩,⟨(R u126 (R u94 Z1544 94) 126),(R Z7012 u44 44),(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨(R (R (R Z2501 u110 110) u111 111) u128 128),Z7726,(R (R (R Z2501 u110 110) u111 111) u128 128),(R (R (R Z2501 u110 110) u111 111) u128 128)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3886,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 Z912 82),Z5836,(R u82 Z912 82),(R u82 Z912 82)⟩,⟨(R Z1814 u100 100),(R Z7234 u44 44),(R Z1814 u100 100),(R Z1814 u100 100)⟩,Z2833⟩,⟨⟨(R u71 Z327 71),(R (R Z4716 u60 60) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u94 (R u82 Z1107 82) 94),Z6742,(R u94 (R u82 Z1107 82) 94),(R u94 (R u82 Z1107 82) 94)⟩,⟨(R u71 Z2019 71),(R Z7442 u52 52),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u57 Z3030 57)⟩,⟨⟨(R Z514 u12 12),(R (R Z5190 u60 60) u124 124),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R u121 Z1279 121),(R Z6898 u111 111),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R Z2236 u111 111) u123 123),(R Z7639 u44 44),(R (R Z2236 u111 111) u123 123),(R (R Z2236 u111 111) u123 123)⟩,Z3500⟩,⟨⟨(R u94 Z681 94),Z5487,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨Z1595,(R (R Z7031 u44 44) u111 111),Z1595,Z1595⟩,⟨(R u121 Z2544 121),(R Z7783 u44 44),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3735⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4248 u60 60) u124 124),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z961,(R (R Z5871 u60 60) u124 124),Z961,Z961⟩,⟨Z1895,Z7267,Z1895,Z1895⟩,Z2860⟩,⟨⟨(R u7 Z343 7),Z4955,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1148 7),Z6813,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,(R Z7470 u44 44),Z2076,Z2076⟩,(R (R (R Z3261 u111 111) u125 125) u128 128)⟩,⟨⟨(R u76 Z576 76),(R (R Z5301 u60 60) u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1378,Z6935,Z1378,Z1378⟩,⟨(R (R Z2320 u46 46) u61 61),Z7673,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3563⟩,⟨⟨(R u7 Z725 7),(R (R Z5570 u60 60) u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u1 Z1666 1),Z7074,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2632,(R Z7806 u52 52),Z2632,Z2632⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3826,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u76 Z802 76),(R (R Z5750 u60 60) u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨(R u36 Z1724 36),Z7140,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2696,(R Z7835 u52 52),Z2696,Z2696⟩⟩,⟨⟨Z288,(R (R Z4614 u60 60) u124 124),Z288,Z288⟩,⟨Z1015,Z6465,Z1015,Z1015⟩,⟨(R (R Z1945 u46 46) u54 54),Z7326,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z2910⟩,⟨⟨(R u65 Z421 65),(R (R Z5056 u60 60) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 Z1200 32),Z6857,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨(R u121 Z2125 121),(R Z7584 u44 44),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3382⟩,⟨⟨Z620,(R (R Z5401 u60 60) u124 124),Z620,Z620⟩,⟨(R u94 Z1474 94),Z6987,(R u94 Z1474 94),(R u94 Z1474 94)⟩,⟨Z2418,Z7713,Z2418,Z2418⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3874,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u82 Z894 82),(R (R Z5800 u60 60) u124 124),(R u82 Z894 82),(R u82 Z894 82)⟩,⟨(R Z1764 u100 100),Z7182,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2758⟩,⟨⟨(R u7 Z314 7),(R (R Z4685 u60 60) u124 124),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1072,(R (R Z6701 u52 52) u111 111),Z1072,Z1072⟩,⟨(R u7 Z1986 7),(R Z7386 u52 52),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z470 76),(R (R Z5163 u60 60) u124 124),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1235,Z6884,Z1235,Z1235⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z7616 u52 52),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,Z3443⟩,⟨⟨Z651,Z5458,Z651,Z651⟩,⟨Z1553,Z7017,Z1553,Z1553⟩,⟨(R (R Z2506 u110 110) u128 128),(R Z7732 u52 52),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3701⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z4108,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z916 82),(R (R Z5848 u60 60) u124 124),(R u82 Z916 82),(R u82 Z916 82)⟩,⟨(R u36 Z1819 36),Z7242,(R u36 Z1819 36),(R u36 Z1819 36)⟩,Z2848⟩,⟨⟨(R u71 Z331 71),(R (R Z4730 u60 60) u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u82 Z1114 82),Z6764,(R u82 Z1114 82),(R u82 Z1114 82)⟩,⟨(R u36 Z2036 36),Z7456,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z520 76),(R (R Z5206 u60 60) u124 124),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u28 Z1291 28),Z6911,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2241 u111 111) u123 123),Z7655,(R (R Z2241 u111 111) u123 123),(R (R Z2241 u111 111) u123 123)⟩,Z3506⟩,⟨⟨(R u94 Z692 94),Z5498,(R u94 Z692 94),(R u94 Z692 94)⟩,⟨(R Z1601 u96 96),(R Z7049 u44 44),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u121 Z2551 121),(R Z7788 u111 111),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3741⟩⟩,⟨⟨⟨Z194,(R (R Z4306 u60 60) u124 124),Z194,Z194⟩,⟨Z968,Z6009,Z968,Z968⟩,⟨Z1902,Z7278,Z1902,Z1902⟩,Z2865⟩,⟨⟨(R u71 Z363 71),(R (R Z4977 u60 60) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1163 71),Z6818,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2080,Z7474,Z2080,Z2080⟩,Z3319⟩,⟨⟨(R u76 Z583 76),(R (R Z5312 u60 60) u124 124),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1389 u92 92) u123 123),Z6940,(R (R Z1389 u92 92) u123 123),(R (R Z1389 u92 92) u123 123)⟩,⟨(R (R (R Z2344 u110 110) u111 111) u125 125),Z7677,(R (R (R Z2344 u110 110) u111 111) u125 125),(R (R (R Z2344 u110 110) u111 111) u125 125)⟩,Z3586⟩,⟨⟨(R u71 Z742 71),Z5580,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),(R Z7078 u44 44),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2640,(R (R Z7813 u44 44) u52 52),Z2640,Z2640⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3830,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u1 Z830 1),(R (R Z5766 u60 60) u124 124),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1743,Z7145,Z1743,Z1743⟩,⟨(R Z2714 u124 124),(R (R Z7844 u44 44) u52 52),(R Z2714 u124 124),(R Z2714 u124 124)⟩⟩,⟨⟨Z293,Z4632,Z293,Z293⟩,⟨Z1032,Z6497,Z1032,Z1032⟩,⟨Z1951,(R Z7349 u44 44),Z1951,Z1951⟩,(R (R Z2925 u118 118) u128 128)⟩,⟨⟨(R u65 Z428 65),(R (R Z5100 u60 60) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1212,Z6863,Z1212,Z1212⟩,⟨Z2136,Z7598,Z2136,Z2136⟩,Z3388⟩,⟨⟨Z625,Z5408,Z625,Z625⟩,⟨(R u94 Z1481 94),Z7001,(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2426,Z7717,Z2426,Z2426⟩,Z3651⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3878,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u82 Z903 82),(R (R Z5814 u60 60) u124 124),(R u82 Z903 82),(R u82 Z903 82)⟩,⟨(R u36 Z1773 36),Z7196,(R u36 Z1773 36),(R u36 Z1773 36)⟩,(R (R Z2767 u118 118) u125 125)⟩,⟨⟨(R u71 Z318 71),Z4696,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1076,Z6716,Z1076,Z1076⟩,⟨(R u7 Z1993 7),Z7417,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z479 76),Z5172,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u57 Z1245 57),Z6889,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2210 u44 44),(R Z7621 u52 52),(R Z2210 u44 44),(R Z2210 u44 44)⟩,Z3452⟩,⟨⟨Z657,Z5467,Z657,Z657⟩,⟨(R u32 Z1562 32),Z7021,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u57 Z2516 57),(R Z7772 u44 44),(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3712⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4136,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z940,(R (R Z5855 u60 60) u124 124),Z940,Z940⟩,⟨(R (R (R u36 Z1839 36) u44 44) u52 52),Z7247,(R (R (R u36 Z1839 36) u44 44) u52 52),(R (R (R u36 Z1839 36) u44 44) u52 52)⟩,Z2852⟩,⟨⟨(R u7 Z335 7),Z4915,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1132 7),Z6787,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2047 36),Z7461,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3231⟩,⟨⟨(R u76 Z526 76),(R (R Z5233 u60 60) u124 124),(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u94 (R u82 Z1331 82) 94),Z6920,(R u94 (R u82 Z1331 82) 94),(R u94 (R u82 Z1331 82) 94)⟩,⟨(R u76 Z2281 76),Z7660,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3522⟩,⟨⟨(R u7 Z707 7),(R (R Z5506 u60 60) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1605,Z7060,Z1605,Z1605⟩,⟨(R (R (R Z2582 u18 18) u52 52) u54 54),(R (R Z7794 u52 52) u111 111),(R (R (R Z2582 u18 18) u52 52) u54 54),(R (R (R Z2582 u18 18) u52 52) u54 54)⟩,Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4363 u60 60) u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z976,Z6065,Z976,Z976⟩,⟨Z1911,Z7286,Z1911,Z1911⟩,Z2872⟩,⟨⟨(R u71 Z367 71),(R (R Z5027 u60 60) u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1171 71),Z6833,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2086 57),Z7478,(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3326⟩,⟨⟨(R (R u76 Z593 76) u92 92),Z5369,(R (R u76 Z593 76) u92 92),(R (R u76 Z593 76) u92 92)⟩,⟨(R Z1393 u123 123),Z6960,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2402,(R (R Z7685 u52 52) u111 111),Z2402,Z2402⟩,Z3594⟩,⟨⟨Z758,(R (R Z5586 u60 60) u124 124),Z758,Z758⟩,⟨(R u65 Z1694 65),Z7101,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2646,(R Z7819 u44 44),Z2646,Z2646⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 (R u65 Z847 65) 82),(R (R Z5777 u60 60) u124 124),(R u82 (R u65 Z847 65) 82),(R u82 (R u65 Z847 65) 82)⟩,⟨Z1756,(R Z7154 u44 44),Z1756,Z1756⟩,⟨Z2719,(R (R Z7851 u44 44) u52 52),Z2719,Z2719⟩⟩,⟨⟨Z297,Z4652,Z297,Z297⟩,⟨Z1049,(R Z6525 u52 52),Z1049,Z1049⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7367 u111 111),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R (R Z2930 u118 118) u128 128)⟩,⟨⟨Z440,Z5114,Z440,Z440⟩,⟨Z1224,(R Z6871 u111 111),Z1224,Z1224⟩,⟨(R Z2161 u46 46),(R Z7603 u52 52),(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3415⟩,⟨⟨Z635,(R (R Z5415 u60 60) u124 124),Z635,Z635⟩,⟨(R Z1499 u125 125),(R Z7006 u111 111),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R (R (R Z2475 u44 44) u46 46) u64 64),(R Z7721 u52 52),(R (R (R Z2475 u44 44) u46 46) u64 64),(R (R (R Z2475 u44 44) u46 46) u64 64)⟩,Z3663⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3882,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u82 Z908 82),(R (R Z5826 u60 60) u124 124),(R u82 Z908 82),(R u82 Z908 82)⟩,⟨Z1802,(R Z7224 u111 111),Z1802,Z1802⟩,Z2825⟩,⟨⟨(R u71 Z322 71),(R (R Z4703 u60 60) u124 124),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1101 u18 18) u30 30) u54 54),Z6732,(R (R (R Z1101 u18 18) u30 30) u54 54),(R (R (R Z1101 u18 18) u30 30) u54 54)⟩,⟨(R u71 Z2007 71),Z7436,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R u62 (R u57 Z2970 57) 62)⟩,⟨⟨Z484,(R (R Z5181 u60 60) u124 124),Z484,Z484⟩,⟨(R u121 Z1271 121),Z6894,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2217,Z7634,Z2217,Z2217⟩,Z3458⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5472,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1590,(R Z7025 u52 52),Z1590,Z1590⟩,⟨(R u121 Z2535 121),(R Z7779 u111 111),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3718⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4182 u60 60) u124 124),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z948,(R (R Z5864 u60 60) u124 124),Z948,Z948⟩,⟨Z1879,Z7260,Z1879,Z1879⟩,Z2856⟩,⟨⟨(R u7 Z339 7),Z4941,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1141 7),Z6809,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2064,(R Z7465 u111 111),Z2064,Z2064⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z538,(R (R Z5283 u60 60) u124 124),Z538,Z538⟩,⟨(R u28 Z1347 28),Z6926,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2310,Z7667,Z2310,Z2310⟩,Z3531⟩,⟨⟨(R u7 Z719 7),(R (R Z5549 u60 60) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7069,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u82 Z2596 82),(R Z7799 u44 44),(R u82 Z2596 82),(R u82 Z2596 82)⟩,Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4416 u60 60) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u82 Z999 82),Z6213,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z1921,Z7295,Z1921,Z1921⟩,Z2876⟩,⟨⟨Z386,Z5042,Z386,Z386⟩,⟨Z1177,Z6838,Z1177,Z1177⟩,⟨(R u57 Z2100 57),Z7482,(R u57 Z2100 57),(R u57 Z2100 57)⟩,Z3352⟩,⟨⟨(R (R u76 Z598 76) u92 92),Z5376,(R (R u76 Z598 76) u92 92),(R (R u76 Z598 76) u92 92)⟩,⟨(R u32 (R u28 Z1405 28) 32),Z6971,(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2407,(R Z7703 u52 52),Z2407,Z2407⟩,Z3610⟩,⟨⟨(R u32 Z778 32),(R (R Z5730 u60 60) u124 124),(R u32 Z778 32),(R u32 Z778 32)⟩,⟨(R u65 Z1701 65),Z7117,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,(R Z7823 u44 44),Z2655,Z2655⟩,Z3805⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39607 ok39607)
