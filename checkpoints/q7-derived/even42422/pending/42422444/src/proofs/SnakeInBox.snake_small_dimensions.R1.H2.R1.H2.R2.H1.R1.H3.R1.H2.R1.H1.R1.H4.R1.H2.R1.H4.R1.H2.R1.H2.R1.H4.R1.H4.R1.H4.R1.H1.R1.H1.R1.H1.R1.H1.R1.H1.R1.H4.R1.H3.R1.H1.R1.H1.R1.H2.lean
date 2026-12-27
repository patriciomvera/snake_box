import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s30209 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 13422911560) (lf 90117) (lf 90117)) (node (lf 1035923583015338118) (lf 704564) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 53331750412361) (lf 1103478676735262756) (lf 53331750412361) (lf 53331750412361)) (node (lf 141303956185305) (lf 6493992586751244533782) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1269899) (lf 774704903854850076) (lf 1269899) (lf 1269899)) (node (lf 11879702695) (lf 123158724870216) (lf 11879702695) (lf 11879702695)) (node (lf 136904298930377) (lf 999876092217098248) (lf 136904298930377) (lf 136904298930377)) (node (lf 3326223) (lf 999917874867535898) (lf 3326223) (lf 3326223))) (node (node (lf 5570224147) (lf 12885426216) (lf 5570224147) (lf 5570224147)) (node (lf 1564735) (lf 14227816532) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 8560226073697495678984) (lf 1876069) (lf 1876069)) (node (lf 3227975) (lf 972867685371658276) (lf 3227975) (lf 3227975))) (node (node (lf 121506572230797) (lf 954857685043019820) (lf 121506572230797) (lf 121506572230797)) (node (lf 98531217821735768159698950) (lf 123153758896224) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7315742821) (lf 1044912086343794700) (lf 7315742821) (lf 7315742821)) (node (lf 3187075) (lf 999917876343930928) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204359) (lf 14228185172) (lf 1204359) (lf 1204359)) (node (lf 10994736874783114616842) (lf 15435874356) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 941365585509941392) (lf 134701315047462) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2105565) (lf 999895884366217238) (lf 2105565) (lf 2105565))) (node (node (lf 7526974222789667537028) (lf 918820091662532636) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 11215908654132681342992) (lf 8412670172889455689804) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6510321741) (lf 999881589775319048) (lf 6510321741) (lf 6510321741)) (node (lf 3440925) (lf 93463186325536) (lf 3440925) (lf 3440925))) (node (node (lf 117108525670547) (lf 14227767336) (lf 117108525670547) (lf 117108525670547)) (node (lf 106115691389105) (lf 1117009263874359380) (lf 106115691389105) (lf 106115691389105)) (node (lf 57731273252903) (lf 7453151215494289850380) (lf 57731273252903) (lf 57731273252903)) (node (lf 3424597) (lf 972878685722574886) (lf 3424597) (lf 3424597))) (node (node (lf 12819095707) (lf 1116987273641672748) (lf 12819095707) (lf 12819095707)) (node (lf 14027399305) (lf 16644030584) (lf 14027399305) (lf 14027399305)) (node (lf 16040902830) (lf 999883789603913748) (lf 16040902830) (lf 16040902830)) (node (lf 112159246352395) (lf 1044953873154637912) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 9463472261) (lf 737291) (lf 9463472261) (lf 9463472261)) (node (lf 11068532857727317475340) (lf 12885639232) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 102762974726248130400632852) (lf 134704134553680) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 141303889002688) (lf 7969930271034297679894) (lf 141303889002688) (lf 141303889002688))) (node (node (lf 1695883) (lf 9150539909450900865052) (lf 1695883) (lf 1695883)) (node (lf 1387172460461588500) (lf 112157300310092) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 14966964382) (lf 7674584199774221926408) (lf 14966964382) (lf 14966964382)) (node (lf 3457321) (lf 114354578571296) (lf 3457321) (lf 3457321))) (node (node (lf 14563860629) (lf 1117015860944044072) (lf 14563860629) (lf 14563860629)) (node (lf 15235375299) (lf 1035953265466703958) (lf 15235375299) (lf 15235375299)) (node (lf 1108016365787996326) (lf 792710503452639244) (lf 1108016365787996326) (lf 1108016365787996326)) (node (lf 3408225) (lf 1044957170481561638) (lf 3408225) (lf 3408225))) (node (node (lf 2617548835) (lf 1116987274044571692) (lf 2617548835) (lf 2617548835)) (node (lf 113263322349706) (lf 1103509461182251016) (lf 113263322349706) (lf 113263322349706)) (node (lf 811059) (lf 7674611227969055965204) (lf 811059) (lf 811059)) (node (lf 116557292929064) (lf 122060286918726) (lf 116557292929064) (lf 116557292929064)))) (node (node (node (lf 1237127) (lf 868363) (lf 1237127) (lf 1237127)) (node (lf 8707655931444491223180) (lf 8265096218100487585864) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 53332287348821) (lf 1071967769841221706) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178761) (lf 747682205236772890) (lf 3178761) (lf 3178761))) (node (node (lf 3288604689) (lf 10469851164) (lf 3288604689) (lf 3288604689)) (node (lf 2039993) (lf 112158642618444) (lf 2039993) (lf 2039993)) (node (lf 141302345441489) (lf 855785093397463048) (lf 141302345441489) (lf 141302345441489)) (node (lf 3424565) (lf 6494019616045590200356) (lf 3424565) (lf 3424565))) (node (node (lf 10404098780955983101962) (lf 1116987273641361452) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 1026937276964864194) (lf 123153758814298) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 128108608659657) (lf 7969759128750899150860) (lf 128108608659657) (lf 128108608659657)) (node (lf 3457387) (lf 936849889374634032) (lf 3457387) (lf 3457387))) (node (node (lf 125905692565667) (lf 1117004865827602484) (lf 125905692565667) (lf 125905692565667)) (node (lf 8707854109071898132620) (lf 1103500665894404116) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007253) (lf 8560226080294565445652) (lf 2007253) (lf 2007253)) (lf 6040223755)))) (node (node (node (node (lf 155659) (lf 112156226453515) (lf 155659) (lf 155659)) (node (lf 26940786663433) (lf 7114276916) (lf 26940786663433) (lf 26940786663433)) (node (lf 12396576851988690042896) (lf 134701180829732) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 9445854497302812360888) (lf 999889287296352278) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 42334217805837) (lf 954848888547082268) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 125357748158536) (lf 12819226795) (lf 12819226795)) (node (lf 1117015867454554312) (lf 666607516339306504) (lf 1117015867454554312) (lf 1117015867454554312)) (node (lf 3277077) (lf 792723697592205344) (lf 3277077) (lf 3277077))) (node (node (lf 10403111059) (lf 1035937872303685672) (lf 10403111059) (lf 10403111059)) (node (lf 1581247) (lf 8486511196778003169364) (lf 1581247) (lf 1581247)) (node (lf 13134604257418382426148) (lf 1071978766232567816) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3457353) (lf 999917875538624548) (lf 3457353) (lf 3457353))) (node (node (lf 990895282651873428) (lf 9150539918246993887276) (lf 990895282651873428) (lf 990895282651873428)) (node (lf 44535120453641) (lf 15301689444) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315693613) (lf 999913475881435148) (lf 7315693613) (lf 7315693613)) (node (lf 3416479) (lf 122058542874686) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1335435) (lf 9060434006) (lf 1335435) (lf 1335435)) (node (lf 11745452195) (lf 16643981364) (lf 11745452195) (lf 11745452195)) (node (lf 1728595) (lf 1103509463195516966) (lf 1728595) (lf 1728595)) (node (lf 2007229) (lf 122058139942934) (lf 2007229) (lf 2007229))) (node (node (lf 647185) (lf 8486421093999130017820) (lf 647185) (lf 647185)) (node (lf 864788446912544912) (lf 9150539935839179931724) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6241755165) (lf 738665108095631368) (lf 6241755165) (lf 6241755165)) (node (lf 3211553) (lf 936845484885409824) (lf 3211553) (lf 3211553))) (node (node (lf 117108525670533) (lf 123151745466408) (lf 117108525670533) (lf 117108525670533)) (node (lf 869299194305118384) (lf 1117009264277127252) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 108203214782563847118798918) (lf 8559955859918876213260) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3359063) (lf 7969849215037097885734) (lf 3359063) (lf 3359063))) (node (node (lf 35736342749213) (lf 1008900882987483180) (lf 35736342749213) (lf 35736342749213)) (node (lf 128107668971721) (lf 1103463281693196296) (lf 128107668971721) (lf 128107668971721)) (node (lf 131407076245678) (lf 936830091722489876) (lf 131407076245678) (lf 131407076245678)) (node (lf 85770967089180) (lf 936853181466984510) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 10000375941) (lf 1026943869403299936) (lf 10000375941) (lf 10000375941)) (node (lf 97318390292621) (lf 12885770304) (lf 97318390292621) (lf 97318390292621)) (node (lf 14564368595) (lf 1103500668712976446) (lf 14564368595) (lf 14564368595)) (node (lf 3227907) (lf 8560262110191096102934) (lf 3227907) (lf 3227907))) (node (node (lf 1433759) (lf 1026906483659030556) (lf 1433759) (lf 1433759)) (node (lf 12416508055) (lf 8412724216084984234060) (lf 12416508055) (lf 12416508055)) (node (lf 53332287299617) (lf 828753600028393480) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 936859778536783904) (lf 3309867) (lf 3309867))) (node (node (lf 12416360585) (lf 15435874344) (lf 12416360585) (lf 12416360585)) (node (lf 15369609411) (lf 125352782102614) (lf 15369609411) (lf 15369609411)) (node (lf 57731273498697) (lf 972854491231813644) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539297) (lf 7969786166841337839658) (lf 3539297) (lf 3539297))) (node (node (lf 11476967587) (lf 109957203165236) (lf 11476967587) (lf 11476967587)) (node (lf 12249124504285802504266) (lf 666609718919331852) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 2007267) (lf 101165002440724) (lf 2007267) (lf 2007267)) (node (lf 327687) (lf 1071984262045827142) (lf 327687) (lf 327687)))) (node (node (node (lf 9740205138888510980100) (lf 16643981323) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1433647) (lf 109957203279944) (lf 1433647) (lf 1433647)) (node (lf 66526963769431) (lf 134705074339928) (lf 66526963769431) (lf 66526963769431)) (node (lf 3293449) (lf 792718201510559770) (lf 3293449) (lf 3293449))) (node (node (lf 11879456909) (lf 1008900880973791272) (lf 11879456909) (lf 11879456909)) (node (lf 12819194011) (lf 116554273046612) (lf 12819194011) (lf 12819194011)) (node (lf 1153045214564909264) (lf 972878683709308936) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 3244351) (lf 7010555471708161441828) (lf 3244351) (lf 3244351))) (node (node (lf 1286173) (lf 109962706092076) (lf 1286173) (lf 1286173)) (node (lf 1026937276964814980) (lf 126450951569498) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 136355080093924) (lf 7674638245168773726220) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309935) (lf 1071957878195994672) (lf 3309935) (lf 3309935))) (node (node (lf 1026915284114751620) (lf 1008922871206674484) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449747535) (lf 134700241305622) (lf 7449747535) (lf 7449747535)) (node (lf 8121147479) (lf 8781695095570539806740) (lf 8121147479) (lf 8121147479)) (lf 136348502523956)))) (node (node (node (node (lf 548883) (lf 13690830859) (lf 548883) (lf 548883)) (node (lf 57727649128485) (lf 123152416636980) (lf 57727649128485) (lf 57727649128485)) (node (lf 123709085573325) (lf 134705073913892) (lf 123709085573325) (lf 123709085573325)) (node (lf 1007723) (lf 7969741119849947774998) (lf 1007723) (lf 1007723))) (node (node (lf 81000834017453136398098442) (lf 7822284264148849655836) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583343) (lf 1117002666804592712) (lf 16040583343) (lf 16040583343)) (node (lf 104576584816600607743361050) (lf 8781316786604770230280) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227927) (lf 936838887815544864) (lf 3227927) (lf 3227927))) (node (node (lf 1220629) (lf 1008918473160097832) (lf 1220629) (lf 1220629)) (node (lf 1564847) (lf 1026937270387376212) (lf 1564847) (lf 1564847)) (node (lf 15369789605) (lf 666609712812425228) (lf 15369789605) (lf 15369789605)) (node (lf 3490125) (lf 792724798580326438) (lf 3490125) (lf 3490125))) (node (node (lf 1302559) (lf 1026915279752052780) (lf 1302559) (lf 1302559)) (node (lf 57730333810761) (lf 15301853284) (lf 57730333810761) (lf 57730333810761)) (node (lf 15906480301) (lf 7674521155976508391444) (lf 15906480301) (lf 15906480301)) (node (lf 3539325) (lf 127555697705030) (lf 3539325) (lf 3539325)))) (node (node (node (lf 7158066364012550996100) (lf 126452897726550) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 918839882871832640) (lf 26941055131661) (lf 26941055131661)) (node (lf 5839151171) (lf 1103486374122078256) (lf 5839151171) (lf 5839151171)) (node (lf 1153055660864929980) (lf 7674701301061115166742) (lf 1153055660864929980) (lf 1153055660864929980))) (node (node (lf 81605370723245044590002182) (lf 918820094346887196) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105564995960976) (lf 1026932871938097228) (lf 105564995960976) (lf 105564995960976)) (node (lf 14832804045) (lf 909801896485847048) (lf 14832804045) (lf 14832804045)) (node (lf 3195173) (lf 111063023042592) (lf 3195173) (lf 3195173))) (node (node (lf 10256777031044682629126) (lf 8456421416) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1153027620231119024) (lf 737366) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 131407277777063) (lf 999881590043754508) (lf 131407277777063) (lf 131407277777063)) (node (lf 3277145) (lf 122056931328038) (lf 3277145) (lf 3277145))) (node (node (lf 53328528777233) (lf 1026915281496997932) (lf 53328528777233) (lf 53328528777233)) (node (lf 1663051) (lf 1103478674856214536) (lf 1663051) (lf 1663051)) (node (lf 1007735) (lf 828752501322055700) (lf 1007735) (lf 1007735)) (node (lf 1008892087498440732) (lf 7969930293024530235454) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 1220741) (lf 15301927012) (lf 1220741) (lf 1220741)) (node (lf 103915728511141) (lf 918844280918343752) (lf 103915728511141) (lf 103915728511141)) (node (lf 14832803989) (lf 134704670638150) (lf 14832803989) (lf 14832803989)) (node (lf 3293443) (lf 101165404782618) (lf 3293443) (lf 3293443))) (node (node (lf 1187857) (lf 1116978477548617756) (lf 1187857) (lf 1187857)) (node (lf 16577257623) (lf 1008918475173527628) (lf 16577257623) (lf 16577257623)) (node (lf 1585320401054597152) (lf 8560036922513145774088) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3522861) (lf 1044953867785797664) (lf 3522861) (lf 3522861))) (node (node (lf 101165137297544) (lf 16643981352) (lf 101165137297544) (lf 101165137297544)) (node (lf 13758963845) (lf 136347495776342) (lf 13758963845) (lf 13758963845)) (node (lf 57731273269289) (lf 8560027917512914272268) (lf 57731273269289) (lf 57731273269289)) (node (lf 3457381) (lf 936842186350706730) (lf 3457381) (lf 3457381))) (node (node (lf 15235113123) (lf 109959619084340) (lf 15235113123) (lf 15235113123)) (node (lf 114912724082829) (lf 134699570216972) (lf 114912724082829) (lf 114912724082829)) (node (lf 135256306630866) (lf 8560145015501272629268) (lf 135256306630866) (lf 135256306630866)) (node (lf 136348502523944) (lf 8560262138778398425162) (lf 136348502523944) (lf 136348502523944)))) (node (node (node (lf 13490069641) (lf 136348502573176) (lf 13490069641) (lf 13490069641)) (node (lf 7449485359) (lf 1117002666804428872) (lf 7449485359) (lf 7449485359)) (node (lf 66526426865737) (lf 1103512766159634536) (lf 66526426865737) (lf 66526426865737)) (node (lf 3244301) (lf 122058139975706) (lf 3244301) (lf 3244301))) (node (node (lf 14027202705) (lf 5771788328) (lf 14027202705) (lf 14027202705)) (node (lf 12617859226) (lf 116555346788436) (lf 12617859226) (lf 12617859226)) (node (lf 7181475939) (lf 936823494653034504) (lf 7181475939) (lf 7181475939)) (node (lf 3375425) (lf 7969786163542802956324) (lf 3375425) (lf 3375425))) (node (node (lf 18143888187405) (lf 918828888023990316) (lf 18143888187405) (lf 18143888187405)) (node (lf 47834058006599) (lf 8456585306) (lf 47834058006599) (lf 47834058006599)) (node (lf 136355080077512) (lf 101164465569804) (lf 136355080077512) (lf 136355080077512)) (node (lf 3252619) (lf 972874282441424944) (lf 3252619) (lf 3252619))) (node (node (lf 1368103) (lf 14227767348) (lf 1368103) (lf 1368103)) (node (lf 14027448523) (lf 134701985955872) (lf 14027448523) (lf 14027448523)) (node (lf 16712130791) (lf 7674539171474529533974) (lf 16712130791) (lf 16712130791)) (lf 1116998269764829248)))) (node (node (node (node (lf 1138821) (lf 1008922873824018516) (lf 1138821) (lf 1138821)) (node (lf 10920940892388331913224) (lf 125351439925300) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 123709085556881) (lf 1103478676869480486) (lf 123709085556881) (lf 123709085556881)) (node (lf 893021) (lf 828759098526138390) (lf 893021) (lf 893021))) (node (node (lf 95118293049477) (lf 900805693421453340) (lf 95118293049477) (lf 95118293049477)) (node (lf 35737416605737) (lf 1117002667207360584) (lf 35737416605737) (lf 35737416605737)) (node (lf 6241869909) (lf 6493929528659879837704) (lf 6241869909) (lf 6241869909)) (node (lf 3162395) (lf 936839987327189024) (lf 3162395) (lf 3162395))) (node (node (lf 10182836931262867980292) (lf 116554004594728) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 175926223028272) (lf 1035944469642133588) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074085041039229092) (lf 6493920523659648335884) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3293521) (lf 855785095410728998) (lf 3293521) (lf 3293521))) (node (node (lf 2080595991) (lf 94566456410156) (lf 2080595991) (lf 2080595991)) (node (lf 12101532535098593321030) (lf 1117019159881777254) (lf 12101532535098593321030) (lf 12101532535098593321030)) (node (lf 69826438324303) (lf 828747003763834900) (lf 69826438324303) (lf 69826438324303)) (node (lf 3441023) (lf 1071967774337515594) (lf 3441023) (lf 3441023)))) (node (node (node (lf 2483101701) (lf 9060728918) (lf 2483101701) (lf 2483101701)) (node (lf 59926672416781) (lf 116561118134336) (lf 59926672416781) (lf 59926672416781)) (node (lf 116562394103954) (lf 1103500667773452336) (lf 116562394103954) (lf 116562394103954)) (node (lf 1720444884832075838) (lf 1044917583901933590) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 1433745) (lf 8412670146501176623132) (lf 1433745) (lf 1433745)) (node (lf 29140480991253) (lf 112158642454604) (lf 29140480991253) (lf 29140480991253)) (node (lf 123160269275294) (lf 1071931485487104008) (lf 123160269275294) (lf 123160269275294)) (node (lf 3260711) (lf 127555697704992) (lf 3260711) (lf 3260711))) (node (node (lf 1237139) (lf 737320) (lf 1237139) (lf 1237139)) (node (lf 1663171) (lf 123152416637014) (lf 1663171) (lf 1663171)) (node (lf 1108016365787996386) (lf 7453178237092054122508) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3473755) (lf 8560226090190170095654) (lf 3473755) (lf 3473755))) (node (node (lf 10625756950164884652048) (lf 1116987273641803820) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 927853687049044106) (lf 1103492968507588616) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007715) (lf 747678906701889556) (lf 1007715) (lf 1007715)) (node (lf 94567060045864) (lf 972891874627551302) (lf 94567060045864) (lf 94567060045864)))) (node (node (node (lf 188423) (lf 15435874315) (lf 188423) (lf 188423)) (node (lf 103915460010125) (lf 112163608428616) (lf 103915460010125) (lf 103915460010125)) (node (lf 65426780905495) (lf 1103496271471706186) (lf 65426780905495) (lf 65426780905495)) (node (lf 3416479) (lf 972862187813208090) (lf 3416479) (lf 3416479))) (node (node (lf 5435957261) (lf 123155772080156) (lf 5435957261) (lf 5435957261)) (node (lf 135252279607446) (lf 126457528238156) (lf 135252279607446) (lf 135252279607446)) (node (lf 123710025179345) (lf 828759097586614280) (lf 123710025179345) (lf 123710025179345)) (node (lf 3260721) (lf 7674593222366639472676) (lf 3260721) (lf 3260721))) (node (node (lf 118759605059720) (lf 94563771777068) (lf 118759605059720) (lf 118759605059720)) (node (lf 15369674957) (lf 1026943867054456922) (lf 15369674957) (lf 15369674957)) (node (lf 66527500509225) (lf 7969741114352389636108) (lf 66527500509225) (lf 66527500509225)) (node (lf 3228009) (lf 8560262121186212380714) (lf 3228009) (lf 3228009))) (node (node (lf 55528357437477) (lf 1008918473160097844) (lf 55528357437477) (lf 55528357437477)) (node (lf 14027432077) (lf 1103472078591655956) (lf 14027432077) (lf 14027432077)) (node (lf 958549) (lf 122055723368468) (lf 958549) (lf 958549)) (node (lf 11543863340) (lf 1044957173300133968) (lf 11543863340) (lf 11543863340)))) (node (node (node (lf 221195) (lf 10469310492) (lf 221195) (lf 221195)) (node (lf 4228243495) (lf 109959619231816) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930389) (lf 6124949611188743929864) (lf 136904298930389) (lf 136904298930389)) (node (lf 3211535) (lf 122056126021658) (lf 3211535) (lf 3211535))) (node (node (lf 1812111379) (lf 8456142888) (lf 1812111379) (lf 1812111379)) (node (lf 1548445) (lf 1008922871206723668) (lf 1548445) (lf 1548445)) (node (lf 15369789635) (lf 7674755336560062316552) (lf 15369789635) (lf 15369789635)) (node (lf 3522881) (lf 122058140057636) (lf 3522881) (lf 3522881))) (node (node (lf 10478164982626875768844) (lf 112161729380396) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 56630687948871) (lf 9150612004428334268512) (lf 56630687948871) (lf 56630687948871)) (node (lf 109412288176133265261609002) (lf 7674701295563557027852) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (node (lf 3449251) (lf 8560199074089963962416) (lf 3449251) (lf 3449251))) (node (node (lf 10847144907794593103878) (lf 123151745466420) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16040714443) (lf 134704670638112) (lf 16040714443) (lf 16040714443)) (node (lf 13872496543863466164312) (lf 855766396733489174) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1026930675263766600))))) (node (node (node (node (node (lf 155653) (lf 1117002667811340360) (lf 155653) (lf 155653)) (node (lf 26940786663461) (lf 136347495612468) (lf 26940786663461) (lf 26940786663461)) (node (lf 53331750395977) (lf 792723702625468452) (lf 53331750395977) (lf 53331750395977)) (node (lf 141303956185273) (lf 828752501456273430) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1400971) (lf 94568469331996) (lf 1400971) (lf 1400971)) (node (lf 12819243183) (lf 9150593976835685220424) (lf 12819243183) (lf 12819243183)) (node (lf 15101272265) (lf 5534689829625983565832) (lf 15101272265) (lf 15101272265)) (node (lf 3178773) (lf 8560262112390119358490) (lf 3178773) (lf 3178773))) (node (node (lf 10134659219) (lf 1116998268757737512) (lf 10134659219) (lf 10134659219)) (node (lf 69823350956079) (lf 1117009263874228308) (lf 69823350956079) (lf 69823350956079)) (node (lf 13134604257418583777378) (lf 999917873659576328) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3260743) (lf 122056797110308) (lf 3260743) (lf 3260743))) (node (node (lf 103914386137229) (lf 8486457131592242069548) (lf 103914386137229) (lf 103914386137229)) (node (lf 1646665) (lf 136354475212896) (lf 1646665) (lf 1646665)) (node (lf 7315742797) (lf 7674755338759085572108) (lf 7315742797) (lf 7315742797)) (node (lf 3219847) (lf 8560262124484747264048) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335431) (lf 1117009264881107028) (lf 1335431) (lf 1335431)) (node (lf 10994736874783047434250) (lf 868404) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1008921229322190992) (lf 1103492970520854566) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 2105533) (lf 8560081966206000955414) (lf 2105533) (lf 2105533))) (node (node (lf 7527046280383705464964) (lf 918820091930968092) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11215908654132681310224) (lf 8486457149184428113996) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 6510321693) (lf 8559964864919107715080) (lf 6510321693) (lf 6510321693)) (node (lf 3490077) (lf 1044928579017981984) (lf 3490077) (lf 3490077))) (node (node (lf 10537312389) (lf 1117009263874179112) (lf 10537312389) (lf 10537312389)) (node (lf 141300197744817) (lf 116556689129556) (lf 141300197744817) (lf 141300197744817)) (node (lf 61029808365639) (lf 7674512144379207122956) (lf 61029808365639) (lf 61029808365639)) (node (lf 3473749) (lf 122058140074022) (lf 3473749) (lf 3473749))) (node (node (lf 14966579355) (lf 94566456442924) (lf 14966579355) (lf 14966579355)) (node (lf 15638143177) (lf 134701181263908) (lf 15638143177) (lf 15638143177)) (node (lf 131407076245678) (lf 8559982885914686996500) (lf 131407076245678) (lf 131407076245678)) (node (lf 9060401163) (lf 127558248497256) (lf 9060401163) (lf 9060401163)))) (node (node (node (lf 10000343173) (lf 1138778) (lf 10000343173) (lf 10000343173)) (node (lf 11068532859376786243596) (lf 105561572720704) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12544308436063486623764) (lf 134704671424600) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 3162371) (lf 999913476552523798) (lf 3162371) (lf 3162371))) (node (node (lf 1302663) (lf 954848891365916700) (lf 1302663) (lf 1302663)) (node (lf 12819308711) (lf 13690945612) (lf 12819308711) (lf 12819308711)) (node (lf 1843297) (lf 8560027915313891016712) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 118753161953312) (lf 3162411) (lf 3162411))) (node (node (lf 12416376969) (lf 15301640232) (lf 12416376969) (lf 12416376969)) (node (lf 14295834819) (lf 125351439925334) (lf 14295834819) (lf 14295834819)) (node (lf 1108016365720846502) (lf 101164465258508) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440993) (lf 1071978768245833766) (lf 3440993) (lf 3440993))) (node (node (lf 2885984291) (lf 12885426228) (lf 2885984291) (lf 2885984291)) (node (lf 1679437) (lf 1103512759717183496) (lf 1679437) (lf 1679437)) (node (lf 679987) (lf 999892585697067028) (lf 679987) (lf 679987)) (node (lf 9060401192) (lf 1044953867785797702) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 1368199) (lf 1138794) (lf 1368199) (lf 1368199)) (node (lf 8707709976289488486540) (lf 954873079279550536) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 48934106603593) (lf 1103512764146368586) (lf 48934106603593) (lf 48934106603593)) (node (lf 3211529) (lf 7674593216869081333786) (lf 3211529) (lf 3211529))) (node (node (lf 5436088337) (lf 136349911810076) (lf 5436088337) (lf 5436088337)) (node (lf 16711688377) (lf 136353133035596) (lf 16711688377) (lf 16711688377)) (node (lf 1013431976714764496) (lf 101164197134344) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3473717) (lf 7969759141945038684196) (lf 3473717) (lf 3473717))) (node (node (lf 10671595675) (lf 94566456131628) (lf 10671595675) (lf 10671595675)) (node (lf 954875284611940484) (lf 125351439925338) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 136904835915977) (lf 8560054939110678544396) (lf 136904835915977) (lf 136904835915977)) (node (lf 3506539) (lf 972878686393663536) (lf 3506539) (lf 3506539))) (node (node (lf 125905692565637) (lf 112158642372660) (lf 125905692565637) (lf 125905692565637)) (node (lf 1695823) (lf 1103509461987557396) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 999917874464882708) (lf 2023543) (lf 2023543)) (lf 1105972)))) (node (node (node (node (lf 286731) (lf 112159514902604) (lf 286731) (lf 286731)) (node (lf 57727649128487) (lf 737332) (lf 57727649128487) (lf 57727649128487)) (node (lf 12396644407632502292496) (lf 1103492970386636836) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 9445854497302812229816) (lf 828753600967917590) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 80999653353768227677749252) (lf 85767678754844) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 9150611991234194735176) (lf 16040452267) (lf 16040452267)) (node (lf 12765696388745191374922) (lf 7674512142180183867400) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3293461) (lf 101166075904032) (lf 3293461) (lf 3293461))) (node (node (lf 14161207443) (lf 13422362664) (lf 14161207443) (lf 14161207443)) (node (lf 12953575599) (lf 123159530176596) (lf 12953575599) (lf 12953575599)) (node (lf 13134604257418583777316) (lf 8781695088973470040072) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3162443) (lf 8781695104366632828964) (lf 3162443) (lf 3162443))) (node (node (lf 990895282651873420) (lf 954857687458938924) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 57730333745223) (lf 1117018059967381604) (lf 57730333745223) (lf 57730333745223)) (node (lf 7315497005) (lf 8560226075896518934540) (lf 7315497005) (lf 7315497005)) (node (lf 3441021) (lf 114361557975110) (lf 3441021) (lf 3441021)))) (node (node (node (lf 1335443) (lf 6040502283) (lf 1335443) (lf 1335443)) (node (lf 783720904639398026) (lf 1032244) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 5839167571) (lf 1103512761730449446) (lf 5839167571) (lf 5839167571)) (node (lf 1941725) (lf 1044936278686892054) (lf 1941725) (lf 1941725))) (node (node (lf 385055) (lf 918820093004709916) (lf 385055) (lf 385055)) (node (lf 105564995961004) (lf 954875279644983372) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101305045) (lf 792708304429383688) (lf 15101305045) (lf 15101305045)) (node (lf 3244321) (lf 972874282441244704) (lf 3244321) (lf 3244321))) (node (node (lf 954848892909928580) (lf 126450683002920) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9445602264933595545776) (lf 123151745499222) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 131407277777123) (lf 8781316788803793485836) (lf 131407277777123) (lf 131407277777123)) (node (lf 3408215) (lf 999903582021468198) (lf 3408215) (lf 3408215))) (node (node (lf 53328528793629) (lf 1026915280154820652) (lf 53328528793629) (lf 53328528793629)) (node (lf 128107132035209) (lf 134699301470216) (lf 128107132035209) (lf 128107132035209)) (node (lf 974965) (lf 972858889278324756) (lf 974965) (lf 974965)) (node (lf 954848891969896476) (lf 1044939574134489150) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 11074117765) (lf 15033491552) (lf 11074117765) (lf 11074117765)) (node (lf 103915460059301) (lf 105561572851776) (lf 103915460059301) (lf 103915460059301)) (node (lf 14295916693) (lf 1103509464806129726) (lf 14295916693) (lf 14295916693)) (node (lf 3252619) (lf 1044957169407819798) (lf 3252619) (lf 3252619))) (node (node (lf 1695903) (lf 1035913683047989276) (lf 1695903) (lf 1695903)) (node (lf 16577405095) (lf 1008918473831350348) (lf 16577405095) (lf 16577405095)) (node (lf 1585320401323098192) (lf 747672309632122888) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 3391789) (lf 972891874627551264) (lf 3391789) (lf 3391789))) (node (node (lf 14563844233) (lf 868392) (lf 14563844233) (lf 14563844233)) (node (lf 15369674947) (lf 15435874390) (lf 15369674947) (lf 15369674947)) (node (lf 57731273498665) (lf 122055186186252) (lf 57731273498665) (lf 57731273498665)) (node (lf 3375461) (lf 8560081977201117233194) (lf 3375461) (lf 3375461))) (node (node (lf 15235063971) (lf 109958276907060) (lf 15235063971) (lf 15235063971)) (node (lf 12249124504285601153036) (lf 1103472078054785036) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2023651) (lf 936849887495585812) (lf 2023651) (lf 2023651)) (node (lf 1105960) (lf 999913480042184778) (lf 1105960) (lf 1105960)))) (node (node (node (lf 79791760605864921497911300) (lf 16644137080) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 3288719403) (lf 1035937872303800392) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882121) (lf 1103509466550960216) (lf 66526426882121) (lf 66526426882121)) (node (lf 3326217) (lf 7969786158045244817434) (lf 3326217) (lf 3326217))) (node (node (lf 14026940557) (lf 11543085096) (lf 14026940557) (lf 14026940557)) (node (lf 12752224426) (lf 1008922871206690900) (lf 12752224426) (lf 12752224426)) (node (lf 1153045214430691536) (lf 122058139828232) (lf 1153045214430691536) (lf 1153045214430691536)) (node (lf 3277119) (lf 792723699068698660) (lf 3277119) (lf 3277119))) (node (node (lf 18143888236565) (lf 900814491930394668) (lf 18143888236565) (lf 18143888236565)) (node (lf 1026937276964864132) (lf 15435874394) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 128108541542600) (lf 7969786150348663422988) (lf 128108541542600) (lf 128108541542600)) (node (lf 3482023) (lf 855780690921766960) (lf 3482023) (lf 3482023))) (node (node (lf 125355399856260) (lf 1026937269984591924) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 1103509462121775126) (lf 5302214727) (lf 5302214727)) (node (lf 8523800679) (lf 693636808134836246) (lf 8523800679) (lf 8523800679)) (lf 105562176667712)))) (node (node (node (node (lf 548899) (lf 116557292945492) (lf 548899) (lf 548899)) (node (lf 57727112224777) (lf 15033172020) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085573321) (lf 1103509463061299236) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007707) (lf 999890386807996438) (lf 1007707) (lf 1007707))) (node (node (lf 95118293082253) (lf 864776896402423836) (lf 95118293082253) (lf 95118293082253)) (node (lf 1450033) (lf 109959619362888) (lf 1450033) (lf 1450033)) (node (lf 12765696388194831515674) (lf 675614713043927048) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277079) (lf 792724797103849504) (lf 3277079) (lf 3277079))) (node (node (lf 46732801122323) (lf 112157300195368) (lf 46732801122323) (lf 46732801122323)) (node (lf 1564831) (lf 125358553464916) (lf 1564831) (lf 1564831)) (node (lf 15906709733) (lf 6051198665889813790732) (lf 15906709733) (lf 15906709733)) (node (lf 3178833) (lf 7674638259462424887334) (lf 3178833) (lf 3178833))) (node (node (lf 2214846491) (lf 94565114232876) (lf 2214846491) (lf 2214846491)) (node (lf 48933703852041) (lf 15435907174) (lf 48933703852041) (lf 48933703852041)) (node (lf 130307430383788) (lf 999881590580625428) (lf 130307430383788) (lf 130307430383788)) (node (lf 3359103) (lf 130854232637510) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1089541) (lf 1106006) (lf 1089541) (lf 1089541)) (node (lf 24741897609229) (lf 112163071557696) (lf 24741897609229) (lf 24741897609229)) (node (lf 5839151123) (lf 134701986136112) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884832141422) (lf 936831191234428950) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 1187979) (lf 954848888681562140) (lf 1187979) (lf 1187979)) (node (lf 105564995944592) (lf 112157300277324) (lf 105564995944592) (lf 105564995944592)) (node (lf 14832803997) (lf 936823494652723208) (lf 14832803997) (lf 14832803997)) (node (lf 3309861) (lf 114361557975072) (lf 3309861) (lf 3309861))) (node (node (lf 1252047976952643590) (lf 123151745499176) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1153027620096901296) (lf 8456454230) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 135805324288167) (lf 8559964867118130970636) (lf 135805324288167) (lf 135805324288167)) (node (lf 3359067) (lf 1044926379994955814) (lf 3359067) (lf 3359067))) (node (node (lf 53330676293661) (lf 126455380754476) (lf 53330676293661) (lf 53330676293661)) (node (lf 58829979623499) (lf 134702523547656) (lf 58829979623499) (lf 58829979623499)) (node (lf 974947) (lf 738671707447132180) (lf 974947) (lf 974947)) (node (lf 10470088732) (lf 999917877283455038) (lf 10470088732) (lf 10470088732)))) (node (node (node (lf 1351813) (lf 15301640203) (lf 1351813) (lf 1351813)) (node (lf 97318390243469) (lf 918844281186779208) (lf 97318390243469) (lf 97318390243469)) (node (lf 9003002018649834406036) (lf 16443490374) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3318163) (lf 855768595756744730) (lf 3318163) (lf 3318163))) (node (node (lf 1140957193) (lf 1026906483659063324) (lf 1140957193) (lf 1140957193)) (node (lf 104465954029718) (lf 1026932872340865100) (lf 104465954029718) (lf 104465954029718)) (node (lf 12986944727638820388896) (lf 8781397851398063046664) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3178801) (lf 6494001601647080685604) (lf 3178801) (lf 3178801))) (node (node (lf 118757323341960) (lf 1032232) (lf 118757323341960) (lf 118757323341960)) (node (lf 15369674953) (lf 8456585302) (lf 15369674953) (lf 15369674953)) (node (lf 66527500738633) (lf 828753600296828940) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506533) (lf 972870983906541610) (lf 3506533) (lf 3506533))) (node (node (lf 1017906985415508131) (lf 954875276826345524) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 13758980237) (lf 1103492968776024076) (lf 13758980237) (lf 13758980237)) (node (lf 2007157) (lf 8781505944386189901844) (lf 2007157) (lf 2007157)) (node (lf 9060728872) (lf 8781695125257353756746) (lf 9060728872) (lf 9060728872)))) (node (node (node (lf 900799099506311300) (lf 954848888546983964) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 3154468903) (lf 109959619199048) (lf 3154468903) (lf 3154468903)) (node (lf 66526963769417) (lf 5460866824533992112136) (lf 66526963769417) (lf 66526963769417)) (node (lf 3293453) (lf 1044936278955327514) (lf 3293453) (lf 3293453))) (node (node (lf 936845489248239752) (lf 123151745187880) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12752076954) (lf 14227783764) (lf 12752076954) (lf 12752076954)) (node (lf 7181492323) (lf 972852292208869384) (lf 7181492323) (lf 7181492323)) (node (lf 3408193) (lf 8560081973902582349860) (lf 3408193) (lf 3408193))) (node (node (lf 51129505521685) (lf 8265060173910305767468) (lf 51129505521685) (lf 51129505521685)) (node (lf 56630151028807) (lf 16643981402) (lf 56630151028807) (lf 56630151028807)) (node (lf 61030211084363) (lf 936849886958714892) (lf 61030211084363) (lf 61030211084363)) (node (lf 3375481) (lf 122057602416688) (lf 3375481) (lf 3375481))) (node (node (lf 10846892702916925472774) (lf 1117009263874179124) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 14966989007) (lf 16442245152) (lf 14966989007) (lf 14966989007)) (node (lf 2040055) (lf 8559982887014198624278) (lf 2040055) (lf 2040055)) (lf 105562176995392)))) (node (node (node (node (lf 1204357) (lf 1026937272333533268) (lf 1204357) (lf 1204357)) (node (lf 1400875) (lf 15301640244) (lf 1400875) (lf 1400875)) (node (lf 123709085524113) (lf 101166210785318) (lf 123709085524113) (lf 123709085524113)) (node (lf 1711434936395595868) (lf 792716002487304214) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 112711552835717) (lf 900805694495195164) (lf 112711552835717) (lf 112711552835717)) (node (lf 35737416605713) (lf 954875276960628812) (lf 35737416605713) (lf 35737416605713)) (node (lf 6241869901) (lf 828744803935240200) (lf 6241869901) (lf 6241869901)) (node (lf 3195163) (lf 972868784883023904) (lf 3195163) (lf 3195163))) (node (node (lf 10182981046450943836164) (lf 116554273030184) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 175926223028256) (lf 126458065109076) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 828743704692031500) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 101166210400294) (lf 3342673) (lf 3342673))) (node (node (lf 4228112411) (lf 1035922479141044268) (lf 4228112411) (lf 4228112411)) (node (lf 99135754527527676485877768) (lf 16643981418) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13503516619794991923246) (lf 693635711173345300) (lf 13503516619794991923246) (lf 13503516619794991923246)) (node (lf 3506559) (lf 122059750834256) (lf 3506559) (lf 3506559)))) (node (node (node (lf 1409392645) (lf 123154631229530) (lf 1409392645) (lf 1409392645)) (node (lf 59926403915789) (lf 105560230510656) (lf 59926403915789) (lf 59926403915789)) (node (lf 1744981) (lf 1103509463866605616) (lf 1744981) (lf 1744981)) (node (lf 17249018081) (lf 7674755344256643710998) (lf 17249018081) (lf 17249018081))) (node (node (lf 1695889) (lf 8486457122796149047324) (lf 1695889) (lf 1695889)) (node (lf 1387172460461703204) (lf 1008918473160212556) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 15034212510) (lf 6125057697579801018376) (lf 15034212510) (lf 15034212510)) (node (lf 3309863) (lf 104458302767136) (lf 3309863) (lf 3309863))) (node (node (lf 1302679) (lf 1035951066443415592) (lf 1302679) (lf 1302679)) (node (lf 1728707) (lf 15033172054) (lf 1728707) (lf 1728707)) (node (lf 9076870068535266394278) (lf 7674539165976971395084) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3490139) (lf 8781587019075087368230) (lf 3490139) (lf 3490139))) (node (node (lf 87046201075363972919820304) (lf 94566456573996) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 927853687049044106) (lf 1103496267042521096) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 1007699) (lf 7674593213570546450452) (lf 1007699) (lf 1007699)) (node (lf 109960223064104) (lf 122059749982278) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 319495) (lf 15436177510) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 918844283602698312) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104419557713788998) (lf 1103500669518282826) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3449251) (lf 1044919782924877850) (lf 3449251) (lf 3449251))) (node (node (lf 2214731785) (lf 125354795368476) (lf 2214731785) (lf 2214731785)) (node (lf 135252682260630) (lf 9150621000632472748108) (lf 135252682260630) (lf 135252682260630)) (node (lf 141302345490649) (lf 792708305905909768) (lf 141302345490649) (lf 141302345490649)) (node (lf 3309873) (lf 7969741127546529169444) (lf 3309873) (lf 3309873))) (node (node (lf 118759605043336) (lf 1008900880973856812) (lf 118759605043336) (lf 118759605043336)) (node (lf 14295867525) (lf 123152416637018) (lf 14295867525) (lf 14295867525)) (node (lf 13282128667113555558440) (lf 999890386136907788) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3309929) (lf 855785096081817648) (lf 3309929) (lf 3309929))) (node (node (lf 55528894308389) (lf 1026932871938015284) (lf 55528894308389) (lf 55528894308389)) (node (lf 130306155323533) (lf 1103473178103300116) (lf 130306155323533) (lf 130306155323533)) (node (lf 958517) (lf 1044916484390305812) (lf 958517) (lf 958517)) (node (lf 94567329153068) (lf 8781695128555888640080) (lf 94567329153068) (lf 94567329153068)))) (node (node (node (lf 352267) (lf 1116978477548240924) (lf 352267) (lf 352267)) (node (lf 7449468967) (lf 8412724213885960978504) (lf 7449468967) (lf 7449468967)) (node (lf 15101272277) (lf 828739306377019400) (lf 15101272277) (lf 15101272277)) (node (lf 3244303) (lf 1044919782925189146) (lf 3244303) (lf 3244303))) (node (node (lf 3422724115) (lf 900825483422728232) (lf 3422724115) (lf 3422724115)) (node (lf 12953559213) (lf 1026937269984641108) (lf 12953559213) (lf 12953559213)) (node (lf 15369789603) (lf 999910177078067208) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 1044936279626416164) (lf 3547567) (lf 3547567))) (node (node (lf 86322065875085) (lf 9150503889449974857772) (lf 86322065875085) (lf 86322065875085)) (node (lf 98530627489893313900199942) (lf 126458870415456) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 109412288176133265261412394) (lf 999903580276637708) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3473785) (lf 7969930285327948841008) (lf 3473785) (lf 3473785))) (node (node (lf 11745419427) (lf 125351037157428) (lf 11745419427) (lf 11745419427)) (node (lf 16040845519) (lf 16443490336) (lf 16040845519) (lf 16040845519)) (node (lf 1693419988264583272) (lf 82468069965846) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1035937874518523976))))) (node (node (node (node (node (lf 286725) (lf 109960223506504) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 8456421428) (lf 22542605918217) (lf 22542605918217)) (node (lf 53331750363153) (lf 134702523777060) (lf 53331750363153) (lf 53331750363153)) (node (lf 136904835801273) (lf 7674584207470803320854) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 1663115) (lf 9150359765465805717532) (lf 1663115) (lf 1663115)) (node (lf 16040468655) (lf 1008916276150272072) (lf 16040468655) (lf 16040468655)) (node (lf 16711950553) (lf 666607513789169672) (lf 16711950553) (lf 16711950553)) (node (lf 3195157) (lf 747687700647411744) (lf 3195157) (lf 3195157))) (node (node (lf 10403094675) (lf 954873077803057192) (lf 10403094675) (lf 10403094675)) (node (lf 69823350956063) (lf 116556688998484) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678076773038304280612) (lf 8560262102494514708488) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293511) (lf 7969930278730879074340) (lf 3293511) (lf 3293511))) (node (node (lf 846763051944411276) (lf 954857686116761644) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 48933703852103) (lf 15033417824) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315742765) (lf 999910177346502668) (lf 7315742765) (lf 7315742765)) (node (lf 3375485) (lf 8781623053369664536624) (lf 3375485) (lf 3375485)))) (node (node (node (lf 1597575) (lf 116557293273172) (lf 1597575) (lf 1597575)) (node (lf 11745468587) (lf 136347495776308) (lf 11745468587) (lf 11745468587)) (node (lf 1008921229322158224) (lf 1103496269055787046) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2007277) (lf 101165136658454) (lf 2007277) (lf 2007277))) (node (node (lf 253969) (lf 8265060165114212745244) (lf 253969) (lf 253969)) (node (lf 106114751783085) (lf 954875278302806092) (lf 106114751783085) (lf 106114751783085)) (node (lf 6241820749) (lf 693629111553441800) (lf 6241820749) (lf 6241820749)) (node (lf 3522845) (lf 101166881308704) (lf 3522845) (lf 3522845))) (node (node (lf 14295474325) (lf 116556688949288) (lf 14295474325) (lf 14295474325)) (node (lf 106115557171377) (lf 136353669906516) (lf 106115557171377) (lf 106115557171377)) (node (lf 56631493189671) (lf 7969660049559096819724) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490133) (lf 1044936279760633894) (lf 3490133) (lf 3490133))) (node (node (lf 14966579351) (lf 1008900881645305900) (lf 14966579351) (lf 14966579351)) (node (lf 14564270217) (lf 1103458883646619656) (lf 14564270217) (lf 14564270217)) (node (lf 16040706222) (lf 101165002129428) (lf 16040706222) (lf 16040706222)) (node (lf 123154362793995) (lf 130856783380590) (lf 123154362793995) (lf 123154362793995)))) (node (node (node (lf 11074084997) (lf 9060728922) (lf 11074084997) (lf 11074084997)) (node (lf 97318390292645) (lf 125357211287616) (lf 97318390292645) (lf 97318390292645)) (node (lf 12544308438262509879316) (lf 134705745166440) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3187075) (lf 8560226081394077073430) (lf 3187075) (lf 3187075))) (node (node (lf 1433735) (lf 85767947468828) (lf 1433735) (lf 1433735)) (node (lf 12819308695) (lf 1117004865827717196) (lf 12819308695) (lf 12819308695)) (node (lf 53332555800657) (lf 8781388844198808289288) (lf 53332555800657) (lf 53332555800657)) (node (lf 3195179) (lf 14898741280) (lf 3195179) (lf 3195179))) (node (node (lf 14563860617) (lf 1117018059967332392) (lf 14563860617) (lf 14563860617)) (node (lf 15369576643) (lf 15301640278) (lf 15369576643) (lf 15369576643)) (node (lf 1908841) (lf 76970511826956) (lf 1908841) (lf 1908841)) (node (lf 3490145) (lf 8781695105466144456742) (lf 3490145) (lf 3490145))) (node (node (lf 2886000675) (lf 918844280247222324) (lf 2886000675) (lf 2886000675)) (node (lf 44535388921869) (lf 666609718516678668) (lf 44535388921869) (lf 44535388921869)) (node (lf 111830139851395718072385586) (lf 828759098391920660) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (node (lf 123154362794024) (lf 127558247841862) (lf 123154362794024) (lf 123154362794024)))) (node (node (node (lf 40134925950981) (lf 9329164394) (lf 40134925950981) (lf 40134925950981)) (node (lf 8707709974640019669132) (lf 116561655005256) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 66526426882133) (lf 134705074274384) (lf 66526426882133) (lf 66526426882133)) (node (lf 3227913) (lf 7969741122048971030554) (lf 3227913) (lf 3227913))) (node (node (lf 5436219409) (lf 10470015004) (lf 5436219409) (lf 5436219409)) (node (lf 12819341467) (lf 13691240524) (lf 12819341467) (lf 12819341467)) (node (lf 1153045214564942040) (lf 909828288926007304) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3506485) (lf 8560054952304818077732) (lf 3506485) (lf 3506485))) (node (node (lf 10537361555) (lf 900814489246040108) (lf 10537361555) (lf 10537361555)) (node (lf 1026932878649868420) (lf 15301640282) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 136904835899593) (lf 828759097855049740) (lf 136904835899593) (lf 136904835899593)) (node (lf 3244399) (lf 122058140155952) (lf 3244399) (lf 3244399))) (node (node (lf 94569074278532) (lf 116554004594740) (lf 94569074278532) (lf 94569074278532)) (node (lf 5436465227) (lf 1103472078725873686) (lf 5436465227) (lf 5436465227)) (node (lf 8523817079) (lf 8560262109091584475156) (lf 8523817079) (lf 8523817079)) (lf 425995)))) (node (node (node (node (lf 548875) (lf 1008918476045942860) (lf 548875) (lf 548875)) (node (lf 57727112241161) (lf 136347495645236) (lf 57727112241161) (lf 57727112241161)) (node (lf 12396644407632502259728) (lf 1103496268921569316) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 9187586568371679461560) (lf 747680006213517334) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 81000833945388945089052676) (lf 85767947190300) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 126457259802696) (lf 12819226791) (lf 12819226791)) (node (lf 12765696388745191374874) (lf 999880490263674888) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3162391) (lf 855774093314916384) (lf 3162391) (lf 3162391))) (node (node (lf 14161240211) (lf 112155958018088) (lf 14161240211) (lf 14161240211)) (node (lf 12953575583) (lf 9150593983432754987092) (lf 12953575583) (lf 12953575583)) (node (lf 15638241507) (lf 5534689831825006821388) (lf 15638241507) (lf 15638241507)) (node (lf 3195211) (lf 828755801064947750) (lf 3195211) (lf 3195211))) (node (node (lf 8117414155484147122316) (lf 94564040491052) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 48933166964745) (lf 125352782151780) (lf 48933166964745) (lf 48933166964745)) (node (lf 15906676941) (lf 999917873928011788) (lf 15906676941) (lf 15906676941)) (node (lf 3473789) (lf 118759604551750) (lf 3473789) (lf 3473789)))) (node (node (node (lf 1597587) (lf 123154362794070) (lf 1597587) (lf 1597587)) (node (lf 1417261) (lf 136347898544180) (lf 1417261) (lf 1417261)) (node (lf 6107603027) (lf 1103509463463952426) (lf 6107603027) (lf 6107603027)) (node (lf 1941693) (lf 1071957876451164182) (lf 1941693) (lf 1941693))) (node (node (lf 647199) (lf 112160655638556) (lf 647199) (lf 647199)) (node (lf 97318457409680) (lf 112156226535500) (lf 97318457409680) (lf 97318457409680)) (node (lf 15101305037) (lf 101164196823048) (lf 15101305037) (lf 15101305037)) (node (lf 3277089) (lf 1044931877552914464) (lf 3277089) (lf 3277089))) (node (node (lf 1237015) (lf 7114244136) (lf 1237015) (lf 1237015)) (node (lf 1153027620231151800) (lf 125351037190230) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 128108608643239) (lf 7674521151578461880332) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424599) (lf 936839987327451174) (lf 3424599) (lf 3424599))) (node (node (lf 53330676293663) (lf 125355869110316) (lf 53330676293663) (lf 53330676293663)) (node (lf 128107668906121) (lf 1103472077786349576) (lf 128107668906121) (lf 128107668906121)) (node (lf 958563) (lf 122055723057172) (lf 958563) (lf 958563)) (node (lf 85770967367708) (lf 7674755366246876266558) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 1155205) (lf 15033171979) (lf 1155205) (lf 1155205)) (node (lf 95119232770189) (lf 136352327729216) (lf 95119232770189) (lf 95119232770189)) (node (lf 14832836821) (lf 134703730999366) (lf 14832836821) (lf 14832836821)) (node (lf 3260675) (lf 8781695096670051434518) (lf 3260675) (lf 3260675))) (node (node (lf 1695919) (lf 85769021210652) (lf 1695919) (lf 1695919)) (node (lf 12819161239) (lf 123158993305676) (lf 12819161239) (lf 12819161239)) (node (lf 1585320401323098144) (lf 7674593206973476683784) (lf 1585320401323098144) (lf 1585320401323098144)) (node (lf 3440941) (lf 1044949469739221024) (lf 3440941) (lf 3440941))) (node (node (lf 14564139157) (lf 136347495776296) (lf 14564139157) (lf 14564139157)) (node (lf 14295867593) (lf 126452293746774) (lf 14295867593) (lf 14295867593)) (node (lf 66527500755017) (lf 6493992581253686394892) (lf 66527500755017) (lf 66527500755017)) (node (lf 3391845) (lf 122058140106794) (lf 3391845) (lf 3391845))) (node (node (lf 11476983971) (lf 13422362676) (lf 11476983971) (lf 11476983971)) (node (lf 12249124504285802504204) (lf 1103478675124649996) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 2023635) (lf 122058139926548) (lf 2023635) (lf 2023635)) (node (lf 327691) (lf 8560226109981379395658) (lf 327691) (lf 327691)))) (node (node (node (lf 9740205152083120300038) (lf 1106046) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 3288719399) (lf 109958277021768) (lf 3288719399) (lf 3288719399)) (node (lf 53332287332425) (lf 1044953869060997208) (lf 53332287332425) (lf 53332287332425)) (node (lf 3178765) (lf 101165405093914) (lf 3178765) (lf 3178765))) (node (node (lf 11879456905) (lf 1116987273641295912) (lf 11879456905) (lf 11879456905)) (node (lf 12752224410) (lf 1026937269984608340) (lf 12752224410) (lf 12752224410)) (node (lf 1859683) (lf 1044936277747367944) (lf 1859683) (lf 1859683)) (node (lf 3309887) (lf 7453277329477995986980) (lf 3309887) (lf 3309887))) (node (node (lf 18143888236557) (lf 7822338316140471222316) (lf 18143888236557) (lf 18143888236557)) (node (lf 47833655337027) (lf 868442) (lf 47833655337027) (lf 47833655337027)) (node (lf 1117020816129425608) (lf 999895883695128588) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3391859) (lf 7674701315354766327856) (lf 3391859) (lf 3391859))) (node (node (lf 1026915284114751620) (lf 1035944469373550644) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 7449731147) (lf 134700509741082) (lf 7449731147) (lf 7449731147)) (node (lf 8523800663) (lf 7010456384819777716246) (lf 8523800663) (lf 8523800663)) (lf 12886007872)))) (node (node (node (node (lf 77978150488493595035746308) (lf 116554004594699) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128457) (lf 1117015860944044084) (lf 57727649128457) (lf 57727649128457)) (node (lf 123709085556937) (lf 1044925281758674980) (lf 123709085556937) (lf 123709085556937)) (node (lf 1007725) (lf 7674611229068567592982) (lf 1007725) (lf 1007725))) (node (node (lf 112710479126669) (lf 7527172387765978988572) (lf 112710479126669) (lf 112710479126669)) (node (lf 35737416622125) (lf 136352864600136) (lf 35737416622125) (lf 35737416622125)) (node (lf 1810525) (lf 6051207670890045292552) (lf 1810525) (lf 1810525)) (node (lf 3293463) (lf 101166210138144) (lf 3293463) (lf 3293463))) (node (node (lf 46732801187861) (lf 13690830888) (lf 46732801187861) (lf 46732801187861)) (node (lf 1581121) (lf 9150611997831264501844) (lf 1581121) (lf 1581121)) (node (lf 15638241445) (lf 6124985642184786214924) (lf 15638241445) (lf 15638241445)) (node (lf 3211601) (lf 7969786164642314584102) (lf 3211601) (lf 3211601))) (node (node (lf 2214846487) (lf 11543429164) (lf 2214846487) (lf 2214846487)) (node (lf 57729796874249) (lf 136354877866086) (lf 57729796874249) (lf 57729796874249)) (node (lf 1957999) (lf 8559964871516177481748) (lf 1957999) (lf 1957999)) (node (lf 3383707) (lf 122059348181066) (lf 3383707) (lf 3383707)))) (node (node (node (lf 872488965) (lf 704523) (lf 872488965) (lf 872488965)) (node (lf 26941055082509) (lf 918839885556187200) (lf 26941055082509) (lf 26941055082509)) (node (lf 14295916739) (lf 1103492971191943216) (lf 14295916739) (lf 14295916739)) (node (lf 14093884496544902529086) (lf 972859988790263830) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1187975) (lf 954848888949997596) (lf 1187975) (lf 1187975)) (node (lf 3557187619) (lf 13690912844) (lf 3557187619) (lf 3557187619)) (node (lf 14832738461) (lf 122054917750792) (lf 14832738461) (lf 14832738461)) (node (lf 3162407) (lf 118759604551712) (lf 3162407) (lf 3162407))) (node (node (lf 1252047977422446598) (lf 126450683035688) (lf 1252047977422446598) (lf 1252047977422446598)) (node (lf 1597507) (lf 1026943867054456918) (lf 1597507) (lf 1597507)) (node (lf 131407143526567) (lf 828747003226963980) (lf 131407143526567) (lf 131407143526567)) (node (lf 3391835) (lf 7969930279830390702118) (lf 3391835) (lf 3391835))) (node (node (lf 53330676293649) (lf 1035922480751755308) (lf 53330676293649) (lf 53330676293649)) (node (lf 99740291179273090748661770) (lf 1103486371437723656) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974931) (lf 7674584206371291693076) (lf 974931) (lf 974931)) (node (lf 10469212171) (lf 8560262132181328658494) (lf 10469212171) (lf 10469212171)))) (node (node (node (lf 1105927) (lf 15301959780) (lf 1105927) (lf 1105927)) (node (lf 103915728511117) (lf 8265060189303468556360) (lf 103915728511117) (lf 103915728511117)) (node (lf 48934106488855) (lf 134705744511046) (lf 48934106488855) (lf 48934106488855)) (node (lf 3326211) (lf 84667093221402) (lf 3326211) (lf 3326211))) (node (node (lf 2214731789) (lf 85769021243420) (lf 2214731789) (lf 2214731789)) (node (lf 135252682408102) (lf 125358016593996) (lf 135252682408102) (lf 135252682408102)) (node (lf 123710025212121) (lf 828755799051681800) (lf 123710025212121) (lf 123710025212121)) (node (lf 3211569) (lf 828753601907441700) (lf 3211569) (lf 3211569))) (node (node (lf 118759605059732) (lf 900814488306352172) (lf 118759605059732) (lf 118759605059732)) (node (lf 14295834757) (lf 16643981398) (lf 14295834757) (lf 14295834757)) (node (lf 66527500738601) (lf 747674508655378444) (lf 66527500738601) (lf 66527500738601)) (node (lf 3539301) (lf 1044928579018211370) (lf 3539301) (lf 3539301))) (node (node (lf 1351717) (lf 112155958018100) (lf 1351717) (lf 1351717)) (node (lf 14832771277) (lf 1103500665357533196) (lf 14832771277) (lf 14832771277)) (node (lf 991349) (lf 936830091722801172) (lf 991349) (lf 991349)) (node (lf 900814492534374444) (lf 999917878491414608) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 1138699) (lf 85767678656540) (lf 1138699) (lf 1138699)) (node (lf 4228243499) (lf 109958277054536) (lf 4228243499) (lf 4228243499)) (node (lf 12691792317210438565960) (lf 5682227753418909384712) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 3326221) (lf 909811792090808346) (lf 3326221) (lf 3326221))) (node (node (lf 1204243) (lf 426024) (lf 1204243) (lf 1204243)) (node (lf 1581245) (lf 1117009263874195540) (lf 1581245) (lf 1581245)) (node (lf 7181459491) (lf 122054918062088) (lf 7181459491) (lf 7181459491)) (node (lf 3440961) (lf 101166076182564) (lf 3440961) (lf 3440961))) (node (node (lf 10478164982626875818004) (lf 8412634126500250615852) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 56630687899719) (lf 1032282) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 122058139861004) (lf 61030076604459) (lf 61030076604459)) (node (lf 3408249) (lf 1044931877553094704) (lf 3408249) (lf 3408249))) (node (node (lf 88859811084653856798556166) (lf 116556688949300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 16040730831) (lf 134703730999328) (lf 16040730831) (lf 16040730831)) (node (lf 2023655) (lf 765694402843901974) (lf 2023655) (lf 2023655)) (lf 109960223178824)))) (node (node (node (node (lf 1335429) (lf 1035944471588290644) (lf 1335429) (lf 1335429)) (node (lf 10994466657705893576714) (lf 1117018059967332404) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1008921229322191048) (lf 134702523793446) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 2105589) (lf 7674638250666331865110) (lf 2105589) (lf 2105589))) (node (node (lf 112711552966797) (lf 109961632350236) (lf 112711552966797) (lf 112711552966797)) (node (lf 91880723694654925561987088) (lf 954875277229064268) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6241869853) (lf 675614715594063880) (lf 6241869853) (lf 6241869853)) (node (lf 3244315) (lf 122056931065888) (lf 3244315) (lf 3244315))) (node (node (lf 10537312403) (lf 1008922871206674472) (lf 10537312403) (lf 10537312403)) (node (lf 175926222913568) (lf 1035944470984310868) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029942616135) (lf 7010429357724455305228) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375445) (lf 909828290939273254) (lf 3375445) (lf 3375445))) (node (node (lf 4228112407) (lf 94565114265644) (lf 4228112407) (lf 4228112407)) (node (lf 14564335817) (lf 1032298) (lf 14564335817) (lf 14564335817)) (node (lf 13503584176538181550126) (lf 7674539170375017906196) (lf 13503584176538181550126) (lf 13503584176538181550126)) (node (lf 3539327) (lf 1044949475108126800) (lf 3539327) (lf 3539327)))) (node (node (node (lf 2483134469) (lf 126452897726554) (lf 2483134469) (lf 2483134469)) (node (lf 11068532859376786292772) (lf 12885606464) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 51133264076821) (lf 1103512762401538096) (lf 51133264076821) (lf 51133264076821)) (node (lf 17249018049) (lf 999910178017591318) (lf 17249018049) (lf 17249018049))) (node (node (lf 1302667) (lf 954848890023739420) (lf 1302667) (lf 1302667)) (node (lf 1387172460461703188) (lf 1026932871938129996) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 123160269275294) (lf 6493992579054663139336) (lf 123160269275294) (lf 123160269275294)) (node (lf 3326247) (lf 972881979022753824) (lf 3326247) (lf 3326247))) (node (node (lf 10134659209) (lf 123152416636968) (lf 10134659209) (lf 10134659209)) (node (lf 1859779) (lf 1117015860944044118) (lf 1859779) (lf 1859779)) (node (lf 1071984270166999206) (lf 7969687071156861091852) (lf 1071984270166999206) (lf 1071984270166999206)) (node (lf 3318163) (lf 999917875672842278) (lf 3318163) (lf 3318163))) (node (node (lf 10625756967207516225552) (lf 136350985551916) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 113263389532298) (lf 1103500665089097736) (lf 113263389532298) (lf 113263389532298)) (node (lf 1007667) (lf 999890386673778708) (lf 1007667) (lf 1007667)) (node (lf 109960491499560) (lf 1044949469739221062) (lf 109960491499560) (lf 109960491499560)))) (node (node (node (lf 581639) (lf 1117019160485757030) (lf 581639) (lf 581639)) (node (lf 6936768500368374268044) (lf 954873077937373256) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 12618104419557713788950) (lf 134705074225226) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3514795) (lf 6493992588950267789338) (lf 3514795) (lf 3514795))) (node (node (lf 3288473609) (lf 9150611967044938924060) (lf 3288473609) (lf 3288473609)) (node (lf 1581241) (lf 13691076684) (lf 1581241) (lf 1581241)) (node (lf 141302345490641) (lf 7674638242969750470664) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326257) (lf 8560036937906308562980) (lf 3326257) (lf 3326257))) (node (node (lf 1269787) (lf 94565113954348) (lf 1269787) (lf 1269787)) (node (lf 15369609349) (lf 15033172058) (lf 15369609349) (lf 15369609349)) (node (lf 13282196222757367775272) (lf 828755799320117260) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3359083) (lf 101166881488944) (lf 3359083) (lf 3359083))) (node (node (lf 55528894341157) (lf 112157300195380) (lf 55528894341157) (lf 55528894341157)) (node (lf 14832738445) (lf 1103478675661520916) (lf 14832738445) (lf 14832738445)) (node (lf 2040053) (lf 7969930269934786052116) (lf 2040053) (lf 2040053)) (node (lf 105562176487476) (lf 1044957173837004888) (lf 105562176487476) (lf 105562176487476)))) (node (node (node (lf 614411) (lf 7527046286976412385308) (lf 614411) (lf 614411)) (node (lf 7449600047) (lf 8486511190180933402696) (lf 7449600047) (lf 7449600047)) (node (lf 14564368585) (lf 630578719320277000) (lf 14564368585) (lf 14564368585)) (node (lf 3260687) (lf 7674755346455666966554) (lf 3260687) (lf 3260687))) (node (node (lf 5570207763) (lf 105558888153128) (lf 5570207763) (lf 5570207763)) (node (lf 12953559197) (lf 1035944469373599828) (lf 12953559197) (lf 12953559197)) (node (lf 15504007363) (lf 7969930263337716285448) (lf 15504007363) (lf 15504007363)) (node (lf 3162439) (lf 1071957877390688292) (lf 3162439) (lf 3162439))) (node (node (lf 103914386186389) (lf 918828890439909420) (lf 103914386186389) (lf 103914386186389)) (node (lf 98531217785703672605851654) (lf 15033253984) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 109412288167125515646877738) (lf 936825693676290060) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (node (lf 3506553) (lf 8560226095687728234544) (lf 3506553) (lf 3506553))) (node (node (lf 15503515811) (lf 126450683002932) (lf 15503515811) (lf 15503515811)) (node (lf 1071978771065200842) (lf 134705744511008) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 1693419988264583256) (lf 936831191234117654) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 109960223342664))))) (node (node (node (node (node (lf 548869) (lf 112159246434380) (lf 548869) (lf 548869)) (node (lf 57727112241189) (lf 125351037190196) (lf 57727112241189) (lf 57727112241189)) (node (lf 101553310987325458780586000) (lf 1103486373316771876) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 9445854497302812360920) (lf 7969732112650693017622) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 1155085) (lf 918820090991247388) (lf 1155085) (lf 1155085)) (node (lf 11745452199) (lf 8486529204579442917448) (lf 11745452199) (lf 11745452199)) (node (lf 16711885001) (lf 6124985639985762959368) (lf 16711885001) (lf 16711885001)) (node (lf 3227925) (lf 765702099425329184) (lf 3227925) (lf 3227925))) (node (node (lf 14161191059) (lf 109956934729768) (lf 14161191059) (lf 14161191059)) (node (lf 1432179870104141854) (lf 8412724220483030745172) (lf 1432179870104141854) (lf 1432179870104141854)) (node (lf 13134604255219359170596) (lf 1044957168468295688) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3342663) (lf 8560226089090658467876) (lf 3342663) (lf 3342663))) (node (node (lf 990878240020267148) (lf 116559775957036) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874311) (lf 126459138850916) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315693645) (lf 7969930265536739541004) (lf 7315693645) (lf 7315693645)) (node (lf 3391869) (lf 8781695110963702595632) (lf 3391869) (lf 3391869)))) (node (node (node (lf 1204363) (lf 116556688949259) (lf 1204363) (lf 1204363)) (node (lf 11611234467) (lf 8456585268) (lf 11611234467) (lf 11611234467)) (node (lf 1008921229187940496) (lf 1103500667102363686) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 2007261) (lf 936849887629803542) (lf 2007261) (lf 2007261))) (node (node (lf 385041) (lf 8412634117704157593628) (lf 385041) (lf 385041)) (node (lf 106114751766673) (lf 116561923440716) (lf 106114751766673) (lf 106114751766673)) (node (lf 6241820701) (lf 828747002958528520) (lf 6241820701) (lf 6241820701)) (node (lf 3178785) (lf 96761721258016) (lf 3178785) (lf 3178785))) (node (node (lf 14295408773) (lf 6040502312) (lf 14295408773) (lf 14295408773)) (node (lf 141300197695665) (lf 14228111444) (lf 141300197695665) (lf 141300197695665)) (node (lf 61029808136231) (lf 999880490532110348) (lf 61029808136231) (lf 61029808136231)) (node (lf 3539285) (lf 1071957877524906022) (lf 3539285) (lf 3539285))) (node (node (lf 14966841503) (lf 123156845821996) (lf 14966841503) (lf 14966841503)) (node (lf 15638012041) (lf 666607519493423112) (lf 15638012041) (lf 15638012041)) (node (lf 131407076245678) (lf 81368558338068) (lf 131407076245678) (lf 131407076245678)) (node (lf 136348502523915) (lf 1071984267011932264) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 1122437) (lf 8456454155) (lf 1122437) (lf 1122437)) (node (lf 103915728511147) (lf 1035933475868033088) (lf 103915728511147) (lf 103915728511147)) (node (lf 12544308438262711230484) (lf 134702925660222) (lf 12544308438262711230484) (lf 12544308438262711230484)) (node (lf 3195139) (lf 999917874599100438) (lf 3195139) (lf 3195139))) (node (node (lf 1695879) (lf 1008892084881113116) (lf 1695879) (lf 1695879)) (node (lf 16577454265) (lf 112158642487372) (lf 16577454265) (lf 16577454265)) (node (lf 53332555735073) (lf 6494001586253917896712) (lf 53332555735073) (lf 53332555735073)) (node (lf 3244331) (lf 127550328717344) (lf 3244331) (lf 3244331))) (node (node (lf 14564139159) (lf 125352782102568) (lf 14564139159) (lf 14564139159)) (node (lf 14295867587) (lf 1117018059967332438) (lf 14295867587) (lf 14295867587)) (node (lf 66527500755045) (lf 936825693675978764) (lf 66527500755045) (lf 66527500755045)) (node (lf 3514795) (lf 792726997603581994) (lf 3514795) (lf 3514795))) (node (node (lf 11208532131) (lf 109956934729780) (lf 11208532131) (lf 11208532131)) (node (lf 59928820162573) (lf 1103463281961631756) (lf 59928820162573) (lf 59928820162573)) (node (lf 2023669) (lf 8560081965106489327636) (lf 2023669) (lf 2023669)) (node (lf 9329000488) (lf 130856782774342) (lf 9329000488) (lf 9329000488)))) (node (node (node (lf 9740061023700435124228) (lf 16644104312) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8707709976289488437388) (lf 9150539933640156676168) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 53332287348809) (lf 1103509466014089296) (lf 53332287348809) (lf 53332287348809)) (node (lf 3260681) (lf 8560054946807259938842) (lf 3260681) (lf 3260681))) (node (node (lf 9731940489) (lf 94564040146984) (lf 9731940489) (lf 9731940489)) (node (lf 12684976283) (lf 1117004866230616140) (lf 12684976283) (lf 12684976283)) (node (lf 1153045214564942032) (lf 936849886690279432) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 3522869) (lf 828759099465662500) (lf 3522869) (lf 3522869))) (node (node (lf 711654513434574986) (lf 900814490588217388) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 1026937276696379524) (lf 125352782102618) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 1117020816129425608) (lf 792710504929165324) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3285391) (lf 1044936280431722544) (lf 3285391) (lf 3285391))) (node (node (lf 125355869642914) (lf 116554273030196) (lf 125355869642914) (lf 125355869642914)) (node (lf 5436465223) (lf 1103478675795738646) (lf 5436465223) (lf 5436465223)) (node (lf 8121147495) (lf 1044957169273602068) (lf 8121147495) (lf 8121147495)) (lf 1138740)))) (node (node (node (node (lf 286739) (lf 13691314252) (lf 286739) (lf 286739)) (node (lf 26940786647049) (lf 8456454196) (lf 26940786647049) (lf 26940786647049)) (node (lf 114912858317001) (lf 1103500666968145956) (lf 114912858317001) (lf 114912858317001)) (node (lf 1040507) (lf 7674593214670058078230) (lf 1040507) (lf 1040507))) (node (node (lf 81000834017446539126980612) (lf 1116978477548339228) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 13422641224) (lf 16040452263) (lf 16040452263)) (node (lf 12765696388745191309338) (lf 8559955857719852957704) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3211543) (lf 90164651393056) (lf 3211543) (lf 3211543))) (node (node (lf 945840594210685075) (lf 112156226453544) (lf 945840594210685075) (lf 945840594210685075)) (node (lf 12953575583) (lf 1008922873220038740) (lf 12953575583) (lf 12953575583)) (node (lf 128108474425509) (lf 5682263784414951669772) (lf 128108474425509) (lf 128108474425509)) (node (lf 3457357) (lf 828759099599880230) (lf 3457357) (lf 3457357))) (node (node (lf 990895282651824268) (lf 1008900880974135340) (lf 990895282651824268) (lf 990895282651824268)) (node (lf 57729259986953) (lf 136354743648356) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906676909) (lf 675621312663830548) (lf 15906676909) (lf 15906676909)) (node (lf 3506557) (lf 14899675206) (lf 3506557) (lf 3506557)))) (node (node (node (lf 1597603) (lf 125353386082390) (lf 1597603) (lf 1597603)) (node (lf 26941055131685) (lf 109964048269376) (lf 26941055131685) (lf 26941055131685)) (node (lf 6107619411) (lf 134702523875376) (lf 6107619411) (lf 6107619411)) (node (lf 1810621) (lf 855766397270605846) (lf 1810621) (lf 1810621))) (node (node (lf 647215) (lf 9150503880653881835548) (lf 647215) (lf 647215)) (node (lf 864788446912544912) (lf 1008918473160179788) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 15101304989) (lf 74771488571400) (lf 15101304989) (lf 15101304989)) (node (lf 3326241) (lf 12348604448) (lf 3326241) (lf 3326241))) (node (node (lf 1252017190627065862) (lf 704552) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 1153027620231151792) (lf 7114276950) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 135805726957799) (lf 7969669056758351577100) (lf 135805726957799) (lf 135805726957799)) (node (lf 3490135) (lf 972868784883286054) (lf 3490135) (lf 3490135))) (node (node (lf 35736342732817) (lf 9150611975841031946284) (lf 35736342732817) (lf 35736342732817)) (node (lf 1044953874766045320) (lf 1103473177297993736) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 958547) (lf 6493992585651732906004) (lf 958547) (lf 958547)) (node (lf 85767946993675) (lf 8560199081786545356862) (lf 85767946993675) (lf 85767946993675)))) (node (node (node (lf 11074183301) (lf 1117015861950873696) (lf 11074183301) (lf 11074183301)) (node (lf 130303739125925) (lf 12885934144) (lf 130303739125925) (lf 130303739125925)) (node (lf 14564368533) (lf 134704133701702) (lf 14564368533) (lf 14564368533)) (node (lf 3285391) (lf 738675003700281370) (lf 3285391) (lf 3285391))) (node (node (lf 7600842271574581133446) (lf 10469687324) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 16577454231) (lf 9150593979034708475980) (lf 16577454231) (lf 16577454231)) (node (lf 1585320401323032608) (lf 999890385868472328) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 3457325) (lf 122060286918688) (lf 3457325) (lf 3457325))) (node (node (lf 14564139145) (lf 8456585256) (lf 14564139145) (lf 14564139145)) (node (lf 15369609417) (lf 868438) (lf 15369609417) (lf 15369609417)) (node (lf 66527500754985) (lf 7969732107153134878732) (lf 66527500754985) (lf 66527500754985)) (node (lf 3424613) (lf 1044936280029069354) (lf 3424613) (lf 3424613))) (node (node (lf 15235080355) (lf 1117002666804314164) (lf 15235080355) (lf 15235080355)) (node (lf 14027432139) (lf 134702523580428) (lf 14027432139) (lf 14027432139)) (node (lf 1859795) (lf 1044936278552674324) (lf 1859795) (lf 1859795)) (node (lf 1138728) (lf 999917878088761418) (lf 1138728) (lf 1138728)))) (node (node (node (lf 9731907717) (lf 1032203) (lf 9731907717) (lf 9731907717)) (node (lf 4228259887) (lf 13422477384) (lf 4228259887) (lf 4228259887)) (node (lf 66526963769429) (lf 134705745477736) (lf 66526963769429) (lf 66526963769429)) (node (lf 3195149) (lf 936849887898239002) (lf 3195149) (lf 3195149))) (node (node (lf 14026940553) (lf 94566456066088) (lf 14026940553) (lf 14026940553)) (node (lf 104466222497946) (lf 1035944469373567060) (lf 104466222497946) (lf 104466222497946)) (node (lf 6913040483) (lf 1071957875511640072) (lf 6913040483) (lf 6913040483)) (node (lf 3350935) (lf 7674638258362913259556) (lf 3350935) (lf 3350935))) (node (node (lf 15944730714125) (lf 918828887755554860) (lf 15944730714125) (lf 15944730714125)) (node (lf 56629748359235) (lf 136347495776346) (lf 56629748359235) (lf 56629748359235)) (node (lf 136355080093896) (lf 8560081960708442816524) (lf 136355080093896) (lf 136355080093896)) (node (lf 3506547) (lf 936845484885590064) (lf 3506547) (lf 3506547))) (node (node (lf 125355869642884) (lf 116555346772020) (lf 125355869642884) (lf 125355869642884)) (node (lf 7449731143) (lf 134701180551200) (lf 7449731143) (lf 7449731143)) (node (lf 7986798679) (lf 693636810684973078) (lf 7986798679) (lf 7986798679)) (lf 12885426187)))) (node (node (node (node (lf 1106053) (lf 116554273030155) (lf 1106053) (lf 1106053)) (node (lf 10920940892388331929636) (lf 123153758814260) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 114912724066449) (lf 1103512761596231716) (lf 114912724066449) (lf 114912724066449)) (node (lf 1007709) (lf 8560054944608236683286) (lf 1007709) (lf 1007709))) (node (node (lf 112711552868493) (lf 900805693153017884) (lf 112711552868493) (lf 112711552868493)) (node (lf 35737416622121) (lf 13422805064) (lf 35737416622121) (lf 35737416622121)) (node (lf 6510321755) (lf 6124994647185017716744) (lf 6510321755) (lf 6510321755)) (node (lf 3326231) (lf 91264163037216) (lf 3326231) (lf 3326231))) (node (node (lf 46732801122309) (lf 1117004865827602472) (lf 46732801122309) (lf 46732801122309)) (node (lf 35738356162593) (lf 1026937271729553492) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676901) (lf 6272559594774731063308) (lf 15906676901) (lf 15906676901)) (node (lf 3244369) (lf 8560081975002093977638) (lf 3244369) (lf 3244369))) (node (node (lf 4228128799) (lf 1116987273641639980) (lf 4228128799) (lf 4228128799)) (node (lf 57730333745161) (lf 15436071014) (lf 57730333745161) (lf 57730333745161)) (node (lf 69826438324327) (lf 8781325800401094754324) (lf 69826438324327) (lf 69826438324327)) (node (lf 3408255) (lf 1044946176573243466) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1409359877) (lf 136348502523990) (lf 1409359877) (lf 1409359877)) (node (lf 59926672416805) (lf 954868680159297600) (lf 59926672416805) (lf 59926672416805)) (node (lf 14295916691) (lf 1103496269726875696) (lf 14295916691) (lf 14295916691)) (node (lf 1720444884832141374) (lf 122055857586198) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 1302673) (lf 8265096193911231774748) (lf 1302673) (lf 1302673)) (node (lf 3557187603) (lf 1117004865827684428) (lf 3557187603) (lf 3557187603)) (node (lf 15034212558) (lf 1044909887320227848) (lf 15034212558) (lf 15034212558)) (node (lf 3227943) (lf 14899675168) (lf 3227943) (lf 3227943))) (node (node (lf 10256777031044682629126) (lf 7114276904) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 5033746499) (lf 1035951066443415638) (lf 5033746499) (lf 5033746499)) (node (lf 135805726941351) (lf 693631313126834188) (lf 135805726941351) (lf 135805726941351)) (node (lf 3440987) (lf 999913477626265638) (lf 3440987) (lf 3440987))) (node (node (lf 10625612834976808796176) (lf 11543593004) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 113813212455107) (lf 134699301781512) (lf 113813212455107) (lf 113813212455107)) (node (lf 974899) (lf 828753600833699860) (lf 974899) (lf 974899)) (node (lf 1116978478555529244) (lf 1044946171204288582) (lf 1116978478555529244) (lf 1116978478555529244)))) (node (node (node (lf 73735) (lf 15436144742) (lf 73735) (lf 73735)) (node (lf 130304007577741) (lf 918844282260521032) (lf 130304007577741) (lf 130304007577741)) (node (lf 47834326425623) (lf 134706147213382) (lf 47834326425623) (lf 47834326425623)) (node (lf 3350935) (lf 936833390257373210) (lf 3350935) (lf 3350935))) (node (node (lf 3288473613) (lf 10469720092) (lf 3288473613) (lf 3288473613)) (node (lf 135252682408086) (lf 1026932873683042380) (lf 135252682408086) (lf 135252682408086)) (node (lf 123710025212113) (lf 999892584891760648) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244337) (lf 747687702794911780) (lf 3244337) (lf 3244337))) (node (node (lf 972878684649324680) (lf 918828887084269612) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15369576581) (lf 1032278) (lf 15369576581) (lf 15369576581)) (node (lf 57731139051561) (lf 7674593209172499939340) (lf 57731139051561) (lf 57731139051561)) (node (lf 3457383) (lf 8560199070791429079082) (lf 3457383) (lf 3457383))) (node (node (lf 29140078370853) (lf 112156226453556) (lf 29140078370853) (lf 29140078370853)) (node (lf 15906513101) (lf 1103509461450686476) (lf 15906513101) (lf 15906513101)) (node (lf 958565) (lf 972858889278636052) (lf 958565) (lf 958565)) (node (lf 11543085067) (lf 8560262142076933308496) (lf 11543085067) (lf 11543085067)))) (node (node (node (lf 106507) (lf 85767947091996) (lf 106507) (lf 106507)) (node (lf 7449468971) (lf 13422510152) (lf 7449468971) (lf 7449468971)) (node (lf 123709622493385) (lf 630578716770140168) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162383) (lf 936833390257684506) (lf 3162383) (lf 3162383))) (node (node (lf 1543675923) (lf 136347495333928) (lf 1543675923) (lf 1543675923)) (node (lf 1548461) (lf 116556688965716) (lf 1548461) (lf 1548461)) (node (lf 15504023779) (lf 1044909887320539144) (lf 15504023779) (lf 15504023779)) (node (lf 3506497) (lf 936849888569327652) (lf 3506497) (lf 3506497))) (node (node (lf 10478164982626875817996) (lf 918828889097732140) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 56630687883331) (lf 125359358771296) (lf 56630687883331) (lf 56630687883331)) (node (lf 109412288176133265261609034) (lf 1044936278015803404) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (node (lf 3424633) (lf 7674755358550294872112) (lf 3424633) (lf 3424633))) (node (node (lf 10847144907794660253702) (lf 6040502324) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 14966972619) (lf 134704133701664) (lf 14966972619) (lf 14966972619)) (node (lf 2039929) (lf 792716001010778134) (lf 2039929) (lf 2039929)) (lf 109957203165195)))) (node (node (node (node (lf 1597573) (lf 116557293109332) (lf 1597573) (lf 1597573)) (node (lf 90068884478223274941366282) (lf 125352782102580) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8265082710607389065360) (lf 101166210834470) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2105581) (lf 7969786155846221561878) (lf 2105581) (lf 2105581))) (node (node (lf 6346382602072256233604) (lf 7822338307344378200092) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11215841098488869093392) (lf 8265096220299510841420) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 6510321749) (lf 7674521149379438624776) (lf 6510321749) (lf 6510321749)) (node (lf 3375389) (lf 1044926379994693664) (lf 3375389) (lf 3375389))) (node (node (lf 14295408787) (lf 1035944469373550632) (lf 14295408787) (lf 14295408787)) (node (lf 106115691421873) (lf 14227947604) (lf 106115691421873) (lf 106115691421873)) (node (lf 61029942616103) (lf 666609715362562060) (lf 61029942616103) (lf 61029942616103)) (node (lf 3391829) (lf 936849888703545382) (lf 3391829) (lf 3391829))) (node (node (lf 10671579287) (lf 11543461932) (lf 10671579287) (lf 10671579287)) (node (lf 15638077641) (lf 136347898544234) (lf 15638077641) (lf 15638077641)) (node (lf 16040902862) (lf 7969687075554907602964) (lf 16040902862) (lf 16040902862)) (node (lf 9060024331) (lf 122060287705176) (lf 9060024331) (lf 9060024331)))) (node (node (node (lf 2483200005) (lf 9060565082) (lf 2483200005) (lf 2483200005)) (node (lf 11068532859376786292748) (lf 105561572687936) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 12544308438262711230546) (lf 16443179078) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 17248821441) (lf 8560199059796312801302) (lf 17248821441) (lf 17248821441))) (node (node (lf 1433739) (lf 116558702215196) (lf 1433739) (lf 1433739)) (node (lf 11363716796102272647188) (lf 1035940071327088716) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 123160269275294) (lf 828752500516749320) (lf 123160269275294) (lf 123160269275294)) (node (lf 3408169) (lf 1044939574134423584) (lf 3408169) (lf 3408169))) (node (node (lf 12416376981) (lf 15033172008) (lf 12416376981) (lf 12416376981)) (node (lf 14161633475) (lf 123153758814294) (lf 14161633475) (lf 14161633475)) (node (lf 1108013067185963174) (lf 747674506507845644) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3375457) (lf 8560262118987189125158) (lf 3375457) (lf 3375457))) (node (node (lf 1335331) (lf 11543756844) (lf 1335331) (lf 1335331)) (node (lf 112163810721930) (lf 134705073684488) (lf 112163810721930) (lf 112163810721930)) (node (lf 811091) (lf 765693305211404308) (lf 811091) (lf 811091)) (node (lf 112159246352424) (lf 1071971067906097222) (lf 112159246352424) (lf 112159246352424)))) (node (node (node (lf 1122439) (lf 1106026) (lf 1122439) (lf 1122439)) (node (lf 8707709976289488486564) (lf 954873078205808712) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 1777753) (lf 1103509465611436106) (lf 1777753) (lf 1777753)) (node (lf 3383707) (lf 828753601236353050) (lf 3383707) (lf 3383707))) (node (node (lf 5435957257) (lf 126454307012636) (lf 5435957257) (lf 5435957257)) (node (lf 16711688377) (lf 1117004865827848268) (lf 16711688377) (lf 16711688377)) (node (lf 123709890961617) (lf 8560081958509419560968) (lf 123709890961617) (lf 123709890961617)) (node (lf 3391797) (lf 8781397866791225835556) (lf 3391797) (lf 3391797))) (node (node (lf 50029859676187) (lf 11543150636) (lf 50029859676187) (lf 50029859676187)) (node (lf 15369674885) (lf 1117015860944044122) (lf 15369674885) (lf 15369674885)) (node (lf 136904835916005) (lf 7453250294686092181516) (lf 136904835916005) (lf 136904835916005)) (node (lf 3391851) (lf 909828291610361904) (lf 3391851) (lf 3391851))) (node (node (lf 88255274378863047984037892) (lf 13690830900) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15906480269) (lf 134700107087892) (lf 15906480269) (lf 15906480269)) (node (lf 2007269) (lf 999913476418306068) (lf 2007269) (lf 2007269)) (node (lf 109960223064116) (lf 1071984269562069096) (lf 109960223064116) (lf 109960223064116)))) (node (node (node (lf 1155211) (lf 7822194192156302082076) (lf 1155211) (lf 1155211)) (node (lf 11879702699) (lf 1008916274808094792) (lf 11879702699) (lf 11879702699)) (node (lf 16711885013) (lf 7674476113383164837896) (lf 16711885013) (lf 16711885013)) (node (lf 3293455) (lf 7969930273233320935450) (lf 3293455) (lf 3293455))) (node (node (lf 1812127763) (lf 1008911876090232872) (lf 1812127763) (lf 1812127763)) (node (lf 12684992669) (lf 116555346821204) (lf 12684992669) (lf 12684992669)) (node (lf 15504007331) (lf 999913475612999688) (lf 15504007331) (lf 15504007331)) (node (lf 3211591) (lf 936838887815823396) (lf 3211591) (lf 3211591))) (node (node (lf 103914386186381) (lf 954857684774584364) (lf 103914386186381) (lf 103914386186381)) (node (lf 98531217821735768226848774) (lf 1117015860944126048) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1941613) (lf 122055186497548) (lf 1941613) (lf 1941613)) (node (lf 3539321) (lf 8781587024572645507120) (lf 3539321) (lf 3539321))) (node (node (lf 15503581351) (lf 7114244148) (lf 15503581351) (lf 15503581351)) (node (lf 1712209) (lf 1103473179177041956) (lf 1712209) (lf 1712209)) (node (lf 1693419988130267224) (lf 122055857274902) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 13422878792))))))
set_option maxRecDepth 524288 in
private def p30209 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbc1b4514f838e07aa8a6c1c703d1452e05b80bb0981452616e832ca28f0a2c2d4467d898606f2058c67d0161451624184eaa28710bc805514181e244fe1f980ce8d6b1ad4047513d850a0ac2344c7670d11193e02b864f016144ee1fc911e8c9f015c3275139845a0a7a89bc317036d44d6104907ea0c301ec09b46778162418433b51338dfa1982898c05700fa194c887512f87861082386c7830e1944b6041827f019d0ef604283bca257015c034800706f544a60749124878302141e051279292252c2cb8952a24b018c14080cea1eb021487a512381760334156512187f6447e14785a4a23b0fcc88dc4d9097944661fd84c0a21b44341e05117806a023a88ac0bb0561444e85886c68e0303741f58700a21f0f9402b8337221d444602b910f87120df2886c025019d442e14585a48d031a04058510980ae04c2380c215071e015c38046eb816219f43b386eb060d441e33b80b083df07bc0fa476d8f121db42e2510586020b6a881c057040a00e40335101819603242d250ffa1621b5a87ed07300d943ee06d820904da41fa87cc51b0b5143de18b82a2a1eb0ce41e050f38a6216a283fc05721421cf435d81f3001e001483f50a180ae19a434a90a0a1e308b415446c98e7a1b22877c0cd084943b60e482628e0f1bbc38350eb86420ac235ac6b5016143a60e481e48cf319e40585085816242140b050e7a16606da872c2c3065d438e02790b6a1c3015c069808b00d2437e8588670a1bb03fc09750db892e10bc24650d38192434a10ec07b043943162ea90c4a1b30a6418e50d780ae036c0ca81b7025e435634886aaa1a702dc15850cb81d2432a868c71b0dde19d2867c0e904a60aa2866c281056119ee03f80e904a619ea328c73d0ca1432e12982aca19317ec863c61b0eea1e243c346c18ed61b0232ec65d0e49109e21384cca18b17942fd50c38f2e1cd63c487348eef1de43bb467f8cfe02c2860c72f0e8e1e6a38fc7890e3d18de2f686368cb3196430d50bf87ea16923c9c7950f26419a85ec3fb0b4942ee1fa80ce8caf039c32b50b98522169285bc1c703c91b0e3c086c2a16b071429381f88d6f1dc435b50b38d5642c63b88664a15b016c10490aca12f0164097413780b202c484b8136a15f176c15d90650bf542b601b80668cdf1e0c33746d38da60a7a855c65f0c6d42962ea865f20cd19ee025809e8c9702c433d864b0d6e07da362c7830d89425602d90a48d6b19dc3c0866c8caf01fc020809e8ca71c1c05886570d01191635a86bb0c8a194c3308705212942a633d80b08e0302c433b867b0c8a192c3308701212b425403550a78ee21c02852c1c503e9428e07f9098a143019c001812ea13f011480e46d581160a7433787830da9427604283f1019d426e84b80b0a133193c05846918ee21a4284bc6910ee219ea327c64f0cf91b6e32986daa12b001c1be468d8f021a32849c1db12bd424602c803901b6423e0339073816241cc330469383b62cd2327c64f0d2604ba83dd07b0d6942360cc812ea1171e0435a508985ba0cca34dc7830d35421e1fb84c08dfb1e0437e50858d361e0c33c50838d4e06e2840c0b120e61a9a35cc6930ece1ae283fc12f00ce41f6346907b8f02198283cc6a90d0b1e0c342502b810a40aa83bc6530d7541d63cb875f8f121d7a0f7c6bb0162194c33f41e783ce00740f746d381621b4c839c7810ced41c6031828d038e0802837cff30bf141b600f802f03c940460239010a0d717ac31a865f8f26197c3c2c7850c3541a623589989feb17947fa41cf839e174232ec65d0ef9419e2f2902ea0cb1dd436fc7890dbd418e1498318a0c319143898408a0bf033425f505d8be6177431e82df0c15416e8168030a0b3132c38f87890e81415e0928188a05f183c31b46e1857a186c81786e08bfb17542fe47218ef21c8282ac71d0e671e5439950538e3a1ca63ca8728a0a31de4370504f85fa18c2826c2870455412e26584278eee1de43a1441d883a02ec21350498bb2118c215843ea08f006c0168362a08b0724178504385da0bc404181c9051208aa679d04319fa0e1c6795043872234041c58cf0a0830a7c35a87810da540fe17b82f0a07b02dc05d84b8a0770bec318439187220e1467b50398e0640de3b38692a06b03040638030a067175c28590318c361d3c817c7790f1540b60e585d0a0570fdc1e0502985ee26f2813c3fb019d40960838438a04712b41f050218be2183280fc02d0255407602f83ab00e5406e1f98424a033017c0768072a02f017c1d38072a02b0a142d3501389ba135c31844bb87e6109405b84bc8773021419c83b8896f12ec06584b6a023017c07783a100e53f9e1f984bc87730f3c1f883b88cb7186c18c87870f121bca32cc78b0cb61b843c386590eea3f9a807c4b505fe18c2806c4b50c61402e24d86130766160c24590098c361ccc3ca87848af7184c2c183b30af5401e2ea85fb0a0a40163ba874d8f121d32801c6130936162c800c23d0c361b3c3b5878c9fff184c24d83b309213ff624b848c9ff7041c08681889ff3104c20d80ce9fef17542f2860f0a7e150c2a285951feb17ec31a8ff38ee63fc63ca87929fdf04340b34feb9fd63fb6585846516753fae234846f15e53fa621a843700613f9e2fe85b705753f962c2894a9fc7125c7f0c613085e122a2fcc5d50bf1) (ReplayFast.packedGroup 6 0x48ee91d8332a47f3fc4319523d86020cb291dd14109d548e62778504a46f10ac2308440a45f10ac91752358c6e48ce26692318e8a1e6a917c4610c6e11043908798a45b12bc272522b8c7a18c2914c3fb0b4d0dae075842286c30d8400f836aa44f03ac05152258e4a1e2a911c497099948862c091f4a43f11a4266521d8ede1d742be521b8b9e1464029833b06c5484e23292130881486618082eca42f1d04265521589f600c2909c72524231df42fe520f8bca17f2906c4fb09f200c20bbc4a302ed482e1ff84caa41311bc21f520785ee18c28f9c49923e548160928452a40711948fd52018eba1dba8ffc61b0b6217f28fec1c9045547d603e807b23e947ee86385fc82ef01e403b81b302ed47e686d873723ef1ddc2fe51f589e215f28f9c42d092147c602d8705214e41dc8f7d0a9001607d28f6c01b03c946560db9195011547ae02680a0a3d3013c0f551e78cde1bfa8f2c21523c70cdc1c791e186fa477e899806aa3bb00ec02c80d523b204bc8edc68d0cd947660b8808aa3af09bc18b8306a3ab177c0f551d384de1bae18b86eaa3a312bc0c751cfa26601a28e6c0410141472e0108166a39314742cd44e98906138e274862109c5471e14182aca38b022c8ca81b8a38703b480bc047202d470618b819721cd46fe0ce9096a37b0ab406684208ca319440fa51bb81e20ab28dcc03900d546de2598630a10b01ec13a9084a36b41ec0fa51b385060c848d551b1a1c20d8a130c25704c146be18f82aea2e707048b99102a35b45ac04551ab81e20ac28d4c3250c61469e86f808ca34b1bbc20651a385f20bc28d0c2850551467e13b90a8a33b12c4318519b83360582186c30d019d450614181a72281409e0d39026a33313242035197837202348cac66f0d51464e0fa801306f946461fd917ca04f0a44813518f8d0e19c28c6d0b3037143ee85886870d2243ec034518b806a019a8c4c1b90d561a44097501d81de40728c3c4b108a5461601781eaa30713240dc518182621ae40fc464da06e19328bfc02f06c9420e3859082a2fb0a442d3517b89b210928bcc169025545de01181e4a2eb42c403551738cc2422c0f9426187b6028a12ec2610c5a09728b6d16d0cd945c628a8366a2df1cbc2e2516d8d1a45a28b5c0ff032644c63388691212d445e04591118ce242c4033510981d60f6405151078d92087a87dc11b08c604c287bc61b0df20c6a870c33d0676174285ac04b04b60f7c05150ab845a027a852c06720fa45a2848c68d212d407e24d87589ffb1e2c3a284ca8dab035c01e823500ee1b5235ac0770d6907be02d81ee8c97016c3254ff58c1e42aa679c051203d1c0603e87008f2b0fac898464580ba19123c8c19521211e3e13790f68f1b017485a47898c1e42923c3c07721c11e0e3078ff48f031514679412f832a04ba3bcc19522111dc60ca90fa8ed70f9c888476980ee445a3b3c04f03c90e461c9839080d7015c035406780ae019a034c05700d101b602b806c8afb18442be45798c2215e22bbc6110aed124e3098492891f184c247448b8c26122a283c5d70a0d14262eb850882c301e40b041f380b607ca047c077011d087e03d821e86fb01741be408b80ee022a1dac07d07690dee02e837a870301741c0437f80ba0dfa0fcc05b03f107d602d81f483ef016c0fb413180b204c2099c059026504d602c8134811b01dc046409180ee024215fc5db057d0af62ed82bc8583176c16044438bb2110a223c5d9088d11162ec84448883176422042bb8bb60aea111c07b044517ee2ea85fa8c67183c31944918c261242246c61309191d863098ffc8bff17542ff443f8bb210fa31ac60f0c6918e63078638844301ec110450b8bae142a281c5d70a0514162eb85048e5b1de4396474f8ef21d3a3acc7890f0d1b2e3c486ca8c931dc432447478ee21d62343c7710d0d1c2e3c091068c871e0432146fb8f021c2a37cc6fb0df11b9e37d86e68da31bec36846a58df61a923a2c7470e891cee3a3873a8e5f1d1c39747258e8e1c92388c7470e211a8e3a386a28ebb1dac3b047578ed61d5a387c76b0e1d1c263b587088ea31dac3a8471b8f2a1d72377c6ef0e351cf639e87688eb71cf43ad46b38e7a1aca398c7670e611ab63b386ac8c8f1e0c32346b18f061ac230dc7910c351e2e3c7861a8f0f1e1c30d476f8f1a186a32ac78b0c3517163b785c4802b195400a464d8c9a0052324c6490029191e32380148c87190c00a50e781b6015c873516981fe423602c908ca2cf12cc82b50db8c26436a31bc60f0c6d4136041904ca043177481040a380fe028a28cc5df0a310eee04283ba877f02141df420180c60802115c0830455181e2ee860688a7178422940a180fe028204fc07f013d01ce02f80728c131774304460d8bba1832305c5dd0c153fbe0408fee82cf02040b35019808a406284fc0ef213d439e8738066a2cb08b40f250ad87b21082367c76b0d9d199633287710dae43da0c3c0dd215906160c3862f0309437613780e1062e0a7286ac19b21ba43540db50dd8336016c86e51638a2a0d92376c71308150cc639e86ec86530cc431183288d331e0434c46bb80ee035c11a803d0115194600a86510d7504be07b812ea2c309948afc0e9056145760769158a2b700b41b4515985ba0ac28abc081034645028aac1db200d454e14082aca2a3)) (q (ReplayFast.packedGroup 6 0x4cf478282050fa14cf628a91e8a6774c5499486890706031c05a933c8a83111c6e586890706031c05a854126760e5c0a6933d884a3ee299dd315265205347e14541871a0e3c2238dcb0d120e0c06380b5029a10947eb44478d120e0c06380b5088e15041c784251bc14c8e36f82c08a831a241c180c7016a4c8a29ec5410b9614f2223c6890706031c05a8447264710946ea44478d120e0c1c69303088e4c8c98a8570a647018c6dd8545262a0d6428a8db5040a1f443df85ff0942412a223c38d07064c0c0318dbb219e36d41028446a60b009400b85e10bbe0d9a8b8c1951a19372e3448383018e02d48b884251b9545c6030805f02b20e0c98a9304a19f009400b9170888f111c3e0480f8306027a0bec021002e05f4095468987064c5402f880f0d12338c1c98f8d219e3724982c44f0911433e3448f029ee7046c21d84889e07018402f8e798222054272ac51526091a2640780c70186018434484b91c6d1a26407933b018e030c34484b91bb135fe01a913101191a261c19315080a100c40788212646122421d80c3004200dc07b93091d8a065463d8d7f0d1205a40b581671cf11a260318f31006e031408d86870d121aac33381b72206061c18a8f03219e3dca63dc17118f534de69b8e5502de351269bc17102d634da991c393018e030c991533b818e030c4108393029a4c8e25c9322a6731794319425584aa0aa284dc27921354ca62398467106d2086407805f261233d2407d315070a0e1c43385ff0eea1c7c4078821093e4124419480f8806203c994931507060d642b85329a6124ca299bd31509114cd62248488a667030c010900d02cd32963ba8c778dbe0aea63acc7518ee05bc6524c7582e205ac63a518f8e9a33960ee85890a1531ee046918f02351e8602f807700fa1e8463d83d319c9323e02f8c8f070e3222998c71f0e824cbe24f84cca3c3004c00291e09947018402f8ca3070e327265bc05f196e0e1c657531585c24c52963c589258d4cb602f806102a1479e8f3808ca657009400b851306cd4b362f982df25994ca602f8d071f8a0e5467a4d0787120e1c683532787123e3a992c58f0c614c8e02f8d0307123f02990c42b087d3b5e031805f19963b5c1078f10a63f018c02f83850726332a76cc06300be333476c820f1e254c7695c82baa63708243e5531985623dea98bd1ab1f013f1e8d58f729e87018402f8d031942115467a4f419f8e3d04798851d1e853f1e98b8fc50a3e3f1a98bc5210a4e3f7a91fd23f0e7d4c5603180610be60b6266fc20319bd490e17f92428f870dd43e15313896612d41b15311818a02d4158505388ba414c21f4cc180c6017c98893131db20834660531380c6017c103821319994c46031805f1a023ce41028f06a61f08241028ee6a61b018c985c4f70a7d4c2606380c309714c1e1048f5ca60b005c01181eaa607031c05a8424a54b18a4952512b8cce1c0c1c4912aa3af065c8eb46458c8a07d2980c5cf03a54bfe11592fd85ee0bb297dc27b03e945d620391750e2d4be674b83891d314bde1e983bca5eb027c051900d85f24032979c19901fe04c21a0c3410ba14bc613981f8a5df039c03952ed8eba1ce2923c2f5248d4bae030805f02a54ba603182010052033a973c7750e9a140a972c2f50c614b8e2f385f8a07718fc81d52e1886a0d9296fc5f30ad6181a96ec4f10a054aae2da85b725554b6e2f285f8a5b316fc284522f893e48ba96bc7110ea54b563b7870f07994b4e24b848aa5a30d141ab8030a2b7006c8ad52cf9e1a3c742ba8f26a59b18f430451b5a36a01aa7a7cf4f1aee08c47b352cb8e521172964c4850c154b1e0ec850aa4cb4994266464d8c9a04ba2e2c5c5258b1c9421f52c387663f8a6d2c4b507c136666d28d9902da346a960c12503194afe15e86e70efe17f295ec07f0106098c12e858f25394aee28292b98ea21b8a95bc2fd25294ad6088818c90ab1f3c2aa8854a56713c428252b18766122a957c42d08814ab61d9857ca557110415e92a98dce1c9a953c01900520792295c52b0ba14a968ea8264a5471dbc3a88502a543098c94fc0bf01660ac28f1c3eb23c54a7600c802903d54a6e90085788fb3218c2c287d8a53310941f05297806a01a486f8768a52b01fc04084af03154a4e32e84409a7705c40b58d3aa52302fc05982aca51f489421f4d4982de3522946c287039a0802945c28125054a2602680a2a50f16cc2df845a8477176c36f875904760b02835c60f0b0a165c835528583a21742941c1c704014a0691382ff014149fe25f927d816e108a93dc05b0382190a1f6c3ed066e149c1c05279842a3c9293bc0e90492028a93ac5eb0c6949ce13f82aca4e3154c546526f8a9a151c54447938f261dca936d0050bf549ae2788508a39f473c1bd50c3a18612328efc3e70712477c1bf5269806a499e1e2808c82c3066407f8160a4cb1d143c5526381060a2406752618772348292fc0f701fe343a92ec6470cc5444e889821ca4b708c40e2821ca4b314540f5525780a600c20e1c1c30466087292ac4fd24a717d42e85251817602e42d2524f87de14741be509b832a426c09a4447893e132c3a0871f088d49362bc924b8602086c17552498b6618ca159c25701d2028a155c2b301720aaa923c30905d549162cc8632a48712d404e818ea48328a447a85551435) (ReplayFast.packedGroup 6 0xe342238063004603741928e9b267a065476d8039041e019c33386ad037206f418b8f2905ee0b944078e6502da3562192d31b10710abe1c18c8284a30e0c982837309d60e0c26a8630848f1e8c644817d10720dcc123838319a9091e3d18c8902fa20e426e83730706018c03084d7072e3e3471a8f2f1d86314406d87a11f8613543188d9300460c941288f010072018c797820d018a02d403386610cc6422c35882af038208b412381df1ea615243b3c2732129094612887669b271dc47b8439782fa018402f815910720e5c3d08d931d8d135606380b509a9364e0308e3900c63ccc3b88f75018a02d48ac4d7f840a45ca3d0c0b50706031c21083c319121e8c0be883909ba135c1b98023260a4cf41eb83d90f4221243e54cfd846a44443b448498526082476b47a18c624b9403193111e223a9c6b38eeb01b600d488186630cde1da4046823302da3d1c1738e6889bb0dcc1c18fc107263eec3d084e486e7031431f8373109233f426e8fc699fb4c447b783931ee1212631f80c507120e3442484dd26223dea424d3171fa90dce1c180c7016a018c0308055004603744248389071e0e3467e82091afe3f547238fdd267a10847848ecf07860f6401c819506e636326bfc06109ba4d047654cfd9e7a137479a484980c633f479884dd109133f6136820919fa03746bf87711d8535fe1cb8d7f033a41fa6bfc63b0fa633843e84cfd80c238d471b839309ba38ca670c793218933562758451804a005c2288cad895a0d8a1b9c26d038208d41b9480f816a005c40743738d6a023c1b986710d6e07d2653c325235520e60be8839018e030c2604c8d832a06f241ccf4310651e86012801707aa11441b144d587ae10820becc890f46017c41c817d09b213520bec8390f46017c0be84d5829a33aa0bec7a3191220e46468d7f088e0e0c06280b500c6018402f84d509b633f40a6847b1992326c5d98cad192218c40be8ca701fe1e84139827904da33546708cd9048e46ba3d0c05f0706009400b836307861e840318cc919da433c65f81c101c6018464d819507ce031405a80550e1604dc3538375037a07bc18a8203056233626c7c0c5016a0ab267ec7a31072017c67e4d7f80be0e1c67ec14d19cd323641c87a300be0534671483999121e8c223838300c6018402a8025002e20e426c84d509b6323406d814d08f60d9c64885df0c6205f467e8f8b1c4e39bc78f838f00f203fc7ce90cf1dee00e40e091030cc21a34321836d0ef133f600b838301b6018c030802107120e547128f911e3606548678ef52206199c356917903713246012801706ce16341b14c8d829a3acc1c48eae907320e40a68eb6907320e40a68f8e90730e0c1c48c8d09be138423d80db00c2009400b836706c6177c2c683c307b218c40a6817d1ce238a46ba80ff033220e2646c14d1f353226223884a990f16dc15e484980c63cbc98f8f2c8f4b1e941c983951f851e967dc83971f791e8e223838300c6017c01280170f4636e46448c8d1baa0e546ed8cfd0f4a0d9428a8c868f4b111c3d1805f191232346ea83951bb637241c98dd70c0a33f442787a501be018c6dc80551afe0d644168c91109135fe02f8c89072a376c0318db90706433c643cc871b6533f63d1805f191232346ea83951bb60e4c6eb80df17be37640308d8f00c636e42238383016a009400b84d509b6369c0ca847b219e4cac1b38db30c62140401c81c1040a440c33186670d621ab40ef81b9045a05a404f8d1f02da08cc6cd82e71b7d32462f485f90eea1dcc3a68729250e116c2838431086600e40e0925d2205323e23d8362991b017c3d18dd900c2322e6428ba787064c0a3d1c383018e02d43d18389071e0e345d38de51bc245ec6f34ba78f46111c1c18ba726060e246458e551b69322e0318dbb190f08143e24ba787061e8c982838d0712111c05a806300c2009400b8ba7190e36446dd8ddd09aa136c6d480db032a11ec867932b06ce36d431885010072070410291030cc6199c35886ad03be06e41168169013e348c0b682331b3a0b9c6e04c8780c2017c642c4d902a52e9e98280611bc6377c6c984e11b5a320c1eb8ba726663682641c0c7016a10825d3c0ff032a036c1e183d91a4e20e60b68d7e8f47017c642805f00c6321c646806119060e0c012801702a6117c67e84d9090a11ec6458c8f070e0d9c28687a31922149c99485f50a851e8e02f806102a61364645847b0706323c012801706ce1434071838707ce121422f8c8300421e8c1ba932908724c223d1c59500be018c643806119062e9c02a87a3106e426c3c18838a653217440e883108ae1164221865d0bf14c2602f8ba90a5e174267ec05f26123232223c383018e02d402f84c30d12111c67e842519154c6638190a7206e42a4004813099fb130c98a93290d12111c1c180c7016a017c67e842519cd33f60a6844700be031c05a83830d12109467e4f0589e216042824cdf89ee1462668ccdf19a1372e3db81b30fe1150606280b50ae2163c1564447888e15040a68dca8a8315042a284470d120e0c011933b071a4cfc2ff877d0e8a134426584a3267a3c12873c27920fd3c1606380c5016a018c03084251c823cd478281950072081487383152632018c79a806126831dc4720533fa6760e342a084470d120e0c98a80c7016a018c01184251e6a))) (q (q (ReplayFast.packedGroup 6 0x19ce1e7842087b70c04169439b816a009400b80a106c605a45f44399846a022a183c39b02fa018c1cc8eaf1d2e0f6c75383071b1e095c33982531d1e081405a801701422fcc1c180c7088e1efc257841f0f8a100c76046739b1e095c5f983dd088d0c1e0308dfb01ee018c74b80370706009400b8d4501a60c1c33986710116023411683c3195e3a3c88186630d0a046c344c43b06c519ce1838d4501a601846fd80f700c63a5c01b838321621a1c033910302360834747843b219e3b1a183cd4501a601846fd80f700c63a5c01b80c5016a34dc3448ebb033a09e48df907f0d2a08141988e8f060e0c54154822d048a19cc7504689818a02d419082e91d4243c4339c0631d2e071413980d30706009400b821d0d8e1b24858867300ce440c3b4820d1d1e0f0c8b18ec687b705f403083991bf603dc0318e970736061c13686610d861a348df8ebb07b61a246a28d3705d2496c750468982fa0e6c1cc83db02d2018c74b81870cd21b6c136820901ba02d400b9139013d0f6e0308dfb01ee04440318e97030e198434691bf1d76198c35886850cde037401b8383023610ec1ed8ec1004a005c1b183c307b202346a243db80c63a5c10480dd070602d40128017072a3b1c867836306ce3a3c1e18501038202340ef8d45045a08bc1ee809f1d420ba417c8188873305f41cd80370706018c03080db07321eac39783db015602b40ca8e0d1c66386c344818704121984331866b21161a1437787a30876046c00781f28f47009400b83630786102a1edc39b02fa036c01b838300c601841ed8f2d1c663dbc07b81870412198432e868d09861de43d187b31f710f6e1cd817d01b600dc1c1806300c20e5434481b90d5642c4343806707b631f40c38e0d17da3cca63ec0611eea386c5f6d0cf01ee2fa621d811a8e5f1cbc3d0468989861a22397c38302fa0e6c3d58c7d072a1cbc1c98bed00c2009400b8be91c6a38e4302931308a131f63d58399073605f40308e3317db03dc988831521ad1cbe3d58399073605f406d811100c6018402f815102a62fb43978f2d1c6639dc63e8315064243547d44c7d80c238cc01b805518fa32263308c838d1a04ba63ec0611c66018c79680db018a02d48818eff0552094c11691ad1af91cbe39787b097db030c8e547b3832a03dc06d80370cc6199c34286ad023606e421d84c3266d1eae1cc839b02fa036c05a806300c2005c0b4817102d61eac7968e331afa39dc0ca809f045a1ecc33d82491dfe3d4488181c104e6444a3d9c0611c66018c7968f6f0f6644d23d5c02102d2030c0be839b02ce1eaa424c44d06c51ece136827904e63dac1748f468f5705ac0b480db016a018c0308055002e2fb469b8e611cda37bc050819507ba0f4c1ef8e75088e01f41f28e69030e09b4839472f88be11ec24287ab0f5a1edc21585e908b61cbc90847b18d121ec212ac32704a91e86781817c8e1302d400b817f19050e661cc819500c238dc0be805f0222322a1ccc383018e02d41cc842484ab031405a825487b7212476b82051dd50e661cd817d01b600dc08880b5002e329c35590b100ce0e6463e83db25021ecc06280b5002e008c92182ad03ca33521edcc7d2162036c01b838300c601843848e0d184203dc87d83db1e5d1c2606d805f02220e0c03091030e12054c1edc4df07b51c2600b802323aa30221ccc39b02fa036c01b86ab2162019c1ff811100c2017c3d091d11912054c22f84850f5a1edc2f485590bf21dec38483988f430e6c0be80db006e1aac85886a90cde0e0c06380b5193a1e84897808c99ab212476b91031dd532be00b9176995b031405a832705511e8631786290c5a03140318d711aaa061c3d08d66993b031405a806302e235540c382f505ee3272653c4c30736036c64481b8993b0aa46b34c89818605a4010817d18fa059c69b4c7d82d202d400b83d90141203e0b880d501190e6e0be811107364baa192c025002e0c921cdc80f0706009400b847b18fa32b41cd4c7d80be203c26d8cf4873705f402f880f098632bc1cd8cf101c632245db80b5002e18c464e816902e231f40508591013d32760be805f073633c40718061193a065440784c300aa4622644c05f00c232740ca80552312017c0b88c7d016a005c0b48c8385ee027a63dc171232d0e6e407817d02220e6c975848500be33dc43385590f950e6e0be805f00c204441cd8152907300ec06a8c7a8737151402f83ff19c6117c302839b0e121dec2ff8866901f0e0c06380b5084a017c67887b98d12212a3d1c46708d64c5442743db89c218c406380b507b610823d0c327235519768c6806689bb08d404744d78ef617fa228c541088f4c44193c32723510e5e32e85fe86e71b9c1604325895a12ac1b142e78bd217f2172c5fb20ca0af2128c06100be05620e1c38d07120e3c7eb417d87061e8c644817d10720dcc22881c309d60e0c228930506e6018402f84d50c6205640628ca6848f07140f741c382fa20e4123838d071e018c03081c31da23cfc72487711f05070e3d18c8902fa20e4123838d04a2018c03080230386387c708933d0412381c17b880f1a5e08d43dc41c38f4605f441c8247071a111c031802305ca3c54755933d01b6065477891030cc2199c36186ad03720bdc0318f15101e35ac0b68e6b05ce3d2413981c285cb1e8c0be8839048e) (ReplayFast.packedGroup 6 0x384c1b68e551c4238241049172855f136403082af1bfd0c963308066855f13641c182af00c21acc69842af81b600dc2618c7b07860aba0efc06100be005401284d919410096030801500be077c64f87a1060e328c1c18325260a130c030805f004a005c23d8c9306c6324486783c3192a0f742238c9887bb017c0308063192e07041f3826d04060f7407186ec87bb422c3e181f483bf0e0c1838015064a4c1403087a102fa03140318025002e008c01b8389071e391470786051bfa036c23d8367219e140470282050382440c33186b103be08b42288e1d045e08ac70a439b893210b421f42b38e3e1d042694255893210b438441878c663fcc2fe403f807631ea00ac72f02fa1e84183838300be009400b8187260a137c12a8015010e00fc3158621064a11341b19333096a31d43d8403f82fa0c1c39787a1030e137c12a8015010e0ffc1c1803f004a005c1b18c9107c100fe0be83070f421cbc0c384df04aa11ec410884a802b1cbc0c3806300be005463c838307ba017c0319305018e030c66784bf08f6136c64884d50c6100560be83070f421cbc0c384df04aa0e0c98280f700be0154159847b064a32441cd8cb1196e005403e8337219e111c1ba8ca9195600fc0e0820304da19421cdc30702fa1cbc3d0818709be09541598383004a005c23d836300aa0e6c34b812e87370c1c07183c309860f9c377840a802b0e0c1f380f7018e031402f8055196232dc03e8337219e32a401f81c1002a1c1c1f6838121f232e2159c30702fa1e84397818709be1ee412ac383004a005c12a836708f60acc06380c300be12e467f42b387060954012801706ce11ec15980c70186017c35984b919010ace00b8383004a0d941e180c7016a017c36484251965095607b838300be0154012801704aa00ec1598cb302e21b241e183630876046c6418682856709541c1839b07860d641c1805f0d9232d426c933684ab0e0c06380c300be0954359911b190109561c1805f196631fc2708cdd07ba017c982801719fe095498a848906b20acc223425587ba4c1423d84db1922095431844e1832a017c67c83eb00fa018c66680f700aa038427044df804a031c1e0437189be0dc2270c26d2131135631486230c5a02d400b82f725e90dc6270863086df03548ca436d818e031405a8605235615042128571055a137c2ef903a830f0e0c1b686b306e20db4183838f02fa00dc397838300c6061c74f8d3f1caa0e6c0698e8507861b1c749820f19f9061e1b6872f0f42061c1c1930509aa0e6c1ea8446830f0dc41b6872f060e05f40c380d301ba35020c3c38307360f0c06380b506de061c8bd8d4a8737031c05a8025002e323c20f4187830e198c33780370736023a1b7c38f006e03dc02a8d411d5a0dbc72a8e88873703dc0c386610d1a46fc331866f071e00dc02a836f011a08c40b7839b1caa396c75f82e91d450e6e7468e8705d2393a1b8c36d060e0e3c0be872f0f420e0c06380b500aa0e6c1b88425032a036c01b80f7004a005c26184d908f61acc1b183c318f6191c8df8d7b236635b2323c0db018a02d434890370d56199c0de9103062a0ac46b790cf1a990e6e06d836d02fa00dc3978383260611ec359872f09b2130c0ca817d0706018c012801706c60f0c63d8d5a86db0c1c0be872f0f4219743d987bf0f8a0db41c48063018e030c25c8f3686db036c1c18389260a01541b88be90c8e18141b6910310910db602a837107060e24982803701ee1984331868d0d0a1de41cd836d07be0f4c2238f771dde01f493d464781b60e3c1c4803701ee0e0c02a8cc11e0e019c0e086610cc61a2c34683d30ef23f341b6807d0c8d2fa602a837107060e24982838f016a395485a8f7d04a632b21b8c19501b603dc0c3820904da1984858868d21161de41ba837123dd1f161c4838f0f8a2fa472a8d8a97d305c406d803700aa005c011812f0d1e19bc8b2808a8f8b036c1c78389006e03dc031805517d21f1479c836f1e0d2fa61c480c7018612fc6c447c58c0a036c1c18389260a00dc07b81710f8a2fa403386630d0a3dca5f4c4511db11f1630280db07060e24982803701ee01541b787c5030e21262288eee8f8b0154644436f80ee0dba3dfc38307124c141c7803701ee018c02a8e991d9a1efc6a3807701a63954748836f83820dbc881836d24b91efe3df8e551d211efe0318e99006e015410281c10d160f7c1e984471d923aa403e833724ba061a1b7c1c1040a01dc06991030cc21a34845927b02620dbc05581f48f6705f418387a10e5e19743978383089a4cda384c71f087d19761c1832508f6130c1c18389071e1c2416e9311006e02d40318025002e3aa47be8f1301b606541b390cf0a023bbc102910303821974331816902e21ac46b490ab03bd1c2623d838f07120e0c384829300c6082479c90cf1db11c261c7838900c61c2479c87711d991c2623d8e5507064c1406e803700ce198c33784c307120e0c0318025002e0d8c64883c30f664be479b81950cba203c26d816b1aae18c43848e628f6703741c4826d0ee245cc74847ab887217423d1c17102d634f2397c17d02224baa364c03b01ee0654898880e8d67031c05a90ac8d1702d4012801706ca028c1cd8501045a1a2c35981de87bb009400b83dd10911b1e26a9305018e031405a91ab0842109415683d52075)) (q (ReplayFast.packedGroup 6 0xa6432d4f3595fa126c5514f31960a126c5554f2f8bba17cc2e84f2985ba0b5278acfe315e93c4e3c5873b1fc62bda783c58124da4b72781c42f15e93c067f189e49dff2b4c83a8eac9def16243ac4d3f893234fa777d2c50ea53b6e24c84a515793b6681892dc9daf126474346599dae17645b88a2713762e7c5c086130b12077423786589d4f1b9c7534ed78932127c5ad4ecd8b0e39d2765c46d087d3b2624c84a5158d3afe02983669d7716143c54eb38f363ab62cb85eb0c653aae2168e749d53076480342b98572204a753c5b705753a8e24c84a5093e2aea750c499093e2d8274fc465167d3a6e0ae82ee9d3307747074e978b8e172429c4e93a48e0c242f982df1cc93a460ed88ee8a530dd42a6846b0bfa1dec3ab852899f313cc2cb8cf89d1f14641ae92149d1b0c048314db59b6a2c1a744d2b905813a1e30785e51c3d24962aa89249d0b1c949904e778bea0b6273ac5d9251d39be5018637145939b61808ff49cd717f43ba8e698e9a204a732c24f05a9260e308896d1306160c7324341867e0d021b9c3730c3539963b7875d15a5398e232846f166925d62c0897495a713cc2cb857692af16142c1895693570bd418482ec92ef26ac2c4858712ed26ae4d5858b15a525d62c2858312e9398623788b7822a35c2452c8a51cc2227c25088b69cc3128c2548a9e914b129424f84a71149396e46084a9155139560d990f69c9f11bc6b84e438a8e4b8a6b8d2ab1ae138d604382669c4b1b9437387250c3616ec22243078b0e0c1a710c1151926111270fc5db23f5386e99887e49b6736cc5bc4e1186260baa707c61109e21604706d0310a0938260d98ece9c0f2d6c702c469165d37ee6a085fc9bcf154c4e64de38bda3fd26efd231099537762f291f69a030bec6804dd78baa175c50e4b3988e611ac59c4803802a200a6e4c0150ff937062ea85db0fd131f62f48c7c9b7f1cd490b4dbb81de01ca2d7c46f0b5e17fa20bc417019d36e62ee863b0c6136d62348aec9b6711845a347b182c6062a2d7c7750e3e48222d6c7b10b5a16bc2be8dada5da12423d8c78519561ccc3d84da183a2072428c4cb7996e1e626c9c46508e229b26c7c4651671362e232847114dd36262388a809af70b5c0cfc19f0212059a6b8c5fd192b1dd436f871f1929329665285fe995f183c6574c878eb219543ba9051190e17ea6b6c5bf195535a67f18b569aaf157c27b8d569acf06cc0bc4d5ba44a11126acc31305ad355e2f885389aab165c5464d4b8b2e2dea6a4c597163535162cb8a2094bb11a42398a5c9a834c8c3ba4391885a4b4a0e1c1c3072134fe21691f320aa10fa69ec11511a911462cb84509a6315548aa4ccd88563332697c7330e7d341600f81ea9a0317749154cfd8f2617f267cc3750a5133c696d85f90bd2281266ec63724624cba159c461022a06cc15987e499ab04b422e4ccd822a17a49094cc18dce0af265cca270c6e27fa65bc777218932d64718115164932ce82882bc996317542ec89f2995f1d643ba90c4995b11845a84cab8c224872654c2dd05a5329e0aa83a502a132462eb8c90994706cc0ba4ca18a8615a264fc105025532760d98a4c993311b4237846114e12fee63484c917f5325e2c08b12992318442c08c90992b1104649c5c305793246278921c991f183c645c5e523f5322686385fe9907217c2c08850990311bc2308a0298ff183c3088a2698fb11a48fd4c7b81be45d263cc3eb23c931d606a91c497db066c84244e181be1382183c547060d05f6070817c807f035401f4be98c4a4a925d3c0df22550a8e07282a29733036c0dc4a8b87e649fa543c0df23bd228e1f791c88f2b037c3ca44dd807a1372429c58125b921262a39270905b00ec8ec4493885e124a410c497091d087613a821c8f1f03843c7478d84ee1e323c3c0350f0d1e0e2ea878289ab014c26a44478346111a40cc1a302cd203e01d880e9027160493547e5893e48da3ebc0eb250109860758260825f0164097476981a61da23e2c04125dd1f0e0d18fee8f7f125c25088088f7303341dd47b38a4e19123d8c5bf09211e8e43087a30fc91e961fd828b019d1e8e2ed87a30c2215fc3eb876f00ee01ec367824103ae1f323d1c6110afe163c429920123e91e860ee82408f031734305472f8056006c0f546eda0fa01a2364c045216d1b1e1fc91468c8b478432246b3834e12fa358c1c525e11a1624c86848d171a2c5c4858715b91a2e2c1858115a91a1625384a511451a0e3d18d491cb1197625584528ca317bc2f485ed1731191e2fa84f70a71070e0e187808b4303b41584391838634041c88d048387070c3d2459f822a48ba2a0ca8b24de2a1a226c035089913861c984c90819137e0e0827903e5136e07391cc89ab091428a81e9839207a2269c5d121c212f627f803088a317948378632849f0734826424b8a2a014c0f485710496093c30083710c620f5420e444d81a6445a223c3f70979102e2cf80cd0b410f7614082008733013404f436d8b0e140a183c5e709de4b9c2fd41df83be2064234881283bf11bc232882c804b149c97d40158e5e009400a830703be0e0c06380b5084a0e2403080c7018612f472142af896a063a0efc05f002a01840128ba70f72327a0bec1710731009600a87a1060e05f401281df071e13641c1806300c20abc05580a51c96) (ReplayFast.packedGroup 6 0x574178821b195616cc2e082f90bb619543bb85fb0dc2151408889dd20852b465688e8708ca2aba751d06b0b2e13cc9264d8f97021bd439189731b1e3a1a6b6cd6d153e1bd493886130bb61c8c17c8ea307663c4c2ed82f920c93a8e30985db164617943c58ff50e760c04176815d21b62bc26b6c6f5154d2a7e37a8b0a8e473a8c54f470fa0b20e6a1e4c46d080610fc1e4870f0e450f2e1d983cb046635b4245527b88da3aaa825d04b0bf949c6938858b0b062612938caa50b0a25b2937d00924d549b64ab8eaa93bb18ac0c4495792ae27744ae526b885a1d8292ec42d1ffd48de00e802f06c548ae309861116b52a7e54f84a1092e2a7254fca9f09362be2912c5b51ce9410e6d090430a3148762ef84f724a51b3e30886cea0f341e437382bb0b7a16dc8fd5217885a12324b9d2170b0616144b952179596162c4d252118b7a0aea822c4fb09f247fa7e5c2f91b42163428c8349208a47fa77fcb1f0b0a261a6dfc6130c222bfa221c49916b90e5e1cb84429b4313ec8554d8985f20bb264cc2990631298603f80850166030494c4a5d885639d24e7ca61193229744e744d394f247fc010843909a529e6015843914f1134e2ef8a7909a640d403180c514cf16942a14a6194c236245334ad38b1a2b4c1a7835d06920be49238a83049e3ca42fa8dbf0ade36826dfd21723fd29865758b0d08d62982569c64122c52a0e04080292155299e54184631679273e57a846714cd1bd61ac8353139e107489c86f5096e2b4c50949cf86b20d4c37a8a131b7e271e4e3847308ce280a4e3c9cf08d2271a6dfd2111402277c5058a23139a0ecc2018dbe95a73bfc7e585f115a53f2e4ef8a0b144627341d98fca9dff277c5058a2314563bfc5105219a272277c5058a23158e28aa90bc0c50455485650086371455484e47a8559139932262ea8c8893bb162c4ee52118942125c4eb52098102020c17751ff85f200c40b290aa8fff00543ff51f79342436c4cb51f589f6074a370c5db0dc1124630987850e66436c2488a31076628ea8f0c6130c222dba83cc77f23fd415e13f822a9927046c83c81b896e31e143998ffe958f0ecc8324a798bbe13ec2e846f599261bd452dcb9d0b0a26fa37acc930dea176c25982f906b20d4c5b08a5b16e22b1c53c861108064b5404391ac94b7176c82b91f50c260d4c1ac876f0e1e478421784672016296a8fac3531526119c5a950578bb6184c1a9876f0f161c3c3a291f520ae47868f08359157147d61a9835915c247bc26550578c261e1439984b305f2415a8f9c6130f0a1ccc2599057a1b6057482b51e187660f242018a9694e711a42398a729b7f36fc7f151df822232ca649c359192644e689c85830b0a25e2851c0592145324e37a85db23be324c8f0835323e62cc42338a76a3e747cc250860f0f161d141a984cb080629da8f9c359158547862ed84970c1e0be43c290651fe20ecc756835915c62b6455a85ed0c6616546ab4c9386b21bd487c8b6d06a6183c2ed84b305f2186c3c286e70e6647848f792d5010e062c0c7815d0222324c24651ef88062a3a8f0c35915b9477e1a983590dea477c8f08ac30942183c2ed878b0e8a29dc2018473099547962798597249a49d28f0c4970bb60be483283b3191e11a42398a50a3bf179430785db21f219543bb8a6d0bf947665b68585133d47365cd85851379472e8e585830b0a25ea8e5c9b90b162b7a8e4d13b0c6d3a6e10d8e9aa38b157c30651bfa272160c56151af88d22ab27e5c4031f9546b6092818e9dff0ecc77f51a982ba0bb237ac6f516b93ca61848f288deb1bd45be519583ae0aea37ac359134e2b341d9849b0de946362c289a6a31307f429f517b89362aba8b1c5df0b1a4032569c4f70abe2b4a89dc3010d99419624b86110f0a1ccc3b7875d10424b4c0ae85bf0b6a15f47fa821b20c935a66b48b7495a7355c89d853e8deb18442ed85850f0a1ccc3b7875d0bbe2d745c28ad316f613dc2fa85d10852122a366c5f305f2458a11fc2f90d9a1bd418c830105d6063c10d8087047d45de2ed91768d9f183c3098b70857f176c32a876f20a21b3c15f8241010e4ad28bcc48720413aae3098eaaa2ef1d648bac6f3063945ce0d990d702f1386e2308e1aa2c70bac12790cea2ab127c24b8afea06707748194e65a48e0c247325147846a0b0289ccadd0b1626da89acb890aa62a3a898c15d135544be5c48589136d44ae2f48e1ea22f0ce41df4cb3996616c42de92bea2274314888d0070eea170463b51038b6e4c7204fc049013d43ee39d85870f1543e62508497158143de2e08508a1af176c35086a520a2186c2de82bc9947128c6514a6d88d211cc53650d58942125c55e50cf85c20b52863c1dd03b623a25afcb5f0936125c5674b5f96be128456250b78bea13fc2e850b583ba076c47650ad849e0baa83ac5cf0b9a41d2855c2f105da0a241154cb38baa32ca5b0cb61092e1284563509b8baa47ea5b0cad109362d8284ac40309954216564849b16b12cce2f28b32a0c716042789062966717a4599507583fa150a837c21b1955419618082eea0c7179482acd311265413621385fc9fe71d3c2844cb39c3e19542db8cb29f8f17f40ea8d409f7311ac59a4f739d12204a7b8d2bb05813dae18882ea9ea7160c5584f518e6e1e644108f47a0ce3cfe0ae92189e6f)))) (q (q (q (ReplayFast.packedGroup 6 0x1b3c2eb89c516fe125c804849721b6485c3b08af30852383a5bfc99f14162db459881dd09e21b3418086370f2e1d342844af9a47e1332504ce6d0d99271612085d702ba339436787850e6626365ba90db16ad09061e4824116fe0f241208b911436176c3668301197232b2120c3c915f20be425a85dd1ad228242f982e10d9a0bc44e283010436049423f818d0c1a021c2a28241136e175c96e8ad30e96125c7f8863713190afe0ee82be9413175c17c85dd0be60b8436689c5060211fc504860d0a8a4b743a58ff1242935a66b48a2a9c1f049423f84529ad30be425a85dd0be60b8417889c50436049423f818d0c1a021c2a28241137d339624b8b749973125c5b24cad9bc62d12504c6cf141232e424b865e96ff44bc2c289ac96570b843054af98b0244ba569c6111db109060ee8ce504821b443aa49d9893e2dfa4e8c1dd03b623aa20bc6130c222d8a207c40f082d25de976857692eb25d44bb49c5a1560bc4015802f08724a124e1c5d71c1d260e30885d912ab40c440947df8c223aea37ac5e923f1110e2ea8c8e87930f242218a1287930f241a784430dea27c417c85d924311b861fb83bc87931b8422186f513061f7c2af84430dea0f248b18601142627c45158a230556102c6a289cd08da3e144af89c3053223d23efc4431426110c37a89f107921b3c2218a0b093e10b43ef846d087e1c743999217262a057457c47df893e176422187df12aa272c57c858502ba49ba1e4c3c9088627144ec49c98e6612324e2c6f50792110c4e983c90886275c37a87230792110c4e2846d24d9271622189c48793110c37a82f907911cde23687368793284c1e189570e461b3c4e483c30e4627c41e189570e1e0f244e549c993ce27242ec846d0f163a144fb49838c7a458c50989df0e46260c4e6870f13e1260e39189e71392100c23689f70e6f416482443c987661764216906507922742387c40308da1c3a390c0d50cde20b2269c7370e420e6a221c6e109a64b3437084d308861bd431e91630e4615942af82f92272176c36787590f2e260c56985db195a2cac53b8ac7152d2cae2368b2a995b2c9c5638b009657100c2ed8ffc95a72c7c547927b16d9260e56e8ae51d5a2b624b6c46d08c229ba269c96d09a6260a4d9c3b31ad1260e4c184430bb61b844d986cf22721bd439187850e361e2c39d87590f2e0be4595815d15a62bf65ba91e516d52b4e5699065242e0ecc7568aa2936716344c1896d08861b8437a82f9208605744d982f915060d7436786f515fa32b45828845093e41147514cad892e2c9c75585f319592bf617c858d20860574541835d0d9e176c37a8eb31e261e1438d8afd1d464c548224ea38be63cbc2148cad1ce92bf64c08ea315f93c4e37a8f01893e2c02759c2f91506125c3c593150e76411424684291e5d2b4e86d8ab924ba2bda4c1c96d0886260c37044d38dc217c427b86f505f23cbc2698b2b02ca2b4c27b8f2f0be21bd490d861f1b430b843044a4985860baa269c2f9150613dc1ae834909a5260e37a91550d9e176c17c8a4922722cac3c5815d1305292617c858d208605742f986f522aa292477f91d9242e1cdc390839b195b117c586c2e10c1929268aa86cf0f16260e39d8b0d163d25b637a8cad0e462924370855f0886176c17c8f130c2244e43c5873b12da260c572925d16e9260e78a898a92db18443c5873b12da41ac8df496d9e2a260c4b683b3130132b637091630c061804524855f0aca110c37a82f9195a05746d08f00995b32b44d9c6191dfe296c8ec8585242e26cc39d8eb2995b18442ed8fcb093e1e2c39d8cad237f127c90b899e995b176c155906b149e254c6568a96a0d7184424f87850e361e2c39d8ea3242e2daa7e5c5db16fe261c78acb270c221e1438d8ea316352dfe24b8b009493292489c84430bb61bd458f8b7f1e27057417c8da10dc21bd47804a4988861bd437091630c062c7c300856514913c0617c90ab1e5e363e015802f0871292615589b71492252c5478cad853211b47b14b7f8d9e127c3c5873b093e2c3690b8b6c8887110c5be86f5161a2c2a595c5f3215629e60178a78961b176c5ae8acd085a402a54fcead16f5110e5c282f90b1a2a7c82186e1153e176c2218b7d0c2246343ac87970abe352c6c4830124ea2dea57cc4b50b1a0d3c1ae8a611f952b4e1a28438953f110c54f8b7d0bb648ac8c6878b0e76057490b8b5c8887110c54f4ad18eb21e5c31949ef87ee0eea370cad30dea1c8c3708cb112ae27bc50686f513ce31fc4ee89f693df1bd437089ef13e62b4c4f08cb1085a402c51249ef95a61b8437a8cb115f231fc37a872313de2b444ab89d307661e2c39d8f0093df1bd456889ee95f31bd439189e912ae31fc4ee89f88dc32b4c3708b730dea1c8c57c8b0d165610b42ed8b7f08c247848e5878b0e762adc1d9839096ff402c5674b2b995a2dfa4a6c9b905da0c0481785b7129a0aea586caf90dea1c8c8e58eaa929b075c4a64af98dea1c8c8f085db23961e2c39d8b0d16422aa41d98f148dc32b4c37086f50e4646fc57c8b2b08de46fc2ed86f50e462db4308922523f535b60e4905696571bd45804af9a4561bd457c85db13ba2caa370cad31ada1b84568c6f50e4644e42378eaa93bb17a490146e18dea1c8c30985db12e61e2c39d8d8f085a0be456883b31ffe) (ReplayFast.packedGroup 6 0x179469888e711e6126447489258b02184449a48f38b0213c482a48e79a6224723efc5810c22175c4d48a4311cd15e63948ff1085e1174817812d22090afe11f8a11047e256c15f85790bca0f2c4794579847e285a15fc23f047a285214dd0c108b908fe17c82bf047e125c14d87df08d215e449289930bca184c2eb8589129924962bc82bf0fbe11a45a94579857e1f7c14d823f092e0be42bc89550b0211cc23485d705f224944b2834d158e25ba4aac5e50b02184c2eb894d83ba3fd432a878b0602414439d82ed057605742e1848c8af3160415f87df08e611a422f829b047e125c30985d70af22534259861305f22594092834d22ce114c4b7815d08522dc24a6c581126b175c473c1dd12a91f7e3ef829b047e0afc1e488e68ec316243b048e7892e184c4738993138a44aa473c5d70b122dfa3efc29b047e0afc3ef8581092e3a1a3efc29b047e0afc2c084970c26239c2c087de91cf44ac4cc47df8bae2dfa3a7c42d0e231dd43b987351fe23d1c2464659929e436a1e5c4f10b02196214dc2bf11ce11a44ac89ff057e239c11f823d053613c42c08469092e184c2eb89c7069a1f7c32a89d50e221cec3a783cb0a110a6e15f88e7047a0a6a473c23f057e175c473895d0b12125c3098c8b144d249e2f28cfc91cf08fc15f89270b02175c17c88e70b02125c2eb91f31409249e2c0823f057e175c2bc88e7892e323a228c4d70a0908fe11f82bf079227145058b750bca11442348e0709e234c44934451a48e093c79485f508a226745b481dd09de151c72190050a0911462f284f11a62239c57081dd08a2266a473c5471269166631b8ddd0f310a6e2348c8113c908fe15f8a0b16ea179411f899d0b0213c4473423f929a0afc4bf84a1047e0a562348473235e0d34534423f92fe128450581dd0b122dd44a684b3057e179452085fd222637ec3ba87730efa1ddc2a981110dbe1d7c7f887290e8a08fc15d82950536170c5b692211662179431b845b26720c1418b805d0b3219dc268497f941607742c48b750c1e0afc2eb86550e9e3a1c4098e06929b0afc5ba85e50c1e282c4bf894d133a26042c0849f1c3d25364bf8f01129925fe234846f15d125362c48a3a924b11a4237897e91cf34c447347a1a5961dca3b0c5d703ba195431cc74f20a243dc15d42bf924a125c30981d1096608f44dc85d705f2253432a87850e6618e451a821b057e05748fb876103ba16fc7f942bf8bae184c3ac879705f20bb41808de3205e265c2db82be8c7308f449282f9129a125c30981d113721e840ae823d05f2253424b86131372175c32a87850e9e1ccc86d91f70c722d423d0c4b30bae0be417889c10436186c36887a1010e4b024a6c6131372175c5018a3114591bd623486f4924b08f45b946598aaa3aa22bcc1d10baa08f436789b30af219642c0876f0ea233944d18639141d15e64d985d513162c8c4fa89251d31074611e83c9171e08f45c1823d1372175c8f082f903a227044d08a31132d074611e89b90bae4784734849f0f0a1ccc30d86e70eb21e5c17c81d1173e28945b7921702ba25320e8c5d7047a47844dc8e69093e1e1438d87330eb21e5c17c8ba123ca260c5068ac513c22b6c2bc9217146a3a642fa859502ba093c2a2853b03a242aa506c23d1cd226e42eb91e1093e1e143b787510e6639b40ae92170c722832736c23d1cd22e844dc91e11cd9260e24f85d7158e260c0ee8a0c9cdb175c24f82f905e2086c3ac879705da0c0425a8ff50b6e0afc73749b98b1216044dc4e69847a2c926b4c3c916ed352e11e8b8e99cb11bc24f8eaa995b03942044b7f83ba41e226bc75109ad2d9e735843d1ee52c1611e8b8295c317e480292b29477175c8fd457d843615f211ec23d07922ddc11e8a3b16f92ac61808a3e949742b416a4a439d422c3a51fc5ed085e430c8174a3b847a1b341808b851426269c0ee8b3b0bda40bc504ce690f2d281e5ae8499161524ce488849b1265278e042910c93b7352c5c2424183ba090211ece93047926ce24f84971609253e0ae8188892348cc81742419d22258a11ec3c9048208f486a89750d9e253c4d9849113b6176c50d49db85f21d64563879723922d0a248c9751562276c2f6849093672b5c5c68b49143e10bc2ed900a929f2d9c59685ed140e12462ed8a08847b0f241208a3f092e175c4ba86cf05f212444f1894f158e186c3c286d10e6626cc4ff8a35043624b44c981dd047926ce24b85d70eb21e5c8e4494f892e175c36787850e66253c4dd92c31331253e24b85d70d9e1e14399861b0da226cc5138b5303ba436c0ae82f1129e086c11ec2990479278e4ba849713c6175c36789750eb21e5c51d4a31892e1e1439987590f2e28c251dd1c91569278e24b85d70d9e1dbc3a889e315c225f431cc1dd102512462eb86cf05f218e424884970bae0be456387590f0a28ec3cb8733146318dc79f90da8923125c2eb8a310bda10bc7fa8f3f092128fe1e4824116ea25d45bf4a35892e0bac178830102ba3fd42da87608c7328d451f8a432286292a120c3c9138a09022bcc5d90eb215e43cb92488af3125c3ac87850f2e1ccc38d8639242e15e41808e9a938b44bc2c2858113590906120815d0d9e0f244e28cad16ca2d142f690db0e761e6c89d902e995b2d245b390db092e1cec3c585db143d2716120815d096a)) (q (ReplayFast.packedGroup 6 0x16484c4a83832e474a4ffc05926311de60ca89fe84772e9c1c490370ef2004400191ce84732a0c30a8239047645d2541c7590caa1bcc8289147063929ee2eb8ef694e3132c918902e854b0a9c15280ce94d3126c32a4a6380a20d8a0b0c69b02c1197623d865c94bf11ec2724a5d8366128c2664a439736160c57147938f264b6a39bc49f0e6d28ee09c82d8946b17340874a318102020c8d140a381ce028a27cc51909f20d8a516c2fd23a1289e2168444944b17d429f474b89f6078428c46518062059417644d38ca21d2a1c8c4d307212866040808305e1285e311818e941302145044a11834e0bb2507ca0f1e9235ac1198ef0941f283c11782351ac1283e6a782311dc5283601591ec94130ce401849ff81ee04c210fc575043d27d66748f6304123c824eac5db196127460a382da93970a3410049c99d9e3ecc18b8f80938f05940c449c1806e01a24b3c967197e4c3c76a49b99f8a341c7ec49b3809a44224c9c13902a5259e4c98966935300543dd499d851e08020c3c5e5030d264e1078203199125fe6768f6704123c92090c4b31fd200c4090845292f702746d249679e1e4c3c66c495b895e36e24aac1070ba11b363668f0f041a336249ec49b1bc51d2e2f38b4c8d9b082c10a8cc88b27277c20189cc861b32dc99c430b86160c321e5cec91e610ae615c89c507960d342c986cd226a23cc2f2893d1342259a366c2b908be164c1e58b9b03a20d3417c8a83095e18ec3668313062237244bd459385720f2c1a689c50b2625fc4ad896b12a9164e15c845f07961d2c4de81d1069a0be454184af0c761b3418983110b2625ea4bfc9b70fbe204c4d289a09027280423589cc8fbf2d5c2358a968e97074415c845f07960be454184af0fbe219c5148ba103ba049432e818f031210d41ad83d902c647fc40984e30e9613047f883fb1d5a41d45ca47df83a20ae422f84af05f236e431d87de92d71794783441183ba3dc21e5c9c50572175c17c83cb12d61044492cb1f08ca2d3a208c6cf12fd0f2e15c84110796261c232899487970f2c232899309322494500499388ca2cc21e5c9b707962482208c9c512d6184417c8b2516e612642088ba092d70ae422f81d10c7617cc59543b7a04643d41db902a92cf259c235899292ab41a44b5493d939611ac4ff48f3952611ac5a947df895e26ca3eacd9314c611ac578445188a211c42328a6888a32ba42358a5e8823175c4aa42b9857210444ce89c50faa13c44e884508fab0ae44ce89c50faa104215cc411127a26a44ce89c50bae074417c88f30d9e26e432e89b708520ae456e8b4f16da1f7c5ce42b98d9e13c42eb85fd13821dd43a682b90ed926e608889b90bca27066598dfb03ba267c24d89789373477c572849b16e926de2f285e916ad23ce208893d133a0d344799134933b2714208893d144626742eb8a0b1402450c4ef499d94460d346f384f125ce33c23eac7d5133926860ee911291e7154c4ad88f3152d256e2a989688fab07744db4593802a1f52226c2350899104620889c50bae0be42c989a10b2610448f089c50bae0be4514895b10261d443b78b7309362b8a2c9c411173624f417c8a83082226a40e884af024a0d3432e8189031e219c214843506b60f640b1809523fe138c26083fb20ea159c0398153038604b454c8a711aaa2592208c1d105f212bc6dc85930c7626a43668313082213924d0d1e116de2e7c5a887df15bd256e2eb895b03ba265c4d087df138126ce1eb84ea92f70f24275495b92b625ea4d4c93d08f607422a4c549172915e62f68578934b154c2aa890a934707444aec63f05f20c248a4493d927a0be44e286cf134a268c4ae8a23173a3b5c5b649a3937e17944d1495d8bae25740ee907909322ccc5b3495d8bae28ac505895d140126965938b1f130e23cc4f849a392be267c24c8e1e933b32942e08450933717d429d498b9602126c55349838aaa24024adc1d9122d1f7e24d87de927b24f44ad497f96422d445cf895d16dd25be4e4878492cb17b414d863292bb12643ef495b974247844dc85d705f22c945b9849912ab1f7c5aa493d927a255424c8b1f09322c9c4c3895b14120764490495ba3922bca4aacb6d16ea267c59885ed0d9a0c048178a0903ba282a240c5f109011046260841109d524f64e2893d1d562552240c63b0902158c30349558c260be42eb8b270fbe2bca4a6c5ed085e430c319493d938a2c043678a5d166124d649a849909362aa249acb03094a2b12488cb7309322c92474c415228915de2168f028793106420880ce847b2cd423583c883a3074411e8d6887930d3453d423d83a208f41e4857717162444474849716c524462348b4291d30f240e8857716860f2411e81d10aee2e2c2f48a19082e271470f4577879227142bb861103a232e45a288e78baa31f22bbc3c903a2352a247c57725da123a11fc49b1595074611f81d116f913f6308849b16e10afe881850483a3239c15f823f0b0213c427e85e51a6223a42c088e709e20afc27e85e51a6208fc83189290bca0afc0ee85812226154c2788d31047e07442eb842f201624441a68a8091e707742f28e6a89fb08fc5c244bd89fa12f2473c23f16091f7e217878b1bc61cec18091a90919074615f823f0fbe26940ee858903a22e042f291130aaa24f23efc4f10b02074415f823f0fbe) (ReplayFast.packedGroup 6 0x21c46688cc290e321c410482051de521c676e820f1e2d21760cc8e4a8dab0c5c13786d4909f0be417547e98fa6083c3f4484b8bca16244d0429b8bda0a6c8174845885617b431b8461053520fe07b8195192520de25781668147010405148338096489a414c42f2561200e1fd90b88ffb20a43fe8802906308d406b9040905305c4401482580f601e473347b387de1eca411c4550ef1207e069806a903b065c0718680903717642538758900b201468f48079a4a367c0b68daa900b369c0b68d9a9007350c0b58d348ffb05bc72847f58a8e1fd44a847fb928a23dc0ee88ec8ff3075c0ec8a1c8a8f1fe44a1854712911fe62a78555170d1fd65c7854b17291fce2ab8b8e8fa700e43e947f1842a01b236cc03900d106ee0dd86ad0db11fb601a808a8fd7073429882008fd343fc14e47dd832e37b23e9c20f00cd11d622a84748fa30cdc1f5837c8f8300d403447bb88f60b740ad47b7895611ec27547ada02213aa3d4c63b09d51e9e07191828f3313dc2af85188edb03b48664709a3e20df4376c00d002607ba326c285222a40522cdc385233116662c2859a857f16642d982be8b3344442fd4525822a129c6b841ed80a607b226fc1fd03c91346234859889970c3c194444185ba0ca21e8c05314110dae1e8836a87b7119456d920e85db0184176810900610dde293851f1f210b1e4a582978b0624520dac17b02cd06b6077805f034e44fa08bc083050e033a080c3eb066e0dea063c1091031030e8ed812e80ab4aa43f2401781ba01aa00ac7e300aa005c0808833022e117c42582e70efe1be400a85e900c6018406180c7100a1f4c16e847d0fe6209416d8845060213445a68319035a0a5c26540c788be0b9c00a81870b2a06d2061c017020220cc08b845f018e030c25f814d06ee2d9c163437788be212c17387750e3e0054402847d104a0c1e24f9320858f0054031806100be061c1638e131d3a333c0ef8dbc858f018429383071d8a38dc6ec81df81b604bc01b86ec836b17a422f8063100e06d43dd87fb0a8613dc27687fd0ff2160469841b580c611f43e0881d0a8613dc276881f1036325c698411788be0b9c3ba871f002a045c5b48804822f0b9c3b98ff100c601840ef410196fe005c02a806300c204040a682d88203005c02a884b265a4c5422f8871100611f4411849f022e0b1c16e81950fe206d43f8880308fa208c215849f0bda1e9c22f87d106ee18dc53887970f321e7438f872d0df20c6414b810108b60de61f38a9286ef018c18089d0858f10ac2f6905283bf0f6c31b4017802e4baa08bc49f099a2b2c3a0401790da044406380c3097e212c03180610042005c0118117025605a44198f43262a213c79e8e47002a3b3c06d81df04f21dc46bf8f811e12079411682530f0e36320efc927245e208a0b0c49f1c9d045e06380c3097e01544259315022e20dc414849700c601840b09105002a1fd402f906719c21e6c2a28745075e049416e83ff0f5a1fac0d984ce82c3018c0308f8f1e460b4c582830119c23fdc2908830822f031c06184bf022e031c06184bf02c204940ef416180c2058471441dfa62a031c06184bf10960b746e582c71d9d05867cf84551f1d045e08b8f430bda212c08880c300c6018401084691e7a391c0b0816902ce3a048b4869520ee249c6fd820509bd0586425846900c2391c0618021024a059c0b08e80822f4c5442587e908d2045c09287a8822f212c061802102d2059c4d58e090fb901562f9884b00aa045c23481df16e1045e02a84410b9a212c1bb81171b950dde02a82c7906e031c0618061097e37fc22a8ec4822f20dc22f882f109d01565c087ed262a212c2f180550f6e208c24f81138856116c565872a80ab11043f68b810e124c54401847d17024c543f68441107e031c06184bf00aa17d442e837900c60184709870910e21fa43d3884b00be208c08b830106060c14169814d1d3a36f40da81131525045e9178f2b02220b1c0a8405597024c543f688710fd2370442587b7104610ac24f860f0f4e178c02a85f510ba0ddc29385250c6625943cb879b0e3e1db43a287e502020ad426681170c991ede22087ed262a2e04401847d0e13031c06184bf262a21c4425883f0b9a018c3848fc11e7a208c5b1879b0e8a297441787b697031fb45bfd315106d20fe98a87f0907b12843ac47ed9096110441987ed107a178c2fe877d0e8a29743b98729108a10bc37a845d02c345a40b0868e907b178c2fe84d10bea1dcc7f88927060a0c0c265883d1d5a20fa265c5fd0efa1d143b987290eea1cd424b842f0dea3f8c265845d00f20f9485144d18efe1be43be8745036a1344072831c886703dc219845c88830c242204b718bea20c2417c4b32409201e24f8ada8883018c0308ca8860f017c67a85271a11040608080f70881077e00a87f503be0d3440380150fea0d4c183882e96df12842c388e696d311f4425806100be209473c87e496cf16540c347098856127c0318f3d1f822d8c384879696c7178c31985270bea21721b6d03106d92d3624f846f20992c1603180610b960b62570ccc90a4e338a56fd2930bf12b6e3ba8acb8e3e4c82427c1df10461184427417d807605f2151c27105452b1e2598e0e89bb035c26e482d81aa20b23a5c58f0e952b162ed8dd6953317cc31d82e12591092e1cf824a9527))) (q (q (ReplayFast.packedGroup 6 0x6b46934bc581be01aa451c0e508191e260cb8d108ecb0b2468d433f87ee0cfa3adc2c31a35091e03d82468e8f064488e8d26864b07dc325908b00020c9239ec0e11a210c161058203041234a46898c730546427c69142a38a4e0fbc072870518e6346c0a78d251a2232a41c28717214e0df419a83370546348469383f7060a0eea38dcd25029e346a382c0e504f6082433bc3890f6506b61f583e71a42348c04281ac8b3b064c68845999fd625422aec001001646d22add07f1a190c160ca81931a1a343c06382f9055d0a8e19b8d21001a09c407283e700ba19dc1e186e11a4d0a869468d16802709c407283e700ba0e1c65e80130546082c68d8d150586344468e81970542493c19a800d066e32ec33b42a1997a004c1518d1b1a22082c68a82c31a3a065c0728271054208b41f3805d214e42a403d8cbe8027004c1058d1b1a2a0b0c68883171a39004e65e851d070e09c407283e700ba2f145e4829f00260df438290a70eb61cf438b855b0aba228c2ce8599195a10342508a7b0f0a1e5c38d922121520c14833401384e2039465e829f0a3a0e1c1f3805d001a004c1bf8705214e1d6c39e8717215215742ce8599195a103418284a10f11004e006827101ca32f414f851d070e0f9c02e8bc500261c5c3b290a9195a10342ce8599094217b41828ff48027004c003827101ca32f414f822d0a3a0e1c85886b70e8e01ac0fa855b18e634542808047229a344c1178cbf849e345a65ec38707ce1b5c36e90a70dde493c6568335066e32ee1e18d2113de349a65ccd1b196f050c0a38c73071a3492659d0e1006114be0a18d1a8377437418b8197037514ae297852a81270bfc049818e92fb16242c3897c8ffb1ff46cc497f85ee25fa64bcc0f17ca302464b8bd88ba72eec46384c90d26174a658c5df229d04d60ca8455026932a61f384c9070a10325d3c07b174d32966388c550a4e30a264bc455057d324e029836898af034c94b4b79809204aa4f4c04d0bbe17844f44b6780a204aa4f4c33916cd25062ef85e1003a454244bc0df0726225a463c5dd0bc2231c4a0846108d227ca4a0c8c70bba324c4f448c78bbe177446389e908ca2de40ed8940918f177c2ee85e108c211a44634c2b9856147c2908c56985730ac28e8c209927119450a4c8fa1a21022645d28d2516099263ec13713fe00441bd4207840e3bec792820519d9081e63e820d040e32fa63eced5042633224bfd03f03420baa366c6cd12fd2e7e103820d198921c64388c8b173e31f44388c8b173e32f2645c8710422084c1038cc698fb082c65d4c778be636825fdc2e105a52a8e0768865808e01ca431c36703db00bc0f6485b803a00bc1b3485599fe0e3c7dd480d894e12a455144fd8b0613f205ec0bd10aa1514431880c90771694323480d817a1f3c2a7885a900f183c30888648d071a0c403480b9076203424b880a9077126c250883a92ef0ecc2c1897709152fde03f80830c3e188c1324ba784ea2a4a329c591201d0aa62518e54817b02f405f80b310d62e9c5fd82a905624af2154c7cf174e02cc05f82a90426085402b808500fe01d400c8083005202040f28bf71dce3bb472e8eeb1a9a3b8410082c905860fac19b838f01a6146c7008ee906fa066413a865297f717cc2a286231b412fde05f80b3003200a415481e5173d2e9e2a292cc973f083410a82131da52e060418081207d218e5c08646900b34dc40240bd817a151443585f3016600640398487161902f605e80851702218c67d8b9f0aea34225cfc08319ad2e0606080bf0b492d6e0b681b8969b113c1b342ef85ea0bba05ec0c1017a130212ec2b104b92cd62c68e8e960b18442c184a90eb12b4e4298f070eaa16dc66049f98c3225962aa89649173128c24f88b8931f0494921492d87f20eea11fd0f9047e2d6a491cbc11246319a3b4d0df0ed1248e1c48c548b831d34283cc770b82141a2e9c5dd0bc2174c4f2490d81be037461b48e9a24a14ea468c0f70265231e58a81db1245225e03491a50cd5174e64089f8857f0afc50043cd80a646141b342bf9702045458286270c3a0f3443a88d1169a11c423781db112e231c47482be879b2e042ee83cd08de2d521e6c11108be2e0421e8b050bbe0f344c78b45170210f458285d303b624342c38ad312591a4e3498928931f18a4313818f0bbe490c4c790c71669263e313861d07b213aa1e6c6290c4e063c043845f0c3a263c27583d90bbe2d1422f86270c3a13ac1ff85dd079a0afc55b43cd8b0e0f3496b850a857f0afc2c38ab4931f177c2ee8b35167a0afc2c48587131e490c5574b8b8b820aea5c0c5e115e52dfe2ef85dd0ae12c1e2ef804503d607240f386290c4a1f1480c826293d3177c2f08b07123a076c4f44a118b1228425b8c26d03e92da622f8bfb17ee13246324b6787a60da2575c3af15d62d8e1ec91ea943b036408083c523cd23762ef85dd143a045446e48d18bba23425a6c5df169a27ea57ac58115a5234650185dd0bc22bd408a88d0969b04544644b05925e17745aa85df0aaa2d12575c0eb01ce0eba20dc6270c3a106c27548c78bc2231c4fc811515d52b2e2fa82da891f123c1d9857b0b7e36b2247c5830766126c2474a718bc20bfc8db433f867e0f02508c1dd057d2746113903e934300748bf496583b60afa493c58f0a3123de0d18a1090e3) (ReplayFast.packedGroup 6 0x34a467880131a31193e0128d0d0c96349c2ce8dc101ea1994327819d19fd199668f83891a4e00b414f807d0002348403483f7077619ac25c83c30dde130c203464b9a4e167468f80251a1a0a7c69183f31a220654325845522363492325c0251a1a370407a813700fa49822cec021004e0a7c0688d4f019e0fcc6914381805a01f469083f907810de68f886ed0701088e111859d1a560094686819900f2347c6e080f50042009c14f82851bda192c06780f106f2348a325c59d1b79088e1118d188abb464469342238c961cf41118d150aba347c0128d0d0042009c14f83e307ce033c69180ef18e61dc4688464b8e7a347c01680cd1c0215722cec64b1a321cf42ce464b8c96033468f82231a2a149c0128d0d053e09fc68b86b908aa16746938d251a9e446c6914005800a423a2cec59d1a3d192e68f83ef004a34340cc80791b8203d45498021004e0a7c6f342238056088c325873d07ba3462325c55d1a3e0084013829f07c60fbc6958d27051e452c0674223844634a4325873d1a32470c2d4464b844634a42988d1f1a5616761f7855d804a343403c819901ea37045494223804a05742a28dcb146a14e42e7810e843b0654688405b841a157432540259a3e08740128d2b050a34641478d1500b60a4468e873d1b82346c0a18c73196e01b43328d1080b708246a14025844608740128d190502345402d81091a1e167403c8dc11b5619e429785a99a6a31ca111c21d004a346413f8d17050234540e280cd1b8200b436282230aea37fa012ccbf004a0c1468f40259b56016c39e859d043a042468780791b8219fc36d9077004a34743c78d10804b0a2468b81c5004a347a2cec1090b3a343a295d1b31a35087610e82479a3a0b1468d421d843a36b410e8ded0212343c18087651a2a042c013802b178e16a428d852b1a3e34a46fd8dd90336370401682471c030fac6ffc3c11a4137ee14f820b041a346466b8c728b5316a410e4ded8042009c14f80d11a9e033c1fa8d22843b0084013829f043a379e0688d4f019e377669183f31a4d376697f8d16843b34ac3b28d15043a149c68f421d8212343c0cd83010eca345402d8dc100564bfc68b81c51bb2087468d822d028631cc6d58247040a28346894dd980f237043628dab0cf137066e08d099b9634246954dd79bae04c26e5cdad1b95375e81c81009b970a7c2608d269b934bf412782f29b8309a40108027053e345413d8d2b1b8249440674dc19a2a09ec6decd2b1b5b0fec6934dab87de347a6cfc19d216201646a788ff1a2e198437e800900221c2c13c826f1a2a34646788c731b3e4a32150c19d00b2353c6d08dab0cc242c437e868d212e004468f83e70ed623fc28d82a09b57353c6d3c0690712347a6d0c19d000e000c01c90971a261a5c94587071b3f146c3b58d1e9b370fa413e90a89b33016c68b807b0cc21c2c3c4c7891a39364e14290ba9ae3080c1058d13213e34a213bc0db00d1087e13b821e9ad7146c6b58d1505020ac415682fb1916163c2b482df1a3535ae28d85271a560fec80a49ff93fe0dea6b4c29f04d209c466b8d189ac341dc3584d558dde101a6a7c0e31a213536034800706f9352e28d85a71a55350e2978c729a6b036c6884cfb81ba1f4a14fcd3519f60a7a69bc6970e0e0dfa67dcd111a36053c69290111a3e33ec691429f853e34d668681a51a4d0a7e14f8d109a1309f467f429f853e4404695429f98e6036c14f8d0f0346349a66cc24505590a7e14f8c731a3e0fbc07f80790322193a14fc27d06263472011c1cd1a2e071c6898029004609dc695829f204e349a14fc2771a5609ac68c829f19b133fe3ad8d1c99fb067447f4cfb81c604d465486ef0d2d33c60768281197b456468d48fd80c61744870810b1fd210e20fcc33706f9003e18b81bc8017067402c800b215204dc35b800f03f1002e004800b23011e4614682a31a291ae613482811a2a07140fc86b925e51b760ca8cf0853f01ec68f805d0a6234a406880bb016e02e4059879118e603bc66b8d231a2234641f3826b045e0844369829f0dba1bbc65e47919a3e14c469480d100720e3c109806b0cc219a43c886db1a3209ac117829e8f2303c469188fd1a2203c469180d10d1a1bf428d807b1a3e1dac0088791015609d468e82cd212e34323c8c0570f221c2c678cd0d032e33961668d1c99b303c469188fd1a3e34440768c73032a01ec02b80f11a4603441c486d91a4e1984858870b11fe09dc68e91911a55335e02f80ed019d031e0638cd185f24742667cd17198f09141554cc587120e3469184d91a49330e0cb826f0e1523fe03d8275215106b60d688ff028e346a0d6c145035907de83d81f691f70fd488d41ad91fa348c47d8d1d1a3e0fbc0d682911a5523fe0ad82c51a3a23ec69188fd87ce347a47dcd11027601846928cc3016602e407880ef1a3231cc0ad831705920b741708d150412240c47e846908d623fc7fc88fa998704ec0308d250a5e31cc0ad82c91a2a347c05480af07c60e341f583ef1a4234ac04280cf05160a1468b8d19038a08240f9c1f3198341ec0364cbf9a360b2468a4cb3a1c2495a019c063178e1f4c0338d130066071c6594cbd832a34346548cba8fd709a4135826d04e2345c68a87eb1a5532ee0a28d24995b346410780e504e24a3414f822f1a2d2f261908d1a835b)) (q (ReplayFast.packedGroup 6 0x8743ca827905a1087e10f821b248d087e0428d211a3e348c10f82a1a19a345210fc0c5001a31cc88786ff0d8a07141398795227a34ac3c4821f050643c2042cd1f1a460f9c0068c731a9e0c1402b829f010a449468a82a106f2345c158913d050634ac68e878911fe1adc3c64379853e4c4489642a1860a0a7c04291251a2a347c06282a11a560de48858d1686f30f9c0068c731a9e015c68d83211a3a1e24193c8ff0d6e1ac2150c3e7001a31cc1c48d4f018a015c13d82a1040a344c68d83211a2234740cb83791a2e366447f90a71a990c160668cbc85a32f2468e42a1801a31cc6a78676852300341508c7283eb2f1c1938d1a818f0e245e240c5806634a468f8d6b1a4d00ce0068c73017a03140638d150066347c28e8dbc818f03142908d1e818b346c06381f5018a43aa0fac00d18e6018c68a820d00c234d468e827903e9031e05e800d18e6002c5e380c7041a084c68a8d131a36071c1658cb2818f031c2a282910a7a0a4405e829f224a347c6ee80bd00162f1c6a783051a26071c2fa8cb2852302f40068c7305a23454019928b1a260a441828d1e839f073c1004305801a31cc01c91e31a420fdc69342d1818e34ac0068c7304f616a468f83ef05470e3c3224291801a16a2063c0bd0b39003600680c70c963462063c00d018e34ac1688d29017a017c14f8291051e14ba006c381018e34ac1688d29017a017c0058bc701da34641828d150a6e00341088d130047071c659400d860a34541688d2901da34640778d231a3e0e1c1f38d11001a343415188a30e321b6c3c78ce4801b0c1468a82d11a5203b468c80ef1a46347c1c383e701a20e0428d805d1a22017c00581950972228c38b87190e26429c36d837d0f1e003419b8d1d0e1634840238023141112e605d829f098612fc69343059a3e0b4469480ef1a460e1c1f380ed1a32034405d80b90702146c05e8d111bf609b42ad83048703347c1688d29017a344425c8d150a420e0405c80bb01a203b40778dfb1a32348c182826d07ce0e1c2adc2a322e21c221c0c2d11a5212e40638d2b017a017c14f82910ab63462148cd15018e34ac1688d29017a017c14f8291019e0fd40528d2285230b44694820b1a3e14840638d2b1a220a2c1488d171a3a0e043b3464b818e34ac1688d29017a017c2cec29f0ab70a14297cdad019d12e60638d2b05a234a405e8d1100be0a7c147928d25061b7468b8d130972033c0638dbc897301ec68f805d05a234a406880ed01de3464691826b045e08441f386d287db011487443818d6e1b5c3c740c785a234a4063851d1a3d031e06390111a450de613f8cd8866309c485440c78e360cc442c8d1f05a234a41c38d4f07de017405e8d1119521c5c37790a706fa0dfc19b84551a42349c68680c707ee35a434043319a3e1654168853d05a21992182c26d07ce0e1c29088a30e2e429c35b919285a3347c8e18d190fd614bc68682d11a4634446a7871b03ef0f9c0ca838508aa07dc0068c7c83ef0e140fb42d1808e4072063cd11053e064c6938d0f07ee031c25c42a39a22132465d41f7832a11544ff40a59a3e34541518dbc80670a7c1829124804b346c0128d1905021b7406d8063059207dc6868d2300662e9c92f91571a4d00ce078829f07c60294892402584ea086c03d86dd01b6018c02b800b052600cc1078d130dd6071c0298a09004900ce68c875b1a3a00cc04082f280671b7439e800b23ae1ba419890b1214200cc1688d0c860b03c469182a19a3607de16482c31a1a0a8468e41f59a1a06742ad400f801e03bc63983051a3234a41fa8d1b07023454104826d0e7a0fb428d81f71a4a0ea430285710a2a344c0e081f5211619843e941f79a52146c00780ef18e60c1468c83f507023454104826d0e7a0de40fb806c87db34a468d839f05c215ba1c0c0b921e5003e69483f5001e34941d4842509b2349a007cd29060a34641c0901718e6344439e837900da199c356839f0e7a0fd414f84250f7a26a426180cf052234740cb800e87030fd414f83811a2a08246b88c7287030a3c29892e886f30e3468f43059a520fd45e380f1050a0e7c21082891a3603c48d583270b220ab2144c421095a109211dc38f249d088e0788d92814b0214012cd2107d6347a010c3e3053e12fc0968c84801700b468f800b07c63802005cd110016008469583811a4e167432780251a1a370407a8195026d0086693800b0b3a193c1118d0f1a3e00946868dc101ea0084013829f014a34648ab8d231a22065411d8c7319ae0fdc690807d026d029668f864b1a2a149c693800b0b3a193c0128d0d1b820c1410e83788017193c3258d151a3e00946868dc1014a19f469585270016347414182891a32345c18287910ece348c35e870707da4982052c64f0c96345468f80251a1a03d4052873d1a320a1413f81311a56345c34a85271ac119f632780251a1a370407a82910516347468b819d20c1193e6938d1f004a343414f84551a4a193c6a7859d1a46033488d464f804a343410e80251a1a370407a8a931a4e00b403e902b1a41192e693864b050e345c03d8dc10502346439e80251a1a01641468d1d033a1c2c35380cd053e344418b819d0cfa12e2325c64b1a4e16740128d0d1b8203d43278c731a22065435c8d2b07022a4a35cc2231a1e043468f802b178e0804929852d0ccb) (ReplayFast.packedGroup 6 0x194239ec5db20f11c6e2ec8e248a5317a429442b3894e0aca387c49f0e1d1c6606e8c7889a7179426947098932485a382c4a71cc1013e027905a8e0303545ad46ed840209a454946eb84621fb2191c03904262f120d0c1a124c50c7e18f83230c611ba614591fc8dbb173416c46d78ca6074236ac47f1655109e21382e68d8f10a466a80c48c8b0b8432246c5893e3a1235ec2fd22911ae694682ea8d6f13dc98591210a711ac60fe81d2816b18fc25782fd247602d234ac12502b51a063d085f88cff11ec417467d895e13aa246c42d255e1234088894e8cef175465746738b22481a332c5df2649193e2558a5e8c9712941ed46458ac645e20bac115094e05d2302cb950b2e2e6a2d4c3f50849167610188308abb075c0ec8a1a8ab701445a645499d1248e22a0c2d705b20a340e7453d8a2615aa297c4ab1b7114ae2ea90c88a0b076c24544d5958e11fc3c044b988c23372245c5db0ede186c3a886e7171614121f6c05b0a750f5e23482e6870312cc1bcc2f9031d0cc61d28360864f128484a432587521072182c19503710b4624b84671ff90a8e015802f246e2cd41b342a18c7e4b9214fc24507d90a4610791c08513032c93e42878caa16e4281427b820a059a050c049014109ce2668d2f0915002e00582730aa615345c342738a922e3a123c2471e8a3c2c1028d0a848f2e7c66982131dbd087e4d592470612042494682da843b121c2f9860c83eb04ec6ac41f38b72401a0f7c2ff031107161278aca801f003c6b78d51045e358a0dac61f0c5a0caa0d6cac30b0e2d9208bc2f5065903162e682d6816b18fc17e832c80c71644210402380c6008a056c42f0e2102ae17882eb02ba2ac2052c59103a1019e17c85e1236d01862c8897a80b7172c16a4033820a06d2010c0e10661004e0b886d4801f003c7a582331de5003e11a82311dc900363108a16801715044248a948013000c002c0e9049249ca001c0090026345467f800501e2348c0098d150016003c686800d18e6000c05780ab01a2368403386611b3e4242009cd1b001e34340068c73000a03440098d130072000c13c8d1d04e6345c00590a505d2343a009c00304f234741368d19064209cc667400b80060034639800b1a2a09b413c8273040a346468e8d171a26346c1908cc68017342400140099a32000c1378d1d04da002a001c0031a3e003c686800d07ce008469140038012000c005c75b1a29000e001800f1a1a0014068800d18e634440ca907e8007003c686800501a202ec05c80b3001a31cc02b82091bf6081468c8d291a2603c46918d11032a004c38586610016000c549400b800a03440068da718e500260078d0d1a3a067400280d1016a0034639800b0066345402d807b00fa002468b8d21039a0f4468980a51a4603c403040a5801601ec68b81cd00fa348400280b507a2344c004800f1a1a0674068800d18e60a44030cd19212e41f43e9405b80b60014068800d18e6015c69180f11a222a0c68c405b801a00141ff829101e500ce0078d0d1a3a067400280d1001a31cc02b90e71afe08341048d131a5234640788d2300261c2c54986610006369a009c07b09aa345a007ccbf0026347c002800d0066003c079403380263464136800d18e6082468f81ad000a034465c86448027091c0028d1f035a02ec05c87651a2a004c2938d4a80270014068800d18e609e46bf8d131a22065c0788d230712015c02d8d2909aa0c9c68b40059a3e004c05681ad0009004e0098d1500c2348c007800d18e600cc104826d014a1cf4322838d0e8e3492052c0131a2a0184691800f006609b40068c7304121cf4192400f8a4e14840078d2a800b0184691803300263454136800d18e6082439e8d0d000a146c0528d2b001e0a8c010c0211a4d02960068c730066004c68a80611a4609b4104873d0f660e0c1c68d251a4e021626c901a800b00cc0098d1504da003463982090e7a015c0428d2b0a4e0fbc42c800503dd02160308d230066004c68a826d001a31cc104873d001e14841c787011a421b1c68b8cc10ecd018601980131a2a09b40068c7304121cf414f8705014a0e241f38d2b0c8a146c0428d1701060a2c06780611a1a045c3cf80c4822f06742ae8d1c818b015c87e4085802634540e2800d18e60e2401980131a2a09b4104873d03e50096018834503d5004e0068c7300260a1c68b828d1a3a0094688401380c600cc39e800d18e6015c14f8bc70026348c84e8d2100fa347c04283eb066e08541078d29001e344c68d8d2b25060b0c16482cb04e2146c2968d1d1a1a17440ce90a9214e0df41c1838d1a4e34946628605266902160098d2300c60a7c69383f3022e033c68b80bd001e0212009c06300660a7c0628d29017a033c68f80131b790316019800d18e60a7c68f80c50a3614c469582711a360b0c1648d1d1a1a067469387951a420fdc4f140c59a3e00cc149800d18e60a7c9418d130072083c06386690db632b46de92e8806700cc68c40859a5615d43e34033806634a41828085018a0e7c210828907ae07d2062c2a1006634a40428305018a34841cf8672818b00346398d3500fa00cc042800f1a5609ec68f83ef001a31cc02b852b05620aac13f822d0f12345c33f8575038a441a042c3051a3e031414f8d23010a348410f8d17010644b48928d1506f20184686800d18e6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x66406083bd030a34ec0578575053e02a40db836f02661de443a8d791eda1a3c14c8720853f03dc1c181c722a607ac11683450c8e47744968d7d14be360a057d011004a34ec02285371be238cc6968e31053e03e402e80d5015e38545f683eb1c750ef60229011074a009403880c1038e03fc05184db04b2062431084af0966181c3ee40a9815203847b784551a6e208a099c0f7008a40441d2802500e203040cc851b07060c5c1b78f6f02660ef46eb8f76818306647d88e411cfe05ac0608d87067e3dec18b80e1036e15d63558691025d03060b581c701aa00ec060916d01160c5c11691531ef50dbe1b78455062e3dba29bc1c71be238746968dfd0326030418b8e3107bb0b0c713436f9c6211547d44025804a024405e83a5008a017c165ccb1038e07ac0aa851125a20b2c08685d0826738747bd8f6f1efe208c22a8132814f29144c18a4c804b024405e81c7008a017c0124091a022029c048836f1c890096084802486df40440a18f9c867f094c8a940c182d600ec8b2836e812301140e381eb0aea071c4ce85350a3614dc1ee865707060244053833f07ce0114658805f069e0304041813511fa365471f8e231be607e407286ff0cde1bb4699824d01451bb601d816f24cd03062ba86ed0182447a376c575038e267429a83dd0cae029c19f80451962017c96886ed0216494a376c99d0a6a146c1f3805d070638fc7118e17026a01f40fc80e504d637cc85390a90322446442e45758cae029c1d28045038e017c558928d040202fc0f5821d06a64b4409c8e491c7e393470b8575124a2e6a32bc3bd0cad0eee19c83ba8caf0ce40e380451562080406681eb07770d3c1dd43bd877a0d3c50b43dd81224a2c55883d1808a071c0f583450502168416e8ca7027240d42d2433f9c72050c7c8428d87d21032099c3ef1a6d029e04883a520220e0c02281c7014e37847eb8fbd08aa23440f58697068a0d3c38381011f9a0ef432387b90401029e1d28383038e011402f80a707ba4a3410089cb133a02fc06681eb068a0d3c96883bb01ea04cc7e48f751eaa3eac1f480e5033a2e9a099c28d0266425c22a819d1f690a361f380590d2e1a44383833f08aa04047ab8f79051a3eba19fc0591f063d647da828d81ca33f2053c0a7074a0e0c28d828d07ce0cfc34b870706fe1154768433f956214d404883a5008a32c40e3805f22d207ac19f88d108aa04d4741433f826a368a146c0a71d8d04d604092d1021a494a053c091074a0e0c0228cb1032a0f44146928d0a362ac429a8135025e1a5c34887070d56029c7e187a702d205c46c0824d0cad029e28d83e7014e0dfc22a9253067e3f7209acde51bb60f9c09a86c988aa34da146c3a5025a024414686c922ba0552364c38320220e941e8828d2506146c0718195025a02440228155058628d407b812f0d2e1c1c05780a71eaa3eac7db83e5174d029e1f380a6851b40441d283d101c60654048804504d20a3c146828115ea28d405786c901ee3f447e18f591f6a0fac5d346c981c6065402c84c903ee3d547d58fc900f60c5c1f4908119190f4680883831f7a0e947eb84550122378441186970e0e04047e68045015f071c0f5834f222d0246808809102923e72048c091020a03d45638b2b032a0e940e38045212e1a4435580af1f8639ec26487a70e0205a46c080e7014203fe1a781ea815f03d40ca80e3020a01140e383e7020e4a3441286ec8123017c0e383d116562b1c1d29011070601140128081017e4a0c28d80911f7a3f341f58b4c8123024403a808102922cac56383a501c603fc7c84091817e4a0c28d807f01022cac56383a520220e0c0578b4d1f7a024411686c8969b029c3819037026a45a474140a786fe07e422a8fd08123029c6c08fb71cf60f140b6916b012103fe0ca83e703ee2a4c07f8e8295eb2bd47ba4107820e48740f54b2b827a05247154af59efa07dc7c14ac782923ae2558c647142d2a0e02281ea94bf11546eb4a359ba237946f08ddb1b8e09bc0fb4a17808a453a4bdd1ab019a25ea4ffc04b03d51f767f58b8316aa1184592419b970a2e845158705164d06660cd8199032a0674729419b8fba064c0cd8df88fbb1f746f549e38bb6129c08a837293b7276c5be496384f222b42518acc8f4b1584323442581061e92065c0b70196109247cc5e12339090612088f903b2076c4b143779f4e0ddc79249dd9cb6129c25288ae935301ec13590a892f703c421246058c0a2e821ccc39907c10ef61fc83bc929f0d3c2b748fb8bae2bd245bc5d5190d228e9358d2f14b921662b08cde90932c7c2c18aa69063160c4ef48298e964b4240fc0c5051a1b723f8d04716cd1fb6069918a84f3128425488d884eb09e413a8f0c8fd72e0c64e88e28fa7236c50d8b13116e2e3a3e3cfcf1faa3634681845b878a315a093c42f08b5047e08f812700611c060c987008d8b118c36247c184da496a3dec1a711f507de07181f68f67038c65447a1893e3b2a319c5ed0c651e7e24d88288f2303743f842b98a020ae23c6c20924f10c8e1ca83228f1303c42d4464f8c7e193a3c0c63f24590876170821c8ee303c48d0476780fe44a23b2c0d30f81106e01a881e87e3120c20d436b87e20daa265c2dd0995134e2fb84d28eb703ac5b1424b8392092a3a3c5d913b917162ec85c48b5b184c2d6465185f2) (ReplayFast.packedGroup 6 0x949854a25961e11a457b492b8e6e24aa50bcaed09322cb2454c4a511510a6e215829b245e0444096815086870d0c090483d8b0e20f2248c1b30921282617e91ac818b03140e7404382aa05640218dba93ff29b453f48b5893622d2162c04d031d071618489ab248e067c0e2415382a60b140ad49bf8bc21c8492949a9923211a448e499d896226742298347023d26761ad8720920f097c4ff8262920b241c23289048d2f15642a989468aab069c06744278bee1fd42fb8427059626749208555125e17542a28a0910f226a44908939085e12744a98a25137e285c34b4a258602378c50bc581129528262aa85d5017a151450489210cfe0d342e78437086a24e448a83550c26161c24d80310eb21a3c3cb85952672254a504c55508ca282424c893894132b6c173499d8bee0b2c2138555127e24bc21384690bd217f43ba871f0aaa2674490834d127224543098b6e933b11a418346d384de1b4a213c5f70fea267421389c98c7e269616e8116933b17dc1658a1b134a236c5c88a45084e2d144a189c916ca10bc2a28a09060226fc4ce86978c1e175434b815d1b91282624e8a3f20ce1e5c3ce86df0df20c6418d821102d60b024e4c8db0bee2c4c23284a70fa51ee63dc84ea822f0c2408b49bf8bea0b5416d813f0cba173c51249a9894e33321f6c5f505060a141f649a58bee1fd45a285f705962e4421384af017a15145b282f90e222c4c33f8125069a173c21b843503122b541aa803102ba126c347859512991c46217846509321c44173454785ba120c05a4427884e2dda23ec1fd1449109e2138b4508fa36245c8830109a111f60ae86f516c9109e5bb88db08fa0b742518a4503662d14234842688fb151c2fa847d11730c246bd89aa88fb236c52281b3117217dc165847d168a11a475a499d869a1a2a468c469030d22e645c88db1626398450d489591a2225444c499b94ae12a444d4983951e13c4698890a92df0bfc4adc09d096a062a496c63f066502d695b80b50f0124960cf82da91fb273454a8a890dfe259448548d1893a12a4529489589362252457d1c70659227e70c8e03041e326a36ac2ff0da921b68b0825e90cf29f42348a6a8a87173c2a1404f8bd214aa00ac015009d109600a8424823f005408f4829802a20a20d0c015034102d600a80b48547005415144bd802a12f242fc0152139217600a8cb2844700541114857802a4832152c0150549194600a865090a30054504430b802a0c2a090c01502410f2600a83c8881f00542074825802a2cd2411c01525a11ffe00a912c8fe7005493147e3802a409a3e5c0152281033e00a80ce8f7300547fc4031802a00c2390c0151fd11c6e282890a8dff160454746ed8b22340236ac591013a0992364c2550ee91a7617d83328d3715bc28c46998c2629da34bc49d12dd1a3e0fe899a8caf03c489246078b6216ec56f457584062eba246c49f091914de2c78a70802b14dc00a87cb10ae21b42a7830d0b2e217a00ac01505c2219a29bc7ff0bea14dc2b0930c8a6f005417087cb0fc6320c428896510cd14d63098a6889f70bfc04e859104cd136e17f858f12b50db62c384ef06d9094624c848c802b1ffc128848300290f8e38d82bd0b7a170c6ad43dd8be61b52027c5e112aa112c02743d189f6071c28c416f87a205bc0b68da887a3000c0b58d46877b0b2c622433f867e35cc0728d64867f035c06c8f6085970b2c4d28a890ab2250a165ca950fe6254207fc36706c6163466f4025808a009403980ff0176447a07fc045004a01cc0e380b92506496407f425380ee01f469c419988ca2c9a09ac9bf0532293a060c2f705d502be5c48b4516ca1e7c56a40a9853226f2048c3bd117d017e25781ee804b071c02f83a7012202f4012821d0fea4b4402289cb251a03041d282f3020a0b2a012c0c1074e024405e83a50706071c022805f043a03fc50b8345069e0d4c968892d03ca04d4129824d09b6047401282cb023a05a407a804501fe07fc28d80a903de12bc0cc90bd0b4a0f8c057805d07ba1a7435583d10a6a0cfc75e919b1cb114d66fb8df501ca26a21eed0a70d221f4484b8e3c815f066405783d10d561a9c34890971c5e37bc34c919a87a3038c0db87a7139102be3ee8ec2804b071c02f83a7012202f450b92d1069e04d426d811d074a030401280a985860552012c1c700be0e9c04880bd142e4b440228345069e04d426d811d018200940578169202217d407f80f5125a146c1c18199212e1a3c34b869b0e0e0f443e88ec1015237521e8ce7d23363eb21dec685053f12a45534135808a071c02f83a701fe285c29a8cb1026a0a7a1b7c89f115e22843428746853f017c02281c7074e024405e8a1725a203041d2829f020e055214fc1c7074e285c14f804501fe07940ff851702920b0c97f83d104c50cfe3649096853f01140e382f703c907e6232846f125104ce4708583115902be0609011015e364207fc1c70c8e07aa060c3a7012202f40e3804500be07ac09c92d0815f0e9c0888025015e03048088df11c3a38c40cc8dfd01f205ac18b80e1036e1aa434d919a8183404416683dc815f0e9c04880bd20220e0c0e3804500be03b49459153067e146c0f58647045a0d141a792d1125a04e471d8e331a5a0fac0fc86ff0cde20b46fe40a9808a071c01280ff00e2146c1d290110706)) (q (ReplayFast.packedGroup 6 0x17a4599849d09362282444ca37111a12644444a37894e12744f3487390ee126443948919122127451b4af5824a2bd259ac5e922f62cca143c5fb0eea1ddc3a682869657020c03f92a0963b1f141334893894e224a58bcb1708ca2d2214fc619053d2956482846b14b12946528847308d62aba528ca5108d22952587caf308d62992584c47308d62cda57cc7c52386099a443c8870936223257bc56f0e95047e09282f714322bdc08f48938932224a57bc22705e225fc13d4af5895e0bfc0c7809924864b8433f4aed85322652574c56f1f412b7e1d4857095b7214403048a9844e4c0234ac47b11510fb614083ec851b11ec34a40e581ca0a32093c5ed024d1bae06986ea83e716c40f942a380520a8a2cdc0e30b3520961a488248cfb18fc33e47b78c7e1eda129c07904a516be24f85ae8473176c11c459d84da1672563c61125350a1e2eb828685a3184c1684ac180ae423a139c49704e52af624b8af8852300e414841f38c2a07ca151c01d05452ad60708cc2837703840dd4977893625da3f4c0dd0fd1123e24d848e8b370f9c2cd42eda4120bb2558c49d13ad2a862c685188b9b17342a14607820e32243038dbe953b43548424a7f80a20da253ec5d121c2112c53148b3916612745744a6d8c2236fc2328b5291ab29b446a849b115529b624e84a9158122f610d903e9177187c311825e87a312641e848a9824a18fc33e883ba0221eea418c48306dd1a1641d84a91061074e11381d286df18fc275429f8d0a0a7c1b7480d9176203445448b5916a22f425288aa916b129c2548aa486df185c34288b506dd29ae25488da94d324fc234892e94bf2c4c2328b44949f284c23789f0920b241455a4a35a2661f42512c15b02060562510c1650061283e512846f1d3d278e76d8aa109362bea461ce631b6922ee40688ba9163278c46184a51161278e25384a91555271e2c28b8c93530bc40ae84fc93270bfc4e349298bee273a469c46914dd229e45388ad0936235a453c4a9093a2b0a41dc8d30936229a418c49d15791cf6547858512d11a3e1cd8a0a8ccb16ec21f465f829a0cb2325c2ff0cc916d6946883a81231a14048455982160b5a2a7c8311445145e5c9858315b1109e250865f0c650f56257863f209d044e1c38112861f163c81d4107884e041c187835307a90c3e213868f020d07963908928820f041c2a781e516362e5c2a78a211696119429288df05f21c445b541e5884e0c3c2c681070a2e109c2fa855903ca15143158a6514de2a5c3258a58861f109c0838559061e27344f88a2b14020d3c32589de861f109c4db85d5061e0d3c2da873d15e62a9c58f914316011cf6213854509ee337c1a285f5146a0794241834f03aa177c2328ab516ae183c39e89058b062d3a39ec9e3119e494c52784388b6b109c27b834f0bbe17542fe877724a610a42da8aa7109214d458045b58bfa1dd438f839b087e0f462528ac2861f041c213854509ee337c4db855914ca29bc54b83d108ca0f6c292830f094a2274088924314b10c3e7e38518820f041c1ea8427069e252c14b86b7061d041e2da84270a2e02f439e84270b6a15140f289050e9620a424185f5146a014c0838992920b16d41e884268e7b109c48285b5084e17d42ef80bd0a8a1cf4823802326151cf62a284270b6a0f443a58053017a0d24018873d0a8a109c3a581072486484c490852510f10f462a283d08b6b109c2a285f503ca16d4315c4830c551ade4908465125d0c3e18788f48c57337c315861f0d6e1392482c58d0afe484c39e830e8b6b16d439ec90508e224822dac4270a8a337c2c6857f24260c3e48a89531242129474341e583ca109c1ea835303ca1cf44d4842703ca0f541a7830f0e7a252c30882970b6926a62a78b9716360f6c5a5483b84020a0412f45b5888616d239ec73d0a9e2c6c24f8b7a8e7b24fc24f89208c8f3f94475454d8172033421143d587aa242c2a78a8c87ab15642a6894883cb109c1ea83531fd607920fcc1f91351079621381e50a8a17d498541e5884e0f541a784f70bbe1514323859524a610a40f2892703aa061c39186cf10761cf473a89f090772e742c18ae483cb109c1ea835703fa079421383d509ee15141a787230a3215fc36789b721350f5621380bd0a8a0f543a58a5307aa109c2a284f7124e078c2fa85df10760d248d8483b8bee1224213854509ee0f5449381e30e9617d42ef80bd0a7e00c4012895513251a3e27b85f5017a15141af9189137d0f561ea84270a2e1a3a3e3c33b24a90f56213868f0b1a151441d80bb2512219406682ad07aa13dc2fa85f7017a14fc0fe824f14a6273c2448a0f14be0fe41fd81c30f8d297e21385450c8d294e27b835f137d20ee213854509ee17d429f81ff10751a3e213854519be0f4627b80530bea0f440f243d5884e17dc2a28a530d1e404452f854509ee249c0f1874b0bbe02f420e83d5069200c42fa8a690c8219ca534c13905ba25540a8468f8a8a109c529868f14bf0d3c21192510c8d294e1fa86468d1f151420e858d19be13dc02981e50d1e49442d44929823e19721e8c3d10a7d16d684d85b50bce39d458e4919817a208a187c929061e11a448c492988de119459b854f1251247657f858315391ae631186b892332c242a7891c861f2bbc2a7891882770b74187813b05a5293e08e8992946b) (ReplayFast.packedGroup 6 0x110c25485f991c222544678cf911bd049e28b8583151e24141ba812716d9173e59c89fe8b4b183c3088b528a8317542a087750bf216c491245418e3e19920faca9b0b062bc2099c10709a617ec3ba87731fe204cc0fa8849027622d44068ead116107d609984d3020e17ec3ba8465063e04ec25284a7114104ce2a081071b7e04cc04881f48a83041c26985fb0eea024438f839b264227dc66088c48267186409941f58a5617a42f389fd119632fc57741c58c0e3224309861118fe34f46df413b8baa1d6433b8a6c80870c240e2813b00861af45fb81f4868b2124990890483eb491c1138344838b04ec021854703a104ee184813a836b173c2a0413b80860d4c0e28feb05ba010c09d864f09ee158442c81f5036a1e941f691230b49193e16e854fa48e12ae4d5928d14e104ee0e288a50086041c09d856110b231b42bf8c888277010c22082dd05ea2864923928d02760b4c09c84ab044e208a255c27f2246415c66b801d06df04ac0ad41998cee066218fc84908ca24120e2c04306a607120fac3a3124d04ce424854f167e045409941c58086120c18480430c7e0b74196862f06de0e8465e4043838a117c2fb804303ea12ac327831f139d193e0e2845f008607d4255869d125112ae33e8bc50f0107d602181c50bee07d42c782fb054e47ac25589cf19162ba2255c1c508be010c0fa82a710ca0b74327865083eb07140fa84cb134e041c34d41f583ea010c255863f038a117c5b184ea83eb2afc0e24043808607d418f81c508be1a7616e81251412028c0ad41f5808617dc0fa858f05f6097c34e8a4a83eb17dc0fa469b84f219da265ca730fe22a120fac4cb05ba26ac34d8fef2439010e0e285f7008620dc4e740438bee07144e781c508be18fc16e892d0c5e13ac021813916ce40440ad41c5838a257418f81f4941312cc5044c958d62294a59fc849192a153a4aec5f7038a07d410f82fd020e0c244d5815d12ba487421487230bfe1dd438f8735087e2c7c5538fff160125762c792370b6a15bc49382dd00b5087e2c785df07a907d60e281d112ba07160e2821f167e0a9c8f581f51917163c17d82650d3b020c27b835f137d07d610f85f5208e26ac16e81f502cd087e0e285f70d3a2cfc2c782fb054e15bc8f5835f124e09942e58083043e215a59fc1c5248e26ac82b824f005604ec0b34a71833e0b4a327c64f178a1eda34ec1c50bee1a742c782fb14e22ba62b78c8b124e172c79447c78122322234ec1c5248e48dc82b41c58bbe1a740e282fd15d2163c1338099063e1f1a574cccd038b1a7427b85df038a163c17d825f04ce4af402687c7137f089c4df47c78f8e0d8a0e2c1c50d3b1a7459f831f15d1333641b81d0990f0bf48444b3f8bee292c574c5f705ba1a6a538c56f009a13e2525ca710b9615bc493469d85ba17dc34e8489020e2ba234dc2f50612292c0da85cb0d3529c692382270b1e0bd418485b5124920de17e892c8d3b18fc41b82dd0d3920de41b862d125b0b744964837a08e48dc2ef82f5054226ac643883684f309e465c47f188d62cfa328c7f102b50c7e2c782fd0966177c18f462b8ac218aa1a2c357068a194218fca7117ee0d2c1af8121044e097c18f82ea932747bc5be412189660484018844f1325331e48782c70a551a3e3ba871f0d1d255e4ab8a0b0a6a277a662cb7507362c9a661c58317391a3e34789f09983045464ad2ab192a17e265fc115116d32f60ad8a2516cd234e23988d299772d8c3db4cb9946e11ac44a4899913211ac4624a518eee1dd42ea8535160a29d42358b2e934f29442c589a68ed31da43f649a7934e11cc4b44cb787461222524cb1b15e60dd453246658cca1d620fdd28d03f621b2492c92525f924ce9468a48922f11c41cd40a981522542340c5e90d0109765d3894a817f020c03f80b3017e0972476c54d235521ee43d8917011223b2054c0a91499243e4878932996732cc4a14b159b662c52659c587122932be475858b1229246e1a9856e921f125c250890e90e721cc24e84a7123532b652e89008cbb1c8432e4ca98cba0d4c2e7869a993b2e6c2c08b8e9937238c2518b82991b0a4c71a4b4193122aa404488c095af162c5714acd96ee161c56640c78072031a3d5d0e10f5525f64be8ad6961f2d4c2328b22957f362c587419983322d5a503c5e90bce2d024c5cf350932129455f49818b662f22440c98b094e126446b487f90fe129c24e898090ff21fc24c888093b327645034ad795ae162c4d84c87819208ac7084c85894a3b325e3cbc71379320e23188c098fb126425388c4931b26345c24c79964e352458f4c7391262e3a3b7c76f1cea1d4496c4ad18c1e2b4242ac855072a341c67a48938b0e2b8a448c89311212fb631d860a9793175c7064bc78b122e3a5e2c0f108430fcc2104ba78b02250a5cfc02d06cd2e3625984b506c124ee49d8cc896f712ac81d4b51896e3e7a548ca910a3e14847c94a919e361474793493b9e360e2478f492b80a20d9a48fc93b1256247a431c51510c508ce76a8d5304663c323eac7d516a22c842318a9096df09146b64b6381e246f25adc40315c52d369938f9a956317643b787510a0616fc73a498b9602127445f43d187a2262a51bcaad093a22824b8d289244e452c2714887910e12a4558487d90fa12a424d888090fb21f424e8970911b))) (q (q (ReplayFast.packedGroup 6 0x12dc6ba4477952e2a645408a6f0c6e1e6c3a287970e6a1c7c310862308ee29942308a5d113a123453b4477862a2a5c54c8a8114de18dc3ce86f912fa17cc170880108fe18348e2890b063632640d9896908ee2272342c68514c925f654c82e1096e3e2245cc5f1117125d654b85e51512273437f898292d71c7c36f84a71c4125962fa85df14a646c226fd24b200103fe2fa84f706920d641ae853f09be03fa4aecaa1008522d645a8a449263267c14c8938925b078c0f080308b3b16744968cf70416332a496c21504123cca2cecf7519b6083478841c1838216741018b708fff188c30f82ab21a61ffc13249278abe249a454ca4511b606cc5bb4833a16e07f445447d789361d4a0e2c10703891d4e08385e50a550dce2ed837284b70494668404b80961f5c419825b202500b60168752925324bc5768a3c819b033488a48f380362e7a477c5f317d923361f78f8e91972d3467545a787ea169a087c359021d1e0e08387829173157c30448b592860a644d64279844e09e223bc58f0bbe0bfc286851503f628ec45a8283056211dc3d548b58b1e177c17f84fb04ce097c04c822723620d2c1af88b482df05bc72b816f1a76367245bd28d13960baa422ca6f1502211454b48b5806204e451d89cb05ad22c61af87208ab315642e841e5869607921ccd14b0731215642a89b891570d6402145e78bd2179c59b48a58aca0872450c14505b122662ec85db13e122362ec85db13d5221642883e090ef1fd42b48ef290cf0aac433413b869a0be409d4867859615c4779483d8bae20f22a7c54f0bea22e2425c989022a221241bc34d16bd0e4603083b1072120360ed89c28a13175c28445898b12424c475458983b2077447a42d38b1223aa062c5f30bba031416947f18c1e49921a0c341077d1f7e30f862d06650db62eb84a506d91dbe2f6849915a11d4e8c383648d0b29bc4e68a970b3e22722ddc60f1ff9140e34285028a131dbc2dc85bb1dde1422342c5bb0d0a1d4a3e9c4030e6d1eee50a8c8113e51e8647184a915c51e0623f905c8eaf2e0c5ad8a948e9f0be494a472382d6436a358c58920650e6684383988d3b3514511469b9612219a342c7250f4119f6113884e88ef12cc0928092827711dc09283550275199606a91968ca30d3457a441ba1be106a327cced0ed235da303cbbd0f0e2f522dac02f1a09150e4fc88728a83150424b849d11b115065ae84a311ad0d5e021835703a62b52285ca070a55074e1ab804314d6150408381d3009e142a2a0c3570086105a285c10703a619dc1ab8043169111262fb8a5f0fa50d5e1ab810700861a2c1a2888d0892127478388aa89f317a45004449820e2ccc78388d486af161c224896506ae12a424d88768893221c1abc587020e0d162ea82870b6616c495140b5816a286a14fc8b70b6216f4172427989fe1ac20f9c4990e9d02d62c389de815f28444754091820e02bc04880b5017e25944a940bf8b0e2b92057c09100862e42048c091016a010c34580af0bca183c05f84f11a62331a05fd0c50eea1d3405f894a815f43143ba8735015d074e021868a812318fc04882fb19c20c048a440b59456010c2fb9241016a25ac51141998ae2311205ac043143502460218091016a06644be81071422259447741c583e626042954199945602d60488043016a25d4083884b11d643143ba874d017f076c28540b5812223d44af8107218a028e3ba874d258d02460218b91020e17943078043014602d44ba8091153a14aa05ac043020e179430789750d0a14aa051c107008625d44f18676812311ec09280b50f76028c0a48a2c8087010c0878091017e066427b835f137e32520ccc10f0122163c42c90470bea13dc099c5df0f55024604883530122041c89c81990c0e071424a82790266049417c82c503a509e60e8827883a7117c09982f9027504ce65c888d026617ea0e2c5d50caa14ac33b90510b6e17a44988999232a28120ccc107021e13dc04891390bea48743678c890bbe0d7c53e8449114e0be40e8813b92e24742093c4a508e21502048c10f0ca202442fa862b03a104769288542812344e408e9139020e02440cc411d820e17dc14f81c4821f04741a98127021e1b3c39181070689049e0878fea823b17dc087811d024e04ec0e8411d821e041c39189290bfe1dd438f86cf03a5043e09385f7023a043a09dca3106be0d2c57b8120823b049423d835f070225c42c78ca8821f049c08e82ff252a13e4021810e823b047408384d30bf61dd489c83d1027507ee0fd85b4868b17fc3ba871f03a70d14644411d89f2049c02181071462193c087c2f9095e043c2c783571046215c0fd81d2821f0be40b2811d02723fec08744f9824e12bc2fb865105fe163c162856f09f10b1609182c48ca3041c55f864f8d9e44e41e88c888c0f183c30888f28bf3184c3088e05245504ce2ea877714a214d444c412782660d4c0934443914e14aa093c133024e110c08384d30bf2181c3088cb90a5517e626985fb0ef61d5c3ba85d50c9e1844582852b0bf21f7a327c8f30cee266c254846b1199110e1a9844314a9181e559846b14ad110e2c1890508d62a3a093c13306a6049c5728607114e110a303c1270a2e2b742798597120a14a452c4127820e17fc3ba85d5024e2e7458288e4824f134c08385ff0ee61ca43bd8757024e) (ReplayFast.packedGroup 6 0x3a520e5c3e51e39030e0638cc9006a3c8c04780151e3e09dc331866f0396030a063cf1b01ce354c79180151e3e072c00a8f1f07ce3a540738d53012e3c84047859b0e2e1c54853866f101e36dc063800706f607a622a817d827a382a063c0e71aa6030c74a4097812e0e940478066812f3c8c04b8f1b1aa6332400a8f1f07ce023c068817d0e2e031c20381cb87860f140d4c6e11e39031e261903c8187034405b880f0186023204bcf1b011e005478f80d101ce03a46648f0f009a06a406380690f2200dc7928db70746113c2df809710c506a600a8f1f1e463c6c0738e9501d23c3c1f3808f01a202ec334866b0db61bbc20684c303521b343c786b31e3106a604783a300cd05f604790b10ec9031e6648967018e3b52047c0151e3e023c0b6cf21070a3c6a061c16d1b6d023e1c180151e3e034449d8f1b01da039c02e83e7070e3c3c6a98e951e4a01dc061866f011e3c9c1388679032a051470540c3808e030c1e183c51e3a0ce40be8363089e36da061c80f029636da047c04701ce354c74a80ed1e1e023c78e8339029605146db8e0b018605f63c1817d0a2a3b52047c0151e3e0f9c02e80e71aa6005478f83c500ee3a540768f0f011e3b5426e866d156a3c644018f22811f14542b8847f079900560688c1d01e203ac0778f0f1aa63a546648077006a015c00a8f27011e33ec03487ed1daa0e0c0d4829d0f1a27d478d81ed049619bc78683b904d63c741f58678811f005479380ef19923a540758d5301e23c3c06886630cde09ec0e58db71e46332414e8f21006a136478d838f00a23c9419283c309ba023c76a822d046214540f48f0c835306a4790829d871a3c6a13dc3b9053905b60b4816d04f6397a14ecf1d1e36198437e80151e4e03bc664805701d6354c03b8e9501e23c3c1f587d1156a146c78c91911e45072e331866f02e205f441686eb1daa08b43748f0c8353065c78c87bd1e4500560788f0f04e203bc664805701d6354c01a80771d2a034460e8f1b07de1fe4790838d04ee19843318669156a1c2c33786db1e32064c0ca8e5f1c16005476a86bb046a06a44b3829c802b03bc0ad810901660b3c42e90e1039640b400a8d8e83db014c01a878d0a2a1e0c0f6822d011e20b41e18db7089e16fa3fcc0b7223a3c8a3c1c3650ab60f0c4078db689c31c4c270473d87ce037c2038717214e42c46a6472b97c618c238dd06d141a10e224fc29903ae18643ba877f0d961b7c24f824289af08b428a80fe887b2b4c429843d09ad1c462f990ce8c9b06947f3449fa32a0b0415b86f9193243640cb8839093e00fa123c2470c9a21c237fccb514511af692182ff12b6041404086bd24860bfc4ad810501020d741a486d5844e00c235ec6d5069224b235cc63f0d79103e0d986f90d4a0c746468d668127188404943e38bb20f8a1a8c40f06a22b6a34cc40f00c11a162c585db0ca9196624b85cd8f161cec32c45bf8a2a0d821dec571077916be6ef86328aab0fcc2aa457d8bae22322a7c07b233d12364258960885b079c60982ef85de1fea094c1290e410bbe17787f9216a2582183c30905ba153a177c9450ff226ba14dc9c713610a2e1a48042839b17c48e24067860e2a5c0e68a9512ea019c51781cd152a43143bb829b113a17542ef828b14b20bbc1ea857f0a6a29da177ca81051629640338a2f039a2a545478a770b0643143ba875f0e6a0ecc67092d310420c042df815d0afa0bba145c067145e073454a85df0536227425a858d05422a041ac8a650b5e10b453b4067839a2a5486287731fe21dd43af829b113a2004033848d0d0a0c0417c82eb1b1229dc0b281630516010c2e6835914ca1cf424c86768b9b0894113835d07922b6a145c29b113a0c046c4816514ee0be40e68a9510020a2c4968a6f0e220d2c532428b86020a6c44e82f905d60724547822b0e7a093c8f2828b151a173490e4685839a338454a44b98b2a1e0a033c1cd152a43143bf86f9091a273448585df039a0c54320829b113a2a5425c89690b1e0bfc53b806703e6299225cc1cd062a190454a829b113a17540eb829919320c0417c86d705d6296453b821b200512360e688fc85370a6c4e642df83c2078c0f2429b860e073454a816905360d5c0ea88950baa1a6416f84778c363a9c29542df853629642c18a8e8537073454a829b05bd0c1e0e6810715290a6e14d835915110b7e08381cd152a29942538abf19810a6e0e68a95152e041c2f28f07151d073608b829b15120c1c44e89cd1216076c54b8a991502073434c8a2f14de18dc3cb879d0dbe20f437c82c114b2326408882de860f05a454c8a81039a1a1454c8a81039a0a6c54485d70d3211fc82e8a2f0dfe0aa20e6c3010be60a6c54488010d320b8454c82d505ae2a0453783070c161834311854505d6073423b8a65133a273452c858709421c6a23bca8114de11845a84307952e17b4096829b15121a6422f847f0282299424f842b139a1174642872b14b225ac53d889d05bf490c4b441178c7a0b7c08b429b95322a0454b8a6f0bda0a6c18085f305c20b5416b812d060e117c23f8a650856127c82943078c16471435c429b952e2a645408a6f0c6e1e5c38f829b145e41743c0845f060e299214dca9715322a0453786370f3a1be42f982e108ee182c1ee890b08be299464c84b9108a48bc14d91dd0f8a)) (q (ReplayFast.packedGroup 6 0x47aa02cc05903160084790829d01b6001c6db80371e46069c000805907e61fcc78682770cc619bc0368d5302e2022c375822d1e1e0a0c8dd406d8cc21b0c0d3800107e61fcc786803f00fe26cc3f18555045a4b3c134822080b3008479080071b6e3c7c2648059199200dc44b405980423c8478f80011e4600446a9807f0fc63c9c0b68f1b007e3c7419b806d1e4a0e9c02c406d80da493a02cc01100b101b685387170f650086791806d00420214008805912750216791806d0002021202cc7c51aa50086791806d000e36dc000808d199200dc06d80690cc619bc01083f309b2107c1e183d9014100860038db71e460234664803701b601a4330868d01ca3c8c0088d53009a01fc78f806d14de3c6c01f8f1d07d60cdc0038db7011a332401b80db00d2198437e837d0bde19ac37790b100ba117c03e8001183a306c60f81a50042064c0cb8e5f1e3204243f182cf1e4e43842918031037e190c07d80fd22de10ca010c07f007e3c741f5805d00fa000438582690042033c78783fb1e4e153c786805908110236036800110c900460038db702e20042036c383007e3c7478d833707d601740038db700020e741d283a31e3e332479280e3006e01a405e806d0cc21bf4346837d15221f8c78c819711fe3c3421281a3034a397c70580f9212d01661e19276807f3c8c01f8d5307ee4bda01fce95000e36dc0b883b9002100ce1b089a10cb900561168ed5046a3c3c043823304fe00041564011802224ec0088cc9000e36dc78f803b03da0f0c1e280591e39004678f80010022014c0038db700e63c6c1f383a51e420e0c01d80df002a00ca008c08700023b54008822d046608d49398f0e80233c7c06c80071b6e00ec0458671214e030c792808d008e00fc07c8e5f01020044000807307060e9474a8f211e36132463a83e706fa065c5488f190fc63c8a061c08d0002405a046c08d199224ec3c3408d845a021c00080c724e608ca01fcf1f1e3600fc790808d0672037a046c03f1e423c7c06c80071b6e00ec0008f1d078a023433886870236030c664810107062192080c0071b6e00ec78f8f211e3a0f1406c808d0cea1bbc1f2840708c2287478d40c3872607b201fcf1f000e36dc01d803f1992030c78e83c5127607b2061c03f1992001c6db803b127607b41e180598672030a01fc45f1e3e03640038db7183e011c1d28e95028a382c78d80591e3a0ce40808195007600fc41f83c30d11040678f80d909863c8c2238e5f0202040e20180668203001c6db803b22da023202cc3e7032a016406c803b00ee0f1419b808d107200fc338866d098e1a1c34886490df604643bc82b5076a115c22c84f50b8903960978e0a81bf0f9c0038db700760e1401983c51e3a0f0c06140c799923b547878967089902864078d52813f038489b404b87be0d82024c0071b6e06940d18e0b1d2a397c0b58304800f001c78f8f1b00963c848088cc9071a012c0038f1f20223324024875b1aa63c6c0288f210eca1984333868d0d5a1cc404f843b0256040c0828e0b1cbe1154979409f80963c8402480e5098611d47058103013d001e78d804b1e42012400083e7070a031c38b87132162001c78e80a11aa61d94664813d1c163a5422a8195026102861e980a0818f3c6c0258f210f663a52003c04b1e420e1402480e50986429c858810103d23c8c66487651d2a001c6a9409f9e46206472f87011d29012e00080e50092052c66484c31e36012c1188f1f12760f9c06f844f018e0f0c39e84070a361c5c858806d0eca1b646a98ed5013e0f7c256851504b236e42b640c781be012407284c3000247ac5318d5306721d9478e866b078a3552025c48301c901260638d531d2a05ec72f8193030601240b480e502fa012c0c5d0111991012e78d84c3183a036c0dc86ab2162012c76a86d919f60e347878f2104c20dc2025c3d9183a012c791417d818e354c74a817b1cbe064c0b480e509863c7c07181b90d5e1bbc78d83e702fa24ec206417d9e3e3c6c1f38e9501ca130c0b480e302963c841c2817c82b30f0c1e981cb080d031e0b480c719923a540c58f1f12760564791418b8316397c74a80c7199203940d082071e41068604080d302d2130c0008f1b071a1d9433186670cde1ab40dc81971e463c641f981a10f963c343758f0e83173a540638cc9006a034c04380e5095e05a4261800102ba1c040c586ab0d52188c858866f0eca02341c183c3127608c421084e484630394103c4d91e45031e74a80c71e3e0394103814b1e4205a42618f1b070a0f9c0bec17d032a0c1422a81310d4d031e000814b074204f4063420781aa3a520f6c76501a6469a0d4ca4f0f7504c637e868d06f60044098400781c6000403f809f01420f0c1e98f1d00fa0f9420387170e2a42c438682770db2001c76a83b50cf609349678f0f0fc607b478c415981c600d43b286630cde023493483c303510086000802104de3c9c3f18f1880db3c9466490a721621d94034806d1aa6001c36682070ed62a4414290ca81cb12dc79140c790ca0562061c9ef1e45025e11a8768811f0e54033403381b2323c0464015878a0ce478e4001812e3c840638cc90186354c74a80151e3e13240748f0f00ae023c06880b71e360f9c9288f2704e2039444b8713000200dc3858db7032600cc72f41ed80ae2ad427040c38186) (ReplayFast.packedGroup 6 0x5ac17c813f096623d42ed8085127e24e4309892f0cb2490c169818386b2250a0b5c1b912a2041c0428879027e24fc49c81bd069a05ac03385ff125e1df437a87452262060a0dec9390c26021447a8879127e128c1ab82c703aa04f20dcc879010a24fc08b890103660b8425b8eb682d70214534413f827e2544042892103f2041c2ff87750e3e0e6c49c413f827e05ac243905c82d7021449088f5127e24040dc8879036604540b541b9827e06e43228948837304fc0dc88a5128506e647a89530c1e021409f89d9124206f492182d30b1206e424541bd922a0db40dcc5450439057e3f2892e827f04fc08b8900827f24e447a8085127e24bc490806708da1f343e481b90dca1bdc0de88790366045415988a3063a0c6c16084050802057c09f86d2837b021449f89d911ea176c3098067125e06e43c589210e1e245492186468373021449f892108da2764742409f832e027a084c5cb021106de2f08b7a836b13fc23e41a389ee249a0d0c499144d062e0458a28830711cc656417d809a25c20aac3a715f104b63078426821317240da408592a6021443c8939093a2a644a88107026a19dc49780ad05ee191a042c95302fa2a644a885e5010a23d4088810705ca170c088810712421adc1cb4085810a2a644a881070212120c0be892102aa24bc35b812d08561a02084ca9912a224e4033817d1242254c2f2810882fb02140be828d0f8a096a0bec18312a205f449c4183810a18ec26a417d92a6183c1a9834d19661f5c48a410988e21b242fe4085830605f4084892112721b3c49786470109060e170895082fb042449082e112a2041c0be86bd122a254c25282c70ced05f61708951020e042447a894312a224844a5843d11f50426170817d12a2041c3e789510212250c3288939136e2454659849b050d042635e8043021219fa0bec9c905c205ee257803f04b611ec17c8359058a25c20b9c5db0eb21dd409a816d822e25420b5ce1b125d05662078726827f128c11a823722e504f62ea847682770be450c8a21215504d608390c48263160c956412f99361fac8f08a4d22ee28a208dc13512a504661e181d2821307844584101895a19ca07ec2f723c903ee08a83e281f3014c28c40e59ed23bf41078cee81c712a42c5865481c308a47b540df95220dda06cc91f1211035612089471362075c50f40c785de3012061c4a71981026e17b82671176026c36a40b5844a0d42057c34f008502862ef830e8117280404589f108ca1a3c173408b820e28ac04580af1436028450989df218a1df43a28a0108d20c9c1a980668143028450d80af936e029e51180a3820e3c1a050c0a106a6204a050ca0b0116277c309849b1456179405080b521350286515920f0eee022c02185d50fce0b7c4ab408b811628aa046c30125f9022e08385e514460d647838a1a810b12643a3406d895a36e2031ccef04123da202ccae119dd013e083804e809348e43aa86e7057616f4245404191e207644ac403f807e001c0f382ab008222d44d68a451286286c0eb8c03135a27145a28b650bd217ec295849b093d010601f80070b1201044af80490b821dd2024c5fb0bd22652020c007007e010402480a309f217ea024c007007e2842020c0af11e900fe0838007937a0aac05481e705de219c003924118062f1c56280a7007e012402088e30f42129c1a68b24808304ec488403f92a2186c8008f370df21b44373821b0602436412182c102e20bac17c88e2800f0aac0f380a905de300c4338877178e01045c7803f137a02a41558ee709860e0c5148a4d12a2463c35f86f30432085c86c8c9903e20c040cb8acb027e36bc0b980068083079c05482ef10ce01240208b8e809320dc4ec40418556079c05482ef18062f1c01fc48b145100ee8c68b7c806f18b430f88af0fbd008679c8fdb0a4e3ef200acf3b0a423efa008c0b9050a23a2000c0011d29001e01b827721662e62000c03f1e3a00041f58f1a80030084000800702da3c7a003c0211e42000414e818a8003005479380591e32065c0108f211e4600fc78e807d000e36dc000803b199200dc06d827700da198c333826f04ea19bc3568f0f084a00440248d53099209244d98f1e8077005479380591e32008479180070002018c042803b04ea0104212408580ba3c6a031cf230042001c07180d501c23c7c6a98f0f00fe088c020c1a502a900ee79180151e4e0fec02c8f19032e0084790803f1e3a01f40038db7000219e4385866f0d4e00446a9807f008200ec0b58e5f0346033c1428f0f062e06f4264807307423c7a01dc197007e3c7403e870b0d4e420c04f87a709863c3c78f83a10f1100460cb80071b6e05c4008882d013e06dc1168f0f062a1dc200ac0591e32065c01f8f1d00fa001c6db827d00c6354c01d80d5002200540c5806d80ae021200ac0211e42005414e8cc8802b018c6a98011000e36dc06a80591e3209f40cb80211e4200fc78e807d1e3601741c586791e4a19bc84f80151059018e0108f2300023074036838302da3c7c1f989b30eb60f64031406d80b23c6413e8197007e3c7403e80071b6e01b46648057006e036c042d07304ed01b602c8f1904fa00847908f230002307478d805d00da3c7c1f989b30eb60f641d0806385fe018c809841e80db065c01f8f1d00fa000407184c9103a420c377816902b2)))) (q (q (q (ReplayFast.packedGroup 6 0x26004886903a7121482e4009909a21a482e847f13b21e8c0e987e120ba11fc40b84870fee20ac171863d0bba01dc03d8847096e1f4c36288090f3618dc18082f5201a0cac32f87af022a00246e141d3a0ba11fc22f807900fa074c69f881483a70b8c31e905d08fe0bd44ec807903a6209c91e8a3e83a7417422f807900fa34fa0c9c1931ce1072e8768266837f274401841bd8b1226b20dcc10719c2296c64441b183be2faa0d5c67d03a105f664e8a430d7a4732092d0e5066502e605c90ee814f075c0ed89ac8147076c2a585488083028c02089fa8147076c092404f88c6019a019c0a30066041c02785a5014e22ac0ea8359120a19dc09e8a04814f029c5a785811689029e01981070cee2d4c47d8b48809f00cc05386cf009d029e23580a300ce0d341a9868a8147029c2328b1f0146029c2328dbf0066160402740a3814e11946df80a300662c440be804e814f028c0198107169e029c33b817d8b02297a053c8fb162d028e05380a30115029e55f834f063d028e55f80a30066041c0538033020e19dc58740a78c2214ac09e85e309a6075431540a39fd600cc08380a7035606c40ea80a302f906c60d580a7142617e40198107027a2b341a685cf138606e20d5c0a7142617e40198107115607540d5813d12e62e040f082f706a6294c2e785e70b0617ec2658aaf015a2aea053c47308d229bc1a9846908e629bc1a685f90066041c05181d5014d028e1a6845f0bf21784019810706ae07445c083550686028c41983450a15029e0d8813d014e270c7a941b19446270c4fd41ab8066041c1a6835902fb173c47d81b8824b075c4c840a38066041c05184691599028e05180a79686161c55940a391f63d4a019c107037e126c0198125014617a478380a713f2244a051cab30146179455c4125806606c40d581bd0a02194415c4033836200cc1a6835900ce11ac5a24033836206f40d5849508be072c12d82f90e9e19fc09282c50e4200cc45581e102f9072e0d88353037e126c56a41bf837e041c5998f07014e27e449b41bf8362117c0d581bd037e096c3a7867f086a10dc5b288ab125a05f20dfc1b1069a0d64033846b165906c60df81b108a20f441a78a1708ca2bea0d8c49b09322a9c0df81b1157d06fe0de81ab020e17dc0df87d5144628440e58499093626145528591013a10541db84e883972cbc2328afe837f041c0df849916663c1a0dfc1cb15e506f60de81bf0a8622220dfc1bd037e17a423581d3014623541a6889a83a711ac24e81cb11aa0d3453a41cb8bd2028a0dfc1bf093a2cc20dfc1bd111627e443a41bd837a06fc0e588c51192126c1ac8a36839706fc254849d155a0d6459641bf98fa22ca0dec465037a1274580849d114e0d645b241bd917e229c1ac88da83630d3c52f41ab836206aa0dccfb900cd06c64ec81b113b20d341a9823f166a028c84241b18942125c14a41ab8a82276422f85cf099620bc2148435086e234c2f280a313b217540d5880b036222ac49681d083632d648058ac883570d6411e4183841e3bd20bcd0d3044505ce23385ba82db160c308849b076615ec630920082d70d242da402d9fde00b40b341618e46488a0afc1db011904fe2c384a10a0903863a681db0a0d024e4b3808d811a045c042c10511d623d40708879010a24fc2518093022225440b08921020e0a7c5088183195d04164978953010a24fc0708879020a06c40d588f50946024c08887cd0f9217b409f895107ae1344468846920961dcc6cd92bf0e521a442e182b7212e117209fc13f0b22021449f80e110f2023417d88f50c7a0b8c19683010b3e23e4490413f810a24fc070808d05f623d40498111027e254431e82e3065a0c049178781124104fe2f6835708d23f1a082c08d11ea038443c8085127e128c0498111020a0b0415e81d50b7a045c4a8894b12a61d4c0b08ba711562482082c0930222021449f86e50e4a04140af8920820b024c08880e110f2021449f84a30dca1a8c0bc8745020a245409f83c7099d04fe48a905111ea176c29a8938820b023447a80e110f2021449f84a312a6183c0b9835904b902360708879010a24fc0498111120206cc09f8647020a328c0ae816b0dbe1bcc046831a82d7038447a8901027e21e40498111010a24fc25181051946057432382f70afe0b0415e81d50b6e4bf4207895306021e748174105827e191c17b894b052e09742bf80e111ea2404042893f10f206cc04981110d421a8c82886f705820c7418d81d505260c041ac826725fa04145bc413f9202021449f80e110f2024c08888f50946435c651815d036605e42ed894b0c220aa411c830125fa23aa070c093022202140708921027e25444a9816b0be624fc170892f245e0c0425b82d702823e7a0b5c085127e1184497413f91ea024c0888085127e0584092892081c30494049c1b90f9e04fc0b581bd037e32cc497891505f223d42ed809300a607ac0e482eb12a60c0449e8938812706e4049809102d9024e0dc87cf027e05ac0de81bf1966250c4978085121e24fc049894b0c2223ec473854518ee2542049c2f901260384006804d02421c8419e8f2f0c81038611380e1056222ea0dfc2f90966192c1a5835f0242089c0f080e11176491c04982b0837b24bc042893f02d606e4657890f05f204fc47a85db127212cc30985cc8373) (ReplayFast.packedGroup 6 0x288a0b3c47103e104ce4c38499133d030e0838033018501be3ba80748043053c0374015972a1d5c20e856f002a008201dc03b08de3bfa085ca2506dd03fe2c288e0802b005428f851d1e5902c60a788a081530d2c090401f820e07e200dc01b0eea01d43cb82f70b1e4bf481f83010436007c05480b1092a27646dc89dc81534bf400d877500ea163c054921c803f006c00f921d25fa1dd403a858f015302a42af8b24815313dc2fa80a8803f40fc10d92fd0602006c3ba80750f2e007c4ec80b1909231e4593863524ea16ac2d98ac71631007e26d8c79172a49d4594401b85ee163c058801b03c6007c4bf903f04ca02640b3401f843602c40f18043003e0efc07f817b081631e408584db15522c840b68b02821721246df81a2816304cc5c0810b10ae13b46df875f02f6059481f821b0162136c4ec81ed0bb621243ac41ed93a6288c09889e682f736fc17b858f03da21240d18db9092a05ea0f6caa91642275458288c0834727640bdc8990eb104ce07f82f70265042e07f82f7021604ce03a87731fe217546df813302f604cc30c81f5123a160c0568aaa82f71d7c3ac898b23ca0f2a099caa516462bc457f849b0159042e08585f315522c844ea8dbf0b0624d43ac410b81fe1d7c39a810b0bb605ec5548b210c2204cc581417b85ee163c6df88490eb212546dc89d88267160c80f410b8bbe174421489d313da288c27989e71ffe04c40ae88bc81ff1cd42c7921d044203fc4f989d30abe486c4f284811602288c9618b0a81ff088427b85f505ee163c2ef85db01fe078c0d1885910922aa45908a7d009a18445828759118247444ec40ffa43a13dc2fa875f0dbe163c2ef91b10f56216408681d51716088490e84f70bea163c97e903f043602c42af80a9a43602a4161853e81632aa459081311605027e08385511729024e0cb826f013e1ab4058405f871a019a013c5f50bbe13dc2e88093045a04cc11885f5012608b4114805f01fe04cc01985df09ee1744013817b0516042c116842900ea1dfc37c87750e3e1dcc21c810d05e20bcc17c8301058607b421f8b27160215e4579410b812608b409985f514f2177c27b85d102f60a2c21c810b049e08ac1888aca82f7017c26b809282670d642fa88ab03aa024c11682290116041c099817b03a104ce09988a703f104ce11691388127177c27b85f50ba2024c0998b81044704f445841338bea024c45581d50116041c1148133044605ec89c823682f717dc0bd423790fa07e2111c1330116024c45581d5020e088c119c1d112c504ce1ac8093812608cc25685f50bbe13dc2e8823705f23fec0994237811608840198107046e08844c342378186220a119c2210bea177c27b85d104631c6c0214223a27207e2049c5f5044200cc03a87750bbe13dc2e884290445009e2fb8027012508a616e8e648447276438f843f130d08862fa84f70066177c2e880750eea1c7c0838133021a4bf41808793198904f60f08278814312b405040af820e04f202fc35300be02bc38d921c80bf022c1a9822113b2186403a87750dbe02bc0ea82c102220aec2de803317021584083921d06a60d3c414810d00be1f1a110c08b015e0d4c03a87750dbe075415d85c30b7a0d3c38f85d50eb200cc21f8848842f01d43ba81070baa1d6433b861316e9076623681d91561081e30c831d0632090c0cb866483f304f42d885bd215d07c62398b0a8013002455a41eb80122b020dcc0091b35055e0048a9281630024058413780121c2a08ec009026d02a605485f50bbe13dc2b081b5243a24640858955194d02a63d285611f2215840548f9707f20eea054c3830a361f44381903706a6158427b85df0bea48743d580f502160434715908d1ce5024e2fa82d50602041c27b8e650556024c2b08f670a7612e408d40938bea4c2c2fa8e650556487428a811d0125009e0f585710bea39940548545115606e40408083004e02cc51887d905e621945b3880706020b340f8845f02ad07c62ff8c890efe1be40f641b98ae202a4021835d0a5a22ac14585f516fe17440fe8031021a06e42ac41ed90e621fc64c889083730c4c180804306ba16340ff81fd027642ac311862f03720f241cc84e683731b3c01989d9037107ae5bf85f5141a4a9c01140a980ce26f42fa8e650152062a08ec5f5023a2192054c0a9007e177c155886b010a075c0f58ee7172a28340e385f510b907ae28d85510ade3d9a0f4c8b90c3e1e620efca9913b107662dc86150a0505de24f852a826b041c052ca0b133e28445b2406f9f2221940778f9d00de3e84044c38500cd01be432806f1d7203b43e28d77028a052c7158dcf23ba3d9c6bb822d046a3d3c8748efa80fb072c541407b929e15a202ac055058101e62f98b0c80ef09541c88741241500364f0888f01122582004c00900f201f443781350eea1cd4006884080eb041c01985fe80a3075c046400980120142006c49310690026006807900fa00240bb869f0e662084420400d801a1ed2028c86915322132004c0090fdd00364348a9903a207a44b781d9001a0ba40ef400d8cfa05940ec81e90bba1b5c03a8adb00a2003203ac3cf014a01d403e807700f636946af8253044a058c34c84bb1b0907a625b911700fa01dc0ec8d8483bf01dc03d82e11ab90766426809d10221efc03c807d00f6218442085830b59)) (q (ReplayFast.packedGroup 6 0x414035812f0706035c05e8545000e177c2f0800d01d62bac4f4804d02d231346058c3506d200e400b83350cc2199c37e86ad0476318c1fa8423019e130c0c88b9917e900362ef85e122b6053400c8013020a0e0c00386290bba189413381a716ce0d5c0dc8c01179a2f745a0800d046e12320dcc01906ae1894003862904ce177c2ee81b905de2f2a0dcc013042a00641ab85dd10f506a62ee82351379069e069800702d2065c6058c3517a608448dc90df0d75065e31385df0c52178419c8a7f031d053600c801300d604bc31385df0c5217840a68bb9067227a41e78a7f031e06a2097c5450b92171c1478539025d05360a68013000e2ec400c8bad0422041406b8197017a1514313861d037203ac57589b30846033c0b4822d09862eac27281bb034e2ed20dcc14d020a2edc00c8bad000e2ec41c180130bbe17745d281a902d21aec33890a702461f420d4cbad000e2ec45d282350c4a18a413385df0bc2456c2ee8b6706ae12345d4414d820a2edc19b819700322eb40038bb100d60e0c00983c307b22e9426e8671214e493c3e88bc30a360a3c2d14105820a004a06bc0130bbe17741ce82ca812f04bc009406b802615142ef803d8b92171c2ee814c802700f41ce803d0032004c1f9841300d60044608406b81ae00f2009c03d01ae025c01e801900260e7c0354017841e005a035c383000e30ec6098c55041e037401c806b0cc21bf43e883b918bd004e01e81b90032304c28d8013002210544a089cb22fa06a20dcc51b0371065e1f98bbe812f065c01ec0190bbe177401e85711826001c61d820f0bbe17841b083d90786025c5eb403d8bbe17742b88bc08027004c01e8bc107522dfa01ec013073a00f45bf80071876312c13785df0c5218742ee832f17fa00fc18b822d0fd100f600980190bbe177456f8c128027006401e8013073e304a009c03d0026065e1cf8bc0802700f41c180070bbe18a430e85dd0072004c6198c47041e037403586690db60cbc0f58bf2802700f41cf80131895035e1cf8c6a807b00642ef85dd00ce082c01e857118d500f600385df0bc208345d88bb5176e09bc02e8361079e0f641e18bb9174a0fac01e80d7046a1ad40cb8baa841b019c00385df0bc20e34619836107b2083c1e1809717a1082e5d68c09071a303a0fcc20f08361372069c00701ba034c5e641f58c5228620f5d0dd045a00fa0dcc5df0bba15a2009cbc10072001c61d820f04de189c2ef86290c3a17843128bfd032e06e41f58c5f13d20ce41e78bd714fe004c39541b99782001c61d80dd03d506a66158ca482f3001c106820b1761051e2908b94825f177c0fa41238a361fd208cc90703cd03c63f182da8033014c00385df0c52178431281e70b6a47541b483d90395001e08c80070bbe17742b88007024604bc00c8bc120321f140a3817901e1048e09780070bbe1774091856d00162a8c5e0412382463a5a097c00700ce177c2ee812f0352313c1ca857118a906a6097800700ce177c2ee8389071e15c4633412f800e019c2ee85e116fe046462a838d18d6122426c8c6e8247001c5bf4119800e04162ef85dd059503c631385df0bc218945e0836111e60a8c0238884800f001c00cc019010600a403f8be92521031e2ee8084800f001c30e89a4800f189c30e90d3018e0a0400384830f71001e00380c7050246ac2ee83830bbe16842b482b122be14c40688105036203c2082c5dd0bbe00fc140915f0b4217840088105196e31241618c42820b08b409181d50bba0a4c2ef8301020a0464639812e824717742f083c3024504662ee85e10232048e65b8bd518ae2ef2082c6270c52048c0c740f197de30145d68c0d1796305c16482c300ae1d945f28c07216206540dc40c7818e177400385df0ad203342e485c714cd031e14285c70b92001c2ef85dd194100462ef85dd0bc206a42cc88c703b6230c5a340078706041400880bb01da03c407483f1075e117c06390f5000d053629f87f4818f17844ec80e901e203b405d80b70bbe17741538231178e0bbc1158bad17962e8c6048c0d164a1fd43b283e70a36198437e837d06fe10c473a40118022051c00881050706189c2ef85c90b8e17743fa92410a3614fc74b80c707ea0fe41fd883118ba314c63287d10e0e19ac0a68c110363014c658414d8bbe17742f08323177e0e946348b1503b61662063c011020a031a008c011020b0e0c31386290c3a18940838c45047a053c08240c78c52187416e80c7054e0c2c196414785ba3112082c14d028e2ff45e081b10e55001e31385df0bba18941f08c730bc217742ef8007045a07e49208b250bba177c00385e113b204145c787dd03b614220fccbc118ce317c22d8bd68023033486985df0b92171c2ee80cf00221fd40fc423d806608e60838c6a846f077446e42318bbe4a7415281e6818f177c2ee81e7018d08ae2ef85dd085907e62ee840b0c0a31c20fac5dd0fe9070e2ee818b03b604120a0cb890b2e2e42091c12305021db40b486270bbe18742ee85e1045a46ac8af8cb10282053427581c30c0e07d40d48787096e2f2c5b488c70d2507d62ef8bab0ba62eb20e1c38316fe070a0a0c5c705ae2ecc6208bcf02821e1c1c98c4283e3052c3e287fc83db11fc03c41a38b26284a07dc4a701f505ee1558ee682db076c9088504803f1d6430a8611003e) (ReplayFast.packedGroup 6 0x267c1838a4116ba235c0d98541001a2dcc598801700ce119c26687490df224c418e40178a82282c5ba860f0ec222945b2401396ba00345b985f316ea004c18092fd033e0b8416b4013860e290446b81b306361bc47f886371661004600184950ce6258a006c30711ae2d7403a877d0e8a128c52081b3243e2cc2003c1010007000c22f800d0c4e18742ee85e10f5a1f72001c5df0bba00440018007059631aa003cb7f000700341d380110bba31ac2ef87f50006001c61c8c6b001a17242e3853b004a303c108808c802300440018e97001a177c2ee814f0fea3112008c00d075a2dfa001c00d00060e9c008801318dd00462a2800d0022177c012803c8027003400986250c5200442ef81e7008a475400381cb0286039c94e80250b8e03c2008c013001a053c01c8011002e000c00683a718d5005e00b8013000e17742a2804d1872303c035821105860b7402b8902809b00e4008c11100260034313861d0f5a00440a18c968073004c01c804c80d7309c63585c90b8e1774628853f028d0136006814f009900e622f8013001a189c30e814917b21eb40084003801a001c314862500722c740014039960e0032001c00d0f8a00340098149029e019c00b86270c5217742f0818f0072000c0358bef1796303c0b88c83057d01ae00b85df0bba0bba001c00717b22f7411a80028073019c2ee85e1131212345f08463132d005e0fa80170072004c006807102860fec2e386290fc60b6c14788f7019d015e0038c4918720c5c5fc4039807216542ef806700ae01ac0c3869680d700e403380570026003400385df0bba053c61c8c6b0ada1f14583851b0a622f5460781c1184d015e23582be8073004c00686270bbe18a430e85dd0c4a00e4033814f02922f8423880570ae21caa02bc5df0bc2154c5894039820e00e4009808517c217842ca800d0c4e18a430e86250e560c341d584eb141d00e601c8012809b05245f04017801a013400b83ab020e31ba00bc013001a053c026801700ae2da4035408582920032035c5e11fd9015e00683a70471013600b85e10026019c0b38c690073053c006401780260034313861d029e1392009c013002e31140038c2f001a177c2e485c70bba1fd4046853f042200946024017874e0032009c013001a005c00686270bbe1784312804706c20d9c19c87c507c1005e07785a88027004c620801700ce00e41c38c3e8073005c2ef85dd0331005e00683a50026189c30e84ea802700341d085df0bba0ef2006c5dd010a013400b851b0026003400385df0c521774312803903ce098c035805717762ebc0bc8bc10ae20e0c5e085df0b6a17841d189e919262edc5de8bb907861f4485387170b362eaa02bc625000e18a42ef81e7120e007413185b50e5e177448682150412309461485710706146c2ef85e113d2324c6108c23013a443c095870700ae2f6a035c04d0c4a001c31485df002600e40f38907003a098c2da872f002e146c00685dd0bc230dc5d88c19121a05e461d8571070630cc4f48c93186a0274887812b0e0e2f7402bc66b1381013602681c900a64752026c0130bba021401cc039009a2eb41048bfe809b083c2ba4039800e2ec460082051831005e00980070bbe17742b487f5178230ec61482090109004e00385df0c52177431280130ad21fd49468bc11876005c01c8c1304be083c4754039800e177c3148625038e046200bc5df045a079c0038c3b182608bc61640138bbe177400b81e700262eb400cc18b014e0232009c013009a005c00c800d0071013600685df0bba0e0c2b88922807317742ef803f03ce146c02685950a62319c62a822b18260f9c048820f007203541e18a8711a231ea026c0670bba177c01f81e70b92171c29c83a3011a083c60786270bba178441887dc802f004c2ef85dd002e2f042b881b107462eb45de81c300662e3a00bc019002e023410781b11811005e00c80130a36003400386290c4a01342988c67124606c41338c1313d200e400b805718bd013600c851b001a177c2e485c70bba14e42b88383000e18a431281b104ce27a40268c0d18b200e451a8016809b013460b8c630072005c02bd133221d0136138808d041e302c602879505860b24603819d17c90066009851b001a001c61d8c37176214c46198c3d009a2f3461782c3059230c45f3827d033a1e5400c404d800e06c42ef86290c3a1774312808704ce049401f40138362001c0098bb10bba30041098084803327a461a40138026023410881b11759004e10a80c6801b035c00c800d009a004c62d404d800e30e460786290c4a27a41e7819704ce2f541ab81a88027035c0068bbd000e30e400c8c0f0072314400987190a36025a006c007029a0034026819101b62fc2026c019009a004c2a2810501ae2bac006814d00d604bc05e80570072048c0b480eb17e60a44623855518a5015e06e816901d6015c09780bd18120fac5f78093180e1554608404d809a00340a68019002604140698191034e30245e580350245069e31280070c52099c2ef85e122b60e0c2ee8039002e198c337812317a208d435d816916ce0d5c2468bde8247177c2ee81230e31064600c8013000e177c2ee8c331802084c01c812323c5013608285dd0bc210543ee400d829a04141c18019000e00341e183cf07b2302c61a81f917a500360a680190026))) (q (q (ReplayFast.packedGroup 6 0x220433b40118016006c08390c50ee63fc43ba875f0c1e02940698011010e206c47080fd11bd021e00580a50022022c00d861901860f6c467401b8016029404380b50036019c00880d3015a041c86287731fe21dd43af812715ba03f456c40d381a6088200dc0b500160bfc1a98221006612bc08390c50eea1cd438f801b18f2094400640ad85fe041c8628619120a02b400640b5816a021e00586bd011600341ac858d078612bc08390c50bca183c04682f9010e036c06e8eff02ee28e206ec10703e6431206dc2f9001a1af41ac8133015a265205ac08b020e43143bb808d0baa44e400680b50a6a25e205ac00d2272041c86287770bca183c2ea852b0a6a127c4d18a3281530d64005c0a5016a236c005800d00ea1ddc05284170baa1274054829b0ca902a608389c50ced002e0528b89016a02a4052800b0026029446d84a7089102a605a80a9014a17dc46d80db0e0a062a06dc0a5002502d608380a5016a036c86287750e6a03744d5815d001a1c2400940dd934602d206dc0a5172102d62fb803f001a0bfc03a80a5172207cc00940a9814a2dda03dc07b12b9029e088818e802b089c1a38014814b02d4045409f843e151c34a800706c101b62ed87848037041c186401586b60482009c0a900222c4c0098b45002a019c0058b7708ce286c2ed801b022e2e4404f800d16ee10bc24b87f100da09ca04fc98f115101b65bb84970bda0ec42b985af157a0ffc03088a880372ddc5a282f7171e01d40068497015a2e42009cb45002a019c0058a1b0d162b545bb84030bb60b44006400b802a019c5a2801b170e0dd4005801308f218ec96f400b85ee164403685670016102c0a08fc880372d1417b801b0b2201b45c78b9100ea0034056849d0ca2236a00dc5f5001a2b5400a83b3014a2a6423d8b8f020e00cc2b88fd0802b2d141a68ad5002a19145c780750eea1cd43cf800c802b0d3456a868b168a2e1c0098a1b172205042ed812d15322dda009cb870d162e3c03a87750ee61d7c7f880fd172100460548011002600544528b2501b601d200acb81243a04f41a78823021a006a009c0a90022019c009809f163613cc54c8b2518f2005204fc58f17020bdc1108b2500da029a009c0a90022027c51c80670b1e276458580dd01c648742af8b2724362bcc35e801308ce17b445f83010921038e2058c7905c229247c940dd964a01d411080db8ee62c9c63c8ff12671027e0338011022e2c941108b1b18f213cc00ac52915e500462c7861105ee034c00a83530022491c08b89ab036e086c0ae835901b500460f180d301ae2e040f280d301ae0bdc45b8b8111620044797850f03d9004625b840b00ce02342c782f7031615bc04f86411fbe14dc47c80111e82181434d8517136e387a06dc00d01b62b8c302848e81b7003403a87750ee61ddc39a8ff1131a036c75683b315b1036e006898d1ea22a7a00ac0db06a6034c923928d0b1e06dc08b8359021e102c00a40db8b1e2e0406980d711620bdc04688b701b6099c06e80e306a61f12071c91b10e103761a98f2f0f8a143443840db8b1e036c11291ab0b4203741a9806707ba18ec25b88cb0c06215206ec58f01a6036c11285a101ae0bdc45b8359011a010c1a9856f0c0a091a06dc2f71ed621b206bc58f05ee035a054c2f717122c7c2c780d30152035e0f0822723ea491c0fd40a986b2034c2c782f701520d4c2978b93169e019c1ba8add083a264c1708f8a81532d3c5c08b9b0316010c03a803303aa078c3ba877d0e6a1d1406b80a911c207945be81610019035e6a0807481a72e04111921c819f07540ac40b580ea1dd408380e10119005e25a809d002e001c17b82eb035602d2063c44b125502f629685330089029e2c784f70abe1d2c07c89648007000c2ac40a580060d0204bc003039d024e00183d48123000c36b408780060a82011c00300450216001925480e3000c85b406b8006481a02bc00321c101360018630808b000c2e8403d87da46aa003c63f000d00b62f98608801b282c0168a99007a2dd43078b5d001a08742a2808d027e2b0c1a689d9101a2db2006c02d15320b8401e8067008a000c016804d16ba2dd43078501001a12dc59884671f3e11fc30089d916021ac40ec899f0ca606b2026c4b71f4501160168a9916ba2dd42a281ed00f227645808b3108be1cdc2f68112807b00b454c8b65005a00f44528066807b003401e899f0d7a2b0c022858316d90116006803d133e1af45ae8ac3080612845ba85db02e62cc201ec03d045a0744006403d953200b201cc1d70532176c26f865a805b2db45ba803916e6003401686bd05fe01d43b98ff10eea1d7c561858323ca009c5b5403996e601d43ba874d020e2db44298b64805b2dcc5b691d900ea1dcc7f887750ebe003417c8afd16e6041c01380a4802f0be43d8400d802e2dcc54c800c802f282c03a802d11ae005c3ba402d807201d40838775005a0d5c0ea85c1110e275c2c381c4805b0034016847b10862672016c03900521404006847b005a04d201cca0b11ae2d941ac8039001a0d5c0f181e11086079201cc35906ae075403a87750eee1b7c15d85bd0baa267c0718ac2805b2674015801d068e047c11381bf12fe0d34016401792d62c02009c0030182089c97e819f0b1e2e0417b85f3124a0b5c4998799243a043442e400d8026) (ReplayFast.packedGroup 6 0xc24923822d002e12aa008c0130186034c00585d70022043c32a818b02be18e2009c18b00260194018801101f601fa018c0650022010c03f8101014e01d403092fd02ba035c17b8a1900fa0044087834906ba00c41768c9f01ea0434006921d0342041420580dd0e3a1c9c2f58d971ba625347f886a5033a0c0c9228175035e0472030c07500220404032810f015e0c0421585ed088a1c747f8902e807700ec7c580518242338a01dc08900be339a009c5010876004a01cc0111346029c01d8065002e00e40c5403b831600ec02880168077005c030803b01fd0186006803b00c2020624d808680770d6401d406180c2176c0c54061801a184c030811106e6062a030c00d09660be40c4815d00fa021c04184fc807700ec02bc01103a100ee02b803b00c201d202bc09300ad01860068087001601f430785d7002e0be424d83b300c21a140ee8c9120a20aec10d85c313510186054807d0766126c00584f105f23f8439c875d0262086c055403b8c3e004401d403985f2003424c8613006600e40464057802200fa00bc011004d005602b8438802301f4045800b0b020054180800d002e027c2eb80af00ea004449e8086802b0034041806105f20bac040800d02ba28c4045800b043601f4278801501321d8c39d8fff010d0186060821b044a022c00580170102003406180db00fa058c0ae8a310bae13f4030849900c9018627885d719560ec404383c900c1020e21780ae8103005c040867f12de005c25781ef0222020a04cc131010d020e045800d01d6062c043806509360f8a040c33b002e28c417c903f044e12bc04080991ff606fa040c4af031a04a48124017801a022c005807d09e2020407c8083002e175c04383b320de40fa040c96f002f01ec045800b002e020403a860f092e175c87d4081802e125c0ae809d00f9005e00b8077931e021a00bc1650102021c04886410612005c032849712da01da04ec3b310423f84056408b801a062c2ed807d0c221af401980870766126c3c5873b1fc202ba008c6bd013a0bfc25a808d031604ec04586f30dbe0042045c08d0d7a04ec0c5809d0b22029c921811105821b8c3a8808b01420a4c8f484fa8143164404e808b0d7a002c17f80b106320c0497e816502c601f41758f05044a0d44165408b85fe089c0e58e8d109d01be082807d09e6016c00380a306a6028400680db01ba25dc03780a50226022a051c1050ade049400380a10b1e027c01b80dd081606dc0068de900fa33cc1df8fd30766021a003c0a3000e1fd4082800b006e038c07440a3801603ac0468105006e028c0c540e989de009c208818a806f050401b81d3020d00de0888a2d0d720bf4257863f006e0c846434037866601340748257006d0506088883b0f6d04f65c683788277002c0ed818a826b04d40828125026a0d4c3fa41358a8a07b2092c125011904ce0968f9c8107125c24d8082825f046452e4069870601a2033c38700cd04b61c48066824f0e3c03341258aa2019a091c55700cd04861c98066823f0dd4033411988ce019a06bc13d01ad031e19d80c6822717643b7410f801a127403f400b80162e3a083c00b0dfd04160058b948203002c65a40ff80162b5a07ec00b0ead03e6005889281e3002c8e540eb801631ca071c00b178d0376005860481b7002c2bb40d380164782061c00b193902d600590288163002c43540af80162d52056c00b167902a60058a02814f002c52640a580162aa2045c00b156d021e0058ae28107002c567407f8016238a03ec00b173501ee0058b8280eb002c5d0406f80162b9a035c00b132d01960058b2480b7002c02180a11939010e0058a428077002c15c9163171d00ce005817c804f002c4de401f804a02c200dc141170d004605382c0801f1f1480c807c8017002c013800f0022491c946830900160b7402d801b16de0ca200dc5f700f60d5a007c011001e002c0e8924706121af42208245008500462fb800f001619040088033003e006c10b401f8b1e010c0ea80750eea175400f849500d500ce008800f001617dc0c5864100ea1dcc7f880a501a6004c21d8033007601940cd88e480cb01d43b98ff1020e01944ed830c80cb1c1475688de8077160c04885171d5a2b92019c2f7173a07cc00640118bee003c008818b006600ec77f852503a203fc4414033802202a489c4011820e004400786770466003c05489d88023003c03a87750dbe002c04685d514b60044043875900370d644ec401194b601d43ba85d5008607545b0801e801f002c00d834f0036002c1ae806f0066004400581070bee009c2b7808b00ca020c03f92a7256e4a7c00787da811700cc005801b069201bc015813a80cb17dc046810700160044019802700ea1dec0c5801b0ade0d243bf86f90d821dd436f86cb0b1a134c205806700de05a452d83c30986209401881d5038e0aec2de80930556046c2958f751e2e08647c3852700ca26d41038a4680df006c0058359002200cc52d808d0baa01bc03a87750dbe1d64043c5bd0c2226ec8ca8c7e80df01bc30b8a5b11ca206c59340338036004400586bd06b200cc2fb8b2711ca14940c5401b8016010c0ea80110bee2b940c5800d19861b3c24d80ae8023041c30785e50036004404391390885021e005834f00160034008801b020e43143ba871f00ce0d6448b81071dfe)) (q (ReplayFast.packedGroup 6 0x4a2c00c806d018500a6055807880170244018801d172e00c405180670a8a00d40468a2b17222e145ab81db08c22c9c1a68029017e002c0244031806200d60518b508063028c5c2811916ad00be03b80068057019c0034029811a006404e841d0a9a00742d3802f005600a400080910756018c5cb80590a4e4c1a017c067012100ae0f380d50071002e2628b508013002c02e8007003a2d44015802f151615341448f9500f6217c1b588cd04e203440778d7519d6014c01a80690cc21b0c09b8009032a064c7c48e2905d20b347a687c1000100be5a88007003a002c0158019006200bc000826d00f6013c7cc83f700a612fc0fb81a51c5901ee2058fa4805f00bc019828f1f4900be00e8201005e102c7cc89ef1f4900c6003801d003200c4029405f9f46019c0f380ad0b123be2029ceb71d6200cc1fb80518d66014425f4031803a2d4426489da80573d7c7b283f71516013c35984bf00323a947b48f5b034a09f40fb8e1880534a3494180751176018200ec06d0101002e25b8f8e800f2d44003800b083a00640448865207a3e3a005c00716a240444328019016640f4005808900522674264801d00560f3450986931de9001e00380310087010c00c403196a210740188359026a15ac7c8805f19d900c600e803115e5001e5a88071014e02040308623011a030c00c80cb1fce001c0298ce303063d72029c05f19d5001e2da805306ca079c00383cc80f303b480c87c5016101460d280a0809f00cc9144043808601447c64043811204b4674402b954601e4053851509c60064015853d02aa188c03a80c0801701ec076807500ae018430f80e70c46072c00580ef0032028c07680bb016e12fc015c02b1eba02247b1402b802200747cf40299d6a0224757401d809e0464585400b812a0074014802b10ae020c225807b01ce03bc04a83590016021c05b845307023fbc04c80430137236408188ac81331a0c402808902dd025604a861f0131025605d802f00f603bc00589a101ce0f041f0409180ea019203dc079015e15ac03d800b017602dc260809106b2015c20e8016812301dc272407b80f202bc2b5801d005200ac03c80c5005e48dc28a8513012a1064048807b0136074408540918056007491b809508320244095805702b5025691b801d012a015c08540c5815e01e42b580d700d5030e090808919c5025635e809500d603ca060c05700c102be0fe801d005206d4037802b097a01c402280c702a602ba018c96d1675001e01880068007000c003402d805a001a03cc079000d02d60f480068023004449440b180221ffa057c711000d02b600888b48157004406640a98022434a053c1cd000d0296008897a814723bc00340a1818a001a04fc0111655027600888ec81330f74003409380221682047cbfb000d022e008876c810f1ea400340839e5e001a040d021000d01fe243800680fb1214003407b8c06001a03bc63b000d01d62f9800680e317c4003406f8abe001a036c563000d01ae00882aa80cf159400340658c1a001a030c60b000d016e300800680af0b840034055804e22fa021c00705c200660038a99003100fe00380250006157c1e6403d86620abc02388f310b618b44288da4801f003c0f340398022046c0bd403788fe001a013c08d000e009c54c8b0a804f00dc008800705c22bcc08c8a390366009c75a8b270022001c1708119147206cc2f985ed025e48d43a1873f06021cb47f882d50d8e18cc16b8145000602f463c4037800e009c452821d13e22c4c2a2880d163d009e0ef8006802717ac2f68b4a8023045c003400d800e17c42af930a8017001c31083dc800f00440068007004e002c1ac80f08017002c040818b001602bc309806d0e6601f43cf80868017002c003c011007e001c2fa80130451006625b8f9a800f009c003801900de0d4c082856f024a002c01c4019800e009c1a981050ade049400c840b01ba3c2c08281250ade02347e4811f0152075c0354019820a04942b78007001600f40468019006e009c6ed8f9121c6052465d859c807b0414092856f0073107407e8fbd0033047c057400b86b2009a003c075000e043c3fa818b00160234406807c800f183c00381050fea15a400c818b0016009c03d808d027e01da00cc00b09de00640f380e3182a2f2402b810e8067032482f4027831600e40808065021e009c1f1401180260042013c03d00fa161430c857f00ca02bc013803300f601fc05a8043014e062c08387e5019e0152021c07d0b0a004c013403d80fa1614013805b002100c625886ed0b2201345958601006201c44ce40318b2212c402686010c06157c2b180c7006205540ad40318ac6157c063855f0b22158c007815a8047241c0e388ba802f3e6c675812d1f1d000e1708a990be64b340f68c770c3e18840218ced1f22005c096841d078629841ec803112f63d9c01e8efb00c21444205800301be1b3406c4003804641c4001403d9aee019c676403185c2010c6768f91002e2a6420e83d91aee0f0c0f692cd0062018477d803d1ece019e10782350c9d01860b58ebe806317cc6ab80312615010e1708043002e338c170808f1f15010e54c82e101963f9c7c78a9905c2032c7f3812719d500c60ff90be802f005c093806719cd005e0998cec8027004c2fa8309135608b408b801705ba35ea009c2dd022e) (ReplayFast.packedGroup 5 0x57000e02340008009000612dc00d40038012001403f80cb1fce33aa000c00b000a01fc004800300de00dc006800119e6156a000c00500fe0024001800b00de000400781508003001401b807f000208140088019025a001401b807f079a3bd2008c0a5079a259a007c00b000a01fc0048003017a00dc09c807500290036004800b000a01fc001806f001a156c0638084801b0024005800500fe000c0378037001a06141b083d9002d0036004800b000a01fc001806f00b600dc006818102fe012c026400d8012002c002807f000601bc09e4009801600140078009001a00dc0a590110f8a00f2007c00500fe4044005800d000a00dc02a8011001e236c08a8a1a801f003c00281450016023409180210a6239da008c0050296011c039903d1b99003605a80250019003e0058005006e003c006803f0169003e00281450022003c04580930506023a008c075003e0012007c7c5067e023400c800f000a052c0a28023003a004417b801280473b9c6e28ea51aca38642ae91dc8023002c04687c5000a052c0a2803700ea0074009820304ce00042c8852d0136004402287c303e100766d88e031dfa3a2c07b819507d209c40ab400f8f8a001401680210c3e188c014800f04ce02340098123015a3b9a00bc4b7002d00460d1809b004e04546e6400b8016004400e808d000a01fc05c85a7014a0ffc01b89d900ea117c4b380e5012e10a44ed8c7920b210fa00ec4b70022006e002807f002d0046002803700ea0514084808305b20b5c6c789ca8017001403a8011028a0424005804480230044002807f0a2a000a008c00500fe01d400f856b0005002e40f92830db9002603f8004800f01f4002c0a3000e0044004800516a2024403383ab03ce023400580131dea115444f864d1df1004e2ae81bc802300140354009800a0024038808100da0184035802e80130024003400b800a079c035804100223b9a004c00500ea01942a2806b0012002c02f8f648017028c0198050801301d403280670a8a028c002806b0016004c4e2801d076200241a6801a803b028c205801c8037183c2be89d915a21954893801b0d3a41440b6401d896e0ff2002c007003a102c0518005096e3e92002c00b000e00740098005060240bc3cb807500ca001c033801d0a8a002c893801b01c21a72002c075000a0b52003c07500c2028c00380a50052010a002c031000a02a40558766800b00c4002807500c2188c30f8065014600ac011400580ea0194051928d000a01b4003403180ea028c030806516a2187c311809f00624a340368007015202ac0458657007500c604f826504c6009405480ab0cae))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30209 : (runProg 6 (evenMask 217) (s30209,get4 s30209 0) p30209).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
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
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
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
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4122 := (m.poolC true [19, 21] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4144 := (m.poolC true [19, 35] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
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
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5899 := (m.poolC false [17] [57, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [57] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6669 := (m.poolC false [36, 54] [57] 0 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h47 h56 h64 h76 h80 h84 h90 h91 h93 h98 h99 h107 h109 h117 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u27 := (R u91 Z1341 91)
  have u29 := (R u93 Z1447 93)
  have u34 := (R u98 Z1712 98)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u89 := (R u121 (R u93 (R u91 Z1274 91) 93) 121)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s30209 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4504 u56 56) u120 120),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z966 u84 84),(R (R (R (R Z5387 u56 56) u90 90) u107 107) u120 120),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2035,Z6358,Z2035,Z2035⟩,⟨Z3114,Z7204,Z3114,Z3114⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4929 u109 109),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1161 71),(R (R Z5690 u56 56) u120 120),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2285,(R Z6728 u47 47),Z2285,Z2285⟩,⟨Z3390,(R Z7392 u47 47),Z3390,Z3390⟩⟩,⟨⟨(R u1 Z402 1),(R (R (R Z5124 u56 56) u84 84) u120 120),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1553,(R (R (R Z5765 u56 56) u109 109) u120 120),Z1553,Z1553⟩,⟨Z2560,Z6876,Z2560,Z2560⟩,⟨Z3645,(R Z7548 u99 99),Z3645,Z3645⟩⟩,⟨⟨Z687,(R Z5269 u109 109),Z687,Z687⟩,⟨Z1791,(R (R Z5849 u117 117) u127 127),Z1791,Z1791⟩,⟨(R u62 Z2777 62),(R Z7020 u99 99),(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z3866,(R Z7727 u47 47),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R Z4578 u56 56) u120 120),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1047 u29 29),(R (R (R Z5409 u56 56) u90 90) u120 120),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨(R Z2079 u120 120),(R Z6422 u99 99),(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u126 Z3202 126),(R Z7245 u47 47),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z295,(R Z5003 u107 107),Z295,Z295⟩,⟨(R Z1206 u56 56),Z5711,(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u62 Z2362 62),(R Z6761 u47 47),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3454,(R (R Z7427 u80 80) u99 99),Z3454,Z3454⟩⟩,⟨⟨Z473,(R (R (R Z5154 u56 56) u84 84) u120 120),Z473,Z473⟩,⟨Z1637,(R Z5784 u117 117),Z1637,Z1637⟩,⟨Z2623,Z6895,Z2623,Z2623⟩,⟨Z3710,(R Z7593 u28 28),Z3710,Z3710⟩⟩,⟨⟨(R u71 Z745 71),(R Z5290 u109 109),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1857 98),(R (R (R Z5872 u56 56) u120 120) u127 127),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R (R (R Z2873 u117 117) u120 120) u127 127),(R Z7065 u47 47),(R (R (R Z2873 u117 117) u120 120) u127 127),(R (R (R Z2873 u117 117) u120 120) u127 127)⟩,⟨Z3931,(R Z7764 u28 28),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4639 u56 56) u109 109) u120 120),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1101 u30 30),(R (R (R Z5629 u56 56) u109 109) u120 120),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2159,(R Z6550 u28 28),Z2159,Z2159⟩,⟨(R (R Z3315 u120 120) u127 127),Z7283,(R (R Z3315 u120 120) u127 127),(R (R Z3315 u120 120) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z5019,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5728 u109 109) u117 117),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2453 u107 107) u109 109) u127 127),Z6801,(R (R (R Z2453 u107 107) u109 109) u127 127),(R (R (R Z2453 u107 107) u109 109) u127 127)⟩,⟨Z3512,(R (R Z7469 u80 80) u99 99),Z3512,Z3512⟩⟩,⟨⟨(R u76 Z576 76),(R Z5176 u84 84),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u65 Z1704 65),(R Z5802 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2664 u99 99),(R Z6935 u80 80),(R Z2664 u99 99),(R Z2664 u99 99)⟩,⟨Z3759,(R Z7630 u47 47),Z3759,Z3759⟩⟩,⟨⟨(R u1 Z814 1),(R Z5312 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1923 u109 109) u117 117),Z6022,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u57 Z2946 57),Z7113,(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4150 u84 84),(R (R Z7827 u47 47) u99 99),(R Z4150 u84 84),(R Z4150 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z4711 u56 56) u117 117) u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1125,Z5665,Z1125,Z1125⟩,⟨Z2243,Z6669,Z2243,Z2243⟩,⟨Z3351,(R Z7325 u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u7 Z342 7),(R (R (R Z5051 u56 56) u117 117) u120 120),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u91 (R u76 Z1430 76) 91),(R (R Z5749 u117 117) u127 127),(R u91 (R u76 Z1430 76) 91),(R u91 (R u76 Z1430 76) 91)⟩,⟨Z2497,(R Z6839 u28 28),Z2497,Z2497⟩,⟨Z3566,Z7501,Z3566,Z3566⟩⟩,⟨⟨(R Z620 u29 29),(R Z5206 u90 90),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u98 Z1759 98),(R (R Z5822 u109 109) u127 127),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2695,Z6978,Z2695,Z2695⟩,⟨Z3806,(R Z7692 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z897,(R Z5371 u90 90),Z897,Z897⟩,⟨Z1974,Z6154,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7165,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩,(R (R Z4283 u90 90) u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4523 u109 109),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z976,(R (R (R Z5393 u90 90) u109 109) u117 117),Z976,Z976⟩,⟨(R Z2053 u56 56),(R Z6374 u99 99),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3119,(R Z7212 u47 47),Z3119,Z3119⟩⟩,⟨⟨Z267,(R Z4942 u90 90),Z267,Z267⟩,⟨(R u71 Z1169 71),(R (R Z5695 u56 56) u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2289 u107 107),(R Z6741 u99 99),(R Z2289 u107 107),(R Z2289 u107 107)⟩,⟨Z3417,(R Z7400 u80 80),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z424 65),(R Z5133 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u93 (R u91 Z1580 91) 93),Z5769,(R u93 (R u91 Z1580 91) 93),(R u93 (R u91 Z1580 91) 93)⟩,⟨(R Z2585 u34 34),(R Z6882 u47 47),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3656,(R Z7561 u47 47),Z3656,Z3656⟩⟩,⟨⟨(R Z701 u80 80),Z5275,(R Z701 u80 80),(R Z701 u80 80)⟩,⟨Z1825,(R (R (R Z5857 u56 56) u117 117) u120 120),Z1825,Z1825⟩,⟨(R u62 Z2790 62),(R Z7028 u47 47),(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z3875,(R (R Z7738 u28 28) u47 47),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4590 u107 107) u109 109),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u93 Z1060 93),(R (R (R Z5415 u56 56) u90 90) u120 120),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z2083,Z6442,Z2083,Z2083⟩,⟨(R u126 Z3206 126),(R (R Z7254 u28 28) u47 47),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z306 7),Z5007,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1229 u84 84),Z5715,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u62 Z2368 62),(R Z6779 u80 80),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3470,(R Z7439 u80 80),Z3470,Z3470⟩⟩,⟨⟨Z484,(R (R Z5158 u84 84) u107 107),Z484,Z484⟩,⟨(R Z1653 u80 80),(R Z5788 u127 127),(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨Z2634,Z6899,Z2634,Z2634⟩,⟨Z3716,Z7601,Z3716,Z3716⟩⟩,⟨⟨Z761,(R Z5297 u127 127),Z761,Z761⟩,⟨Z1861,Z5958,Z1861,Z1861⟩,⟨(R (R Z2877 u117 117) u127 127),(R Z7077 u80 80),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,⟨(R Z4058 u90 90),(R Z7777 u99 99),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4650,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1105,(R (R (R Z5647 u56 56) u117 117) u120 120),Z1105,Z1105⟩,⟨(R u98 Z2164 98),Z6586,(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3321,Z7288,Z3321,Z3321⟩⟩,⟨⟨(R u71 Z330 71),(R Z5023 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u91 Z1375 91),Z5732,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2472,(R Z6808 u28 28),Z2472,Z2472⟩,⟨Z3524,(R Z7474 u80 80),Z3524,Z3524⟩⟩,⟨⟨(R u76 Z586 76),(R (R (R Z5184 u56 56) u84 84) u120 120),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u98 Z1744 98),(R (R Z5806 u107 107) u127 127),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2669,(R Z6942 u80 80),Z2669,Z2669⟩,⟨Z3764,Z7639,Z3764,Z3764⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5355 u90 90) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1945 u34 34),Z6031,(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u121 Z2951 121),(R (R Z7130 u28 28) u99 99),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨(R (R (R Z4177 u56 56) u84 84) u120 120),(R Z7832 u99 99),(R (R (R Z4177 u56 56) u84 84) u120 120),(R (R (R Z4177 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4723 u56 56) u120 120),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1129,(R (R Z5672 u107 107) u109 109),Z1129,Z1129⟩,⟨Z2248,(R Z6690 u47 47),Z2248,Z2248⟩,⟨Z3357,(R Z7346 u99 99),Z3357,Z3357⟩⟩,⟨⟨(R u71 Z363 71),(R Z5066 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u93 Z1487 93),(R (R Z5753 u107 107) u109 109),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2505 u80 80),(R Z6844 u28 28),(R Z2505 u80 80),(R Z2505 u80 80)⟩,⟨Z3609,Z7513,Z3609,Z3609⟩⟩,⟨⟨Z652,(R (R Z5255 u56 56) u120 120),Z652,Z652⟩,⟨(R u98 Z1763 98),(R (R Z5828 u109 109) u117 117),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨(R (R Z2714 u84 84) u120 120),Z6987,(R (R Z2714 u84 84) u120 120),(R (R Z2714 u84 84) u120 120)⟩,⟨Z3824,(R Z7696 u28 28),Z3824,Z3824⟩⟩,⟨⟨(R Z913 u84 84),(R Z5375 u90 90),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u7 Z1987 7),(R Z6206 u99 99),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3021 57),Z7172,(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R Z4306 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4543 u56 56) u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z983,(R (R Z5399 u90 90) u117 117),Z983,Z983⟩,⟨Z2058,(R Z6390 u47 47),Z2058,Z2058⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7223,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z271,Z4981,Z271,Z271⟩,⟨(R u71 Z1175 71),(R Z5703 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2320,Z6747,Z2320,Z2320⟩,⟨Z3425,(R Z7406 u80 80),Z3425,Z3425⟩⟩,⟨⟨Z440,(R Z5141 u84 84),Z440,Z440⟩,⟨(R u93 (R u91 Z1590 91) 93),(R Z5775 u117 117),(R u93 (R u91 Z1590 91) 93),(R u93 (R u91 Z1590 91) 93)⟩,⟨(R u98 Z2596 98),(R Z6886 u80 80),(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3677,(R Z7581 u99 99),Z3677,Z3677⟩⟩,⟨⟨Z705,(R Z5279 u107 107),Z705,Z705⟩,⟨Z1835,(R (R (R Z5861 u56 56) u120 120) u127 127),Z1835,Z1835⟩,⟨(R u126 Z2818 126),Z7048,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z3879,(R (R Z7752 u28 28) u99 99),Z3879,Z3879⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4602 u107 107),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R Z5599 u107 107),Z1079,Z1079⟩,⟨(R u57 Z2097 57),Z6498,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u126 (R Z3210 u125 125) 126),Z7260,(R u126 (R Z3210 u125 125) 126),(R u126 (R Z3210 u125 125) 126)⟩⟩,⟨⟨(R u7 Z317 7),(R Z5011 u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1233 u84 84) u120 120),(R Z5719 u107 107),(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨(R u126 Z2391 126),(R Z6787 u80 80),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3489,(R (R Z7447 u28 28) u80 80),Z3489,Z3489⟩⟩,⟨⟨(R Z515 u12 12),(R (R (R Z5164 u84 84) u107 107) u127 127),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1657 u80 80),(R (R (R (R Z5793 u56 56) u107 107) u109 109) u120 120),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨Z2646,(R Z6914 u47 47),Z2646,Z2646⟩,⟨Z3729,(R (R Z7615 u47 47) u99 99),Z3729,Z3729⟩⟩,⟨⟨Z773,(R Z5302 u127 127),Z773,Z773⟩,⟨Z1871,Z5986,Z1871,Z1871⟩,⟨(R u57 Z2938 57),(R Z7085 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩,⟨Z4094,Z7787,Z4094,Z4094⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),(R (R Z4682 u56 56) u120 120),(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z1113,(R Z5654 u107 107),Z1113,Z1113⟩,⟨(R u98 Z2180 98),(R Z6638 u99 99),(R u98 Z2180 98),(R u98 Z2180 98)⟩,⟨Z3325,(R (R Z7297 u28 28) u80 80),Z3325,Z3325⟩⟩,⟨⟨Z334,(R Z5027 u107 107),Z334,Z334⟩,⟨(R u91 Z1387 91),(R Z5737 u127 127),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6816,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨Z3534,(R Z7484 u80 80),Z3534,Z3534⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R (R (R Z5190 u56 56) u84 84) u120 120),(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,⟨(R u98 Z1751 98),(R (R Z5812 u107 107) u117 117),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2676,Z6957,Z2676,Z2676⟩,⟨Z3780,(R Z7668 u99 99),Z3780,Z3780⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z5362 u90 90) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1954,(R Z6074 u99 99),Z1954,Z1954⟩,⟨(R (R u121 (R Z2964 u89 89) 121) u125 125),Z7143,(R (R u121 (R Z2964 u89 89) 121) u125 125),(R (R u121 (R Z2964 u89 89) 121) u125 125)⟩,⟨(R Z4182 u84 84),Z7838,(R Z4182 u84 84),(R Z4182 u84 84)⟩⟩⟩,⟨⟨⟨(R u76 Z185 76),(R Z4730 u127 127),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u7 Z1139 7),(R Z5678 u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2256,Z6710,Z2256,Z2256⟩,⟨Z3375,(R (R Z7359 u28 28) u47 47),Z3375,Z3375⟩⟩,⟨⟨(R u71 Z370 71),(R (R (R Z5079 u84 84) u90 90) u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R Z5757 u107 107) u117 117),(R (R u93 (R Z1498 u89 89) 93) u125 125),(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩,⟨(R u57 Z2512 57),(R Z6864 u99 99),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3614,Z7518,Z3614,Z3614⟩⟩,⟨⟨Z663,(R Z5260 u109 109),Z663,Z663⟩,⟨Z1770,(R (R (R Z5834 u109 109) u117 117) u127 127),Z1770,Z1770⟩,⟨(R (R Z2718 u84 84) u120 120),(R (R Z6994 u28 28) u99 99),(R (R Z2718 u84 84) u120 120),(R (R Z2718 u84 84) u120 120)⟩,⟨Z3854,(R Z7714 u99 99),Z3854,Z3854⟩⟩,⟨⟨Z917,(R (R (R Z5379 u56 56) u90 90) u120 120),Z917,Z917⟩,⟨(R u71 Z2007 71),(R Z6306 u80 80),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3046 121),Z7183,(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4562,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z996 u28 28),(R (R Z5404 u90 90) u117 117),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z2071,Z6406,Z2071,Z2071⟩,⟨(R u62 Z3191 62),(R Z7238 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z290,(R Z4994 u109 109),Z290,Z290⟩,⟨Z1193,(R Z5707 u127 127),Z1193,Z1193⟩,⟨(R u62 Z2354 62),Z6753,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3441,(R Z7418 u80 80),Z3441,Z3441⟩⟩,⟨⟨(R Z461 u12 12),(R (R Z5148 u84 84) u107 107),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5779 u117 117),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2608,Z6890,Z2608,Z2608⟩,⟨Z3694,(R Z7588 u28 28),Z3694,Z3694⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z5284 u107 107) u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1839 u34 34),(R Z5868 u127 127),(R Z1839 u34 34),(R Z1839 u34 34)⟩,⟨Z2839,(R Z7058 u28 28),Z2839,Z2839⟩,⟨Z3883,(R Z7758 u28 28),Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4618 u107 107) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1092,(R (R Z5614 u56 56) u120 120),Z1092,Z1092⟩,⟨(R (R Z2131 u107 107) u109 109),Z6518,(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩,⟨(R (R Z3235 u47 47) u64 64),(R Z7276 u99 99),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z321 71),Z5015,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1296,(R (R Z5724 u107 107) u127 127),Z1296,Z1296⟩,⟨(R (R Z2449 u107 107) u109 109),(R Z6792 u80 80),(R (R Z2449 u107 107) u109 109),(R (R Z2449 u107 107) u109 109)⟩,⟨Z3503,(R (R Z7451 u28 28) u80 80),Z3503,Z3503⟩⟩,⟨⟨(R u91 (R u76 Z522 76) 91),(R (R (R (R Z5169 u56 56) u84 84) u109 109) u120 120),(R u91 (R u76 Z522 76) 91),(R u91 (R u76 Z522 76) 91)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R Z5798 u107 107) u117 117),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2660 u99 99),Z6926,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3738,Z7625,Z3738,Z3738⟩⟩,⟨⟨(R Z780 u12 12),(R Z5308 u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R Z1919 u109 109),Z6006,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u57 Z2942 57),(R Z7100 u99 99),(R u57 Z2942 57),(R u57 Z2942 57)⟩,⟨(R Z4122 u84 84),(R Z7823 u99 99),(R Z4122 u84 84),(R Z4122 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4699 u56 56) u120 120),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1119,(R (R Z5660 u56 56) u120 120),Z1119,Z1119⟩,⟨Z2209,Z6654,Z2209,Z2209⟩,⟨Z3331,(R Z7303 u80 80),Z3331,Z3331⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5039 u56 56) u120 120),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z5744 u56 56) u120 120),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2485,(R Z6829 u28 28),Z2485,Z2485⟩,⟨Z3548,Z7496,Z3548,Z3548⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R (R Z5199 u90 90) u107 107),(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,⟨(R u98 Z1755 98),(R Z5817 u109 109),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨Z2686,Z6967,Z2686,Z2686⟩,⟨Z3795,Z7683,Z3795,Z3795⟩⟩,⟨⟨Z877,(R Z5366 u90 90),Z877,Z877⟩,⟨(R u98 Z1963 98),Z6114,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u62 (R u57 Z2971 57) 62),(R (R Z7155 u47 47) u99 99),(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4244 u56 56) u120 120),(R Z7846 u47 47),(R (R Z4244 u56 56) u120 120),(R (R Z4244 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z4918 u56 56) u84 84) u120 120),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1146 7),(R (R Z5686 u109 109) u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2280,Z6718,Z2280,Z2280⟩,⟨Z3384,(R (R Z7380 u47 47) u99 99),Z3384,Z3384⟩⟩,⟨⟨(R u1 Z392 1),(R (R (R Z5087 u84 84) u90 90) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R Z5761 u109 109),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2541 121),Z6869,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3619,(R (R Z7528 u28 28) u47 47),Z3619,Z3619⟩⟩,⟨⟨(R Z678 u30 30),(R (R Z5265 u56 56) u120 120),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1782,Z5841,Z1782,Z1782⟩,⟨Z2741,Z7004,Z2741,Z2741⟩,⟨Z3861,Z7721,Z3861,Z3861⟩⟩,⟨⟨(R Z943 u27 27),(R (R Z5383 u90 90) u107 107),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨(R u71 Z2019 71),(R Z6334 u80 80),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z3092 u64 64),(R Z7193 u80 80),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4490⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4506,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z971,(R (R Z5388 u90 90) u107 107),Z971,Z971⟩,⟨Z2041,Z6359,Z2041,Z2041⟩,⟨Z3115,(R Z7205 u28 28),Z3115,Z3115⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4934 u56 56) u120 120),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1163 71),Z5691,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u76 Z2286 76),Z6731,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3412,Z7393,Z3412,Z3412⟩⟩,⟨⟨(R u65 Z415 65),(R Z5125 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1562,(R Z5766 u109 109),Z1562,Z1562⟩,⟨(R Z2581 u34 34),(R Z6878 u47 47),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3647,(R (R Z7549 u47 47) u99 99),Z3647,Z3647⟩⟩,⟨⟨Z695,Z5272,Z695,Z695⟩,⟨Z1818,(R (R Z5850 u56 56) u120 120),Z1818,Z1818⟩,⟨(R u62 Z2780 62),Z7022,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z3868,Z7728,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4582,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1049 u29 29),(R (R (R (R Z5412 u56 56) u90 90) u117 117) u120 120),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z2080 u120 120),Z6426,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u126 Z3203 126),Z7246,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z296,(R Z5004 u109 109),Z296,Z296⟩,⟨(R Z1207 u56 56),Z5712,(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u62 Z2364 62),Z6762,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3456,(R Z7432 u80 80),Z3456,Z3456⟩⟩,⟨⟨(R u76 Z477 76),(R Z5155 u84 84),(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1641,(R (R Z5785 u117 117) u127 127),Z1641,Z1641⟩,⟨Z2625,Z6896,Z2625,Z2625⟩,⟨Z3712,(R (R Z7594 u28 28) u47 47),Z3712,Z3712⟩⟩,⟨⟨(R u71 Z746 71),(R (R Z5291 u109 109) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1858 98),Z5899,(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R (R Z2874 u117 117) u120 120),Z7066,(R (R Z2874 u117 117) u120 120),(R (R Z2874 u117 117) u120 120)⟩,⟨(R Z3939 u107 107),(R (R Z7766 u28 28) u47 47),(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4640 u56 56) u109 109) u120 120),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1102 u30 30),(R (R Z5631 u109 109) u127 127),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2160 u34 34),(R Z6554 u28 28),(R Z2160 u34 34),(R Z2160 u34 34)⟩,⟨Z3317,(R Z7284 u47 47),Z3317,Z3317⟩⟩,⟨⟨(R u71 Z327 71),(R Z5020 u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u91 Z1372 91),(R (R (R Z5729 u56 56) u109 109) u120 120),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2454,Z6804,Z2454,Z2454⟩,⟨Z3517,(R (R Z7470 u80 80) u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u76 Z580 76),(R (R (R Z5180 u56 56) u84 84) u120 120),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u98 Z1740 98),(R (R Z5803 u107 107) u117 117),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2665 u99 99),(R (R Z6936 u28 28) u80 80),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3760,(R Z7631 u47 47),Z3760,Z3760⟩⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5349 u56 56) u90 90) u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1924,Z6026,Z1924,Z1924⟩,⟨(R u57 Z2947 57),(R Z7115 u47 47),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R (R Z4154 u84 84) u107 107),(R Z7828 u99 99),(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z4712 u56 56) u117 117) u120 120),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1126,(R Z5668 u117 117),Z1126,Z1126⟩,⟨Z2244,Z6670,Z2244,Z2244⟩,⟨Z3352,Z7327,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z5054 u56 56) u120 120),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u76 Z1439 76),(R (R Z5750 u56 56) u120 120),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R Z2502 u80 80),(R (R Z6841 u28 28) u99 99),(R Z2502 u80 80),(R Z2502 u80 80)⟩,⟨Z3568,Z7508,Z3568,Z3568⟩⟩,⟨⟨(R u93 Z628 93),(R (R Z5207 u90 90) u127 127),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u98 Z1760 98),(R (R Z5824 u109 109) u117 117),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨Z2700,Z6980,Z2700,Z2700⟩,⟨Z3808,(R Z7693 u28 28),Z3808,Z3808⟩⟩,⟨⟨Z909,(R (R Z5372 u90 90) u127 127),Z909,Z909⟩,⟨Z1977,Z6162,Z1977,Z1977⟩,⟨Z3018,(R Z7167 u47 47),Z3018,Z3018⟩,(R (R (R Z4302 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4524 u109 109),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z977,(R (R (R (R Z5394 u56 56) u90 90) u109 109) u120 120),Z977,Z977⟩,⟨(R Z2054 u56 56),Z6378,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨Z3120,(R Z7217 u28 28),Z3120,Z3120⟩⟩,⟨⟨Z268,(R (R Z4943 u90 90) u107 107),Z268,Z268⟩,⟨(R u71 Z1171 71),Z5696,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2316 u47 47),Z6743,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3418,(R (R Z7401 u28 28) u80 80),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z5135 u56 56) u84 84) u120 120),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u93 Z1581 93),(R (R Z5771 u56 56) u120 120),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2586 u34 34),Z6883,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3661,Z7566,Z3661,Z3661⟩⟩,⟨⟨(R Z702 u80 80),(R Z5276 u127 127),(R Z702 u80 80),(R Z702 u80 80)⟩,⟨Z1826,(R Z5858 u117 117),Z1826,Z1826⟩,⟨(R u62 Z2792 62),Z7029,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z3876,(R (R Z7749 u28 28) u99 99),Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4591 u107 107) u109 109),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1072 u117 117),(R (R (R (R Z5416 u56 56) u90 90) u120 120) u127 127),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u57 Z2086 57),Z6446,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3207 126),(R Z7255 u28 28),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z314 7),(R Z5008 u117 117),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1230 u84 84) u120 120),(R Z5716 u127 127),(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R u126 Z2386 126),(R Z6782 u80 80),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3471,(R Z7440 u80 80),Z3471,Z3471⟩⟩,⟨⟨(R Z491 u90 90),(R (R Z5160 u84 84) u107 107),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1654,(R (R Z5789 u107 107) u109 109),Z1654,Z1654⟩,⟨Z2640,Z6900,Z2640,Z2640⟩,⟨Z3718,(R Z7602 u47 47),Z3718,Z3718⟩⟩,⟨⟨Z762,(R Z5299 u117 117),Z762,Z762⟩,⟨Z1863,(R Z5970 u80 80),Z1863,Z1863⟩,⟨(R u57 Z2933 57),(R Z7078 u80 80),(R u57 Z2933 57),(R u57 Z2933 57)⟩,⟨Z4082,(R Z7780 u99 99),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4662 u56 56) u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1107,(R (R Z5649 u117 117) u127 127),Z1107,Z1107⟩,⟨(R u98 Z2171 98),Z6594,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3322,(R Z7290 u47 47),Z3322,Z3322⟩⟩,⟨⟨(R u71 Z331 71),(R Z5024 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u91 Z1376 91),(R Z5734 u117 117),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R (R Z2475 u47 47) u64 64),(R Z6811 u99 99),(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨Z3528,(R Z7479 u80 80),Z3528,Z3528⟩⟩,⟨⟨(R u76 Z587 76),(R (R (R (R Z5187 u56 56) u84 84) u117 117) u120 120),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u98 Z1746 98),(R (R (R Z5808 u56 56) u107 107) u120 120),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2670,(R (R Z6943 u47 47) u80 80),Z2670,Z2670⟩,⟨Z3775,Z7641,Z3775,Z3775⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5359 u90 90) u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1949 u34 34),Z6046,(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨(R u121 Z2955 121),(R Z7132 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R (R Z4178 u56 56) u84 84) u120 120),(R Z7834 u47 47),(R (R (R Z4178 u56 56) u84 84) u120 120),(R (R (R Z4178 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4724 u56 56) u120 120),Z164,Z164⟩,⟨(R u7 Z1132 7),(R Z5675 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2250,Z6694,Z2250,Z2250⟩,⟨Z3359,Z7349,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z364 71),(R (R (R Z5070 u56 56) u84 84) u120 120),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R (R u93 (R Z1495 u89 89) 93) u125 125),(R Z5754 u107 107),(R (R u93 (R Z1495 u89 89) 93) u125 125),(R (R u93 (R Z1495 u89 89) 93) u125 125)⟩,⟨(R Z2506 u80 80),(R (R Z6845 u28 28) u47 47),(R Z2506 u80 80),(R Z2506 u80 80)⟩,⟨Z3610,(R Z7515 u99 99),Z3610,Z3610⟩⟩,⟨⟨Z653,(R Z5257 u127 127),Z653,Z653⟩,⟨(R u98 Z1764 98),(R (R (R Z5829 u56 56) u109 109) u120 120),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨(R (R Z2715 u84 84) u120 120),Z6988,(R (R Z2715 u84 84) u120 120),(R (R Z2715 u84 84) u120 120)⟩,⟨Z3830,(R Z7698 u99 99),Z3830,Z3830⟩⟩,⟨⟨(R (R Z914 u84 84) u90 90),(R Z5376 u90 90),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u7 Z1990 7),Z6226,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3029 57),(R Z7173 u80 80),(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R Z4434 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4554 u107 107),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z986,(R (R (R Z5400 u56 56) u90 90) u120 120),Z986,Z986⟩,⟨Z2061,Z6394,Z2061,Z2061⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7224 u47 47),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z287,(R Z4983 u109 109),Z287,Z287⟩,⟨Z1182,(R (R Z5704 u117 117) u127 127),Z1182,Z1182⟩,⟨(R Z2321 u47 47),(R Z6749 u80 80),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3427,(R Z7412 u80 80),Z3427,Z3427⟩⟩,⟨⟨Z450,(R (R Z5144 u84 84) u117 117),Z450,Z450⟩,⟨(R u93 (R u91 Z1591 91) 93),(R (R Z5776 u56 56) u120 120),(R u93 (R u91 Z1591 91) 93),(R u93 (R u91 Z1591 91) 93)⟩,⟨(R u98 Z2598 98),Z6887,(R u98 Z2598 98),(R u98 Z2598 98)⟩,⟨Z3689,Z7583,Z3689,Z3689⟩⟩,⟨⟨(R u7 Z707 7),(R (R Z5281 u107 107) u117 117),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1836,(R (R (R Z5863 u56 56) u117 117) u120 120),Z1836,Z1836⟩,⟨(R (R Z2821 u117 117) u120 120),(R Z7050 u47 47),(R (R Z2821 u117 117) u120 120),(R (R Z2821 u117 117) u120 120)⟩,⟨Z3880,(R (R Z7753 u28 28) u99 99),Z3880,Z3880⟩⟩⟩,⟨⟨⟨Z35,(R (R (R Z4610 u56 56) u107 107) u120 120),Z35,Z35⟩,⟨Z1082,(R (R Z5605 u56 56) u120 120),Z1082,Z1082⟩,⟨(R u57 Z2099 57),(R Z6506 u99 99),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z7273 u99 99),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z318 71),(R Z5012 u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1234 u84 84) u120 120),(R (R Z5721 u107 107) u117 117),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨(R u126 Z2393 126),(R Z6788 u80 80),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3495,(R (R Z7448 u28 28) u80 80),Z3495,Z3495⟩⟩,⟨⟨(R (R Z517 u12 12) u27 27),(R (R Z5165 u84 84) u109 109),(R (R Z517 u12 12) u27 27),(R (R Z517 u12 12) u27 27)⟩,⟨(R Z1658 u80 80),(R (R (R Z5795 u107 107) u109 109) u127 127),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨Z2648,Z6915,Z2648,Z2648⟩,⟨Z3733,(R Z7616 u99 99),Z3733,Z3733⟩⟩,⟨⟨Z774,(R (R Z5304 u56 56) u120 120),Z774,Z774⟩,⟨Z1879,(R Z5990 u28 28),Z1879,Z1879⟩,⟨(R u57 Z2939 57),(R Z7088 u99 99),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R (R Z4110 u56 56) u120 120),(R Z7791 u47 47),(R (R Z4110 u56 56) u120 120),(R (R Z4110 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R (R Z4683 u56 56) u120 120),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z1114,(R Z5655 u109 109),Z1114,Z1114⟩,⟨Z2185,(R (R Z6642 u47 47) u99 99),Z2185,Z2185⟩,⟨Z3326,(R Z7298 u80 80),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z335 7),(R Z5030 u109 109),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R Z5739 u117 117),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨(R Z2480 u64 64),Z6817,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3545,Z7490,Z3545,Z3545⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R (R (R (R Z5191 u56 56) u84 84) u120 120) u127 127),(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,⟨(R u98 Z1752 98),(R (R (R Z5813 u107 107) u117 117) u127 127),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2680,(R Z6961 u28 28),Z2680,Z2680⟩,⟨Z3782,(R Z7669 u99 99),Z3782,Z3782⟩⟩,⟨⟨(R Z859 u89 89),(R Z5363 u90 90),(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u98 Z1957 98),Z6078,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨Z2965,Z7144,Z2965,Z2965⟩,⟨(R (R Z4186 u84 84) u127 127),Z7842,(R (R Z4186 u84 84) u127 127),(R (R Z4186 u84 84) u127 127)⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4911 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u7 Z1141 7),(R (R Z5679 u107 107) u127 127),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2259,Z6713,Z2259,Z2259⟩,⟨Z3378,(R Z7360 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R Z386 u80 80),(R (R Z5081 u84 84) u90 90),(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R (R Z5758 u56 56) u107 107) u120 120),(R (R u93 (R Z1499 u89 89) 93) u125 125),(R (R u93 (R Z1499 u89 89) 93) u125 125)⟩,⟨(R u57 Z2518 57),(R Z6865 u99 99),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3615,Z7520,Z3615,Z3615⟩⟩,⟨⟨Z665,Z5261,Z665,Z665⟩,⟨Z1771,(R (R (R Z5835 u56 56) u109 109) u120 120),Z1771,Z1771⟩,⟨Z2722,(R Z6996 u28 28),Z2722,Z2722⟩,⟨Z3858,(R (R Z7715 u47 47) u99 99),Z3858,Z3858⟩⟩,⟨⟨(R Z938 u27 27),(R Z5380 u90 90),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u71 Z2012 71),(R (R Z6322 u80 80) u99 99),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 (R u91 Z3048 91) 121),Z7186,(R u121 (R u91 Z3048 91) 121),(R u121 (R u91 Z3048 91) 121)⟩,(R Z4466 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4566,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1023,(R (R (R Z5405 u56 56) u90 90) u120 120),Z1023,Z1023⟩,⟨Z2074,(R Z6409 u28 28),Z2074,Z2074⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),(R Z7241 u99 99),(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z292,(R Z4998 u117 117),Z292,Z292⟩,⟨Z1196,(R Z5708 u107 107),Z1196,Z1196⟩,⟨(R u62 Z2356 62),(R Z6754 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3443,(R Z7419 u80 80),Z3443,Z3443⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z5149 u84 84) u109 109),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5780 u56 56) u120 120),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,(R Z6891 u28 28),Z2613,Z2613⟩,⟨Z3696,(R (R Z7590 u28 28) u99 99),Z3696,Z3696⟩⟩,⟨⟨(R u7 Z719 7),(R Z5287 u109 109),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1843,(R (R (R Z5869 u56 56) u117 117) u120 120),Z1843,Z1843⟩,⟨(R Z2848 u56 56),(R Z7061 u99 99),(R Z2848 u56 56),(R Z2848 u56 56)⟩,⟨Z3885,(R (R Z7760 u28 28) u47 47),Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4624 u109 109),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1095,(R (R Z5621 u107 107) u117 117),Z1095,Z1095⟩,⟨Z2136,Z6526,Z2136,Z2136⟩,⟨(R u126 Z3302 126),Z7278,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R u71 Z322 71),Z5016,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5725 u109 109),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨(R (R (R Z2450 u107 107) u109 109) u127 127),Z6793,(R (R (R Z2450 u107 107) u109 109) u127 127),(R (R (R Z2450 u107 107) u109 109) u127 127)⟩,⟨Z3505,(R (R Z7454 u80 80) u99 99),Z3505,Z3505⟩⟩,⟨⟨(R u91 (R u76 Z525 76) 91),(R Z5173 u84 84),(R u91 (R u76 Z525 76) 91),(R u91 (R u76 Z525 76) 91)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R (R Z5799 u56 56) u107 107) u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2661,Z6927,Z2661,Z2661⟩,⟨Z3739,Z7626,Z3739,Z3739⟩⟩,⟨⟨Z782,(R (R Z5309 u117 117) u127 127),Z782,Z782⟩,⟨(R Z1920 u117 117),Z6010,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u57 Z2943 57),Z7102,(R u57 Z2943 57),(R u57 Z2943 57)⟩,⟨(R Z4142 u84 84),(R (R Z7824 u47 47) u99 99),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4700 u56 56) u120 120),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R Z5662 u127 127),Z1121,Z1121⟩,⟨(R Z2210 u47 47),Z6658,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3333,(R Z7305 u80 80),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z339 7),(R (R Z5044 u56 56) u120 120),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u91 (R Z1393 u89 89) 91),Z5745,(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2486,(R Z6832 u99 99),Z2486,Z2486⟩,⟨Z3550,Z7497,Z3550,Z3550⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R Z5201 u90 90),(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,⟨(R u98 Z1756 98),(R (R Z5819 u109 109) u117 117),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R Z2689 u56 56),(R Z6968 u47 47),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3799,(R Z7688 u28 28),Z3799,Z3799⟩⟩,⟨⟨Z879,(R Z5367 u90 90),Z879,Z879⟩,⟨Z1966,Z6118,Z1966,Z1966⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7156 u99 99),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4252 u127 127),Z7848,(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4919 u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1148 7),Z5687,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u76 Z2281 76),(R Z6721 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3385,(R Z7381 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u1 Z395 1),(R Z5115 u84 84),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u126 Z1541 126),(R Z5762 u109 109),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2542 121),(R Z6871 u47 47),(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,(R Z7529 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z683,Z5266,Z683,Z683⟩,⟨Z1787,(R (R Z5844 u56 56) u120 120),Z1787,Z1787⟩,⟨Z2743,(R Z7006 u47 47),Z2743,Z2743⟩,⟨Z3862,Z7723,Z3862,Z3862⟩⟩,⟨⟨(R u91 Z954 91),(R (R Z5384 u90 90) u107 107),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u71 Z2023 71),(R (R Z6338 u47 47) u80 80),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z3093 u28 28) u64 64),(R (R Z7195 u80 80) u99 99),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4494⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4510 u127 127),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z973,(R (R (R Z5389 u90 90) u107 107) u127 127),Z973,Z973⟩,⟨Z2048,(R Z6362 u28 28),Z2048,Z2048⟩,⟨Z3117,Z7210,Z3117,Z3117⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4935,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1165 71),(R Z5692 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u76 Z2287 76),(R Z6733 u80 80),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3413,(R Z7398 u80 80),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z418 65),(R Z5128 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1563,(R (R Z5767 u109 109) u127 127),Z1563,Z1563⟩,⟨Z2582,Z6879,Z2582,Z2582⟩,⟨Z3649,Z7557,Z3649,Z3649⟩⟩,⟨⟨(R Z699 u80 80),(R Z5273 u117 117),(R Z699 u80 80),(R Z699 u80 80)⟩,⟨Z1823,(R (R (R Z5851 u56 56) u120 120) u127 127),Z1823,Z1823⟩,⟨(R u62 Z2781 62),(R Z7024 u47 47),(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z3873,Z7729,Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4586 u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u93 Z1051 93),(R (R Z5413 u90 90) u117 117),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z2081 u120 120),Z6430,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u126 Z3204 126),(R (R Z7250 u28 28) u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z304 7),Z5005,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1210,(R Z5713 u117 117),Z1210,Z1210⟩,⟨(R u62 Z2365 62),(R Z6764 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3458,(R (R Z7434 u28 28) u80 80),Z3458,Z3458⟩⟩,⟨⟨(R u76 Z479 76),(R (R Z5156 u84 84) u127 127),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1643,(R (R Z5786 u56 56) u120 120),Z1643,Z1643⟩,⟨Z2629,Z6897,Z2629,Z2629⟩,⟨Z3713,(R Z7595 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R u71 Z749 71),(R Z5294 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1859 98),Z5954,(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R Z7072 u28 28) u80 80),(R (R (R Z2875 u117 117) u120 120) u127 127),(R (R (R Z2875 u117 117) u120 120) u127 127)⟩,⟨Z3947,(R (R Z7767 u28 28) u47 47),Z3947,Z3947⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4646 u109 109) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1103,(R (R Z5640 u56 56) u120 120),Z1103,Z1103⟩,⟨(R Z2161 u34 34),(R Z6562 u28 28),(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3318,Z7285,Z3318,Z3318⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z5021 u107 107) u109 109),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u91 Z1373 91),(R Z5730 u109 109),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2465,Z6805,Z2465,Z2465⟩,⟨Z3519,(R (R (R Z7471 u47 47) u80 80) u99 99),Z3519,Z3519⟩⟩,⟨⟨(R u76 Z581 76),(R Z5181 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u98 Z1741 98),(R (R (R Z5804 u56 56) u107 107) u120 120),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2666,(R (R Z6939 u80 80) u99 99),Z2666,Z2666⟩,⟨Z3762,Z7632,Z3762,Z3762⟩⟩,⟨⟨(R u1 Z823 1),(R Z5352 u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1928,Z6029,Z1928,Z1928⟩,⟨(R u57 Z2948 57),(R Z7118 u28 28),(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4162 u84 84),(R (R Z7830 u47 47) u99 99),(R Z4162 u84 84),(R Z4162 u84 84)⟩⟩⟩,⟨⟨⟨Z157,(R (R Z4720 u117 117) u127 127),Z157,Z157⟩,⟨Z1127,(R (R Z5669 u56 56) u120 120),Z1127,Z1127⟩,⟨Z2245,(R Z6678 u47 47),Z2245,Z2245⟩,⟨Z3353,Z7328,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z344 7),(R (R (R Z5055 u56 56) u120 120) u127 127),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1476 93),(R (R (R Z5751 u56 56) u120 120) u127 127),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨(R Z2503 u80 80),(R Z6842 u28 28),(R Z2503 u80 80),(R Z2503 u80 80)⟩,⟨Z3569,Z7510,Z3569,Z3569⟩⟩,⟨⟨(R u93 Z631 93),(R Z5249 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u98 Z1761 98),(R (R (R Z5825 u56 56) u109 109) u120 120),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨Z2706,(R Z6982 u28 28),Z2706,Z2706⟩,⟨Z3821,(R (R Z7694 u28 28) u47 47),Z3821,Z3821⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R (R Z5373 u90 90) u107 107),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u7 Z1981 7),Z6178,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3019 57),Z7168,(R u57 Z3019 57),(R u57 Z3019 57)⟩,(R (R (R Z4303 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4528,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z980,(R (R Z5395 u90 90) u109 109),Z980,Z980⟩,⟨(R Z2055 u56 56),Z6382,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨Z3121,(R Z7220 u99 99),Z3121,Z3121⟩⟩,⟨⟨Z269,(R (R Z4944 u90 90) u109 109),Z269,Z269⟩,⟨(R u71 Z1172 71),(R (R Z5699 u56 56) u120 120),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2318 u47 47),(R Z6745 u47 47),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3422,(R Z7402 u80 80),Z3422,Z3422⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z5139 u84 84) u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1582 93),Z5772,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u98 Z2589 98),Z6884,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3663,(R Z7568 u28 28),Z3663,Z3663⟩⟩,⟨⟨Z703,(R (R Z5277 u107 107) u109 109),Z703,Z703⟩,⟨Z1827,(R (R Z5859 u117 117) u127 127),Z1827,Z1827⟩,⟨(R u126 Z2815 126),(R Z7031 u47 47),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3877,(R (R Z7750 u28 28) u99 99),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4594 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1076,(R (R Z5417 u90 90) u127 127),Z1076,Z1076⟩,⟨(R u57 Z2089 57),Z6486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3208 126),(R Z7256 u28 28),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z5009 u56 56) u120 120),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1231 u84 84) u120 120),(R (R Z5717 u107 107) u109 109),(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨(R u126 Z2388 126),(R (R Z6783 u28 28) u80 80),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3472,(R Z7442 u80 80),Z3472,Z3472⟩⟩,⟨⟨Z493,(R (R (R Z5161 u84 84) u107 107) u117 117),Z493,Z493⟩,⟨(R Z1655 u80 80),(R (R Z5790 u107 107) u109 109),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨Z2643,Z6912,Z2643,Z2643⟩,⟨Z3719,(R Z7613 u99 99),Z3719,Z3719⟩⟩,⟨⟨Z768,(R (R Z5300 u56 56) u120 120),Z768,Z768⟩,⟨Z1864,Z5974,Z1864,Z1864⟩,⟨(R u57 Z2935 57),(R (R Z7079 u47 47) u80 80),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨(R Z4086 u107 107),Z7782,(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),(R (R Z4663 u56 56) u120 120),(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z1108,(R (R Z5650 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u98 Z2173 98),(R Z6630 u99 99),(R u98 Z2173 98),(R u98 Z2173 98)⟩,⟨Z3323,Z7292,Z3323,Z3323⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z5025 u107 107) u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u91 Z1384 91),(R (R Z5735 u56 56) u120 120),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R (R Z2477 u47 47) u64 64),Z6813,(R (R Z2477 u47 47) u64 64),(R (R Z2477 u47 47) u64 64)⟩,⟨Z3530,(R Z7481 u80 80),Z3530,Z3530⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5188 u84 84) u117 117),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u98 Z1749 98),(R (R Z5810 u107 107) u127 127),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2674,Z6948,Z2674,Z2674⟩,⟨Z3776,(R (R Z7649 u28 28) u47 47),Z3776,Z3776⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z5360 u56 56) u90 90) u120 120),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1950 u34 34),Z6058,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u121 Z2956 121),(R (R Z7134 u28 28) u47 47),(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R (R Z4179 u56 56) u84 84) u120 120),Z7835,(R (R (R Z4179 u56 56) u84 84) u120 120),(R (R (R Z4179 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (R Z4726 u56 56) u120 120) u127 127),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨(R u7 Z1135 7),(R (R Z5676 u107 107) u117 117),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2253,Z6695,Z2253,Z2253⟩,⟨Z3372,(R (R Z7355 u28 28) u99 99),Z3372,Z3372⟩⟩,⟨⟨(R u71 Z366 71),(R Z5071 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R u93 (R Z1496 u89 89) 93) u125 125),(R Z5755 u107 107),(R (R u93 (R Z1496 u89 89) 93) u125 125),(R (R u93 (R Z1496 u89 89) 93) u125 125)⟩,⟨Z2507,(R Z6846 u28 28),Z2507,Z2507⟩,⟨Z3611,Z7516,Z3611,Z3611⟩⟩,⟨⟨Z654,Z5258,Z654,Z654⟩,⟨Z1767,(R (R (R (R Z5832 u56 56) u109 109) u117 117) u120 120),Z1767,Z1767⟩,⟨(R Z2716 u84 84),(R Z6989 u47 47),(R Z2716 u84 84),(R Z2716 u84 84)⟩,⟨Z3835,Z7700,Z3835,Z3835⟩⟩,⟨⟨(R Z915 u90 90),(R Z5377 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u7 Z1993 7),(R Z6266 u99 99),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3030 57),Z7179,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R Z4458 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4555 u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R Z5401 u90 90),Z989,Z989⟩,⟨Z2067,Z6395,Z2067,Z2067⟩,⟨(R u62 Z3181 62),Z7233,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z288,Z4991,Z288,Z288⟩,⟨Z1184,(R (R Z5705 u56 56) u120 120),Z1184,Z1184⟩,⟨Z2348,Z6750,Z2348,Z2348⟩,⟨Z3428,(R (R Z7413 u28 28) u80 80),Z3428,Z3428⟩⟩,⟨⟨Z459,(R (R (R Z5145 u56 56) u84 84) u120 120),Z459,Z459⟩,⟨Z1606,Z5777,Z1606,Z1606⟩,⟨(R u98 Z2602 98),Z6888,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3690,Z7584,Z3690,Z3690⟩⟩,⟨⟨(R u7 Z710 7),(R (R (R Z5282 u56 56) u107 107) u120 120),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1837,(R (R Z5866 u56 56) u120 120),Z1837,Z1837⟩,⟨Z2825,Z7051,Z2825,Z2825⟩,⟨Z3881,(R (R Z7756 u28 28) u47 47),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z4611 u56 56) u107 107) u120 120),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1088,(R Z5607 u127 127),Z1088,Z1088⟩,⟨(R u121 Z2117 121),Z6510,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z3233 u64 64),(R Z7274 u99 99),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u71 Z319 71),(R Z5013 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1244 57),(R (R (R Z5722 u56 56) u107 107) u120 120),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u126 Z2394 126),(R (R Z6790 u47 47) u80 80),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3498,(R (R Z7449 u28 28) u80 80),Z3498,Z3498⟩⟩,⟨⟨(R (R Z518 u12 12) u27 27),(R (R Z5167 u84 84) u109 109),(R (R Z518 u12 12) u27 27),(R (R Z518 u12 12) u27 27)⟩,⟨Z1659,(R Z5796 u107 107),Z1659,Z1659⟩,⟨Z2652,(R Z6922 u28 28),Z2652,Z2652⟩,⟨Z3735,Z7623,Z3735,Z3735⟩⟩,⟨⟨Z778,(R Z5306 u127 127),Z778,Z778⟩,⟨Z1894,Z5994,Z1894,Z1894⟩,⟨(R u57 Z2940 57),Z7090,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R (R Z4111 u56 56) u120 120),Z7792,(R (R Z4111 u56 56) u120 120),(R (R Z4111 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4684 u56 56) u120 120),Z88,Z88⟩,⟨Z1116,Z5656,Z1116,Z1116⟩,⟨Z2198,(R Z6646 u99 99),Z2198,Z2198⟩,⟨Z3327,(R (R Z7300 u80 80) u99 99),Z3327,Z3327⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z5032 u109 109) u117 117),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z5740 u56 56) u120 120),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2481,(R Z6819 u28 28),Z2481,Z2481⟩,⟨Z3546,(R Z7491 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R (R u76 Z595 76) u80 80),(R Z5196 u90 90),(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,⟨(R u98 Z1753 98),(R (R (R Z5814 u56 56) u107 107) u120 120),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2681,(R Z6964 u99 99),Z2681,Z2681⟩,⟨Z3783,(R Z7671 u99 99),Z3783,Z3783⟩⟩,⟨⟨Z864,(R (R Z5364 u90 90) u107 107),Z864,Z864⟩,⟨(R u98 Z1961 98),Z6086,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u62 (R u57 Z2966 57) 62),(R Z7153 u99 99),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨Z4206,(R Z7843 u47 47),Z4206,Z4206⟩⟩⟩,⟨⟨⟨Z194,(R (R Z4912 u84 84) u107 107),Z194,Z194⟩,⟨(R u7 Z1143 7),(R (R Z5683 u109 109) u117 117),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z2264 u12 12),Z6715,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨Z3380,(R Z7377 u99 99),Z3380,Z3380⟩⟩,⟨⟨Z387,(R (R (R (R Z5085 u56 56) u84 84) u90 90) u120 120),Z387,Z387⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5759 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u57 Z2525 57),(R (R Z6866 u47 47) u99 99),(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3616,(R (R Z7524 u28 28) u99 99),Z3616,Z3616⟩⟩,⟨⟨(R Z675 u30 30),Z5262,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨Z1773,(R (R (R (R Z5836 u56 56) u109 109) u120 120) u127 127),Z1773,Z1773⟩,⟨Z2735,(R (R Z6998 u28 28) u47 47),Z2735,Z2735⟩,⟨Z3859,(R Z7716 u99 99),Z3859,Z3859⟩⟩,⟨⟨Z940,(R (R Z5381 u90 90) u127 127),Z940,Z940⟩,⟨(R u71 Z2013 71),(R Z6326 u80 80),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 (R u91 Z3059 91) 121),(R Z7190 u80 80),(R u121 (R u91 Z3059 91) 121),(R u121 (R u91 Z3059 91) 121)⟩,(R Z4478 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1044 u29 29),(R Z5406 u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z2077 u120 120),(R Z6410 u28 28),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u126 Z3200 126),Z7243,(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z293,(R (R Z4999 u56 56) u120 120),Z293,Z293⟩,⟨Z1203,(R Z5709 u109 109),Z1203,Z1203⟩,⟨(R u62 Z2358 62),(R Z6757 u99 99),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3445,(R (R Z7420 u47 47) u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u76 Z467 76),(R Z5150 u84 84),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5782 u127 127),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2619,Z6892,Z2619,Z2619⟩,⟨Z3707,(R Z7591 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R u7 Z722 7),(R (R Z5288 u109 109) u117 117),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u98 Z1855 98),(R (R (R (R Z5870 u56 56) u117 117) u120 120) u127 127),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R Z2850 u56 56),Z7063,(R Z2850 u56 56),(R Z2850 u56 56)⟩,⟨Z3886,(R Z7761 u28 28),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4630 u109 109),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1098 u30 30),(R (R (R Z5622 u56 56) u107 107) u120 120),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2149,Z6530,Z2149,Z2149⟩,⟨(R u126 Z3303 126),(R Z7280 u47 47),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z5017 u117 117),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5726 u109 109),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6795,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,⟨Z3506,(R Z7457 u80 80),Z3506,Z3506⟩⟩,⟨⟨(R u76 Z574 76),(R (R Z5174 u84 84) u117 117),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z5800 u107 107),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨(R Z2662 u99 99),Z6928,(R Z2662 u99 99),(R Z2662 u99 99)⟩,⟨Z3756,(R Z7627 u47 47),Z3756,Z3756⟩⟩,⟨⟨(R Z783 u12 12),(R (R Z5310 u56 56) u120 120),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R Z1921 u109 109) u117 117),Z6014,(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u57 Z2944 57),(R Z7104 u47 47),(R u57 Z2944 57),(R u57 Z2944 57)⟩,⟨(R Z4144 u84 84),(R Z7825 u99 99),(R Z4144 u84 84),(R Z4144 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4702,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1123,(R Z5663 u107 107),Z1123,Z1123⟩,⟨(R Z2212 u47 47),(R Z6662 u47 47),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3337,Z7309,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z340 7),Z5045,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u91 (R u76 Z1426 76) 91),(R (R (R Z5747 u56 56) u117 117) u120 120),(R u91 (R u76 Z1426 76) 91),(R u91 (R u76 Z1426 76) 91)⟩,⟨Z2488,Z6834,Z2488,Z2488⟩,⟨Z3551,Z7499,Z3551,Z3551⟩⟩,⟨⟨Z599,(R (R Z5204 u90 90) u117 117),Z599,Z599⟩,⟨(R u98 Z1757 98),(R (R (R Z5820 u56 56) u109 109) u120 120),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2691 u56 56),(R Z6972 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3801,(R (R Z7690 u28 28) u99 99),Z3801,Z3801⟩⟩,⟨⟨Z882,(R (R Z5369 u90 90) u117 117),Z882,Z882⟩,⟨(R u98 Z1968 98),Z6126,(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7163,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,⟨(R Z4262 u90 90),(R Z7849 u47 47),(R Z4262 u90 90),(R Z4262 u90 90)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4926,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1149 7),Z5688,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u76 Z2283 76),(R Z6724 u99 99),(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3386,Z7383,Z3386,Z3386⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z5118 u84 84) u107 107),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u126 Z1542 126),(R Z5763 u109 109),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2547 121),Z6874,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3642,(R Z7530 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z684,(R Z5267 u127 127),Z684,Z684⟩,⟨Z1788,(R (R (R Z5847 u56 56) u117 117) u120 120),Z1788,Z1788⟩,⟨Z2744,(R Z7017 u99 99),Z2744,Z2744⟩,⟨Z3863,Z7725,Z3863,Z3863⟩⟩,⟨⟨(R u91 Z958 91),(R (R Z5385 u90 90) u107 107),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z2024 u99 99),(R Z6342 u80 80),(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R (R Z3094 u28 28) u64 64),(R Z7197 u80 80),(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,(R Z4498 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4518 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z974,(R (R Z5391 u90 90) u109 109),Z974,Z974⟩,⟨Z2052,Z6366,Z2052,Z2052⟩,⟨Z3118,Z7211,Z3118,Z3118⟩⟩,⟨⟨Z247,(R Z4941 u90 90),Z247,Z247⟩,⟨(R u71 Z1167 71),Z5693,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u76 Z2288 76),Z6735,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3415,(R Z7399 u80 80),Z3415,Z3415⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5129 u84 84) u107 107),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1574 u27 27) u29 29),Z5768,(R (R Z1574 u27 27) u29 29),(R (R Z1574 u27 27) u29 29)⟩,⟨(R Z2584 u34 34),(R Z6881 u47 47),(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3651,Z7559,Z3651,Z3651⟩⟩,⟨⟨(R Z700 u80 80),(R (R Z5274 u56 56) u120 120),(R Z700 u80 80),(R Z700 u80 80)⟩,⟨Z1824,(R (R Z5854 u56 56) u120 120),Z1824,Z1824⟩,⟨(R u62 Z2789 62),Z7027,(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z3874,Z7732,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4587 u127 127),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u93 Z1054 93),(R (R (R Z5414 u90 90) u117 117) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z2082 u120 120),Z6434,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u126 Z3205 126),(R Z7252 u28 28),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z305 7),Z5006,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1222,(R (R Z5714 u56 56) u120 120),Z1222,Z1222⟩,⟨(R u62 Z2367 62),(R Z6769 u28 28),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3469,(R (R Z7437 u80 80) u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u76 Z481 76),(R (R (R Z5157 u84 84) u107 107) u109 109),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1650,(R (R (R Z5787 u56 56) u120 120) u127 127),Z1650,Z1650⟩,⟨Z2632,(R Z6898 u47 47),Z2632,Z2632⟩,⟨Z3715,(R Z7596 u28 28),Z3715,Z3715⟩⟩,⟨⟨(R u71 Z751 71),(R (R Z5295 u56 56) u120 120),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1860 98),Z5957,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R (R Z2876 u120 120) u127 127),(R (R Z7075 u80 80) u99 99),(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,⟨Z3967,(R Z7768 u28 28),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),(R (R Z4647 u109 109) u127 127),(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨Z1104,(R Z5646 u127 127),Z1104,Z1104⟩,⟨(R Z2162 u34 34),(R Z6574 u99 99),(R Z2162 u34 34),(R Z2162 u34 34)⟩,⟨Z3319,(R Z7287 u47 47),Z3319,Z3319⟩⟩,⟨⟨(R u71 Z329 71),(R Z5022 u107 107),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u91 Z1374 91),(R (R Z5731 u109 109) u127 127),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2469,Z6807,Z2469,Z2469⟩,⟨Z3521,(R (R Z7472 u80 80) u99 99),Z3521,Z3521⟩⟩,⟨⟨(R u76 Z582 76),(R (R Z5182 u84 84) u127 127),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u98 Z1743 98),(R Z5805 u107 107),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2668,(R Z6941 u80 80),Z2668,Z2668⟩,⟨Z3763,(R Z7636 u99 99),Z3763,Z3763⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5354 u90 90) u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1940,Z6030,Z1940,Z1940⟩,⟨(R u121 Z2949 121),Z7126,(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R (R Z4176 u84 84) u117 117),(R (R Z7831 u47 47) u99 99),(R (R Z4176 u84 84) u117 117),(R (R Z4176 u84 84) u117 117)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R Z4722 u56 56) u120 120),(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1128,Z5670,Z1128,Z1128⟩,⟨Z2247,Z6682,Z2247,Z2247⟩,⟨Z3355,Z7341,Z3355,Z3355⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5065 u84 84) u109 109),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1481 93),(R Z5752 u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R Z2504 u80 80),(R Z6843 u28 28),(R Z2504 u80 80),(R Z2504 u80 80)⟩,⟨Z3570,(R Z7512 u28 28),Z3570,Z3570⟩⟩,⟨⟨(R Z647 u109 109),(R Z5254 u117 117),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u98 Z1762 98),(R (R Z5827 u109 109) u127 127),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R Z2713 u120 120),(R Z6985 u99 99),(R Z2713 u120 120),(R Z2713 u120 120)⟩,⟨Z3823,(R Z7695 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z912 u84 84) u90 90),(R (R Z5374 u90 90) u109 109),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u7 Z1984 7),Z6190,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3020 57),(R Z7170 u47 47),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R (R Z4304 u56 56) u90 90) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4542 u56 56) u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z982,(R (R (R Z5396 u90 90) u109 109) u127 127),Z982,Z982⟩,⟨Z2057,Z6386,Z2057,Z2057⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7222,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z270,(R Z4950 u90 90),Z270,Z270⟩,⟨(R u71 Z1174 71),(R (R (R Z5702 u56 56) u117 117) u120 120),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z2319 u47 47),Z6746,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3424,(R (R Z7404 u80 80) u99 99),Z3424,Z3424⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z5140 u84 84) u109 109),(R Z436 u89 89),(R Z436 u89 89)⟩,⟨(R u91 Z1585 91),(R Z5773 u127 127),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2590,Z6885,Z2590,Z2590⟩,⟨Z3675,(R Z7578 u28 28),Z3675,Z3675⟩⟩,⟨⟨(R Z704 u80 80),(R Z5278 u107 107),(R Z704 u80 80),(R Z704 u80 80)⟩,⟨Z1828,(R (R Z5860 u56 56) u120 120),Z1828,Z1828⟩,⟨(R u126 Z2816 126),(R Z7046 u99 99),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3878,(R (R (R Z7751 u28 28) u47 47) u99 99),Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4598 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1077,(R (R Z5595 u56 56) u120 120),Z1077,Z1077⟩,⟨(R u57 Z2095 57),(R Z6494 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3209 126),(R Z7258 u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z316 7),Z5010,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1232 u120 120),(R Z5718 u107 107),(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u126 Z2390 126),(R (R Z6786 u80 80) u99 99),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3475,(R (R (R Z7446 u28 28) u80 80) u99 99),Z3475,Z3475⟩⟩,⟨⟨(R (R Z514 u12 12) u27 27),(R (R (R (R Z5162 u56 56) u84 84) u107 107) u120 120),(R (R Z514 u12 12) u27 27),(R (R Z514 u12 12) u27 27)⟩,⟨(R Z1656 u80 80),(R (R (R Z5792 u107 107) u109 109) u117 117),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨Z2644,Z6913,Z2644,Z2644⟩,⟨Z3722,(R Z7614 u99 99),Z3722,Z3722⟩⟩,⟨⟨Z772,Z5301,Z772,Z772⟩,⟨(R Z1869 u99 99),Z5978,(R Z1869 u99 99),(R Z1869 u99 99)⟩,⟨(R u57 Z2936 57),Z7084,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨(R Z4091 u109 109),Z7785,(R Z4091 u109 109),(R Z4091 u109 109)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4666,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1109,(R (R (R Z5651 u56 56) u120 120) u127 127),Z1109,Z1109⟩,⟨(R u98 Z2177 98),(R Z6634 u99 99),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3324,(R Z7293 u80 80),Z3324,Z3324⟩⟩,⟨⟨(R u71 Z333 71),(R (R (R Z5026 u56 56) u107 107) u120 120),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u91 Z1386 91),Z5736,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R (R Z2478 u47 47) u64 64),(R Z6815 u47 47),(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨Z3531,(R (R Z7483 u47 47) u80 80),Z3531,Z3531⟩⟩,⟨⟨(R u76 Z592 76),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u98 Z1750 98),(R (R (R (R Z5811 u56 56) u107 107) u117 117) u120 120),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2675,Z6955,Z2675,Z2675⟩,⟨Z3778,(R Z7650 u28 28),Z3778,Z3778⟩⟩,⟨⟨(R u65 Z853 65),(R Z5361 u90 90),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u98 Z1951 98),(R Z6062 u28 28),(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u121 Z2961 121),(R Z7135 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R (R Z4180 u56 56) u84 84) u120 120),(R Z7837 u47 47),(R (R (R Z4180 u56 56) u84 84) u120 120),(R (R (R Z4180 u56 56) u84 84) u120 120)⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R Z4727 u56 56) u120 120) u127 127),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u7 Z1137 7),(R (R (R Z5677 u56 56) u107 107) u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2254,(R Z6702 u47 47),Z2254,Z2254⟩,⟨Z3373,(R Z7357 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z5072 u84 84) u127 127),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R u93 Z1497 93) u125 125),(R Z5756 u107 107),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u57 Z2509 57),(R Z6847 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3613,Z7517,Z3613,Z3613⟩⟩,⟨⟨Z657,(R Z5259 u107 107),Z657,Z657⟩,⟨Z1768,(R (R Z5833 u109 109) u117 117),Z1768,Z1768⟩,⟨(R (R Z2717 u84 84) u120 120),Z6990,(R (R Z2717 u84 84) u120 120),(R (R Z2717 u84 84) u120 120)⟩,⟨Z3840,(R Z7713 u99 99),Z3840,Z3840⟩⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R (R Z5378 u90 90) u117 117),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u7 Z1996 7),(R Z6294 u80 80),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z3032 57),(R Z7181 u99 99),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R Z4459 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4559 u109 109),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z992 u28 28),(R (R Z5402 u90 90) u127 127),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z2069,Z6398,Z2069,Z2069⟩,⟨(R u62 Z3182 62),Z7236,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z289,(R Z4993 u107 107),Z289,Z289⟩,⟨Z1187,(R (R (R Z5706 u56 56) u120 120) u127 127),Z1187,Z1187⟩,⟨(R u62 Z2351 62),Z6751,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3430,(R (R Z7416 u80 80) u99 99),Z3430,Z3430⟩⟩,⟨⟨Z460,(R Z5146 u84 84),Z460,Z460⟩,⟨Z1614,(R Z5778 u127 127),Z1614,Z1614⟩,⟨(R u98 Z2605 98),Z6889,(R u98 Z2605 98),(R u98 Z2605 98)⟩,⟨Z3691,Z7586,Z3691,Z3691⟩⟩,⟨⟨(R u7 Z713 7),(R Z5283 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1838,(R (R (R Z5867 u56 56) u120 120) u127 127),Z1838,Z1838⟩,⟨Z2836,Z7052,Z2836,Z2836⟩,⟨Z3882,(R Z7757 u28 28),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4614 u107 107),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1089,(R Z5609 u109 109),Z1089,Z1089⟩,⟨(R u121 Z2119 121),Z6514,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R Z3234 u47 47) u64 64),(R (R Z7275 u47 47) u99 99),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u71 Z320 71),Z5014,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1245 57),(R Z5723 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R (R Z2448 u107 107) u109 109) u127 127),(R Z6791 u80 80),(R (R (R Z2448 u107 107) u109 109) u127 127),(R (R (R Z2448 u107 107) u109 109) u127 127)⟩,⟨Z3501,(R (R (R Z7450 u28 28) u47 47) u80 80),Z3501,Z3501⟩⟩,⟨⟨(R Z519 u27 27),(R (R (R Z5168 u84 84) u109 109) u117 117),(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u1 Z1672 1),(R Z5797 u107 107),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2657,(R Z6925 u99 99),Z2657,Z2657⟩,⟨Z3737,(R Z7624 u47 47),Z3737,Z3737⟩⟩,⟨⟨(R Z779 u12 12),(R (R (R Z5307 u56 56) u117 117) u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1898,(R Z6002 u99 99),Z1898,Z1898⟩,⟨(R u57 Z2941 57),(R Z7097 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4114,(R Z7821 u99 99),Z4114,Z4114⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4698 u56 56) u120 120),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1118,(R Z5659 u117 117),Z1118,Z1118⟩,⟨Z2204,(R Z6650 u99 99),Z2204,Z2204⟩,⟨Z3328,(R Z7302 u80 80),Z3328,Z3328⟩⟩,⟨⟨(R u7 Z337 7),(R (R (R Z5033 u56 56) u109 109) u120 120),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R Z5742 u127 127),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2482,(R Z6826 u47 47),Z2482,Z2482⟩,⟨Z3547,(R Z7494 u99 99),Z3547,Z3547⟩⟩,⟨⟨(R u76 Z596 76),(R Z5197 u90 90),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u98 Z1754 98),(R (R (R (R Z5815 u56 56) u107 107) u120 120) u127 127),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2682,Z6966,Z2682,Z2682⟩,⟨Z3789,Z7676,Z3789,Z3789⟩⟩,⟨⟨Z875,(R (R Z5365 u90 90) u109 109),Z875,Z875⟩,⟨(R u98 Z1962 98),Z6094,(R u98 Z1962 98),(R u98 Z1962 98)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7154 u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R (R Z4243 u56 56) u120 120),Z7844,(R (R Z4243 u56 56) u120 120),(R (R Z4243 u56 56) u120 120)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4913 u84 84) u109 109),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1145 7),(R (R (R Z5684 u56 56) u109 109) u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2279,(R Z6716 u80 80),Z2279,Z2279⟩,⟨Z3382,(R Z7378 u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z5086 u84 84) u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R (R Z5760 u107 107) u127 127),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2535 121),(R Z6867 u99 99),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3618,(R Z7526 u28 28),Z3618,Z3618⟩⟩,⟨⟨(R Z676 u30 30),(R Z5264 u117 117),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1779,(R (R Z5840 u56 56) u120 120),Z1779,Z1779⟩,⟨Z2740,(R Z6999 u28 28),Z2740,Z2740⟩,⟨Z3860,Z7718,Z3860,Z3860⟩⟩,⟨⟨(R Z942 u27 27),(R (R (R Z5382 u90 90) u107 107) u109 109),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u71 Z2018 71),(R Z6330 u80 80),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3071,(R Z7191 u80 80),Z3071,Z3071⟩,(R Z4483 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4574 u117 117),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1046,(R (R Z5407 u90 90) u127 127),Z1046,Z1046⟩,⟨Z2078,(R Z6411 u28 28),Z2078,Z2078⟩,⟨(R u126 Z3201 126),Z7244,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z294,Z5002,Z294,Z294⟩,⟨(R Z1205 u56 56),Z5710,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u62 Z2360 62),Z6759,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3451,(R Z7421 u80 80),Z3451,Z3451⟩⟩,⟨⟨(R u76 Z470 76),(R Z5152 u84 84),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1634,(R (R (R Z5783 u56 56) u117 117) u120 120),Z1634,Z1634⟩,⟨Z2620,(R Z6894 u99 99),Z2620,Z2620⟩,⟨Z3708,(R Z7592 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R u71 Z742 71),(R (R (R Z5289 u56 56) u109 109) u120 120),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1856 98),(R (R Z5871 u117 117) u127 127),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R (R (R Z2872 u117 117) u120 120) u127 127),Z7064,(R (R (R Z2872 u117 117) u120 120) u127 127),(R (R (R Z2872 u117 117) u120 120) u127 127)⟩,⟨(R Z3903 u84 84),(R (R Z7763 u28 28) u47 47),(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4634 u109 109) u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1100 u30 30),(R (R Z5624 u107 107) u127 127),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R Z2157 u34 34),(R (R Z6542 u28 28) u99 99),(R Z2157 u34 34),(R Z2157 u34 34)⟩,⟨(R u126 Z3306 126),Z7281,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5018 u56 56) u120 120),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1312 u28 28),(R Z5727 u109 109),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z6796 u28 28),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,⟨Z3509,(R Z7459 u80 80),Z3509,Z3509⟩⟩,⟨⟨(R u76 Z575 76),(R (R (R Z5175 u56 56) u84 84) u120 120),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u65 Z1703 65),(R (R Z5801 u107 107) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2663 u99 99),(R Z6933 u80 80),(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3758,Z7628,Z3758,Z3758⟩⟩,⟨⟨Z811,(R (R (R Z5311 u56 56) u120 120) u127 127),Z811,Z811⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z6018 u47 47),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u57 Z2945 57),(R Z7111 u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4146 u84 84),(R Z7826 u99 99),(R Z4146 u84 84),(R Z4146 u84 84)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z4710 u56 56) u117 117) u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1124,(R Z5664 u109 109),Z1124,Z1124⟩,⟨Z2242,Z6666,Z2242,Z2242⟩,⟨Z3341,(R Z7322 u28 28),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z341 7),(R (R Z5048 u56 56) u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u91 Z1427 91),(R Z5748 u117 117),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2491,Z6837,Z2491,Z2491⟩,⟨Z3564,Z7500,Z3564,Z3564⟩⟩,⟨⟨Z603,(R (R (R Z5205 u56 56) u90 90) u120 120),Z603,Z603⟩,⟨(R u98 Z1758 98),(R Z5821 u109 109),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨Z2694,Z6976,Z2694,Z2694⟩,⟨Z3803,(R Z7691 u28 28),Z3803,Z3803⟩⟩,⟨⟨Z887,(R (R (R Z5370 u56 56) u90 90) u120 120),Z887,Z887⟩,⟨(R u98 Z1969 98),(R Z6142 u99 99),(R u98 Z1969 98),(R u98 Z1969 98)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7164 u47 47),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,⟨(R Z4266 u90 90),(R Z7852 u47 47),(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4927,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1158 71),(R Z5689 u117 117),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u76 Z2284 76),Z6726,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3388,Z7388,Z3388,Z3388⟩⟩,⟨⟨(R u1 Z398 1),(R Z5120 u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u126 Z1546 126),(R (R Z5764 u109 109) u117 117),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2548 121),(R Z6875 u47 47),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3644,(R Z7547 u99 99),Z3644,Z3644⟩⟩,⟨⟨Z686,(R Z5268 u107 107),Z686,Z686⟩,⟨Z1790,(R Z5848 u117 117),Z1790,Z1790⟩,⟨Z2772,(R (R Z7019 u47 47) u99 99),Z2772,Z2772⟩,⟨Z3864,Z7726,Z3864,Z3864⟩⟩,⟨⟨(R u91 Z961 91),(R (R (R Z5386 u90 90) u107 107) u117 117),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2030,Z6350,Z2030,Z2030⟩,⟨(R (R Z3097 u28 28) u64 64),(R (R Z7199 u47 47) u80 80),(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,(R (R Z4502 u56 56) u120 120)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30209 ok30209)
