import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s32503 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 3539315) (lf 155659) (lf 155659)) (node (lf 88858040197222780681601030) (lf 981901273039798312) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 8634058124478159274122) (lf 8191020978444014092300) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 7315742765)) (node (node (lf 385035) (lf 864791188308672523) (lf 385035) (lf 385035)) (node (lf 16040468655) (lf 981884780365398070) (lf 16040468655) (lf 16040468655)) (node (lf 12544200349672429731908) (lf 6051207677487115059220) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 8121147495)) (node (node (lf 84022336846697872777953286) (lf 139646432772120) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 16644571321) (lf 14227783764) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066955) (lf 828750302701420570) (lf 122610245066955) (lf 122610245066955)) (lf 3293455)) (node (node (lf 4228112407) (lf 7379472334386467536924) (lf 4228112407) (lf 4228112407)) (node (lf 869299194036617376) (lf 720657312494387220) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 123710025179297) (lf 8191327236412815376420) (lf 123710025179297) (lf 123710025179297)) (lf 3473729))) (node (node (node (lf 1597603) (lf 3506557) (lf 1597603) (lf 1597603)) (node (lf 11745468587) (lf 16643981352) (lf 11745468587) (lf 11745468587)) (node (lf 6376005711) (lf 8781343810401557757964) (lf 6376005711) (lf 6376005711)) (lf 17114718443)) (node (node (lf 5435957261) (lf 116554004594699) (lf 5435957261) (lf 5435957261)) (node (lf 106114751783085) (lf 9371981917422762115126) (lf 106114751783085) (lf 106114751783085)) (node (lf 103367511432038939215151126) (lf 6493992585651732906004) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 206716307161176)) (node (node (lf 1269787) (lf 1116998268757737496) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 136353669906516) (lf 12953559197) (lf 12953559197)) (node (lf 761941) (lf 7010501426313609642016) (lf 761941) (lf 761941)) (lf 3326235)) (node (node (lf 53328528777233) (lf 8633941003393546321948) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111478853827) (lf 1103475377529241626) (lf 117111478853827) (lf 117111478853827)) (node (lf 15772442819) (lf 7969930279830390702118) (lf 15772442819) (lf 15772442819)) (lf 3178833))) (node (node (node (lf 13221798021) (lf 196615) (lf 13221798021) (lf 13221798021)) (node (lf 11068532859376786292772) (lf 109962706092076) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 16040714439) (lf 7969732107153134878732) (lf 16040714439) (lf 16040714439)) (lf 1958065)) (node (node (lf 1812111379) (lf 14630469643) (lf 1812111379) (lf 1812111379)) (node (lf 20669939748) (lf 1144019866924793920) (lf 20669939748) (lf 20669939748)) (node (lf 53332287332377) (lf 7969849205141493235732) (lf 53332287332377) (lf 53332287332377)) (lf 1941725)) (node (node (lf 18143888236557) (lf 123151745466392) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953575583) (lf 17046683734) (lf 12953575583) (lf 12953575583)) (node (lf 69825364418639) (lf 8191327234213792120864) (lf 69825364418639) (lf 69825364418639)) (lf 3326247)) (node (node (lf 1008894837821505680) (lf 1035913683047989276) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 126457663258823) (lf 1103500667773452336) (lf 126457663258823) (lf 126457663258823)) (node (lf 15503777959) (lf 909834889216999492) (lf 15503777959) (lf 15503777959)) (lf 3440987))) (node (node (node (lf 1269899) (lf 1144000075715018763) (lf 1269899) (lf 1269899)) (node (lf 8707709974640019669132) (lf 9150638997438796218412) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 1008921229322158224) (lf 882806691430170636) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 13651140118577370775602)) (node (node (lf 1946361877) (lf 16644137080) (lf 1946361877) (lf 1946361877)) (node (lf 135802102669479) (lf 1008916274136924232) (lf 135802102669479) (lf 135802102669479)) (node (lf 136354476007624) (lf 828753600967917590) (lf 136354476007624) (lf 136354476007624)) (lf 140204243140798)) (node (node (lf 103914654638221) (lf 15704342552) (lf 103914654638221) (lf 103914654638221)) (node (lf 175926223028256) (lf 9150639026026098540640) (lf 175926223028256) (lf 175926223028256)) (node (lf 1144036915530023070) (lf 936849888569327652) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3473717)) (node (node (lf 12013854883) (lf 136349911810076) (lf 12013854883) (lf 12013854883)) (node (lf 14564270277) (lf 999917872787210328) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133265261412394) (lf 8781541996272953114686) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 100067236438178) (lf 119852807929896) (lf 100067236438178) (lf 100067236438178)) (node (lf 7315480645) (lf 6493929530858903093260) (lf 7315480645) (lf 7315480645)) (lf 1941677)) (node (node (lf 1433745) (lf 981884780365135883) (lf 1433745) (lf 1433745)) (node (lf 12819226791) (lf 1053942375477067830) (lf 12819226791) (lf 12819226791)) (node (lf 119311307415701) (lf 828747003763834900) (lf 119311307415701) (lf 119311307415701)) (lf 8523800663)) (node (node (lf 100066162565266) (lf 1053936877918584856) (lf 100066162565266) (lf 100066162565266)) (node (lf 12819259547) (lf 8265123246295321624660) (lf 12819259547) (lf 12819259547)) (node (lf 999920078253867210) (lf 7674566195271317061658) (lf 999920078253867210) (lf 999920078253867210)) (lf 3277079)) (node (node (lf 10805829783) (lf 7084369465202851627036) (lf 10805829783) (lf 10805829783)) (node (lf 5033730115) (lf 134702523645972) (lf 5033730115) (lf 5033730115)) (node (lf 123709622460577) (lf 855785095410728998) (lf 123709622460577) (lf 123709622460577)) (lf 3211591))) (node (node (node (lf 2483134469) (lf 3408255) (lf 2483134469) (lf 2483134469)) (node (lf 15772016811) (lf 8043600165833586163756) (lf 15772016811) (lf 15772016811)) (node (lf 7449731147) (lf 828750301761896460) (lf 7449731147) (lf 7449731147)) (lf 17114718415)) (node (node (lf 1187981) (lf 14228217940) (lf 1187981) (lf 1187981)) (node (lf 12953460909) (lf 8265042170506912530496) (lf 12953460909) (lf 12953460909)) (node (lf 53332287348821) (lf 7969732111551181389844) (lf 53332287348821) (lf 53332287348821)) (lf 16711884985)) (node (node (lf 87421711769747) (lf 13422362648) (lf 87421711769747) (lf 87421711769747)) (node (lf 35738356211743) (lf 1008926169741606998) (lf 35738356211743) (lf 35738356211743)) (node (lf 14832853205) (lf 828753601639006240) (lf 14832853205) (lf 14832853205)) (lf 3490077)) (node (node (lf 87045020344130017658339344) (lf 109961632350236) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 109964384813188) (lf 101165808181280) (lf 109964384813188) (lf 109964384813188)) (node (lf 61029808365607) (lf 936849888971980842) (lf 61029808365607) (lf 61029808365607)) (lf 3375445))) (node (node (node (lf 1179780) (lf 85764591550475) (lf 1179780) (lf 1179780)) (node (lf 97318390292645) (lf 981879282807259180) (lf 97318390292645) (lf 97318390292645)) (node (lf 6510223439) (lf 8191102043237306908684) (lf 6510223439) (lf 6510223439)) (lf 15906513073)) (node (node (lf 12013707411) (lf 1144034160575987723) (lf 12013707411) (lf 12013707411)) (node (lf 1499191) (lf 123158187999296) (lf 1499191) (lf 1499191)) (node (lf 66526963769417) (lf 7969876226739257507860) (lf 66526963769417) (lf 66526963769417)) (lf 2089087)) (node (node (lf 85837127537679366701088780) (lf 136347495612440) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 140200686117023) (lf 9150593986731289870426) (lf 140200686117023) (lf 140200686117023)) (node (lf 123710025195727) (lf 828755800930730020) (lf 123710025195727) (lf 123710025195727)) (lf 3309867)) (node (node (lf 1008911880453062800) (lf 8265123215508996046876) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964805) (lf 134704134553680) (lf 48933166964805) (lf 48933166964805)) (node (lf 2040039) (lf 1071964475802632260) (lf 2040039) (lf 2040039)) (lf 3244383))) (node (node (node (lf 3020136461) (lf 116553870016523) (lf 3020136461) (lf 3020136461)) (node (lf 3288719399) (lf 8043645207327418089526) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 972878683977744396) (lf 6107619411) (lf 6107619411)) (lf 2007219)) (node (node (lf 5704425477) (lf 819740897712504856) (lf 5704425477) (lf 5704425477)) (node (lf 7010591510958326464662) (lf 119860189937736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398212635) (lf 882806692101259286) (lf 51133398212635) (lf 51133398212635)) (lf 3227907)) (node (node (lf 8117414157133615939732) (lf 1117021358502264856) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115691421873) (lf 136354877866086) (lf 106115691421873) (lf 106115691421873)) (node (lf 53332690018385) (lf 7674701308757696561188) (lf 53332690018385) (lf 53332690018385)) (lf 3408183)) (node (node (lf 8338730055520019054755) (lf 819749693805658152) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1712329) (lf 5903624713299868942348) (lf 1712329) (lf 1712329)) (node (lf 130307900137643) (lf 8191291225207982391364) (lf 130307900137643) (lf 130307900137643)) (lf 3506539)))) (node (node (node (node (lf 1204357) (lf 3539321) (lf 1204357) (lf 1204357)) (node (lf 1035927981531652258) (lf 1008926169741606952) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315529741) (lf 6125012663782550487052) (lf 7315529741) (lf 7315529741)) (lf 61030076833839)) (node (node (lf 1695883) (lf 105558888153099) (lf 1695883) (lf 1695883)) (node (lf 35737416622125) (lf 8486484158687564480566) (lf 35737416622125) (lf 35737416622125)) (node (lf 9003002017000365523092) (lf 7674539170375017906196) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 7986667575)) (node (node (lf 100066162565266) (lf 12214255640) (lf 100066162565266) (lf 100066162565266)) (node (lf 104466222563482) (lf 9150566961834990714964) (lf 104466222563482) (lf 104466222563482)) (node (lf 1810525) (lf 828753601236353050) (lf 1810525) (lf 1810525)) (lf 3408153)) (node (node (lf 12819095707) (lf 8264961085922410414108) (lf 12819095707) (lf 12819095707)) (node (lf 15235326147) (lf 1103500665894404116) (lf 15235326147) (lf 15235326147)) (node (lf 1013431976446263456) (lf 936849888703545382) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3342663))) (node (node (node (lf 1220741) (lf 85763786211339) (lf 1220741) (lf 1220741)) (node (lf 26941055131685) (lf 9150404810258172526636) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448523) (lf 7674566187574735667212) (lf 14027448523) (lf 14027448523)) (lf 140203773485263)) (node (node (lf 1319057) (lf 123151745466379) (lf 1319057) (lf 1319057)) (node (lf 1466419) (lf 8265096213702441074752) (lf 1466419) (lf 1466419)) (node (lf 53332287348809) (lf 7674593213570546450452) (lf 53332287348809) (lf 53332287348809)) (lf 1007707)) (node (node (lf 120407060603027) (lf 116554004594712) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216672815) (lf 1144034160575987798) (lf 69823216672815) (lf 69823216672815)) (node (lf 14832803997) (lf 7674638256163890004000) (lf 14832803997) (lf 14832803997)) (lf 3244321)) (node (node (lf 106113677910173) (lf 116558702215196) (lf 106113677910173) (lf 106113677910173)) (node (lf 56630687948871) (lf 134702523777060) (lf 56630687948871) (lf 56630687948871)) (node (lf 13208400238163494748198) (lf 972878686393663536) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490133))) (node (node (node (lf 1638544) (lf 954848888546885643) (lf 1638544) (lf 1638544)) (node (lf 130303739125901) (lf 119858310889516) (lf 130303739125901) (lf 130303739125901)) (node (lf 12396644407632502259728) (lf 7674611223571009454092) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 974947)) (node (node (lf 14161207443) (lf 1053965465221333003) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 136352327729216) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123709622493385) (lf 8191327227616722354196) (lf 123709622493385) (lf 123709622493385)) (lf 14093884496544902398014)) (node (node (lf 10478164982626875768844) (lf 1117012562409111576) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 17114325167) (lf 139652607492186) (lf 17114325167) (lf 17114325167)) (node (lf 140202833862815) (lf 8191120070829955956772) (lf 140202833862815) (lf 140202833862815)) (lf 3178801)) (node (node (lf 2886000675) (lf 9371927859933582409756) (lf 2886000675) (lf 2886000675)) (node (lf 119310502125765) (lf 891820486613844036) (lf 119310502125765) (lf 119310502125765)) (node (lf 16644882632) (lf 1071965575314260038) (lf 16644882632) (lf 16644882632)) (lf 3375457))) (node (node (node (lf 6346382602072256233604) (lf 327691) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 4228243499) (lf 8486403093894271664182) (lf 4228243499) (lf 4228243499)) (node (lf 14295916691) (lf 7674737324360576057356) (lf 14295916691) (lf 14295916691)) (lf 1859795)) (node (node (lf 116558702747794) (lf 10469212184) (lf 116558702747794) (lf 116558702747794)) (node (lf 9076653869361651826838) (lf 9150593976835685220424) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961242) (lf 972878684648833046) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3514795)) (node (node (lf 1302559) (lf 864776894657396764) (lf 1302559) (lf 1302559)) (node (lf 106115691323553) (lf 139654620758136) (lf 106115691323553) (lf 106115691323553)) (node (lf 12986944728738600517712) (lf 7969876235535350530084) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3244351)) (node (node (lf 3020201989) (lf 954863182198259752) (lf 3020201989) (lf 3020201989)) (node (lf 99740291233317385788735498) (lf 6493920523659648335884) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 129207851638955) (lf 7969930299621600002122) (lf 129207851638955) (lf 129207851638955)) (lf 3285391)))) (node (node (node (node (lf 1335435) (lf 3391869) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 1035951066443415592) (lf 1400875) (lf 1400875)) (node (lf 12249124504285399777292) (lf 7305604284502109274124) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 13503584176538449985582)) (node (node (lf 927837191354318986) (lf 1053947873035026443) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 11215908654132681343016) (lf 126456051843126) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 48934106488855) (lf 7231844334202947633172) (lf 48934106488855) (lf 48934106488855)) (lf 17114783975)) (node (node (lf 48930482233365) (lf 105558888153112) (lf 48930482233365) (lf 48930482233365)) (node (lf 1581245) (lf 9150593983432754987092) (lf 1581245) (lf 1581245)) (node (lf 6241869853) (lf 7453277323980437848090) (lf 6241869853) (lf 6241869853)) (lf 3195163)) (node (node (lf 14966841503) (lf 8043645193033766928412) (lf 14966841503) (lf 14966841503)) (node (lf 14161633475) (lf 1103469879702585366) (lf 14161633475) (lf 14161633475)) (node (lf 7181459523) (lf 7305793449980110340134) (lf 7181459523) (lf 7181459523)) (lf 3342667))) (node (node (node (lf 11074117765) (lf 116553869885451) (lf 11074117765) (lf 11074117765)) (node (lf 59926672416805) (lf 105564659515436) (lf 59926672416805) (lf 59926672416805)) (node (lf 13893198023) (lf 828752500785184780) (lf 13893198023) (lf 13893198023)) (lf 9372022478413690945710)) (node (node (lf 14027071633) (lf 136347495612427) (lf 14027071633) (lf 14027071633)) (node (lf 12282388643) (lf 9150539929242110165056) (lf 12282388643) (lf 12282388643)) (node (lf 48934106505241) (lf 891813891221798932) (lf 48934106505241) (lf 48934106505241)) (lf 208915397443676)) (node (node (lf 14698111123) (lf 1035944469373550616) (lf 14698111123) (lf 14698111123)) (node (lf 96114251527134608588390430) (lf 1144037459110920278) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 69825498701915) (lf 999900283084193824) (lf 69825498701915) (lf 69825498701915)) (lf 3211559)) (node (node (lf 123705863938193) (lf 9371900838335818137628) (lf 123705863938193) (lf 123705863938193)) (node (lf 98531217821735768159698950) (lf 134702523793446) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16577847527) (lf 882809992917844030) (lf 16577847527) (lf 16577847527)) (lf 3424599))) (node (node (node (lf 221195) (lf 1008892084880637963) (lf 221195) (lf 221195)) (node (lf 6936768500368374268044) (lf 126455380754476) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15101206729) (lf 828759097855049740) (lf 15101206729) (lf 15101206729)) (lf 1007667)) (node (node (lf 1220629) (lf 15704342535) (lf 1220629) (lf 1220629)) (node (lf 101717107957911) (lf 8043735289215570313288) (lf 101717107957911) (lf 101717107957911)) (node (lf 1117015867454554312) (lf 7969714098252183502870) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 140204310257855)) (node (node (lf 86322065875085) (lf 1053965465221333016) (lf 86322065875085) (lf 86322065875085)) (node (lf 9371810785588483047582) (lf 126458870415456) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1008928926708908190) (lf 7969786163542802956324) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309873)) (node (node (lf 11476967587) (lf 9150593952646429409308) (lf 11476967587) (lf 11476967587)) (node (lf 14564270279) (lf 972888578441543754) (lf 14564270279) (lf 14564270279)) (node (lf 61030076604459) (lf 999913478834339920) (lf 61030076604459) (lf 61030076604459)) (lf 3514795))) (node (node (node (lf 139275) (lf 981879282806915083) (lf 139275) (lf 139275)) (node (lf 7449600047) (lf 116560447045686) (lf 7449600047) (lf 7449600047)) (node (lf 1744981) (lf 8781559983183671934988) (lf 1744981) (lf 1744981)) (lf 2040053)) (node (node (lf 47830433718291) (lf 1144000075715018776) (lf 47830433718291) (lf 47830433718291)) (node (lf 136352328261814) (lf 139651399532616) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 7969903249436533407766) (lf 122610379350219) (lf 122610379350219)) (lf 3162383)) (node (node (lf 6375612447) (lf 10469310492) (lf 6375612447) (lf 6375612447)) (node (lf 106115288670369) (lf 666609718919331852) (lf 106115288670369) (lf 106115288670369)) (node (lf 123710025212121) (lf 8191246171619522560036) (lf 123710025212121) (lf 123710025212121)) (lf 3350935)) (node (node (lf 11074289796) (lf 1008911876090232872) (lf 11074289796) (lf 11074289796)) (node (lf 981897982089117834) (lf 7305577262904345001996) (lf 981897982089117834) (lf 981897982089117834)) (lf 1062978719843958954) (lf 3359091))))) (node (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 88859811084653856798556166) (lf 1008922871206674472) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5436432453) (lf 8781316788803793485836) (lf 5436432453) (lf 5436432453)) (lf 892973)) (node (node (lf 81605370723245044590002182) (lf 900819985864507403) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745452199) (lf 1008906378532274230) (lf 11745452199) (lf 11745452199)) (node (lf 12544200349672429731860) (lf 7969669061156398088212) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 8121147479)) (node (node (lf 84023517438318590189256710) (lf 900814488306286616) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819341483) (lf 1035944469373567060) (lf 12819341483) (lf 12819341483)) (node (lf 122610245066907) (lf 7231844337501482516506) (lf 122610245066907) (lf 122610245066907)) (lf 3326223)) (node (node (lf 6375596055) (lf 7822194192156302082076) (lf 6375596055) (lf 6375596055)) (node (lf 869298094524989600) (lf 1103472078591655956) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 123710025113761) (lf 8781650068370359042084) (lf 123710025113761) (lf 123710025113761)) (lf 3506497))) (node (node (node (lf 873787397950750852) (lf 3539325) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 11611234467) (lf 17046683688) (lf 11611234467) (lf 11611234467)) (node (lf 7449747535) (lf 6051252709085342334988) (lf 7449747535) (lf 7449747535)) (lf 16040943823)) (node (node (lf 3288604689) (lf 981901273039798283) (lf 3288604689) (lf 3288604689)) (node (lf 11879702701) (lf 9150639002936354357302) (lf 11879702701) (lf 11879702701)) (node (lf 103367511405016791359471638) (lf 828752501322055700) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 25233924214)) (node (node (lf 10404098780955983101962) (lf 1144019866924613656) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 12684992669) (lf 139652204838996) (lf 12684992669) (lf 12684992669)) (node (lf 6241820701) (lf 7453223284083444187168) (lf 6241820701) (lf 6241820701)) (lf 3375389)) (node (node (lf 53330676293661) (lf 9150449837458353291292) (lf 53330676293661) (lf 53330676293661)) (node (lf 117111478853765) (lf 1103492969715548186) (lf 117111478853765) (lf 117111478853765)) (node (lf 15772442787) (lf 828759099868315690) (lf 15772442787) (lf 15772442787)) (lf 3244369))) (node (node (node (lf 188423) (lf 196619) (lf 188423) (lf 188423)) (node (lf 11068532859376786292748) (lf 954857684774584364) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 16040845519) (lf 8191093036038052151308) (lf 16040845519) (lf 16040845519)) (lf 16040730801)) (node (node (lf 1812127763) (lf 14630871130) (lf 1812127763) (lf 1812127763)) (node (lf 20669939732) (lf 8265123235300205346880) (lf 20669939732) (lf 20669939732)) (node (lf 66526426865737) (lf 7305793440084505690132) (lf 66526426865737) (lf 66526426865737)) (lf 1941693)) (node (node (lf 15944730714125) (lf 704536) (lf 15944730714125) (lf 15944730714125)) (node (lf 17114341567) (lf 1144040757645852758) (lf 17114341567) (lf 17114341567)) (node (lf 105784551419033653416149022) (lf 828753601907441700) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3375401)) (node (node (lf 1008911880453079196) (lf 1053928081825906716) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 126457663250626) (lf 134703329247300) (lf 126457663250626) (lf 126457663250626)) (node (lf 131407143526599) (lf 936856486981271620) (lf 131407143526599) (lf 131407143526599)) (lf 3473755))) (node (node (node (lf 1400971) (lf 100059182333963) (lf 1400971) (lf 1400971)) (node (lf 8707709976289488437388) (lf 9371999926323713490988) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1728595) (lf 891813890684928012) (lf 1728595) (lf 1728595)) (lf 2023669)) (node (node (lf 46731190542357) (lf 17046683659) (lf 46731190542357) (lf 46731190542357)) (node (lf 105015642841239) (lf 13422477384) (lf 105015642841239) (lf 105015642841239)) (node (lf 1117015867454554312) (lf 7231916392896497319958) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 140203706269886)) (node (node (lf 121506840682637) (lf 16643981336) (lf 121506840682637) (lf 121506840682637)) (node (lf 1441187619047604256) (lf 9371999954911015813216) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 1843297) (lf 972878685588357156) (lf 1843297) (lf 1843297)) (lf 3506485)) (node (node (lf 15235080355) (lf 139648446742556) (lf 15235080355) (lf 15235080355)) (node (lf 14564270277) (lf 1071975466825269336) (lf 14564270277) (lf 14564270277)) (node (lf 109412288167125515646877738) (lf 7674737355146901635140) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 126455515504802) (lf 123151745466408) (lf 126455515504802) (lf 126455515504802)) (node (lf 5033730061) (lf 828744804203675660) (lf 5033730061) (lf 5033730061)) (lf 1957999)) (node (node (lf 1695889) (lf 1008906378532012043) (lf 1695889) (lf 1695889)) (node (lf 16040452263) (lf 1116992771199778870) (lf 16040452263) (lf 16040452263)) (node (lf 9003002018649834406084) (lf 7231817312605183361044) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 8523800631)) (node (node (lf 10604437650) (lf 954863182198259736) (lf 10604437650) (lf 10604437650)) (node (lf 12819194011) (lf 119860995244116) (lf 12819194011) (lf 12819194011)) (node (lf 999920078253867162) (lf 7969714100451206758426) (lf 999920078253867162) (lf 999920078253867162)) (lf 3293463)) (node (node (lf 12819112095) (lf 7822239228152575868956) (lf 12819112095) (lf 12819112095)) (node (lf 5033746499) (lf 1103486372243030036) (lf 5033746499) (lf 5033746499)) (node (lf 1013431976714764496) (lf 882806693175001126) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227975))) (node (node (node (lf 2483200005) (lf 3441023) (lf 2483200005) (lf 2483200005)) (node (lf 15771984035) (lf 8264961094718503436332) (lf 15771984035) (lf 15771984035)) (node (lf 6375989319) (lf 7231844329804901122060) (lf 6375989319) (lf 6375989319)) (lf 17114718383)) (node (node (lf 10805715085) (lf 1117009263874179083) (lf 10805715085) (lf 10805715085)) (node (lf 11879686289) (lf 109964048269376) (lf 11879686289) (lf 11879686289)) (node (lf 48934106603593) (lf 8781388850795878055956) (lf 48934106603593) (lf 48934106603593)) (lf 1121531563521802424)) (node (node (lf 10671595675) (lf 1035937872303685656) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956087) (lf 14630469718) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832853149) (lf 828755800662294560) (lf 14832853149) (lf 14832853149)) (lf 3522845)) (node (node (lf 87046200935750735069642768) (lf 954848888681562140) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 116561454579844) (lf 1103496268653133856) (lf 116561454579844) (lf 116561454579844)) (node (lf 61029808136231) (lf 999900283755282474) (lf 61029808136231) (lf 61029808136231)) (lf 3391829))) (node (node (node (lf 13422952580) (lf 774704900767711243) (lf 13422952580) (lf 13422952580)) (node (lf 97318390292621) (lf 11543429164) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750412361) (lf 828755799320117260) (lf 53331750412361) (lf 53331750412361)) (lf 1712305)) (node (node (lf 14161191059) (lf 15033171975) (lf 14161191059) (lf 14161191059)) (node (lf 34638307680295) (lf 9150593972437638709312) (lf 34638307680295) (lf 34638307680295)) (node (lf 53332287234073) (lf 8191246162823429537812) (lf 53332287234073) (lf 53332287234073)) (lf 69826438225983)) (node (node (lf 10478164982626875818004) (lf 139646433148952) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819292335) (lf 126458467762266) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862875) (lf 7231889378995314442276) (lf 140202833862875) (lf 140202833862875)) (lf 3391789)) (node (node (lf 1335331) (lf 119857237147676) (lf 1335331) (lf 1335331)) (node (lf 48933703852103) (lf 134704671424600) (lf 48933703852103) (lf 48933703852103)) (node (lf 1892553) (lf 936857586492899398) (lf 1892553) (lf 1892553)) (lf 3277151))) (node (node (node (lf 80999653353768227677749252) (lf 119852807553035) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 4228259887) (lf 105565330604086) (lf 4228259887) (lf 4228259887)) (node (lf 5839151171) (lf 1071957875780075532) (lf 5839151171) (lf 5839151171)) (lf 2023651)) (node (node (lf 117108525670547) (lf 85767678558232) (lf 117108525670547) (lf 117108525670547)) (node (lf 9076653869361651925158) (lf 8634058121173113978952) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 52232909840411) (lf 891813891356016662) (lf 52232909840411) (lf 52232909840411)) (lf 3260675)) (node (node (lf 8117414157133615939724) (lf 1144042956669141016) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115691421857) (lf 139653412798566) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332690018337) (lf 8191210142822503530532) (lf 53332690018337) (lf 53332690018337)) (lf 3424567)) (node (node (lf 1351717) (lf 1008900880973791272) (lf 1351717) (lf 1351717)) (node (lf 1777865) (lf 6051198665889813790732) (lf 1777865) (lf 1777865)) (node (lf 131407411962059) (lf 8781587035567761784900) (lf 131407411962059) (lf 131407411962059)) (lf 3539307)))) (node (node (node (node (lf 1335429) (lf 3187075) (lf 1335429) (lf 1335429)) (node (lf 26940786663461) (lf 14630469672) (lf 26940786663461) (lf 26940786663461)) (node (lf 7315431437) (lf 6272586616372495335436) (lf 7315431437) (lf 7315431437)) (lf 69826438324303)) (node (node (lf 1433759) (lf 981890277923356683) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 123157516910646) (lf 35737416605737) (lf 35737416605737)) (node (lf 9003002018649834291348) (lf 7969687075554907602964) (lf 9003002018649834291348) (lf 9003002018649834291348)) (lf 17114800375)) (node (node (lf 18143619768341) (lf 1053942375476805656) (lf 18143619768341) (lf 18143619768341)) (node (lf 104466222497946) (lf 9371927890719907987540) (lf 104466222497946) (lf 104466222497946)) (node (lf 6510321755) (lf 7231889373497756303386) (lf 6510321755) (lf 6510321755)) (lf 3424537)) (node (node (lf 14966579355) (lf 100066027552796) (lf 14966579355) (lf 14966579355)) (node (lf 13624729795) (lf 972858891627593748) (lf 13624729795) (lf 13624729795)) (node (lf 1013430876934635680) (lf 972878685722574886) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3408201))) (node (node (node (lf 1351813) (lf 2684551179) (lf 1351813) (lf 1351813)) (node (lf 26941055131661) (lf 7379562415175108132908) (lf 26941055131661) (lf 26941055131661)) (node (lf 14027448519) (lf 7969714092754625363980) (lf 14027448519) (lf 14027448519)) (lf 140203773485231)) (node (node (lf 1450129) (lf 704523) (lf 1450129) (lf 1450129)) (node (lf 450611) (lf 116561118134336) (lf 450611) (lf 450611)) (node (lf 66526963769431) (lf 7969741118750436147220) (lf 66526963769431) (lf 66526963769431)) (lf 1007725)) (node (node (lf 14698127515) (lf 981901273039798296) (lf 14698127515) (lf 14698127515)) (node (lf 69823216672799) (lf 15033172054) (lf 69823216672799) (lf 69823216672799)) (node (lf 1008927827197329564) (lf 7969786161343779700768) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 3277089)) (node (node (lf 123705863954589) (lf 8486457122796149047324) (lf 123705863954589) (lf 123705863954589)) (node (lf 98530627489893313900199942) (lf 1103486373316771876) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911075) (lf 999900284157935664) (lf 16040911075) (lf 16040911075)) (lf 3539285))) (node (node (node (lf 13422952580) (lf 85767678558219) (lf 13422952580) (lf 13422952580)) (node (lf 103915728511141) (lf 8486484153190006341676) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573321) (lf 7969759128750899150860) (lf 123709085573321) (lf 123709085573321)) (lf 974931)) (node (node (lf 12013756563) (lf 1117015860944044043) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 139650862661696) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136904298930389) (lf 6272586621870053474326) (lf 136904298930389) (lf 136904298930389)) (lf 14093884496544365527102)) (node (node (lf 88521223397525) (lf 1144034160575987736) (lf 88521223397525) (lf 88521223397525)) (node (lf 17114325151) (lf 9150639022727563657306) (lf 17114325151) (lf 17114325151)) (node (lf 140202699612367) (lf 828759099465662500) (lf 140202699612367) (lf 140202699612367)) (lf 3211569)) (node (node (lf 3422871587) (lf 123155772080156) (lf 3422871587) (lf 3422871587)) (node (lf 13490512069) (lf 1103500669115629636) (lf 13490512069) (lf 13490512069)) (node (lf 1925227) (lf 936859785516154954) (lf 1925227) (lf 1925227)) (lf 3408225))) (node (node (node (lf 702640716170477700) (lf 819749693805658123) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 7449468971) (lf 8633977046484216512566) (lf 7449468971) (lf 7449468971)) (node (lf 14698569923) (lf 8191246158425383026700) (lf 14698569923) (lf 14698569923)) (lf 1859763)) (node (node (lf 116558232961156) (lf 1035913683047514136) (lf 116558232961156) (lf 116558232961156)) (node (lf 9076653868811560468630) (lf 126457259802696) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357895706) (lf 999900282413105174) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3547567)) (node (node (lf 2214846491) (lf 954848888546983964) (lf 2214846491) (lf 2214846491)) (node (lf 106115557171377) (lf 9372063010803357253738) (lf 106115557171377) (lf 106115557171377)) (node (lf 12986944728738600517664) (lf 8191237164420267802660) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3277119)) (node (node (lf 94569074278532) (lf 1008906378532012072) (lf 94569074278532) (lf 94569074278532)) (node (lf 129206509461699) (lf 828743704692031500) (lf 129206509461699) (lf 129206509461699)) (node (lf 1071986469458690250) (lf 8191327257303536304202) (lf 1071986469458690250) (lf 1071986469458690250)) (lf 3309935)))) (node (node (node (node (lf 1597579) (lf 3416479) (lf 1597579) (lf 1597579)) (node (lf 10994466657705893576714) (lf 1144037459110920232) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1695823) (lf 7453178237092054122508) (lf 1695823) (lf 1695823)) (lf 13503584176538181550126)) (node (node (lf 1187857) (lf 1144019866924613643) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 128655075131446) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 52232641372183) (lf 7305631310497920057364) (lf 52232641372183) (lf 52232641372183)) (lf 17114783927)) (node (node (lf 10330573015638421454868) (lf 981890277923356696) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 1548461) (lf 9371954912317672259668) (lf 1548461) (lf 1548461)) (node (lf 6510321749) (lf 999900282681540634) (lf 6510321749) (lf 6510321749)) (lf 3244315)) (node (node (lf 1318945) (lf 8265006121918684200988) (lf 1318945) (lf 1318945)) (node (lf 15235375299) (lf 134702523662358) (lf 15235375299) (lf 15235375299)) (node (lf 7181459491) (lf 7674728331454972461094) (lf 7181459491) (lf 7181459491)) (lf 3391821))) (node (node (node (lf 13221601413) (lf 5771558923) (lf 13221601413) (lf 13221601413)) (node (lf 59926672416781) (lf 8633941012189639344172) (lf 59926672416781) (lf 59926672416781)) (node (lf 14966972619) (lf 7010501415318493364236) (lf 14966972619) (lf 14966972619)) (lf 1958125)) (node (node (lf 14027202705) (lf 139646433148939) (lf 14027202705) (lf 14027202705)) (node (lf 12282388627) (lf 12885606464) (lf 12282388627) (lf 12282388627)) (node (lf 66526426882073) (lf 936849887495585812) (lf 66526426882073) (lf 66526426882073)) (lf 2007277)) (node (node (lf 8043492070650799079562) (lf 1117009263874179096) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11732696719070564040734) (lf 15435874390) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 53332690001999) (lf 7969903254934091546656) (lf 53332690001999) (lf 53332690001999)) (lf 3227943)) (node (node (lf 123708011454621) (lf 981870486714236956) (lf 123708011454621) (lf 123708011454621)) (node (lf 113263121064130) (lf 972868787232243750) (lf 113263121064130) (lf 113263121064130)) (node (lf 16040911047) (lf 891817192172601406) (lf 16040911047) (lf 16040911047)) (lf 3490135))) (node (node (node (lf 352267) (lf 10469212171) (lf 352267) (lf 352267)) (node (lf 8707709976289488486564) (lf 128654404042796) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 123709085524113) (lf 7010555458514021908492) (lf 123709085524113) (lf 123709085524113)) (lf 811091)) (node (node (lf 1677893651) (lf 15704342539) (lf 1677893651) (lf 1677893651)) (node (lf 105015777091751) (lf 8265096218100487585864) (lf 105015777091751) (lf 105015777091751)) (node (lf 123159866671304) (lf 7010501420816051503126) (lf 123159866671304) (lf 123159866671304)) (lf 140203773386943)) (node (node (lf 121506572230805) (lf 1117015860944044056) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 128657893703776) (lf 1581121) (lf 1581121)) (node (lf 1144037465621479582) (lf 855785095276511268) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3375413)) (node (node (lf 12013838499) (lf 9371954881531346681884) (lf 12013838499) (lf 12013838499)) (node (lf 14564270279) (lf 1103500669920936016) (lf 14564270279) (lf 14564270279)) (node (lf 58830516477995) (lf 999917876880851032) (lf 58830516477995) (lf 58830516477995)) (lf 3539297))) (node (node (node (lf 253969) (lf 1008900880973791243) (lf 253969) (lf 253969)) (node (lf 11879702699) (lf 8486457137089800208438) (lf 11879702699) (lf 11879702699)) (node (lf 48933972369429) (lf 7969930265536739541004) (lf 48933972369429) (lf 48933972369429)) (lf 2007253)) (node (node (lf 47830836387863) (lf 116553870016536) (lf 47830836387863) (lf 47830836387863)) (node (lf 136352328261814) (lf 9150639012831959007304) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350171) (lf 7969930271034297679894) (lf 122610379350171) (lf 122610379350171)) (lf 3211535)) (node (node (lf 2080595991) (lf 1053928081825529884) (lf 2080595991) (lf 2080595991)) (node (lf 869299194305118384) (lf 1103466580496564236) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 123710025212113) (lf 7969930278730879074340) (lf 123710025212113) (lf 123710025212113)) (lf 3375425)) (node (node (lf 94569074278532) (lf 12885426216) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053955576127045770) (lf 7453151215494289850380) (lf 1053955576127045770) (lf 1053955576127045770)) (lf 1071985919098699946) (lf 3391859))))) (node (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 88859811120685952419553286) (lf 14227767336) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7315529803) (lf 5682272791614206427148) (lf 7315529803) (lf 7315529803)) (lf 1941739)) (node (node (lf 1187979) (lf 954863182198259723) (lf 1187979) (lf 1187979)) (node (lf 12819226795) (lf 12214517814) (lf 12819226795) (lf 12819226795)) (node (lf 12544200348022960848916) (lf 8191029990041315360788) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 8121147447)) (node (node (lf 84023517546408279848181766) (lf 954857684640038936) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 12684976283) (lf 1053958868151484500) (lf 12684976283) (lf 12684976283)) (node (lf 122610245001371) (lf 7305631313796454940698) (lf 122610245001371) (lf 122610245001371)) (lf 3211543)) (node (node (lf 6375858207) (lf 94568469331996) (lf 6375858207) (lf 6375858207)) (node (lf 1597507) (lf 738671711003901972) (lf 1597507) (lf 1597507)) (node (lf 123709890961569) (lf 828755801064947750) (lf 123709890961569) (lf 123709890961569)) (lf 3522881))) (node (node (node (lf 1089541) (lf 3359103) (lf 1089541) (lf 1089541)) (node (lf 129204227498147) (lf 7379517379178834346028) (lf 129204227498147) (lf 129204227498147)) (node (lf 5302214727) (lf 6272613637970259607564) (lf 5302214727) (lf 5302214727)) (lf 16040943791)) (node (node (lf 5436088337) (lf 1008922871206674443) (lf 5436088337) (lf 5436088337)) (node (lf 12953460911) (lf 900825484362317888) (lf 12953460911) (lf 12953460911)) (node (lf 103367511432038939215052822) (lf 7010501419716539875348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 206716307161176)) (node (node (lf 85232590831888008332066826) (lf 109956934729752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1564735) (lf 9150639019429028773972) (lf 1564735) (lf 1564735)) (node (lf 761885) (lf 8191093047033168429088) (lf 761885) (lf 761885)) (lf 3391773)) (node (node (lf 53328528744465) (lf 7822320292945868685340) (lf 53328528744465) (lf 53328528744465)) (node (lf 116561655931074) (lf 972862190162477082) (lf 116561655931074) (lf 116561655931074)) (node (lf 1053968771877191842) (lf 7969786166841337839658) (lf 1053968771877191842) (lf 1053968771877191842)) (lf 3293521))) (node (node (node (lf 319495) (lf 136347495104523) (lf 319495) (lf 319495)) (node (lf 11068532857727317475340) (lf 116559775957036) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 8781650092566125297862) (lf 8781388846397831544844) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1941713)) (node (node (lf 10134659219) (lf 1053962166686400523) (lf 10134659219) (lf 10134659219)) (node (lf 169328146415636) (lf 119859653066816) (lf 169328146415636) (lf 169328146415636)) (node (lf 48933972287513) (lf 7453367392674450538516) (lf 48933972287513) (lf 48933972287513)) (lf 1810621)) (node (node (lf 18143888187405) (lf 126450683002904) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200686117047) (lf 1144050653250650198) (lf 140200686117047) (lf 140200686117047)) (node (lf 105785658228184424664121374) (lf 7674593222366639472676) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3457321)) (node (node (lf 8265006124671624773776) (lf 1116978477548617756) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 1646665) (lf 134703463465030) (lf 1646665) (lf 1646665)) (node (lf 135805726941383) (lf 972885284000301124) (lf 135805726941383) (lf 135805726941383)) (lf 3490139))) (node (node (node (lf 1663115) (lf 105557411561483) (lf 1663115) (lf 1663115)) (node (lf 1433647) (lf 7379562420672666271798) (lf 1433647) (lf 1433647)) (node (lf 5839167571) (lf 909828289194442764) (lf 5839167571) (lf 5839167571)) (lf 2007267)) (node (node (lf 5704458261) (lf 85764591550488) (lf 5704458261) (lf 5704458261)) (node (lf 105015642742935) (lf 1053952271081717832) (lf 105015642742935) (lf 105015642742935)) (node (lf 1794139) (lf 7674638250666331865110) (lf 1794139) (lf 1794139)) (lf 1148553160883421374)) (node (node (lf 6936696433977169445004) (lf 17046683672) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 175926222913568) (lf 9372063005305799114848) (lf 175926222913568) (lf 175926222913568)) (node (lf 53332690051153) (lf 999900283352629284) (lf 53332690051153) (lf 53332690051153)) (lf 3522869)) (node (node (lf 12013887651) (lf 9150638988642703196188) (lf 12013887651) (lf 12013887651)) (node (lf 1646789) (lf 5534689831825006821388) (lf 1646789) (lf 1646789)) (node (lf 109412288176132714901618730) (lf 8191246189211708604484) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3473785) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 126456052375714) (lf 704552) (lf 126456052375714) (lf 126456052375714)) (node (lf 6241787973) (lf 7969669056758351577100) (lf 6241787973) (lf 6241787973)) (lf 69826438324327)) (node (node (lf 1302667) (lf 12214255627) (lf 1302667) (lf 1302667)) (node (lf 16040583343) (lf 8265123229802647207990) (lf 16040583343) (lf 16040583343)) (node (lf 9003002018649834406036) (lf 7305604288900155785236) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 7986798679)) (node (node (lf 12215050386) (lf 100061329932312) (lf 12215050386) (lf 12215050386)) (node (lf 12013887643) (lf 8486484175180238897236) (lf 12013887643) (lf 12013887643)) (node (lf 999920078253801626) (lf 6272631660065350516762) (lf 999920078253801626) (lf 999920078253801626)) (lf 3326231)) (node (node (lf 14966595743) (lf 819740899860201500) (lf 14966595743) (lf 14966595743)) (node (lf 13356277955) (lf 1103489670777962516) (lf 13356277955) (lf 13356277955)) (node (lf 1013431976714764448) (lf 891813892429758502) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3260743))) (node (node (node (lf 4630814725) (lf 3506559) (lf 4630814725) (lf 4630814725)) (node (lf 8633859947400709554314) (lf 100067101294636) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731143) (lf 7305631306099873546252) (lf 7449731143) (lf 7449731143)) (lf 140203773485287)) (node (node (lf 11879456909) (lf 1144030862041055243) (lf 11879456909) (lf 11879456909)) (node (lf 12953460881) (lf 954868679890862144) (lf 12953460881) (lf 12953460881)) (node (lf 66526426882133) (lf 828753600833699860) (lf 66526426882133) (lf 66526426882133)) (lf 1040507)) (node (node (lf 120407194837147) (lf 1053952271081603096) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823350956079) (lf 1035947767908483158) (lf 69823350956079) (lf 69823350956079)) (node (lf 15101305045) (lf 828759099197227040) (lf 15101305045) (lf 15101305045)) (lf 3178785)) (node (node (lf 87046201075363972919820304) (lf 8043735265026314502172) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 116561655931012) (lf 1103500666699710496) (lf 116561655931012) (lf 116561655931012)) (node (lf 13208400242012121219142) (lf 1071957877793341482) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3424597))) (node (node (node (lf 13422952580) (lf 819740897712504843) (lf 13422952580) (lf 13422952580)) (node (lf 103915460059301) (lf 1035922479141011500) (lf 103915460059301) (lf 103915460059301)) (node (lf 6510223433) (lf 7010528436916257636364) (lf 6510223433) (lf 6510223433)) (lf 130857723101360)) (node (node (lf 10403111059) (lf 15033171979) (lf 10403111059) (lf 10403111059)) (node (lf 34638307581975) (lf 126456722931776) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769369) (lf 7674755343157132083220) (lf 66526963769369) (lf 66526963769369)) (lf 14093884496544902529118)) (node (node (lf 10478164982626875817996) (lf 1008926169741606936) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12819292319) (lf 128657491050586) (lf 12819292319) (lf 12819292319)) (node (lf 123710025195679) (lf 7674611236765148987428) (lf 123710025195679) (lf 123710025195679)) (lf 3457325)) (node (node (lf 2617548835) (lf 8634058096983858167836) (lf 2617548835) (lf 2617548835)) (node (lf 48933703852101) (lf 134705074077790) (lf 48933703852101) (lf 48933703852101)) (node (lf 16711999689) (lf 972886383511928902) (lf 16711999689) (lf 16711999689)) (lf 3318163))) (node (node (node (lf 95118293082253) (lf 123151745089547) (lf 95118293082253) (lf 95118293082253)) (node (lf 7449485359) (lf 8633941017687197483062) (lf 7449485359) (lf 7449485359)) (node (lf 14698586323) (lf 7453340366678639755276) (lf 14698586323) (lf 14698586323)) (lf 2023635)) (node (node (lf 117108525670533) (lf 981870486713761816) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925142) (lf 123158724870216) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 50033349713947) (lf 909828289865531414) (lf 50033349713947) (lf 50033349713947)) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 1144050653250650136) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115691389105) (lf 136355146301546) (lf 106115691389105) (lf 106115691389105)) (node (lf 53332689952801) (lf 7305793448880598712356) (lf 53332689952801) (lf 53332689952801)) (lf 3522871)) (node (node (lf 3020202019) (lf 11543085096) (lf 3020202019) (lf 3020202019)) (node (lf 1663051) (lf 6124985642184786214924) (lf 1663051) (lf 1663051)) (node (lf 131407411962027) (lf 7969903275824812474438) (lf 131407411962027) (lf 131407411962027)) (lf 3162479)))) (node (node (node (node (lf 1597573) (lf 3219847) (lf 1597573) (lf 1597573)) (node (lf 1333091880732508196) (lf 1035947767908483112) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 12249124504285802479684) (lf 828747003226963980) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 69826438291535)) (node (node (lf 1695903) (lf 1008911876090232843) (lf 1695903) (lf 1695903)) (node (lf 35737416605713) (lf 8486511180285328752694) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232775721031) (lf 6051252713483388846100) (lf 52232775721031) (lf 52232775721031)) (lf 16712130791)) (node (node (lf 48929945346069) (lf 900825483422728216) (lf 48929945346069) (lf 48929945346069)) (node (lf 103366039781530) (lf 123159530176596) (lf 103366039781530) (lf 103366039781530)) (node (lf 6241869909) (lf 7453250302382673575962) (lf 6241869909) (lf 6241869909)) (lf 3490073)) (node (node (lf 12819095703) (lf 8633895967397272535068) (lf 12819095703) (lf 12819095703)) (node (lf 14161600707) (lf 1103503964429336596) (lf 14161600707) (lf 14161600707)) (node (lf 1859683) (lf 999900283486847014) (lf 1859683) (lf 1859683)) (lf 3195211))) (node (node (node (lf 1613957) (lf 100059182202891) (lf 1613957) (lf 1613957)) (node (lf 24741897609229) (lf 7822284272944942678060) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966989007) (lf 6125057699778824273932) (lf 14966989007) (lf 14966989007)) (lf 140203773452495)) (node (node (lf 1712273) (lf 1138774) (lf 1712273) (lf 1712273)) (node (lf 417811) (lf 8486457142587358347328) (lf 417811) (lf 417811)) (node (lf 53332287348761) (lf 7969786154746709934100) (lf 53332287348761) (lf 53332287348761)) (lf 1007709)) (node (node (lf 10671579283) (lf 1008922871206674456) (lf 10671579283) (lf 10671579283)) (node (lf 11732417495893667069982) (lf 1053965465221333078) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1826911) (lf 936849888300892192) (lf 1826911) (lf 1826911)) (lf 3326241)) (node (node (lf 123708011454623) (lf 8634031075386093895708) (lf 123708011454623) (lf 123708011454623)) (node (lf 98531217785703672605851654) (lf 1103500666968145956) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15504007367) (lf 1071957878195994672) (lf 15504007367) (lf 15504007367)) (lf 3359063))) (node (node (node (lf 1138699) (lf 981870486713761803) (lf 1138699) (lf 1138699)) (node (lf 97318390243469) (lf 123156845821996) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027448521) (lf 8191120057635816423436) (lf 14027448521) (lf 14027448521)) (lf 974899)) (node (node (lf 14161240211) (lf 1144037459110920203) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 9150639008433912496192) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 136903762026697) (lf 828747003898052630) (lf 136903762026697) (lf 136903762026697)) (lf 140204310388959)) (node (node (lf 88521223397517) (lf 15033171992) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551833775) (lf 9371999951612480929882) (lf 140200551833775) (lf 140200551833775)) (node (lf 140202699612319) (lf 7010555471708161441828) (lf 140202699612319) (lf 140202699612319)) (lf 3244337)) (node (node (lf 6644097059) (lf 8486511165991677591580) (lf 6644097059) (lf 6644097059)) (node (lf 13490512069) (lf 972885279906660420) (lf 13490512069) (lf 13490512069)) (node (lf 59930565173323) (lf 999910180299456586) (lf 59930565173323) (lf 59930565173323)) (lf 3440993))) (node (node (node (lf 774698310208405636) (lf 864785690750451723) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 4228243495) (lf 8043735279319965663286) (lf 4228243495) (lf 4228243495)) (node (lf 14698569875) (lf 7674755338759085572108) (lf 14698569875) (lf 14698569875)) (lf 1728691)) (node (node (lf 954848892909928580) (lf 1053928081825431576) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 136902151184567) (lf 128656283091016) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584816600607743361050) (lf 1071957876451164182) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3383707)) (node (node (lf 2214846487) (lf 981870486713860124) (lf 2214846487) (lf 2214846487)) (node (lf 106115557171361) (lf 134704670924888) (lf 106115557171361) (lf 106115557171361)) (node (lf 12986944728738600452128) (lf 7674737337554715590692) (lf 12986944728738600452128) (lf 12986944728738600452128)) (lf 3309887)) (node (node (lf 11544076450) (lf 12214255656) (lf 11544076450) (lf 11544076450)) (node (lf 129207314800843) (lf 7010429357724455305228) (lf 129207314800843) (lf 129207314800843)) (lf 1071986469458690218) (lf 3342703)))) (node (node (node (node (lf 1335443) (lf 3441021) (lf 1335443) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 15435874344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465227) (lf 7674539165976971395084) (lf 5436465227) (lf 5436465227)) (lf 110621361574202983892762670)) (node (node (lf 2214731789) (lf 981894675969933323) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132681342992) (lf 136351656640566) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 65426780905495) (lf 7674566191972782178324) (lf 65426780905495) (lf 65426780905495)) (lf 16577781943)) (node (node (lf 1261056275853262868) (lf 12885426200) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1548445) (lf 126458065109076) (lf 1548445) (lf 1548445)) (node (lf 794717) (lf 7453340374375221149722) (lf 794717) (lf 794717)) (lf 3277083)) (node (node (lf 35736342732825) (lf 105563585773596) (lf 35736342732825) (lf 35736342732825)) (node (lf 1613893) (lf 101165137092630) (lf 1613893) (lf 1613893)) (node (lf 15772475619) (lf 7969876236634862157862) (lf 15772475619) (lf 15772475619)) (lf 3457357))) (node (node (node (lf 11074183301) (lf 119852807421963) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 7822320301741961707564) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040714443) (lf 7305649320498383061004) (lf 16040714443) (lf 16040714443)) (lf 16040960177)) (node (node (lf 1204243) (lf 1008926169741606923) (lf 1204243) (lf 1204243)) (node (lf 1466531) (lf 1053947873035206720) (lf 1466531) (lf 1466531)) (node (lf 53332287332425) (lf 972878684514615316) (lf 53332287332425) (lf 53332287332425)) (lf 2007261)) (node (node (lf 1286173) (lf 1144030862041055256) (lf 1286173) (lf 1286173)) (node (lf 12953575607) (lf 15704342614) (lf 12953575607) (lf 12953575607)) (node (lf 69825498701911) (lf 8191264183819008819232) (lf 69825498701911) (lf 69825498701911)) (lf 3260711)) (node (node (lf 123708011454609) (lf 1008892084881113116) (lf 123708011454609) (lf 123708011454609)) (node (lf 1035941177416278210) (lf 134702523826218) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 16040911015) (lf 972881985465417790) (lf 16040911015) (lf 16040911015)) (lf 3359067))) (node (node (node (lf 614411) (lf 1053928081825431563) (lf 614411) (lf 614411)) (node (lf 8707655931444491223180) (lf 136350985551916) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14027399313) (lf 7453277316283856453644) (lf 14027399313) (lf 14027399313)) (lf 811059)) (node (node (lf 1946329107) (lf 16643981319) (lf 1946329107) (lf 1946329107)) (node (lf 105015777091735) (lf 116561655005256) (lf 105015777091735) (lf 105015777091735)) (node (lf 136354476007636) (lf 7969732112650693017622) (lf 136354476007636) (lf 136354476007636)) (lf 140204243271902)) (node (node (lf 121506572230797) (lf 1144037459110920216) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356162593) (lf 136354475212896) (lf 35738356162593) (lf 35738356162593)) (node (lf 9371954918371161129118) (lf 882806693040783396) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3391797)) (node (node (lf 15235063971) (lf 126454307012636) (lf 15235063971) (lf 15235063971)) (node (lf 1646791) (lf 1103503968455868496) (lf 1646791) (lf 1646791)) (node (lf 109412288176133265261609034) (lf 1071975470918910040) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3424615))) (node (node (node (lf 647185) (lf 11543085067) (lf 647185) (lf 647185)) (node (lf 11879702695) (lf 8634031089679745056822) (lf 11879702695) (lf 11879702695)) (node (lf 51133264076821) (lf 8191327223218675843084) (lf 51133264076821) (lf 51133264076821)) (lf 2023543)) (node (node (lf 47832447000599) (lf 5771690008) (lf 47832447000599) (lf 47832447000599)) (node (lf 16644513974) (lf 981901273039814740) (lf 16644513974) (lf 16644513974)) (node (lf 121510733439179) (lf 8191327228716233981974) (lf 121510733439179) (lf 121510733439179)) (lf 3244303)) (node (node (lf 4228112411) (lf 1116978477548240924) (lf 4228112411) (lf 4228112411)) (node (lf 869299194305118368) (lf 738667312957390860) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 123710025212065) (lf 8191291207615796346916) (lf 123710025212065) (lf 123710025212065)) (lf 3408193)) (node (node (lf 11544076420) (lf 13422362664) (lf 11544076420) (lf 11544076420)) (node (lf 1053962173398212746) (lf 7674512144379207122956) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 1941613) (lf 3424627))))) (node (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 88859811120685952352403462) (lf 1144030862041055272) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5436432397) (lf 6272568601973985820684) (lf 5436432397) (lf 5436432397)) (lf 15906726061)) (node (node (lf 1302673) (lf 100061329932299) (lf 1302673) (lf 1302673)) (node (lf 16040452267) (lf 1035927976699150390) (lf 16040452267) (lf 16040452267)) (node (lf 12544200349672429617172) (lf 6051225691885624573972) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 8523800679)) (node (node (lf 84023517546408279781031942) (lf 11543085080) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819259563) (lf 1117009263874195540) (lf 12819259563) (lf 12819259563)) (node (lf 120410684874907) (lf 7453205266386399789082) (lf 120410684874907) (lf 120410684874907)) (lf 3227927)) (node (node (lf 10805829787) (lf 8633850931400998748188) (lf 10805829787) (lf 10805829787)) (node (lf 4765294659) (lf 1103478675661520916) (lf 4765294659) (lf 4765294659)) (node (lf 123709890896033) (lf 828759099599880230) (lf 123709890896033) (lf 123709890896033)) (lf 3547567))) (node (node (node (lf 1409392645) (lf 3383707) (lf 1409392645) (lf 1409392645)) (node (lf 15772000427) (lf 819749695953223724) (lf 15772000427) (lf 15772000427)) (node (lf 6375989323) (lf 6493974566855176880140) (lf 6375989323) (lf 6375989323)) (lf 17114718439)) (node (node (lf 5436219409) (lf 14227767307) (lf 5436219409) (lf 5436219409)) (node (lf 106114751766673) (lf 8043681241621995257920) (lf 106114751766673) (lf 106114751766673)) (node (lf 1777753) (lf 7305649324896429572116) (lf 1777753) (lf 1777753)) (lf 25233924184)) (node (node (lf 10404368998033136959498) (lf 1008916274136809496) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 35738356211759) (lf 9371999948313946046548) (lf 35738356211759) (lf 35738356211759)) (node (lf 15101305051) (lf 8781388857392947822624) (lf 15101305051) (lf 15101305051)) (lf 3440925)) (node (node (lf 53330676293657) (lf 8265042150715703230492) (lf 53330676293657) (lf 53330676293657)) (node (lf 954873085387358340) (lf 134702523744288) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 1892455) (lf 909828291207708714) (lf 1892455) (lf 1892455)) (lf 3342673))) (node (node (node (lf 581639) (lf 139646432641035) (lf 581639) (lf 581639)) (node (lf 11068532859376786243596) (lf 9150539918246993887276) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 1712209) (lf 828753600296828940) (lf 1712209) (lf 1712209)) (lf 1941681)) (node (node (lf 10403094675) (lf 1117012562409111563) (lf 10403094675) (lf 10403094675)) (node (lf 20669825044) (lf 8634058116775067467840) (lf 20669825044) (lf 20669825044)) (node (lf 66526426865689) (lf 7674728321559367811092) (lf 66526426865689) (lf 66526426865689)) (lf 134156258083004)) (node (node (lf 10477894764999764770828) (lf 128649974693912) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 140200686117039) (lf 123159932829786) (lf 140200686117039) (lf 140200686117039)) (node (lf 105785658223678075989245982) (lf 8191102056431446442020) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3195179)) (node (node (lf 1008911880453079184) (lf 1144000075715493916) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453701) (lf 108864000188486) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870067985174806694) (lf 999906881764573252) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3539291))) (node (node (node (lf 1155085) (lf 109955994943499) (lf 1155085) (lf 1155085)) (node (lf 3288719403) (lf 7822284278442500816950) (lf 3288719403) (lf 3288719403)) (node (lf 6107603027) (lf 936849886958714892) (lf 6107603027) (lf 6107603027)) (lf 2007251)) (node (node (lf 5704491029) (lf 774704900767711256) (lf 5704491029) (lf 5704491029)) (node (lf 135802505322647) (lf 1117002666804428872) (lf 135802505322647) (lf 135802505322647)) (node (lf 52233044189267) (lf 7969786155846221561878) (lf 52233044189267) (lf 52233044189267)) (lf 3195139)) (node (node (lf 8117288054694580748428) (lf 1144040757645852696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691421881) (lf 128658296356966) (lf 106115691421881) (lf 106115691421881)) (node (lf 53332690051105) (lf 1071957877390688292) (lf 53332690051105) (lf 53332690051105)) (lf 3359031)) (node (node (lf 15235113123) (lf 9371999917527620468764) (lf 15235113123) (lf 15235113123)) (node (lf 14564335817) (lf 5682263784414951669772) (lf 14564335817) (lf 14564335817)) (node (lf 130307900334283) (lf 8781541999571487998020) (lf 130307900334283) (lf 130307900334283)) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3506553) (lf 1138821) (lf 1138821)) (node (lf 126456052433063) (lf 126450683002920) (lf 126456052433063) (lf 126456052433063)) (node (lf 5436383245) (lf 6051225687487578062860) (lf 5436383245) (lf 5436383245)) (lf 61030076833871)) (node (node (lf 1433739) (lf 954868679756480523) (lf 1433739) (lf 1433739)) (node (lf 1450033) (lf 119858981978166) (lf 1450033) (lf 1450033)) (node (lf 9002984002601856041108) (lf 7453178241490100633620) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 7986798647)) (node (node (lf 12215107735) (lf 981884780365135896) (lf 12215107735) (lf 12215107735)) (node (lf 104466222563498) (lf 8634058127770183745620) (lf 104466222563498) (lf 104466222563498)) (node (lf 990912328639266970) (lf 7969732114849716273178) (lf 990912328639266970) (lf 990912328639266970)) (lf 3375385)) (node (node (lf 10671579287) (lf 8043600157037493141532) (lf 10671579287) (lf 10671579287)) (node (lf 13624713411) (lf 1103490770289606676) (lf 13624713411) (lf 13624713411)) (node (lf 1013431976714698912) (lf 909828290939273254) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3293511))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 1417261) (lf 8633895976193365557292) (lf 1417261) (lf 1417261)) (node (lf 7449862223) (lf 7453205258689818394636) (lf 7449862223) (lf 7449862223)) (lf 131407411994831)) (node (node (lf 14026940557) (lf 119852807929867) (lf 14026940557) (lf 14026940557)) (node (lf 864788446912544912) (lf 8043735284817523802176) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 48934106603545) (lf 7231871355800711905300) (lf 48934106603545) (lf 48934106603545)) (lf 1007723)) (node (node (lf 10537361555) (lf 1117002666804314136) (lf 10537361555) (lf 10537361555)) (node (lf 69823350956063) (lf 1117012562409111638) (lf 69823350956063) (lf 69823350956063)) (node (lf 15101304989) (lf 7231916398394055458848) (lf 15101304989) (lf 15101304989)) (lf 3211553)) (node (node (lf 87046201075363972919787536) (lf 8265096193911231774748) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 56630687899719) (lf 1103503965234642976) (lf 56630687899719) (lf 56630687899719)) (node (lf 13208400242012121219110) (lf 936849889374634032) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3473749))) (node (node (node (lf 1638532) (lf 864776894657298443) (lf 1638532) (lf 1638532)) (node (lf 95119232770189) (lf 1116987273641639980) (lf 95119232770189) (lf 95119232770189)) (node (lf 6510223377) (lf 7453250294686092181516) (lf 6510223377) (lf 6510223377)) (lf 1007735)) (node (node (lf 12013723795) (lf 15033524320) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161703) (lf 128655746220096) (lf 65425170161703) (lf 65425170161703)) (node (lf 66526426767385) (lf 7969930269934786052116) (lf 66526426767385) (lf 66526426767385)) (lf 14093884496544902529086)) (node (node (lf 10478164980977407000588) (lf 14630469656) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325175) (lf 136354072559706) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862863) (lf 7969759141945038684196) (lf 140202833862863) (lf 140202833862863)) (lf 3522861)) (node (node (lf 2885984291) (lf 9150566931048665137180) (lf 2885984291) (lf 2885984291)) (node (lf 12101460473106039095364) (lf 122058139721822) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 2040009) (lf 999907981276201030) (lf 2040009) (lf 2040009)) (lf 3342687))) (node (node (node (lf 95118293049477) (lf 327687) (lf 95118293049477) (lf 95118293049477)) (node (lf 3154468903) (lf 109963377180726) (lf 3154468903) (lf 3154468903)) (node (lf 14295916739) (lf 7305793435686459179020) (lf 14295916739) (lf 14295916739)) (lf 2023603)) (node (node (lf 85771907383428) (lf 1008892084880637976) (lf 85771907383428) (lf 85771907383428)) (node (lf 9076626847213796245654) (lf 8634085142770878251080) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608357357961290) (lf 936849887629803542) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3449251)) (node (node (lf 8117414157133615890572) (lf 819740897712603164) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115691389089) (lf 139653681234026) (lf 106115691389089) (lf 106115691389089)) (node (lf 53332287299617) (lf 7674728330355460833316) (lf 53332287299617) (lf 53332287299617)) (lf 3162431)) (node (node (lf 3020234789) (lf 1116987273641295912) (lf 3020234789) (lf 3020234789)) (node (lf 7181393995) (lf 6272559594774731063308) (lf 7181393995) (lf 7181393995)) (node (lf 131407411765419) (lf 8781650087062056714310) (lf 131407411765419) (lf 131407411765419)) (lf 3260783)))) (node (node (node (node (lf 1204363) (lf 3375485) (lf 1204363) (lf 1204363)) (node (lf 162730942472228) (lf 15033172008) (lf 162730942472228) (lf 162730942472228)) (node (lf 12249124504285802479628) (lf 7231817308207136849932) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 13503516619794991923246)) (node (node (lf 1695919) (lf 12885426187) (lf 1695919) (lf 1695919)) (node (lf 91880723694654925561987088) (lf 8634085132875273601078) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 52232775720983) (lf 828750302298767380) (lf 52232775720983) (lf 52232775720983)) (lf 16712130743)) (node (node (lf 48930482233367) (lf 954868679756480536) (lf 48930482233367) (lf 48930482233367)) (node (lf 104465551409306) (lf 8634085149367948017748) (lf 104465551409306) (lf 104465551409306)) (node (lf 761947) (lf 7674611231267590848538) (lf 761947) (lf 761947)) (lf 3522841)) (node (node (lf 14966579351) (lf 864776896133988380) (lf 14966579351) (lf 14966579351)) (node (lf 15235342531) (lf 1103512760522489876) (lf 15235342531) (lf 15235342531)) (node (lf 7181492323) (lf 1071957877524906022) (lf 7181492323) (lf 7181492323)) (lf 3260747))) (node (node (node (lf 10000375941) (lf 105557411430411) (lf 10000375941) (lf 10000375941)) (node (lf 26941055082509) (lf 864785692227010604) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040730831) (lf 6272631652368769122316) (lf 16040730831) (lf 16040730831)) (lf 140203773452463)) (node (node (lf 11879587985) (lf 128649974693899) (lf 11879587985) (lf 11879587985)) (node (lf 1499315) (lf 8634031095177303195712) (lf 1499315) (lf 1499315)) (node (lf 66526426882121) (lf 882806691967041556) (lf 66526426882121) (lf 66526426882121)) (lf 893021)) (node (node (lf 14698143899) (lf 14227767320) (lf 14698143899) (lf 14698143899)) (node (lf 11732696719620923834398) (lf 1117015860944044118) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 53332690034775) (lf 972878685319921696) (lf 53332690034775) (lf 53332690034775)) (lf 3162407)) (node (node (lf 106113677893777) (lf 9150539909450900865052) (lf 106113677893777) (lf 106113677893777)) (node (lf 98531217821735768226848774) (lf 1103503965503078436) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 15504007335) (lf 7969930285327948841008) (lf 15504007335) (lf 15504007335)) (lf 3408215))) (node (node (node (lf 106507) (lf 1008892084880637959) (lf 106507) (lf 106507)) (node (lf 130304007577741) (lf 8634085127377715462188) (lf 130304007577741) (lf 130304007577741)) (node (lf 15101206735) (lf 8781415867995595816972) (lf 15101206735) (lf 15101206735)) (lf 1007699)) (node (node (lf 7748434236364146507923) (lf 15435874315) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107957927) (lf 9371999937318829768768) (lf 101717107957927) (lf 101717107957927)) (node (lf 136904298930377) (lf 6125039690877872898070) (lf 136904298930377) (lf 136904298930377)) (lf 140204310388927)) (node (node (lf 121506840682651) (lf 1035951066443415576) (lf 121506840682651) (lf 121506840682651)) (node (lf 140200551833759) (lf 9372063002007264231514) (lf 140200551833759) (lf 140200551833759)) (node (lf 1144037465621479630) (lf 7453277329477995986980) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3260721)) (node (node (lf 11208532131) (lf 8634085118581622439964) (lf 11208532131) (lf 11208532131)) (node (lf 14027399367) (lf 972886379418288198) (lf 14027399367) (lf 14027399367)) (node (lf 61030076801099) (lf 972891881070067792) (lf 61030076801099) (lf 61030076801099)) (lf 3490145))) (node (node (node (lf 774704907278172292) (lf 954857684640038923) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 7449468967) (lf 8265096208204882935862) (lf 7449468967) (lf 7449468967)) (node (lf 981901281160872082) (lf 8191264172823892541452) (lf 981901281160872082) (lf 981901281160872082)) (lf 1108019663920054450)) (node (node (lf 116558702747780) (lf 1116978477548142616) (lf 116558702747780) (lf 116558702747780)) (node (lf 12886417590) (lf 136352864600136) (lf 12886417590) (lf 12886417590)) (node (lf 104576584825607806998102042) (lf 7969876227838769135638) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195149)) (node (node (lf 4228128799) (lf 1008892084880736284) (lf 4228128799) (lf 4228128799)) (node (lf 106115557105825) (lf 1103463281961631756) (lf 106115557105825) (lf 106115557105825)) (node (lf 12986944727638820388896) (lf 7969885242734605287460) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3326271)) (node (node (lf 94569074278532) (lf 1053942375476805672) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 7231790286609372577804) (lf 129207314768067) (lf 129207314768067)) (lf 1071986469458493610) (lf 3482023)))) (node (node (node (node (lf 1597587) (lf 3473789) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 15704342568) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436465223) (lf 7969687071156861091852) (lf 5436465223) (lf 5436465223)) (lf 16040943847)) (node (node (lf 3288473613) (lf 13422911560) (lf 3288473613) (lf 3288473613)) (node (lf 11215908654132681310224) (lf 139650191573046) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 103367511432038939215151174) (lf 7969714097152671875092) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 2039929)) (node (node (lf 1261056276323049492) (lf 1053947873035026456) (lf 1261056276323049492) (lf 1261056276323049492)) (node (lf 12953559213) (lf 128657088397396) (lf 12953559213) (lf 12953559213)) (node (lf 6510321693) (lf 828752502127362080) (lf 6510321693) (lf 6510321693)) (lf 3293467)) (node (node (lf 53328528777241) (lf 8486367050803601473564) (lf 53328528777241) (lf 53328528777241)) (node (lf 5704851525) (lf 972859991139221526) (lf 5704851525) (lf 5704851525)) (node (lf 15504007363) (lf 7969885243834116915238) (lf 15504007363) (lf 15504007363)) (lf 3490125))) (node (node (node (lf 13221666949) (lf 123151744958475) (lf 13221666949) (lf 13221666949)) (node (lf 11068262641749675245580) (lf 900814489246040108) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 14966972615) (lf 7453223273088327909388) (lf 14966972615) (lf 14966972615)) (lf 1958097)) (node (node (lf 1543675923) (lf 14630469639) (lf 1543675923) (lf 1543675923)) (node (lf 1466515) (lf 1116998268757917760) (lf 1466515) (lf 1466515)) (node (lf 66526963769429) (lf 1071957876316946452) (lf 66526963769429) (lf 66526963769429)) (lf 2007229)) (node (node (lf 18143888236565) (lf 119852807929880) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953575599) (lf 16643981398) (lf 12953575599) (lf 12953575599)) (node (lf 69825364451415) (lf 7969930276531855818784) (lf 69825364451415) (lf 69825364451415)) (lf 3309863)) (node (node (lf 864779649745649808) (lf 10469687324) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 126457260597442) (lf 134702523875376) (lf 126457260597442) (lf 126457260597442)) (node (lf 16577781959) (lf 891820490707484740) (lf 16577781959) (lf 16577781959)) (lf 3391835))) (node (node (node (lf 1155211) (lf 1116978477548142603) (lf 1155211) (lf 1155211)) (node (lf 8707709976289488486540) (lf 139649520484396) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 15101206673) (lf 7969786150348663422988) (lf 15101206673) (lf 15101206673)) (lf 679987)) (node (node (lf 5704425491) (lf 16643981323) (lf 5704425491) (lf 5704425491)) (node (lf 101717107859607) (lf 8634031099575349706824) (lf 101717107859607) (lf 101717107859607)) (node (lf 136354006204616) (lf 8191093041535610290198) (lf 136354006204616) (lf 136354006204616)) (lf 140204243271870)) (node (node (lf 88521223348365) (lf 15435874328) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926223028272) (lf 139653010145376) (lf 175926223028272) (lf 175926223028272)) (node (lf 1144037465621381278) (lf 891813892295540772) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3424565)) (node (node (lf 11476983971) (lf 128653330300956) (lf 11476983971) (lf 11476983971)) (node (lf 14027399365) (lf 1103503968992739416) (lf 14027399365) (lf 14027399365)) (node (lf 109412288176133265261609002) (lf 1071978769453793374) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3457383))) (node (node (node (lf 253963) (lf 11543863340) (lf 253963) (lf 253963)) (node (lf 12819243183) (lf 9371900852629469298742) (lf 12819243183) (lf 12819243183)) (node (lf 48933972254741) (lf 8781650055176219508748) (lf 48933972254741) (lf 48933972254741)) (lf 8523817079)) (node (node (lf 47832447049751) (lf 327704) (lf 47832447049751) (lf 47832447049751)) (node (lf 136352328261814) (lf 1008922871206690900) (lf 136352328261814) (lf 136352328261814)) (node (lf 121510733373595) (lf 6051252716781923729434) (lf 121510733373595) (lf 121510733373595)) (lf 3260687)) (node (node (lf 6375596059) (lf 1144000075715117084) (lf 6375596059) (lf 6375596059)) (node (lf 869299194305052832) (lf 134702523580428) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 123710025179345) (lf 8781587017975575740452) (lf 123710025179345) (lf 123710025179345)) (lf 3440961)) (node (node (lf 56628540153895) (lf 116554004594728) (lf 56628540153895) (lf 56628540153895)) (node (lf 1053962173196812426) (lf 7969660049559096819724) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 893035) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p32503 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b141bd4a498a7a29223ccc7790f313e261458f729f0f021c04585608e8f1d1c10f44ed80660132274c4ed09d2385a7c2c4350c991bfe2e5804c81071bfc041473d805e1cf27c1c0331c653e060198e569eff0f740264f7d88d238727bdc0bb1ef310d404c4f77802601227bac109002238ca029c03500a506a61ae81a89ee716f41054f7180b63c027b7c7190f110ff603283fc9eaf0e2c7ab4205840a020a768c26f1da13db605d8f689ed71e243cac8150f293da6031827b01313d9e15580989ecb02dc0e04ee581063b94081440180ca10027b1c27d01313d8621a85609ebf0b347804f5d8bae385a1fec43107f93d6e032843d07f91c0e38180829eb31b2c19d4f578bb20fc27aac087011a01ca714c56d1c511be637c808283fb07f41014f538d520bea3fdc81b0ff619827a8c2a906fd3d3e1ae829e8eb315b422842058eb208127a6c6cb06711dce3f887729e971c1c38d4edf801a020c76f86e68e931f343a44f49832e042a7a3c0c51e853d160ec825e9e87062408547918ef21e427a0c039049e07640f946fb8df6020a714c08308a238a437c4f3f9e5a0d9279ec19502113cee28984690a6e13c279cc53716bd086e02d821a9e6f0a4c1b247318e0e1cc279ac4a70b193cce0188e329e631aa41804f2f871a0eea796c8090efd3cae4038f169e5309f41044f278d463c9635c880710362062791c7610e8b1fdc3a24f21810e3baa78fc0c502193c7630585c69e37119c26385151d7d3c6672f85729e2f19fc3514f1590521efe40d87be9e271a143514eb39d6615ca404c80b10111c0638080829e2311642c947ab90361eaa787c1bb06fd1b46344853d0da1209641388251d713c3621b80989e1702a477a4ed5832a3b523a3c0831dbe1d1a784c0331ca93c1e05a8f0587d20142781c1d10b56081a39dc8030e753c0602180831dca041a77fc06507f93bf61608eb59d6a1a8a03ac05f00e91bde40a86f69d9b3b3414d4e178cc21ae470b87f88deb1bd43684efb8dea3ae277cc8150e8d1d663ac873a9def06ec1c14ef1808a3bc277ac05f005e01c2779c02f006205b237ec6fd01051e2e401878a8e7f1cfc3e6878e9de307441014eef8716126c1dc4eed806638c214bc06b052e1bdc40a87529dd700c40244ee988620262773cee50105040608080828e0f200c3834ee58e0e1d6640186fc82031bfc7228100853b020c380829d0ddb1bb43ac471d8fe21c72771c05f00e51c6640a87189dc310ec2b04edf902a1bea76ec72d03553b6e04382ae8e7b02a402447098e121fc439e4e3b80ca38ea76cc6ed0e7d3b5e41487e390361f8a76ac2dd021107f639f80830dda1c020fac1f5002607f2769c3e3009d3b460e882009d9f0a5c766c0830ea2204c37c4ecb8cfe1b3c704ce090d413b261c683be9d8f005401081f287bf00d41ef4ec58d9e1bd641286f5102f205c35c4e0b8cfe382a761c4a70d491db631386de8de71bcc3b64ec183c2078c33b4ebf89061bc63d886a50de2203a746c51d1d193af628f819f0ae53aee34086a09d7319fc7494eb785863ad6403875d90361d72759c7d50ddf1bbc40486a09d632024377877f06bd3abe147835e9d5b172452c4eab8d1a0ebc24f4ea9812e157a74bc6b90aea3a5c40c4ea78d2e19e417a86aa9d4b38fc0114ea3807207da750c68b0da13a7e0d383608ecf209c3b34e9d8c0a1b1a74dc5711d331eac74bc81b0fa53a560d183609d271ab4368475f8ebe0d84377877e9d232094413875a9d1f0b0c720c6b91c821d7a746c44d0ae13a2e07e82d28ffb1ff43304e898e4e1eb640587ac8f7b1ef441387229d0f1a4c36f47158de21c52742c36d06de193436086a90b253a0e3d48e81904e1ef273fc1bb0b2539f6377876b05a539ee3d487b5904e1ed273cc31106260af41164e778e4e39d6405875e9ce70dfc738c2ad054a0262737c63b0d8d39b600e801f0b4939ae0f38287045939a634884b51ccf03f42504e6586421b1a731c2830459398635085711cbf202440587d49cbb1a2c19582d09cb712ac232848083b7076c0ec83149cb30d0c1884e578166012272ac3eb009d394e06480ee9c4f0e4c7134e5180ca10e41c984009c9f03bc00e81f88e6f1cdc40987509c9b0c6c18a476f810e022c2ac433784d60a7419b875110261dba725c31f0d8d392604580950381012e058804a9c8f1e34722c7f10e1116d61de85b50b7e19da721c09100453906405881c9c7f076c0ee86769c7b10e41dd4e3b8876100271cc6930aad38de2218098999710d471a4c8599a2321424c8cca9c6b06342ac4e33816201220e4c0b107c6012a0e1c1c9010e070a718c3e9009938be33c86930d5538b6059804c9c570f940264e2990261e82713c06508720fe2712c5870d8d388e0c681c10afa1b1a2adc065071e388a2abc55b012a155a1efc0b507be012a711c43107f10f5e21983d70775388635c835f1032206c3be4e1f8d0a13343524e1d8a2e1ac41f785ff1c3713bc70cc6b90f7a385e41388169c2b1ac42ff83ef0bc1384e35885170c0638461208e0f8d721d343fb881e9c1b1ac428b83ef09e9114e229845b0131382e35186cf1c132014703c8271049381634184bb0d49380e06a813a9c0313243534dff8d0a1a926fec46f08e2008a6fdc6a51bf319541604df783be0a0c1084df58a261ac429b846909dd) (ReplayFast.packedGroup 6 0xc3a843d0870705422670386cca10f3ee42c9508588ca12a4241508188ca4202841c573105b1f5c416508189521b4424187ad105541fe29686c681ef14b424540f181ee0044078507d850a0d6283dc54907f541e6236848aa0ef134c831507587260ef2839c72b029d0eb618d83aca0e319e41d6506f8cf241b619183ad8c121b1a1d2c3a5002a0eb2835c7b1103941a60cd858ca0cf14e4832c5130ae5418e294846d091913de29f84f6a0c311b4248505f83d60b022f0c8170fc2178282ec53d096615ca82dc4bf0d494166159832b05a5415e40087e70bc5415629a8eb8a0a71f04828c8090d45413e32f82c2a09b089c726504b8a6a142a75fc4ad1d7d412633486c6a08f06ec1be5045864a0c42821c52b20594106394881ca07f1eac29e87d30ae140f615882c2a07714e4279503980b201747fd8467206f1f0481ac7ad090540ce33f86a4a00b147c802503188da14227b3c2a31ecd3cd60cd8f34a05f0c6c3634ffb8a2a3fea816c1330a1540ae3158629013206cc22f858ea05318ac04c50279e5a0d820d9c1b903660262761cec30b154096073814ea04712b480650218fce200280fc32506c1407611385f4a0371c9c395880920331ae432786a4a02f089c18750158686403a809c2a90c994046192900f8c421b7a806cf250d49402e3778726a013066c1bf50078db20c42802c05900ae400e0d1814ca0033cec7ffc6ef0f813ff621a845f01313fee23384f49ff301143c7878b1db21bf400182029fef017c05580989feb00440f943d1871a0f441dd4ff3807a07e27f8c18d01723de27f7c0430936200c72381069fdb09ac1ae83349fd716742f94fe984d60d74380877506693f9e297816e8def140c701406b80d61bdc0d54fe5816638ae01a8e2a9fc70ea41d583e10a5212327f0c03b00e90f9e1f380509fbf18f43634fdd832a042a7cbc5a31f2d171627285588b87170c2e286769fb71b242b04fd98b4a19da1cbc5310d8d0e561cb83950ced1d1e02d82710e8d3f5e1bb86c69fab03cc298816a9fa738cc0c4801102153f4631486dc86e70dcc3634fcf8592043a7e6c03700e93f2e31886dc9dab3b547e4c01100913f1e3028fc58c4217da7dfc359063a3efa12ac0ad007209527e1c17d02453f061ac8fbf856e0c527dec3230c1209827ddc34101313ee613f81991ef5095612a80749f6706647d9472f8c46026237bc6f70e5d3ede29086b89f6b10fc1e14fb3851a38da7d8c43f07813ebe30285f89f5b38646fa4e31816a38c27d5c2c10eba1df41af4fa9815606fa322c6450d8d3e9e33c86c68e6315ac24b81ab0e62040a7d2c49b020d3b7637c8edc9f4700e47714fa19c7e07ea7cfc6eb0eb53e7601980489eaf0e1c1da425d805e3b8a12cc7850d71058612e86c304b101c60b080709e9f1b6c14683589e4302ac03a47bb8f761fe2781c195021d3bee0578ee29ddf02bc03a4ecb806e01da750c60704bd393e35c878506c1382e0b081630d8d209e0bf86f890471d9c3ad48218a2e1f6240fc81d0fae15c214bc26904260a5a40dc0c51e42042a14bc09f005208dc14b481981721182178c79f1039057e062810a80e700dc0af807285d30ba433782f08e7f1cfc1da429780ae0a5a0fec04503f9081602282048deb1ab437a475988421d6240ac26b1e9d204e02e8f569017011c7814803884e3bba3fec6ad1df51fde3568e0a8feb00f472747f38d5a3b2a3f8c6ad1d41179635785e48bc31abc2f045e38d5e178a2efc6af0bbd177635785dc89ef1ac427b44f38d6213ca277c6b109dd048e02c812284030114100421d80b60872092c0590249049e02c8126876b011c1da406b80ae01aa1d9c04707650ee602383b8876f011c1db4207808a081a101c0450405041e02181068207010c08141058086041210fc05b043d0fc602e83f08d9b1ab436644f58d6213d2278c6b109e11b3e35686ce8da71ab436947ed90161ff23eec80b0fb91ee640587b88ed7202c3b5471390161c4a3ecc81b10311e6e40d879a8e97206c3a5472590361c92374c8030dd11be640986f88f0f204c3f647858f0e1e123b2c7870ec91d3e3c3874e8e571e1c39547178f0e1c5a3ebc7d90fad1f163ec87c48f771f643dd47b18fb21ec23cfc7d90f3d1ca63ec87288fcf1fdc3f347df8fee1f7a3cec7f70f391bae41386ea8fc3209c3f047798ef21fd23e7c7790f9d1e9e3bc87a68f9b1f343f947cb8fe21f2a399c7f10e651b9e40a86e68d73208c35c481d90421ae240cc8190d71200640f86b88fff207435c4661900219823fcc7ff0cc11bae3fc8660801b1bac00646e98dd20032373c6e700193e6e0be827106693b460228ed09f3305cc7cc4f3b8d623cea368c6ad0da139ae0318e6a9cc7018c73143f980ca0fe203bc05f00ed0fee03283fa87ff01941ff422d80c608b2246c67b091901c602f8070892719ec249448f8cf6123a245c67b0915124633d84908d5719e43554e0380c2380a09dc061027538f61c98e3c9c5b00cc7164eed816a3bb20e4c03503913e6602c80c1027e048a7cbc5a100453e563b0874d8fee1d320b3c31f04b504260c4810882cb059c36281649eeb06247ba429b84260a6a665c583199501ce02f80ab00e516262c481c29f2706342c081c09f2316040e147718e0e1dc27c7c581031a157a7c6c6210dc51dd63e687749f17)) (q (ReplayFast.packedGroup 6 0x25c1fd46ff91b617f4357805d00b61bfc8ff88d6a4331b0436e86e30cda0c2c28552038152480a90bc65b09e9480e3049202a42b04cc28652138d861b04908c133241f142c33a8314a41b21c40f7887ca417005401b906107fd482636091f0a40f0224045822d00420fea902c443050e0262901c02f00e948060548074a3ff165c82b51fd80b2015c731822d01120a1414380750622308460c8c110cde47ee2d585c711ad47e673b82c2a3ef1ae4395814ca3eb19bc18751f381b20b1a8f8c4d10b1547be0dd912ea3db04cc8ec51eb856e0baa8f4c0e521e53ffe7ff8df4a3cf0d148aa51e584fa083a8f1c01d002207e2038c0ab00e1452e0eb820ca19b02bc77a4d0b83a2452a60fcc1f219a342a8f0c52d0919477e56e91dd81ce26a28edc0e721010976054825ca3b311b42854e098cfe38228ebc35906320c528aec5bb22b9398e0ef8e62a3ab02c48b951d3887614142ae51d192f207bc4c2506d816e06fc0e382af159714bc8364ab1a3a22ac42568acaa3a312a42598ab8a39f089c12d51cd84fa082a8e5c059018605ec76f51c9895e12d425d8b18a38f02cc8b951c580a2013c04591c3802a0eea70bc2b31c2d470628a8467090146fe3d587d30aed382670486cca2e307348b851bd9d621a9a850d0a10aed46ee2bf85c4a373141409d51b78cf619e426c51b18c360db48d84e479c8e0ee260fc145027e307a8dac66d0cea0bca8d9c49b020546c63648358a35f1a0c3524eb79d6e1a8a778c26f1de146b64128f16a35707b40fe5171842645c28d4ceb52201469e09982b70621469628a90f6a347195416151a1900e467e3ae910083ab07540e986eaa33b1a843758804a3371e343c58e450dfa00040814d058eba0b1a616d19b1a0a050c616519b828a04fc60c449f8cbe195424f51998cfe1b328cbc8070eba0b028cac7ab23271f4c8c8c51b0ae5460618e9180a31f0c7c1548382a31b0394243518b86da19047434fab85663eaa8c4c2070e12041a73dc51b1cf5422684487d0a30f0cac3f8918586be460e3c2882ea30314ac0998168a2ff1d74161517d85861f5673a87d4a2f70d0c8bcc31906fd45de29586c68f771a343dd8eaa9cf711948bb8e7b1cd145de0729084a2eb13fc1fc517387d601427f6c1771fd945c613481fc83d319c433a81e8a2df08b48b6c2b722d70c6c1885169831e042a8b3c38707920eca8b2c9bf0966274a8b1c1cd04ee080a8b0c5310915452601791489da700d4769515f802a006c0108dfd091d457622083bca2b7025404581c6a2b3022c04486db0c71455e1c783f8a2ab1a6c36f515389d6049a7acc18504f23d628a8c17b0186041a8a7c04303061c028a6c39b0ced452e1378206a29302a40265147a04e1a9a8a2c677228710f42f5839b07f51f0e3f387c2a283042c179508b8632422a653cca711e203944d84ca781c2039c49b4c81994e32a424c8c808033082c00c8098a27f13c489ec7bd029944ee31d8e86a2730c6436351378c4e44d634c86dca26700c402751318ca61954877512f8a5e163a896c69b068a1b82787c6c31e1d420628d9080a2571b0c360816b1f9b3f340b451298a2614e4277512786560d82892c03b00ed448e29180e321e5448634785971c2d1db634c876ca23f08dc625511d81b2120a88dd0a10ae5446683590849bd311341cf8de8a22f173c26d50238d06408a88ac5171e4d3f163028fc4a2271fe43d88480a22303cc0b6510f9bfe201c30187d8a21b1564371510b8c161b3a644cc97191205045f950ff8a4e43fa884c2c3220f1d9440886a4a20b017c00780630032439a872c31f00be018c15490e4a2070acc07082c2a2030acc16150fd8642017c03090fca0e732540a08bea9aab41cc35c4c5b846a08c462d4c3b987608cc6aa50ff80ca01842a5850ca1fb14bc0dd816aa1f70fbc27750f9898243de2338482a1eb0194030852921d13a2e3488e8aa1e711942578482a1e30fbc2f150ef890643b616190eb8eca1eca7eac05f002e003c0308fd502c943a6236850e83e7003c00c81f28b6716cc33b50e783f20982872c60904bd438e130800f003207e2810d0210bbd3f1603280631f89438623385391c39437e34290de9cfb39f441550dda1ba0b4a86fc2d30d4a43763798810a1b714e427850d98586208c1694c1d828a04fc60e50d788ce435681a87fea1a741ac24050d18d8a0e0a867c6210c9943360a18c32a1970a0c0ef820aa19309f485f423d8eba1f6411e82c683cb07940f38676a18f19dc0f38314a18b37d4259853721871efc3e98572a183016c1338700a17f075c10550bd884a0e2c1dc8f6b07e142ee05b8379055d37ce214838b0b560ee269ec037217534ee69e8df30ada34ea69ec5690ade34f285dc0ad049601d285cc6870d9d42de05b90b583160262859c0b7031a0262858c441078142be30285f2904b209440250ada13e02640308314a157101c854c40317ed429e7928dfea14b3c5427845fb87f217ea851c2f70d5542863eb881ca13f018c1428098a13b02fc0618be6a137182403a41638afa058c0e24ee580863b927a5c17b02463d2c081459f8b3e1a7433b509984ce073c118821ca12f004c0265095831e03340885075887241d2773c1751dce0412849c5df21230c9410c830ea11f1944366425784ae02b403a508d9cea1dfa845c33d056e) (ReplayFast.packedGroup 6 0x2e4218913ea47346fc357923901ce27844df85ff22d148e63579239167e17fc975c46521a941ae8df906b253f4ba48edd29f16b946fe5b68b3d247a277a835c2190d5e4bd407391bf15762b2468b85ff20d546fe10c92f501ce46fc090923923b62dc4192832b22de2a7291cc6af25e1487691c92eaa37f1abc9798b5d167e17fc8df921d081e355297ac9d30bfe416a979c6af01ce4bc689885ff2019167e15b859ea5df14f488d52ed872610e41fd52eb8a1619d48b55239861648e28edd1db16414ba625f92a4a3b72dc48ed8b5ca5cf1eac24180e725cb277c971c6af25c317fc3ec52df8a5604cc91c4fc182763f028fad1f50dc14b7653a832b16254b6e233846516554b6625689bca5af0adc1a6830ea5ab19fc3438b68a5a73c5c8cbc2b3232d3a267448d16a5a306fc2c752cf834606744aa52cda4ca1a92965c65d0bc54b260328dfd091612341c780eb00454b1e33d902e9bdf18346f752c58d1214fc37a5251a4a2277a551c9e515aa068c5514c1180ca008c0778c10a447488c4ce52c3a5822bb42678954a58313242668928a57f02541ac52bd8a7a2caa862cb41218a2d42928cacf24a22cf295dc7d31d794ade00a838f256d4ae618f8fa6a56f124406380eea56b0cac91952b3a49e098a958c683216d4abe00f92ad802a03ca955c0d905854a8e4b580e5098e4a8a954c0e505853cfe79f86a4a54f12cc58052a5895a2cca78dc0e51e354a8e8988f1aa5431a0c5a0529f89522cfa94ec68b06561b3a94dc0b902d54a667b3864ca52f1f0c27a5217902e415c7409216a52b38647fd5231a46220aa949c4bf166b12b459a4f9f85663e7c880529185da4a3e0c780cd02754a3625f900ca5171a94403875d0f5647da944c65f090548ee192923b0d494a1e6fa8e831a2d402e805921495470c941a78aa30ebf1d7c88052858d5a3caa81ad0570ffe196c81a528396e62d4c3569272a50319fc82887e4a0b71abc3ec905713c2201c328905aa4ff1f643ff88071cea468c351527d864a49ee090916aa4f3068c0a85277a082054293ac0e7058d49ce70c92629bdf14fc6f75271842616ba937c6790cee45ac34b83589bdf0ebc6f7526d9cea0b1a6d9c75b058134b66d78d2d0ada36ca935c5390a7a2bf247cc0e701ca23e2492c4c1124949a6192916aa4cf165c82b52659a0a201a931c4672251414e23391290cfe414a930c53f230d497e3498fd0a4bb381c368525ba4963f4292cc5392359495e0738a6b23422b4292acac515a2431455d525386ca3cb4351523d88ca48f23e8ce810fa149460d190c4a49f00540fc524d8dc2492e33186c6a49310f4326524788ca3afa922c2a704c5490e12c8362a483024c0e34e5f9cbe1a9a412c8250d4946462cb860d0bc920b6368882d232146fe25480e7034646fc68b523f89ae162a91ec0e71d7d48ee7968e94a473142c333902e9d7f1a0c75f4ab7962e26d455b8b25160a3a5434184b30dde1dfa91bc0e72451476e4f091db167d46868d08dfea46b1ecc3b29100a467409c6ff523190123c5a917c6b920ae1d9432e82c2a45b39d41614b97972a2e2c3658b96a457061c04c52298ffe489e73a91009e571f6479552258d5e1ffc82b8b1513a639d432e80e705853b9e0218ee6a0af1abc82b5223833e2472910c0e7090e487e87582c6a43b039c90a8e89090d48560d1814aa41b2c042588adca4171a4c3705203897a12fc2548ae6924b12f42548924a3fb12cc49841c5830e071289fc221026e02625d7d13f0ad215bc5d751f7a09e120a6aac0e71aa947b635691d38cfe40328e7cf250d4d45a6341900ca2a7068c8fb513f975a15b45ef45e18d5e178287cc2f9179542de259900c9fc7146489f409d80823f8a035c09d00d51cc60bc87308e8f05f43a34c5b8162014261dcc5b1875426e053829e9fdf060c7f7433b84e20cea842c607239d40ee28a90f8a07305fc8a94fe1815e426a0b1c18d02c53dfe13f90b69e97030c7a544f788d213da7a7c51320753bbe138821a8eb302943ac481581462052409c4251025202e139880a9007011c4014ed58a564852751c52923d939ae0c991d29cb3064c8dc4d51819a45a26a6c32b0fe1352e0cc8f4e9a2f146c8424d138a2a40e2686c0b31da922960598f7e8def0c6472c45e983261bda2b2c5ed1cd51036771803b241509462f482511841079e37f805700b61824302852510b6079c90e86090c0a1bfc292885b03ce016402d856508763bfc1fd8505002a0e3c6898eef081a345a0f3c6c30d82486c61081e708763bfc1fd850500420e6c1c991fc8acb18243028c210dfe1b0402c805b241a352c04584311fc23bd403a8039241634346a88d4d02aa15942c788a49a971bfc3048605241a308402d83fb004200541c78ea31dde352c2068d4c914b148445251fb8c12181461091fb01163bd403a9213002a0ffa8fdc6090c0a308477f83fb2426005403b4c21a40e486c03a46ff8c0a480c37f805700ba182461081f5187d3086304920c98333bfc1fd846d18230e3c24846ff8c12480c02b805b0dfe022c90383fb0042005490f41e780b2015c731902d012e10f421c822d0042079c1ff81330a1630446108c190cda47ea816ceff07f60e6481646ff8dfe480c02b805b0c1248760fa921ca43f07ec90ed20d186d1bfe30486ff2437004c00a91ff845a))) (q (q (ReplayFast.packedGroup 6 0x16542cb860b0a5604cc8738b68a0b70c740999110971f3c4c14e8c21171e416c4ef4b8f8a560c74099816d171e0364898505b87da086435791190bfe4bd482d91cf0a4e417a873c5c70cda142a789c29d2232439c568829d21ce44647898b6ca233481c88c83fb00420e64116827b050e19342e784610a4e3e9c182850aa233025c79ac2af11b13c4e09e821907da47fc79a85271e253cd6073813d240e398c10c83ed1e6a3e9c182850b22320e641fd8095232710c49684f3596ba464c79a9034a3ff0fb410c86af01ce068c8c985ff24ce1ae439585c902a201a452c51938d5e17fc52e86b900d21cac0a8511987da4bb4285866d0ce20e6497b919307f610f42e350e7956e04f4073921d20be149c974505f898612b4253821907da4bcc789858b08b22b8a789c5ff24492e3e253850b07324ba496c83fa96c3007400f91fe956f12fc551c0e7226126be29085250a3a26ba14ed2df053a26262908988934714944db49898a4a26c214ec31b00ca4b7c14e89891f4e13fc1898315057a0adc4d18aa324be0fec00a8f6703f2096a551d30125fe0d624d1c087012a0fec00a8ee321cd26264c4831b25be0a7498089a3226e47d497c9145064a0d4c97e8aa3156d2ac6253923295471abc55889b715722c642ff8aa30d712ac63578ab116c226cc4d785ff0d02403425989aa95631abc55a85ff0d022ac48064b618d5e0c6c2ff86b91c421d94551828f14ee096c59ac2b320bd26960d18e4e9347262458f92df13121abc4d189b9136e17fc33f900d094e26ac25b84b3134a44644d749a393120c6c14e92ff1642268c5594ab195622ab24d1c6af06360fb44d18527171e19a418783250bfe1ae440e8e210f0a1e7c147836104be066c033858f088e105a4d1c6af134617fc35c87d9100e2a8c7898a7695471d943c2831b03460d8c1b282b1051e49bc16049a38d5e0adc2ff86b90fb20d8c4038f171635262618d92df053a4c0459a91f525f24514192835325fa26244d180e713ca26844ca92931bfe0acc40388110eba1e14160835f03d60a3c12d49a3933e2a8c5b0499fa52644c24c4c31b053a4b7c9808b3523ea0d4c97e914525f244dc35792b32606268c4cd899f131212fc2cb868105661a9440387fb08ca265a981c31b053a4b7c9808b3523ea0d4c97e92b3064a4be435785ff0d721f643c28765100e27841af828f04b607ac1608dfb056612fc4c852fd80ca149c92d80991ece117c12f8ff70b1d4ace14e92fc971712fc8984b35853a4b7c5c592b3166a277a96cc4310b152cd696f831b26022cd42938b8f241e19a409b830f01ce4c145b64b3596c2039c59a9130a5672e2c18d92df053a4bfc959899d0d5e0c6c96c8527171e19a418785ff064a278435c8785239e3cd41b052d98d5e27644ed867f0bfe4b6480652b38d5e0c6c14e80652566149c9078121026e039c2ff86b91aaa1cac033814b04be066c9815305a262129c2c584312517117c8565131a2624a2a981c58f08623d9a959c31b053a4bfc9594b8b86364b7c14e92ff17154c06044809705460fec12f80151dc54bfe15488d904b6097c1fd8039004207e23afc32b0ebd0d8e395878503460c6c726830f02420c94801836300ce0a3c12f52b3853a4b7c9598b5b16ba17fc35792fd25b2473a97ec5ff0d5e0c6c35c80e70eca0b1c16181eb05620984726806702423552959c29d25be2e2e18d92b316da277c56784bf17154ace14e92df25fa278456885ff0d5e0c6c0d186b901ce1e14395921502a20484033831304be0c9495952fd8d5e12fc97dc5ff239d2e2e5c5828f24de44fa959c28f06c549be0f5825aa49b088c11082b722de0d3493752498d021a8a883d107220148de34091a89717039c25f9131171544fe073913125992e5e0d1900d0d4a201c40787250fae400c2088576972b19fc9464b8f8a4e40ba5c5c4bf03463cfa46cc431249113f623a81390a150a7618d84fd228a0aa497692df17162c7c5b789df11b62364073829d15361a2c5c78b6d1f4e149c5ad91010ec61ec468b8b3c971f039c8d44b8b863613f41118219246d2e1e25689be853b0d6c1118221045e019419e916f09fe40bc0788ca7172a2e3c5c58b87172e10ac0c2826b053a10f404d913ea46f17fc35782a907da20742f0879f0c16404c2238431082e0fec03392b2a28b0d0c92686e109fe41ae33786f689fb086496f831b07da41ac97c84fd226e45148df8b1ea28b45149338b1ca28b1abc93385ff13ba48dc54c44fd8cf21a4c9058fa70dba0c1c27e9144a5f30d3c973c69b0dc14b8e073904f090940d63579034a0d7086496f83ed20d64b8a58bc4a7096e12cc56f9119162d4b8e5918b1f1602499c35686890bfe2c7435c90570eca19742e48b21201a0b0c25384b70966477c58a911988b2149c2c5506b8446088410c92df06360fb48358fa70a4e13fc88c85c92327464c9338b3d09522d6a933c5ff24cd464e5ac84a91675446688c8acf167a2dbc5ad89df08ca068c29e92e72325446635792e31576267456485ff01ce4462971c21925ee274c97189bf13c614f441486891d263534192916f13254bde35780e7206b17fc81a51958a7a465468b52f3894e4ba425684c30a4e4bc62c5845915c9487689886a5100e1d7482792e6a0d7088c11092df00ca0fb48358527243a48e4253858d0b16) (ReplayFast.packedGroup 6 0x1dc1ff801f1dfe10f42188095012e039c291813d07da0c6c80980f50432267c46c828f0bc217242e79267206a2cec2558af2964f499c5b545e18d5e17fc5b88ad1169e17842338e1d0d9638824cfc3ed0a4604f477f8431087a404c1ff801f012a025c18d80f50432039c357905b2262499c2618b6b0b962be223dc12105620c5207ac13b1f820c4a03bc0770d761b0407a847b25f2079c8168b1f136249bc590447b81ea2c7c03b8609164e03d44d8847b00ee03d42fe83ed133e2c825c3cca72201267e59186af0a4a205c3f08b61244911ee07a80770bfa11ea3a7c80701c2341223dcb230cfe14945c340f580ee1b0435d874f03ce40b407a89df133e2db207ac0770e9e40b436086bb03ce03d44f091fb00ca11ea816c6c1242640b421e921888f74be489b86c30d8217f423d813302da484406c92e925bd48463609309242640ac90c52078c121b0c03286e323ea10f431592070131079e349920b24be1b741fd91430732142c184867681eb148c09e86af00ee1d3c8fd81e70c121b0c36085fd0ffe39d407a80e725f248423a7c0770c120fb4593874f13be182436085fd0a462dbc52d80690d5a039c400881d0f3a1ca43d8841702a22cf4223819b1a2e4c0a5c2d0ed090d1d3e03b8609164e1d3c29085fd17094c2e1598f1da3a20b023a7c74f00ee182459391fb03ce1b0c36085fd01eb01a407385210d5e13f41f68801103a35543a6879d0e52048420b81510a16483c0b980a507320864731921b07f6499c121824501ea106c8b88bec8e9f01dc3048b2726161abc36085fd14be26143a785c914b91d3e290874f0cfe3c72985c3ed26154c3615b908b067a1a5c17a8e6305d54c2e35786090bfa297c9858a589e53004c794530b8a4247fa2cfc69d00ca439c8458507243607942cf8022964f1b045939212a2331b0488c5307875e12dc9835309826e0d4c285866d0dc14c1e352880d0fbe16b2982c19b203d4c0e2c78b5aa6030acc34786eaa4bb0c44352832524ba2012965c75d0fc64b2c16152ff864a3aba97ec1a721414bde29e86f4a5eb1e1479b52f3a46a345a389c77f0e26047a416c53d10594bc625684c315c14b6696c881c970b47440fa8ca71709465e8cb8dfea5bf44c428d91a115252e1616387650d7203c45c252d98f6247a2959d0ed23d1402673890088ffb172450e474f81ce148c55b92a522610a760cd836480ef1d3c14e80770ffa26c2949c6930db91ff63a78077163e4be493785ff0d5e44dc1f68b1d164214943fe526fa26e17fc3578b1d14f214948a2c68f1e4d01de3a7829d00ee277c1f692f9053a444689b91110bfe44dc35789dd13c214843fe51118bfe11ee35789dd132614842cb868f05661ffc70b900d1cea11ec161429d8a560c7492d902c80ef1d3c88892f9053a451407385231e2604f452d8a9b00d244045c7876507f61ae400f801500ee03d45bc499f81ce148c4cf91310a4e129c25684c325e1451614e874f25f20fb48a2923f8bfe1abc29186b9103a1d943cf80e70a4648440348419073e440454e85cf14dd48468808a2ca28b17fc35780e70a461ae43b29101226212b45425111863245123fec59710021a4c3f386dd0c1617723a7c74f242244443fe85211361444629287fd8ffa2c7c3fe9110a45f111c305864ca223444459183ed0bfe1abc40087e716c22c84912c5c91639444682f8b22970f1abc79347fd8e9e48443fe89df0e9e48443fe8b870d5e17fc40087e707da278c4f08b6122212e1e9088b86a43b0acc1604b878d5e17fc5c391cea42314ac18e92108ffb0a743fe91bf1e260fb452d806916de2db4356881d0f3e10641cf85cf15e945361cc914ca37f1a7c09e91bea3ff20043f38b608ffb1d3c14e87fca233116491f503d86323e9a3fec5ff01ce1abc35c87650ffa446436284ff207a0c5288ccead0d5e17fc0348d550242483c285831907322e3c1fd4ead8d5e17fc40087e707da297c52e8b611d591ff635785ff103a1e7c35c87650e56039c1f6910122321b1429384ff06260c5419282b7145a2a7c54987fd00d2105c2b68150a23317fc88c80e70d5e1ae440e87b10f3e1cac1f680691aaa105c0a88121088e066c285858f08c64ba4241511994be417e357905b8bfe3caa78ed00d094e130c2c5845914812e3e04b808b1e692d862cb860d0bb92c9603484188e9f0a743a78511164a14944d88b2796c2486c610905a964b14843a74b17863a04cc28586670d8d1d3e14e8b8f0e9e3c7459389b51e261ab4295831d1f4e2c145928683162e403278ed05f1e3a26c282fc6af184201944d885ff156614ac816831d026605ac35c809703361e141b083251cf11d3e5c7829d163e08643578a450bfe01a435c874f048a2e560f78a04971f08641f68b8f20be3c745ca89df1e3a278493391118b9227725cacb8f1e3a417c14e8e6325da2e544ef4f1d8a5604cc89c86670a152e5610c83ed1e3a149c29585ff0d5e278c5ca89d29e3b44e433386630cca142c09985ff24ce178478e89dca0bf2e3c14e8b612436308409e80f52222039c82f511184320fb435780e70bfe48ba82fc3ed20bd439e18c82b7067a0c4282fcf1314b62dbc35680690d7220746008b770e561e7c89c8151082e149c2b68b5a9e27180c52d4b8f853a398c10c92ed07da44647898b8f16da17fc82b85e113c2)) (q (ReplayFast.packedGroup 6 0x2c3428e91449d8723641478eb19d621a8a756c5ff0bc137ae03b847b0d5e2c8c59085ff1616145c7954d9b856e0c5a661c32b1f552d9e2598ffe933f11a458345e196c23b5c988447b88f601dc66185e108f601dc77f8fd10cfa2d349518b6c8bc311ec5b385e100ee330a2f0c0770bc20ff423d8eff07fe025c010801f1b3608b44cf4de988ce37962328b2e933f3f4433e866f07da379436086c30b160c5425381210a4217fc357899e9bcb3f4433e866f012a37942ff86af25f21484888813b247e0c543ec86c5100e3b0a6f2c31d0a5e496a6cdc47b00ee3bfc21e86e3064a4be489b83ff1fa2198c33785e1003e02541fe83ed0c1240bc46c85110a5e0a3c09d8e4d0432366c8708ad1157612b492b4d9b8d5e48e42ff84a7262e490a661d25f1dfd2d9e03b83431eb61b8a593c31906861b8c8fa843d0c56493420045e188f601dc1f68eff07fe025c7e8925f004219bc33e85e10bfa1b0c304822d062a048429086af253e267e40e87d90f8a201c7fd86a5169d178603b847b1dfe10f437183ff004200541f688d91fa20d0c331866f24be022c04b82af051e1abc18d902f0a6607e44cf85ff0bc1267e18d815d04960c522f0c521064a17840cd82610616059406c8e2115922aec9438ac48bc3490c92a8ac888f701dc72885e107fe007c00a838f133e37a488c85c901e611ec5938b4d167a2d9c57a839f0a7e0ebc6f24b2787fe39442e4838f198603944b2447b80ee17844cf8de90d5e0ffc00a801f1dfe10c42e486c10b1e066c3048097004208b404a91fb0d8617f41f68b2708f637ac8f78521103a1ca46cd8ca720b537ae07980f502da048429086af103a205c3e287e11ff62d845a5447b87da01dc2f085fd0d821b0c30491fb1dfe025c21883ff0042267c6f485c9164e08b4528847b14b137a62f080771dfe10c4360899f0bfa37a42c584a725062d345b6851523d937a629080770bc217f436086c30c1247ec4cf8eff086237a4357858b094e025c1ff8021045a005400f809507da20743e28deb23de329c8f68eac9bd703d4079816d02423fec9308b4e9bd33bfc21883ed164f1abc2c584a716a21454233881d0f621f142418ffb01b2039c090816d13c5267e2f080770bfa0fb4290899f16de1ab45a6927316b5267e03b85e107fe3bfc21e899f0b92182404b8021045a0e3c21886c30bfa0fb48df86af0a42173c6f5846708f62d64579839f097a434a4cfc0770bc214842fe83ed244a2dbc5a68b2716b51ff610485c68bc301dc6f483fd0bc2267c3fe921323de277a3fecde90ffa19e42f0899f205e14bc4ef4de980ee17843fe8eff07fe10c41c785cf16de2d345ad8af50a7237a24b4c0e509051ff603b899f0bc21ff49418b4d08ce145403b83fd25be2794297912f0b16066c253896901ca120c3d98717023d4b7e33f92a39e362582941cb5516e614549514df98eca37e2593d05325051ff603b85e107da2d345b78b6d20a62d6a2f0c5e1133e01dc1f68b270ffa0ff4909831923de3bfc1ff85ff012e00842e4822d1b37278c4e5847b13b91ff61f68eff07fe025c218843d171e008400a838f0b924c340fd822d0416173c18c85ff1b3637ac23d87fd14b22bcc5ac81ef089a14e46be447b88ce1abc2cb860d0d0e2d8423d87e510521fb496f86ce9b372d7c57c8a2316d62a7c1cf844d03fe366a593c5e10cf2267c03b83ed063640bc2888eff07fe025c04a8431087a007c80985c9164e14bc07a821921c3499c4ee4b278cf240bc288831b07da3bfc1ff8097012a10c421e801f071e404c2e485cf164e1abc2ff8deb21c247fc5ac4deb968e2ba46f58b4a964f2c9c5a845e180ee48941fe899f0bc23bfc1ff8097012a2364010801f045a1484147931526324c6c8f789e0a63717fc35789e1063a14bc89786c7033619a4187832524862b4298cc5ff263247bc18c813b06260dc42c884a723d94c668f684a70b161b1429780f4a62b14844f1912f03764c622f0c07726360fb477f83ff012e0254218843d11b2007c147852120260c6c82f8b4f0bfe1abc40e93150bc14c6e290922500ee3bfc218843d11b2404c147931996e217fc35787d90efa201c56986a706ca129c98bc19b0b212c9e2ff86af164e207498ac2190f8a03d47fd81211f7e0c4a989c601103911ee2cb84670d5e1efc3f187fb1ff611ec8c853118c1a1a1c3664deb8c1a0e7c2268deaa61f119c869519d85664672981c53f166549be7df8e78a44b01dc9379224a5bf0c94158830ea4df49bc5ae90e1169d49be290905ea4c317fc8f6522580ee46fe8df8b5e967312b459c521981ca44c28dfcb5108ce387429b8b40933f46fc4cf8077244a4862926c02104594896073852316de1ab477f83ff1e26025c01087ff045a39d484591011535486603b91bf24272e3c77f51bf80ee04f418d83ff003e3bfc04b8095086210f480980f5133e04ec1cd839916de46fc46c828f16da4934908cb4d159e2cf49308a9aa37f267c29191be88f7086423d505b80d20542661cb4116d62be41d7839f198540d609083129f8312fc5494ead8d5e29745a7860121ad267e07386af0a4604f403b80651dfe0ffc04b8095086210f4010801f0276267c11685ff0ffe39d440487ad171e0c643268e79062a0dc41588669058a44e42998591094e120c32984670d423ab40f78a12933f) (q (ReplayFast.packedGroup 6 0x8b4845838f0732005453f85312592124425380d90bfe2d0c3578faa9bc319bc2734b67a14e2a7a5a1ca770cfe441c557ca930a262a3a53fceff086210f453383ff0042025c116839b003e025418c8e510276439c18a866f0ffa2ac42ff86af0ffe2024515cf1716861a8a4cdc0d91d1d26662cf8077155e3bfc1ff80970862008400a8399071e29fc7e8866f133214b42c78de10922054c18e831524b618241164999a5f23f4421e86e3064a19f41f689990a620c74964925b094e17f430486af13364594806499b892203643578eb10d4a4b3488c880710221d743c282c306be0acc1188a2b0a2628a24ccc3ed1d86266c4cc8b67132d3b0e3578ec30bfa2ac47934a7f8b3e0ffc1c7839900423bfc2188095012e01dc33d806514fe14b42c78de10922054c18e86c70c1208b49374a7f8b3e01dc8a98a7ea2cb147428b8ac2a2a70ffc1c783990a621abc8a285ff1d61451628e8f358a2e2d1a53fc3ff071e0e6400f8eff012a025c357807707da3cd418d80f5043229fc2ff90570ca23c9a53fc51114fe19fc88c4b318cfe1a0c5984b438d021a0c5a151198d6e122c24884a701b21a949658806a0b70c941894eb18ffe39d42458491094e03648d1900c955f04f42cf807707da3bfc1ff8095087a007c09d905b0c1214946f08aaf226e3f4437188d90cde19f4192828f1c9a086475892671599378604a852d1bc12abe29283ed20be2aba862c1a324a52abe5578ad2a0b70ffc00f813d1dfe025409d8399002a008404b8077045a3cd47e8866f062a1b146084f3587fe008477f8097045a007c04a808b01ea1b0c79a4ac18ce60c3a557cb5f034643123f5c5251885167e55780771d462784557807708da14a42858137158219ec89c901316e2149423685290a1619ec89c86090bfa048427e83ed14ba01a43f58b6116d2167c54e89631e3b0acc07091f9029d1fae3f587e90e561e7c6b94aaf95823c7403b867b0a5244e430485fd09fa3a8c82d91190cfe14a423686af0cf60fb43ff88011cea1f9c5b089dd0b3e2abc4c9511988da14a428581370cf644e48098ea313c5416e5608f1d00ee416c33d8529227218242fe846d0a16048427e86af07da200435c879d0e5644648a2859f1ae628b28a2c6af0cf644e42fe88010fce2d8435c872b0f3a182487051198ffe39d433f8aafa2022abc80650e19ae6296282dc46d0a52142c09b867b2272404c30485fd02421abc1f68c4314bd3c7603b846d0a52142c09b867b2272404c30484fd1d46149482d904521c2167c4f1867f222a129c4c982b30d4a201c3ae8f1ca22b14a4236848b20c644461c7803f075143862fe8ea307da278c4ee928116c1416e03b8ea31561411622c9208a0270d0c9034fff80d2400a7d5d00d0ffe2c3632a922c958301dc23685290a1604dc27e8ea315822c346f589d8961b01dc7518b0d08da14a427e850b026e2b043578a5d0c022b444f081211bd62d746fdc06922a52b0603b846d0a52142c09b84fd1d4637ec5604f5b8b2e4c1a76bc1ef142d37ee23685291bd62ac2560c0771d4611b4294850b026e13f46f58ac10bfe1abc8b291ed201a278c340913713b92b0658683ed00ee1abc23685290a16048475185ff09fa04dc6f58dfb1dad248e3ff8809094e474c4918e0515813b5e51c8c43903a01a4394879f188537ee2ff80770d5e1ffc40e87d91cea2024394879f0efa11b4294850b02420fb46fd8d7314a937ee23685290a16048474a81a320064854192836501b2123460c84a7087a47b46fd86e3046e297a6f5cde107f6008400a8c109bc3022c8c94d7380d2310e20c814f073a03642484c3b856e0d2c1874ab5894e2ad2586c60900ee14a496349d98a4a14744ec4ad9894e2ad48804567865637fc95a88050ace381c3f84ab18a3a2ac255ac0d920c52ac629289d2955f0364253848c94ff147429289da94ef14745af47f98a5211b4020803d0921139e29c87c110563d3c23dceb90242411203bc47b00ee2c7a0fdc2931c4101de3fc847b00ee07ec77f83ff087a172404b80210862299c11683190bfe497c35783ed164629fc55785970d0e2d842f08a770fca0c9418782b109cd2abe28b8b0c89cf1fb42738b0a94ff1abc59191ff163929de3068b611dae42e20fdc0771dfe025c3fc925f012a0ffc1cc839b10420d6421e8e510b92005400f8021011611ec1f68ab500ea2e3c0fd85ff14ee446453f8ab10a2e2abc58692dd15fa2b6430683af1bc129fe53c864714fe291461d8b2306562aca53bca771627145c5854ab18a2e2c4a53bc5ff14ee1abc55887ff14fe39d490e823114892ad62ff88210b92497c04a80970cf20fb4304831b205e2364288828f156214bc07a821914fd2ac62ff86af14ee2acc710832b164529fe82b85971639208633c82b70d2e19da3fcc7f908f601dc77f83ff012e10c421e802114ce08b4590908b14f21a144104a7b9afa35cc2078c42904317fc35786a3100e20845854a7794fe29ec53a8a770a721782533c60920251fe623d8deb15622ae423d92f914ce0acc89b8ab50b2e1abc03b8685155e0fb477f843d0a2e1b8c1928aad08d21fe433086eb0f8a1bcc40284ef05a6125c3504ab19bd611ec03b92f9226e3bfc21e8fd10dc619f41928f5b164210c476186c10b1e162c53c819b15613d6e3578b211d8617f453c91151612) (ReplayFast.packedGroup 6 0x413e28e86fea08b41ac756503586860df280cc16902da02ac0e34b538d621abc5a94ac78d621abc56350139022406232ac6590caa4032805c193172d3eb61a18fab9cf20c4c761c2870dbd159618785650ced3ab61a186e09ca30fbc3f34e098a6e38726fdc4cb25f937be82784f09bd7165c3069093217135ce10c90349a0b06dc1bf4b0d88c6197c5864c7d82420c42621d1850d9d30ce19e82b7228130460f782c0972f024c0cc8e7896c74a74195918496ab0c9455e47e78a261f9a400c685216d1f9e35788171d0220043f385391e9e44a4090865b0ca6178c37a821920b52d0e29e84b31c112c36955849095af07ac77e4ad5824213d255ec697056e261e18e8986956b1ab43588b54952f14ac610816c94c703640cd816894c30adc1a7831094af0adc1a7830e947707bc90e49e78d624c3a4f2c77d06c9275e0d189cd924605424d0c4a92329261e188830f025604bc731914092f714f475e4959846e0b1a48fc19f223524263ae87b68fd70e3c1ff479f8f721f0227ec12121cd079e7d581c58c9e196488440f780ca01dc33d80f7168603dc1ff839b07323bfc21e843107fa079c3048a67038a2db492f882111b20a3c9088b6e838b03dc77f843d0862079c533831b0c120ff403b83ed16b613f492d8531038913f61fe80f7169a0ff45b780f71dfe10f421883fd07da299c18d8acf0a723c5c8d688090656139c15b8a9a881b1ac479341e781ee0ff41f68f1316b614745a686b11f5a2cf20e2c1c524a22d320e2c51f0a26273207bc07708da14a40e281e709a641dc2c580f708b244420f3c0770cf614a40e2846d0a1604dc75183fd03ce44e4809904513be4454253867b0a5244e42fe8b6f16da1ab433f85252019079e03b8529038a11b4285813709fa3a8c6f541c580ee14a4236850b02423a8c1fe867b07da07140f383ad081a0c649868fa70bfa277c3f5851f0a5211b45b786ad103a1ca43cf8d73123e24244a3c19f02951fae52b8a9712b21494608440d80ee19ec29481c5075a079c75183fd07da14a4236850b02423c4c3f5840d13ce261c4d086ad0a3a1f643be897b1e6e069c47a491f81c22422206c51f16de1ab440e8729123e2d8455a840c923f251c070891e928f147c0a5819f123d103628f86ad103a1ca40d18b612236038429e8946838b01dc1fe81c50a5211b428581370cf644e480986090bfa048475183ed0fd610345b989e514c227643568c42881b3a8c20689de92d747cc831440d8a5211b428581370cf644e480985fd02420fb428f840d094e418c24580d9073a2dbc356881d0e521e7c0a5856f0829103633d8529227217f48f68b6e838b01dc75183fd0a5219ec0e283ad16da2d6c4ef8f130a5211b4285812113ae03648318c19094e10f47e886e30cfa48ec56741c587fa01dc0e2860916da0c6c294846d0a1613f4751867b16b625ac25384b320c6122c01f838f07f6022c721840d0446098412f8e3f051e270c55e867d218925ae4ef8b5b159e147c0908a3b01c225ac356867f172d28ee28f8b6120162c3439341c580ee0ff4751852908da142c09083ed1e261fac0e28b7313ca2b5453089d90d5a37ea0e2c3ed00ee0ff423685291d46142c0908f130fd6071425384b320c603644e189d78a3e248c5b0814f00d228ea491c7270e5639d435c8659058507161f6807707fa11b42948ea30a16048478987eb13ae0e3c89283fb011610c40e2892313ce268433f8d0492473c4c294846d0a16048428f8a6314762b5c03486ad124631ec63e856d1865298e28f91ed20363ffc53149d79e26122c5b786ad13be19fc28f8d0512451fae5b189d714ae1ab43f54d059a0a279c4c386ad0c0614748064d058d4a201c392851f172e3ffc3568a6296c3147c90a47bb89661324572459f9a0a20a21fec0770b3e1eec29684d30b1610c41fe83fb08da0e3c07b47bb8b3e2d847288eff07fe0e641cd85c9104210f42e7925f07da1eec6f78b8f1d5a3b0a3ddcb4115f22d7c25887ba9d872d2c7be8b3a9bdf2bb45998b591bde2d1a3ddc6af16a22d045b58af9153e2d7c29b84690b2e0acc3dd4b8f8a724af25b0c59f00ee19ec29481e700ee14a4751859f08da142c95b867b07f62e3c2e485fd16c130460348f1c96c301dc751846d0a52142c1f6852908da4adc1fd867b171e1824236852902421abc55888010d721e743f3872b18222d8487089dc9823278c6b98a5e971f44e48178b8e93330cac368475f81c206743af459f80ee19ec032859f13322d0e29683fd0b1e3bfc1ff8097012a008400f801507320e3c5a18c1109220c740a986c70c1208b453f8e791f7e19bc7e849998b3e3bfc8c992f91fa210f437183430cde44dc4cc911900ee19ec1f690570a620c7436385fd0d5e205c7408b4f1d862d7282bc3ff1dfe446400f809507da04ec8b28e4d043217fc82b516587da459282bd0570b2e2da28c9c59f13322d3c5b88b5d0a7238742348b3ea2cb1abc4f08a5d16ba2b445b48a9d0c02068c2cb87d90ffe415c3be8e7506ca08c490e51538a72353288ccb4f0a262d72883c53f0a722cda761cdf5167d3ac6731830e964f29fc33785c70ffa398c144831294ff0c541888285045926662cf807713323bfc1ff8431087a008400f80150732299c5a18b2714fd2d0e29691ef182129fe1ff80211dfe025c218843d14ce))))) (q (q (q (ReplayFast.packedGroup 6 0x285a534c1a516b6295430086af159229a492691bf168e145c50b829316aa3882534c1a514aa2d6c30088cd119604f45498a69168e2ccc357851705663a3c2348691242129a60d28a9314d22c5429888cf026646fc2368ea31666143c2a985550d22415c60c895505660c9406c80fd21b129a60d28a5516b629a48768b4694d306945ad86af14aa180429088170f6a19e418e852b237e1b1c816853516661194348895514d2399a876c6010d5e14543ff8e751dae4872484c2c312121282309c31d0266184a758c2b71d6247aa734c68908d214fc8528e92957b145c5084ab5a416402c2ac4a698b9e249a309cfad21d90cc615992a8834b2af49868a6926322ad498d8b8f034a2d3459e8a9b0a2611a478987d90f6e39a44b041a5863a2af4986931914d24c6c5c78557156a19e42ff931d0a6244e496381a50a262abc5958a51129e03f40fa8a1303de337a0d2d317171e1f643ff86f5263e1bfc3b488291cea2cac5288a8f129e4c4436682b306620ccc25a80fd0c26446c16082d5034a07bc8d5531d8bfe40ec98e931f863a394298ecb2b14a22c2c30092d9129d4c6e55a8b4116a22dbc52f8a9f08d214dc28986010fb21edc73489648fdb0acc34887eca63329a4876c31d026614ac983867508da43b453f5313824205a2841d0831d254b1e84a810d003a0afc53f508fa11e177a55ed3130a3a4b045348ab5063a4c6c55e92c7171e0c743ec8e5110522cf46a693190da14b1e5b792c716812af65a88b2b171e1a2437a832506562af4547531b959e2b4c7288ac4a513144c40b8e810fb220a434486d11e7613a4192812105620c42861c513096a430c6fa46d38a721f643698829211d35ce3ff8e8f0f5a4a22369c5390a261f6440b88291d021f8436990db0bbe0c946b95319864a2af454d5089a11215ca98bc6890d162a12524c53914914c566a68e919d22487280cc5390a7a24fa73cc31d02d24064049818b1cf14c4e53491bfa37e4c1a863d0c714fd01de03b850ca61f12a457153078a5604cc18e90430a1e2e5c88852f796462c0434492f6a37f11b48df503b8a36144c5854e839d0640ea97ac6b10d5e2d32959c0b102dd48261438e86a2fb1d7438845af83fe16ba805ce870886482a3cfc79f094137ee21d855894d30c7480585cf258249345348dfb14b62a6c57a8b1f0a3a1134159853124121ac45a6813308da3a8c59e850f0a6a154c2588c190ae203648be52098ffe39d490e90a183de287a6fdca690b9e147492686af24124b04959844d1bf64bd49838531129e04cc23690a10a1e129c88a5307a5822c2c90690a0a5eb1abc2268dfb103a1f141f78df512854ace35792c125ea20743e292b3158a42842588abaa5670fbc6fa8abaa4134b045208a6f0a3a4822956c1211e7543a6298813321d1407e29a901f241529a62e7924d14d148263ff8e7515c34874563c1ef13f929a628d847925824ab45708a6915d22d344a7844d0d5e2b1a570c51b25821ac49838ae124121134959896095c324a45708a6ea60f146c5559209159d2b1e28d8dfa94d3246c5638a6925fb039491452f5889a2aaa978c13321c14b7e48392dd81fa292a965c69321454ab618e81330a5646fc87690430a1e29fc2a98555057e0fec9569018a58f11a470452c18bfe3c4a940ca79126e03f458050ed80260074940503f82d205ac01b80f295c30acc8764927a07e2b842578926a05b14ac099902d0a194af63579312a0031a0c80052b781a20432959c4c125f94aae3cf8df4a547069c97a86b8a53f10ec77f52879d0213c2941c1a7223540fe25584c5128112f625e903f1cb54a060798f20a4e70e7c22684bd24df3a6c8e051bf826614ac18e91bea4cf3c84930c03b02d9497e23485371cd143b607290ed2075496e731925785b60c3a92ad1110a1d41f618a907d0621494e00e802108ed402e7d681332015494607292b2a37f19d423a8a7f002646fa926c34f1579490e045855ea47f1f6441486cc9f5b0d0c7d650a18fb21f4c099852b063a42842b8819b0a6a05ac9078c210a192dce35686af16e548ee21d83fa853b1a94884881101b21e1414e8168a4730e7c72d522d826614ac18e81e7202603643c28f2102d2004c0cd8a7f06c219d4192850f24360c4a912c0e5207548562639218a4070c7490152138a6a1b828fdc31d23f5484635887ff1cea487401582b3103a1f1470b859b001b1ac470e87ed1c1a05fc2cc80c10019482623383ef0f5f12f41cf844d090210543ce87aea40f1a1479346f189860e7c37891c0801b048c38e800ca4072984095812f24053c860b48f2102d9480e8458e630d3630ca8fdca6102560d3c97c915523f318a42ac50d3a01a194c86951f38a3a2b6a55ac6af1569195680987650caa0b0286dc46721b52c6e58d84cd1279474e159868505a146fe07990e0a3470a4c1af4b97811a2e5a8cac061216d4616835830e96332c6490192c1127647245834b1996324bc48c251938a7a39ea58ccaff163212dc56d518595e212ac59b4aa18cfe1a143408aa0a2cb042c174500b8d260d0c7568e8708861564046900aa2833bfc894c43b087a4a4a888c43b0abd438618e90190622062c0b450b786220c4c031906aa12701840318312a0d70af415f8022a0b714747475057863a39e418980891842071c0b54fad86260c44031866f1f59) (ReplayFast.packedGroup 6 0x3a606f8077034a2d749748b1481bf01dc5ad86af14aa18040d28b5d22d22cca03bc1a500ee2db419380df0a26146c5a680e9163d0c9e2598b3c81bf01dc59e81a500ee2db434180df01d24bd4789900c81d3069403b8b6d20fa1f9a06fc1a500ee2db406f8b6f0cfe2c7c18e8b3d08ca14f407482b7064e38645a6432781d20adc03b8b1f167a119406f8b6f034a2db418e81330a560c44192882d14c63afa074c1a500ee2db452d8a9b2142465a03bc51d00ee11ec2ff82b70cde0ac433a80e9205a29a42b386af0baa0c9c2ef867f171e1a9423486af100e20143df87e30ff6381c6fa85db0bae423a23dc51d08f5177e8538a848acf12cc2b345d58d5e294430090a7151d0c9e3578a5f0c022d9a03bc0e9064e01dc2ef82b70baa17fc36945d58d5e266c81d88010c0229145168a5f1496294423290530baa415a400c7d916aa20a425f8a7916462acc8a98b0a80ef0c9c074831d00ee11ec35b851310021f9c5a88b2b0cfe12cc3528807100a1f8c7038deb0da22d2c192869d130d200628d831d133640ec5918b01026619fc92e447b864e03a418e847b0fce20043008a5f14962944524867f09663eaa400c47b0fce0c9c07486af063a4ac45958e511681159e266894288f70c9c07486af063a266c23d85670c02291452f8a4b14a2119433f8a491c31159e80691ed254111ee074899b064e0c74099852b06220c9423d8601148a297c525908114c620b223dc31d02660c441928327260e118c18a852b01d2266c357881d25ee1ec424180d902d22a5c0cd88011da901de19380e900ee1f9c23d8aaf0a262b145a890c7165511ee03b87e7064e03a4357831d0ace18045168a5f1496294429e84b308d211ec6ff45678fb24ac44148b2b16822aec8a98a8480ef0c9c074899b00ee146c5918ab30ace29e203bc0e913360c9c357831d00ee2d543008a45145a297c5258a5108ca37fc29e847a96ab429c8f68a9e93374ba495346d3856e19d4298851d0d5e4ac429d8a84864f2d542ff83268a770acc4cd90a6864f147407486af0fb2201c9588a851c3e250a074c1a514ba180418e80e916e20c9c33a93071ca22d3a193c1a501d22dc452e86010da61abc18e87e7169e446429c8c7d167d03a60d28a5d0c021abc18e80e91f5a04840998b4f223214ea074c1a5167e3d740d28a5d0c021abc82d91190cde205c7408b4f11c23cec0748121064d3d760d286af14ba180482d9119169e0c743578601102e3a040748f5d167d416e369853108da04cc3f390430a1e0ac482d507d8a620adc15886750266410c287843b20fa036488486830d0a2a2286fce710705266e253899b0919431e25985668f870c9486f45dd8bba1f0c2794a69863a0d0c7d68a691d5940b618e81332059416e2a9907d01b2416a83ec531183131f6234881d258a1f141928c7d09e1400629f847a9f5711a470c4f5d98fa3cea758c7a70e69386623d86a496e7119c23dc807100a1efc703847b09e1209633f8824964f14f48d64077863a04cc295907d172e01da400c53522351fb61a7869b1d611f9e099831d062219ec2368ea3260e1b6486347e18bfa44e2369c0df034a0c745b98b7116ba29745908b6d0a3618043f08675056219cc15e82b7153a1a2c3ec88290fda2d3c23387e71eba1b4a3f6ca9d0d162db418e81330a56410c287853526221b345b4860b25da2c9a3f0c1a501be2dcc5b88b5d16422db452e86010a360c743ec88290fc22d3c3f386d30bae4a2459f47e1863a04cc18883250dcb1b4459f46539cc604ac61945df8cea4c1a2cdc74b0ef90a7628d853921b63c543f840df81be0a7458a8a5516b618043578b330a42408a14ec0df063a0a747d6812102664bd42cd86532582177a329d2030539177e25f85df151e400454245dfa076429a2cdc31d053a3eb4099903b25ea048458f8a451616180440e87c50fc10a7606f859b0a360a7452d86af14964b04811429d81be166c25f851b063a1b9414e92f50bbe194c5aa8a9a8ca712fc28d92c1214d177e97a84bf0a3618043f6834f0d36298452b81210432408c80686510ca6177c59547ed8a36180425f90a70caa07bc4fa429d863a04cc2958a610fda2cf454d86831bfe0acc403829d0eba487411c922c8fdb1abc30090a722d22a12372c51b159e1abc30090231575166e28e8a45163e1804357831d257a1f142cd8b0b0dca29e453081210fc33cec58046e5963e1abc52286010ffe39d45ca921c8b370c740998a611602200453c40df834a0c745ae8a5d16422db428d86af0c02037c7d6812102662d3c29dce191e762cfa06fc1a514ba2db430086af16ba146c18e881d0f8a037c5a7853b14c24ab459f453b94ba2db428d80df169e119c07486af0c022a7415991210eda2da2193c31d1f5503a656886010d5e1b9206fc6af0a3618043ec877d103a1f5c3d887ff15a2237c46e831d026614ac5308b3f153a12a42328d170fda036407480df0b32166c0b486e903360d842b98365064e0ca429d82950df91b961928e21052628822efd2bd102e1f143f084f10bbe14d430586e4a1b3029c1368ecca0af1a148ce4b55863a298409991fa94d31b7c09591f88c271a4407e86128f3f18ac7388d050131184e3cf84f0834b06945ad8a550d5e1804534930d15260acc3098b470a2e2d52816cfad260d2d563ff8e751822)) (q (ReplayFast.packedGroup 6 0x3ba9a7c52d0cf644e29a6c01f00220ea29a5c197021d4d160cd852d006a4d1405a859309a2013a9a4c05b00b2304a638c423085a31c29a3c11317e53b3e02d826704623b3a9a2c19b0a5a00d41ef804d07c6164a1f3c0b507cd4d0e0588189038d27564c8897703fe27529a0c1df05060822079c03101e54cfe05881c6932f10e41c983c283fb001400581fc923324640d381a311d5246648c819f132d4cf61c7923aa67710bc30e53398086011416a41678c12059a99bc5270a96142a99ac28b041d45fe072917ea667039c2919130a0cb14dc83251f18a5a11648f8533188760fe2997cdfd0915236646c86230be54cb61fb8508a65714643ec53298a4a4a127a8c31f1ea136960208da49cfb1a2c73e87f0a64f08a4110800c9dd3061c03080b91dd105660ac813aa64b3b041065323883e12648b35321816a3de60cc8f78a63f02c42c9531d80c60a0c04c531b818205cc0924fa583063e9298cc6210be9476629491d88f271eac3c953178a563e9a986d0eb1a2d4c1e3048e4aa4270c9490952f78b3a4072978c6891cfa1b42976c1330cea0c425c5c51b1715401e337866d0266410c18e9006a5d314ac97852c782664b1618e8310a57b17bc1fd52ad8a3a1f62954c3ad00194a9e320837ea543039c880528b899a48b2944d29d1d7e397280bc31b202d4a1e80e822715814076303901ca13709b484d433b82fa0cea05fc113017d368e3028da294d314ac5345085863642120b1c0ab02c504c62958130a0f314a483c44e98d6213a2080c04302013fa60bb8fe8a337010c8cd40bf82ea02fa752c0331d492796847800c92b3256411dc6b3047608f44f249598fb21ffc3be8e7512b20d92153c2a705420262377ca970d061bba8cec527233949ae1a1837f054e3eb292ec6930dba0a34905524d8062013231bc6990c6e1b7a91cc521247149162a8858ea4831b7c14380770626034c09d5231837a46fa813d0270d4548b60709108a05318a481452118c520262901c54f1fa147ee1bd91f3850242ca8dfc349068e02628d5c1bd06fd46762a5858ea06b0c6481a51958346147c2b951658a721fc2124d08b067a09241bf4fbf80da491225ec51b0979023e18e806100c602340478fbf2329279e28a89e69fcf0c840dd8fe6890b119c24251538a6a1632890c52123e5447e28e92b0a23b0224920511b83160592883c023025e42da876c6250be941a68348360a11f0c745b34da38c3e17d23d7c6030ffd1056030806306290bc6226851b0f5e105432b82f09a93368c88f8d489b9336e46e386cb1b913696032908e9ab315747358d4f83320c4262fcd4f1b4a317c11a8d589a9f353c118823718a5353e62082331a9d33a6019804e826304c467450dd8abe1432157c097055d431e01a804ea14b0c943fb4edb81263b6a157c08b055d4286298913898d331a46eb840f1b893fd600e8ff4a11f0e3c01150818c321de43bb507d8206000437c40bf817e040a83dc2a904c5416e31f8592a0b30e641fc4fdd85de3f741754b2fa20e2cbc29e8b48a0a70a24105503b8c9a39461468638825304a40b4818901ad390e3459058962314ac5884ddd9b7a376c3658ddc962311d40988b111bcb48ec2874b118a56394428583fb0262390a0d2c1a51bca2c42816c12d0a1540ae33f90dd2065167e2cf86ce85731a7415c8676a033180c123421583de08527d5c0d10ced0ae615c8faa9f77022404586389f570aec0114f5d886a1182584d26b1611248648b892096132bfc29f8b089e6b40644a6853f12813c4e492920c92a7254c76ac53712953b0e29e853914113afe3b5882a9d2314bc7d34e798192032c33b49a181ca2682733c2bb05d5394629585089c333a4494e4deb83fe3972676c1d10e8d33a623a850a98fb0c048b2429d86560a725cbc60706462d9e29786c6957f48c48cc4ab986561fca556c33f1f7524864908ab8922f245c2568917098e246248bcaad0976245a490cabf095e2482521c4c3099e24c251eca3d098612b451f4a3d948612dc51e461388ce14543094a65954a299407e891496ab03f467643fda53e0ff254bc5170ffd29a6099850e94c7003418e846d026629fc010852f1d4641ec2874a498112021c1ac499f8b16164c2a781b29337115c94547fb8a7e1fea4c3c0fd19e1233e13f835891970d3c3b6482d869e4552400c32b06bd1fee2348e668fcf152c82147b7863a04ac5cb4613a50e205a250c51508ca1a4407e8613094204843db81690f564472369c4690c251b36344853f08d2429436645df8a2e148458845db863a0d4c09583108baf1aa467445d586a218ac36f453b8a9e1b8a23dc52f20561b720d2c467133d01de1a88ec3061d003603b800d0a220694253847b0a2e2d1c23681330fce418c28782bd01da4b220d2c077001a145c5a3853b0cea003428881a500ee2d7415b8a930d0a0ac488480d9119e04cc8168e788a7701dc006847b0fce3cd223dc077001a037e2908b14801b037c253807716b61abc52a8601034a2d74006867505623a3c06c92e9162a03a6298848c801b01dc5ad86af14aa180418e80e90fce2d1c0068b5f166614fc63e432792aa07b625d8b32801b01dc07487e7168e2d6c52a81a516ba00348fd8a92801b1abc30086b90eca205c74087ff0a622334465813d0d0a0acc29d8e8f0582118c0f681f10019) (ReplayFast.packedGroup 6 0x2fac0098f0504fa172c1054f0596ee2fb413b85ab039a081c5f982cd06f22fd413f873f831641b20e3c0b1009202c47158bf71fa610b400a803317d6071c5f691d500a22ffc1e283e922ce2ff43c4878b014e3be43d18451174e15a4600818d087648ec98e85d321322fba0e3c2130b7216ac3c78ed922c5070605881c11e0a2ff20e0cc03016206245bb81c117e238cc00781c7012e41b41bc8bf2838f3d8c7b48bed0e7e2fba0e0cc03085a3f4c0588e2b17ee0e1c9db83b30f161e8c223818923aa029c5ff8f7508a22e9c2b18569038e070460091e7064210ec2ae8e6b09f205b27e9d1d517fe12647e94f93a7723e4c7e9cfd317c93e4e058849909362ffc60081c907d616047c98e3509b614c483053b9812a110c600849509362ffc5f283eb0216004402553b787960f1c5ff81c917ed4ed6143843d0bde0fec77f802109fe0eb4116429b84620a6a16fc2df17e53ca6794804ca7670b6c5f953af842634365f583851dda2ff21c2c2770b5610b40538f091f062ffc5f493ad07961e8c3d2878b0f9a0ed41db8617070a0e2c24a8d0ca757109420f8bfb17fa019499053a98ba6185a9d3c6170ba60fea9adce3d17f534362e98bfb24763002638c171021d1cfe9cf83c51fca2fdc1ee83e917f231c42d583870e7e3f945fb80b300b609dc02285ab101610b41c382c91eea2fa45f98d0d17ea01441e283e9076a4d6c5fe45b98b560e1c21683b88437073c118821a8b6716e42d953a387a645729c1c32300da05ba7c2c09920523e147e85381899e132449a50e38ade15a46924d2b8ada34aa816c603120d3d0e26384cd1629322656484bf1565305660a8c889e2337fc54f4ccd86364e8a482c8f91279239e47380e101ca260a473c90501ce239a663c52b20592f368558cc6974f2e9c666840b17f92e9e207840317f52e6e788867905523d0c17c8ba71736475487c4b9b855219e47a182f91e222e9c7ba8b9b27022e244758499092e2f145e6818d21c53d0e33c82a906023c445d38f4323aa2f2a7a1d38117123c445d393a711d63d0c7888ba70cc619a45cd82ed0932125c0c58bc5179a438e21f90e2a7034e9c9d74f119e220aa49c14f1183364e9c15582a90cf603cc35e8679060201449d48bcb1e224e029c1d3b307ce1cf47698b7fa7564e0c5bf53b38cf20c029d8c175093204129d7c67b01e54eb620f856f079611429d5c67906022f0a871c6bf055618247b38f6900be438a87cc67921f14ea633c83011711239647d80e711c94e069c088eaa74f00441558048a70319e49d39381095a2d729d3c6790cf612a42598b20878711041e153a58cf60e92004cee5233600241d953a39c9a064418749b391e603944d950378ce617b48eb49f988ce40dc277497193f2069c0cf897093f327e40ce8976a743180c12240538166014a9cfc0b300a1273603489cca73b01a40738150a73711942568482a6df0194031806106260c5c36286750a1d3236073936e983f307c646539989a23c4286ec0e103cd3ef602f80631f7941ce26891e09a07340c6a6408d81220234032806121b9105618c8414934b147c4d24c87a0e6321a611cc2319fe050c64a5397856e1052616c2b71c9930a66168c28a72b1c7409353938abe4e46293850e9b37018c030834f1b354e3e3c583b4a6b71e449ad538d80c601849c5c3190625200e4018f6f207149969328f16a7131abc2ff85250fb14e1e18d824b04fe0c540c88098a70b089c18d908504c20ad60568ee281bb0ad406e82c29217147c3ec48e99216039c474537d8cd21afc20a537b8a0a38d20e9c1cd03a60b0276bc6851d6a48725ccced714a923ae25386bd0d7e19e44a1811502324df426384cd11d62e9c5cc830105fa0b741bf80b300a23c449c048eb92864df426384cd023203649c088eb0162014439e867903764dec1808b7f07d24e0e2078bc8a70319ec58a537f8266439a9bec6790cf60394590537b8cf24de41808bc3174e06e471553798e7a3f9a9bbca6700194a5e792924897bb06ec2c649ab844e422a475c67b11d64a5c26380e113552eae2538baf175615ac2b78bdca1db199435d90eca52f19e433d8b0701ce271279ac0e5136d24c6263894291d719ec47580e71261254e79a895312b93c8e34e82f29c2b17741f78e150cb64a5a2eec5ff07de145c2ee468f8c0e16742fa41f7844e08ac0fb45af8d1e16ba10acf2304294dd60c68187208947ee1a1900b24163a1c18c91faa6e70c342f48564a3f747ec81a537180da098a9b7c5231d1d4db633d8323072d4dae1cc850108014da61a1837aa3e7110c8f94feb888610ec7f54d4f8326353a0d6c56d03594d9e33d85290d8d4d969498fb91d0d466629c9198a6bb149c297813aa65f1b04362825ea40314c4997402f805e480272cc03f0915368e303822706260c3c33980d31cb217e2680c59d1b4530569ae8d0118294d8e06380cb0a154d862988490a6bf187c7f5535d828a30529adc177014a1c0a8c1c4330781340e8c191269937162c05c858c9857148c3ec4c17982e050c09f8c2a982f305c0a28d02985330a45fc4c99802a0132646cbff1926050464f4c8b9916050464c4c29993605046464c15985204fc60a4d01828634029acc1ef14590b86107820b05c23b029abc32102d54d5621d915683bf077c7b9535389ca04ea9a8c3a9003e))) (q (q (ReplayFast.packedGroup 6 0x2fb42d58045019a2f9c02c826502fa1c0476c8325002200741648d0b040e2fbc0e6916f03ee2faa7b9c42d08524ef2786c0071e1a1a740874f0d819a0c9406880cf003a2ddc33b859d062e0b7e8b5822c84df0b7c13745c1803a082a137c01d041109961378265003a17041044ecfa0722fea2e0c26f1d9e300c13c85c09d9f09bc132801d1ee5391e8b58e63062d38a660088a58db64e4c23a856084df2fb41348bf1000e005c13293b917da09dc601843d17f609bc5fe826917e2100c7f28bf684df09dc6018007086e09ba3d1c6d70bda19da374c6dd0cd617ca276c1791c51125613b849b0b5645421efcbed0b7a432a1edc00702150e4e2d583b4805b2fe41e283930b4e16ac5f683eb21922ffc5f5802d0eb10e4e5fc8387083e0f141da878b0f461d620e7cbf717f20e1c20f804700ca0f14773800708761904601802517d202cc9dc8f631ed209fc5f68bef17ea16ac0bb938f04e10706220800705024ee400788a4832b3b9c022802517d20fac7698bf702020f1c60088671c51063e146802517d2001c059836d277648441ac417185023c32080c02517d23f4c5fd843b00ca001c0808bf101663d8c3208bed0b56300a080c5a702023c245f5821317da01440278089038104060128be920da04040ef828f0b4e00945f48fd317f6107c773804716ee07ac0c7817117de065460185ab21962fb20cac089087618ec2f78fbb26d61b540f2822d0636098a0c7c43b00ca107c7738047000e02640c78bed0b56300c7d9828717ea2fbc1ae8ece831f001c98e828b17de300c02d823121b105c602d82311d9904168cd83b2820702d402841019e122faa040ced91a15001e00383c5039e2fe404a808707bd001e7bb8bfd000e073c9d540079eee2ff40b88e47004a2fa40038bf5032a06440cc8be5213a300404086e917fe125c0818f930e1902060408f7717fa3b9c0e78bf9020a2fb40b88087022e2ffc1ed84ed273e2fac8b88bf0800f3ddc5fe8ee71c8e02040128be9020a2fb4022817104ea001c5f281971c523002003c10517da01147bb8bfd1dce02040b882750dfa1cec0e78bf9059a081c00384950202045c5ff40819eee2ff477381cf17f204145f6809500ba01640408bfb17ce0e4c0c7819103262f945fa8c012312125c1dd83db17fd3e4e3d387589dcf02943c64e478b4e073c5fc83dd039e2fe404a83c0839f3b9c7bb8bfd039e2f940c78be700b205c40828bed008a06245f480a5032a2fd413a819718020f1471441cf839e2ffc374c08722e5073e3c68f7717fa02940e78117020a2fb49d886e91c8d3dde1f48ee7810e0142723c2cd17e93916051878d804a2fa2374c171032a06440cc8be5213a46cc60045c1a7662fd224ac095010e0f6c1efd1c3009904160828be5010e024c024801305be0822082c1050126082400982e5810e0122082c3df0b4e00945f480870b7a17046018bf9020a045c02883eb17fd041621680871c562fdc164802517d212545fe83e9020a2fd4172861b8146192c5f84495885a0e1c05283c705ca0ed45fa878d03220664722909d1f4a30021efc08701263ddc10543b789360eda172c17104f210b4172849b1802064c5f3909d00b20402172d19b1dce016c139c00517de0ee42d390ca83af0b2410441cfa75a1e9c386411183ae07e2016c02d070e029420f80470f461e9c3c5932322ce0ed45f284950b4e3004865819717de016c0e782730dd21c0c05e82e502210706009820a820b0a2405a802517d205d49dd83df009a4c845fb801318020e1c105849b0b4e391c0824025a7822fe40e08c032182070460191d517fe00940e3c41f0c7e2ff2012c0b11c562fdc0e38bed0382300c0ef8f9322ce00943c78be51db23dd4164861aa7830f7462d461b8c3607341008213218319045f8461b9f062faa2c1c5a727822ff41418bef00b609f45f8828b1806010c13290c10df21f34396861b012e024c36486cb1802157c2b185830afe2fa45ff835d022e06ba9e0c28317de016c13e8bf10516300c0218265012e024c05384230e061bec3bc87190c2e186c2ec86c90d962fec600856109ca14145f3909d024d46260c08043059a000c37e8f010e76001c10340038002000c8c44737814e0994144828517da2fbc1c293af17d63bc439b829aa77f099413e827f17da2fd40e882cd22a3081c384915085cb05d40bb8be505ca2fd27d5c0cf1f554ef65fd899717f138a62108e28a727066436d85ef2726158283ec7a30f421c1c83e53bb801e01940428bfb009a0fa45fe83dd1fa62fe29dcc0b301313db60bb826b0df109c602d82710df909be134826f17e23db45f753b7886e1b6c2bf855ea75710742118bf917f6300c2dd8996a39703340854fd3a3963f4c5f851cb9fca42aa7e9cfd320db05d40b98be51aa22f9a7e9c1df008e017420e80a50df21e847e980a5275a2ffa7e9ced32155077e132826704d209b45f78bed03be300a719c3c717ee00d41e2804e8f130eec045804c843710ac9d58c00804b071c5f682690162011c8ea8e2b17fe2fdc1c38f831c6601445f5802507d207341098bfd083e029c99191cb0f121e3c5f38ef91db208041668bf504363c161858bee838f0704601828b0b7a082c0098e328383182c0e08be51e0a071c5f84f059fca2fdc2168fd323aa2ffc8b3878f1db202c47c080510092) (ReplayFast.packedGroup 6 0x1f45f2817b00b20f0c5fc842d02fa035c04b83c317f209bc5f685ab00fa2f940bd80bd000e09ec13f8bef17ea07449df82cd092a126440581d518022ffc39c8ee70e322ff48dd812681af0f0c5fc826f17da16ac03e8be5017a005c00380d701363b9c04c8bfd086a10c4600880317f5035e1e18bf9085a09bc5f6807d17ca05ec02c80d702fb05f45f840d780fa2f941378bed03aa2fcc1668bf507862fe4216817b04ca016402187010f9a035c2d58007236107561e18bf9085a01f45f2817b04ca016402187030f221c0476c826f17da16ac1028207275e002c0e68bf1076a2fac1e28e2c81af0f0c5fc842d04de2fb42d5807d02422f940bd80590086099405e8b7905920aec06b846305961c0478082051db212749d78207039a07543a1821685970f0c5fc807d17ca02f400b800701363b9c04c8bfd086a10c46008fef17f509be00e82cb04de39148e68bf084df0b2c219801d09d20a0c144827d17de2fd45f8826f084d13a616585c088670f0c5fc8017000e106c216841f18062ff414580b501310b2e00e82cb05124ecc104441d8db63e1a165c2cb0b4e16dc2de841d07862fe4601842d00fa2f940bd805904ca02f4780849917fe10cc8e38bf08867169c5fa85bd180616dc20e83c317f210b4091c3c317f201f45f2805902f602f41328f0109322ffc24d8c0100861c043ba86fb0e323fa419a812317d20d6c09e8f90884f0f0c5fc807d17ca01640bd80bd04ca3c0424c8bff0936300402187010eea1bec38c8fc31f3604f47f4835b1f222fa220ec3c317f2300c216807d17ca05ec02c804304ca02f400f801d000e0b241678bf11c8a08249a086fb0e02025c5f787190f9a049c27285fb08022fec2ec90390c3a3f6c60043c387ba007c00887888677022c1dd42e780fa2f9400b80071f7202ec5fa8f63059a2fb216fc7091a150b3e13e801d03ad0a7e780826f85920832100c71f0eea1d2438d873b03a20b34777820105263e6a03ec07d00220224024417d9c8a16ac8b88d0c80fb0344067801f16ee05f403e841c843f169c4cb407d843e300c19d8017000e05f404c809b00fa2fd41378bed019a2f9c13285ab085a0f0a10fc33b000e01f45fa826f17da033406880cf04ca2ddc16784270ba60a7c33b85ed206e2fbc16481d11da21ce477c821e853f0b3c0be8b77000e033406780d100fa2fd4213843317f60cec00b809901362f9c13280bd05ce0b7c1ac835b1ce22fc414f87530e3240e471444338bd617bc16f8676884f0b3c0be807d17ea0344067801f16ee39442d385c317f2109c1fd8bfa884f0cec00b800702fa026404d807d17ea09bc5f680cd17ce099421283c3878605cc3c643c380b208141648f02859f005c003817d0132026c03e8bf504de2fb402280cd17ce016406880cf04ca02f400f8b770dae1b6c33b8c0102fe0f0c5fd8427059d0cee0be80d1019e007c5bb833b083b2fe41ee85b48677005c003817d04de2fb419d8c03275e4ee45f8433b82fa01f45fa80d1019e2ddc2d9833b17de107431c863f0bde2ff45fd80251fa62fa220ec0cf01a216cc00f801d0dae1e8c7ec433b803e033406780d102fa005c003809916ee09bc5f685b30866026c03e8bf5008a2f9c02c8265017a086416f867706761b6c600817f01061c7481c8bfb078717ac1fd433b800e475c16e8bf285bf1b5c17391d6859f020c38e903882fb05f4165cee717fa009430d8be882fb01f45fa817d17e60b74638417d883609bc5f68045019a2f9c02c826501061c0438e87cd02fa300c165843908762fe42d593a901ed0b2e0668be700b2099420d826f17da0114041871d02fa300c37e878b011602f40088bfb2072300421f8bf90b560e2c1da83c5009905f605e82ca80fb03345f380bd00fa107438e817d0597110c21e8ecf180105f603e80d1019e2ddc2d98017000e026420e871d00fa07dc0668be702fa09bc5f680bd003e10cc3e582cb17f61e5c71d84e5024d0b2e00f807d0f960f0c5fc81f7019a2f9c02c826502fa09bc5f68045019e034400b8007013210cc38187990e021d2420e87730e3a0c9405e801d16ee0e2c2a282df0c722fbc36486d503a20cec77786770e8e049c16782cb0b2a18042744545808a001c5bb85d307e2139467686770bda1512676c6d50ac11f2e03e81f7019a2f9c1378bed003e005c00380990866107438e80bd18023b3c5f383fb0f2f01142e985ef0a8b33b45f744338866300421583c317f110ce00383c317f2107c5fe8433084a2fea219c45f247618842af441d80fa07dc0668be702fa09bc5f6804500b20344067826516ee020c219841f083a2fe45fd85c3132d10ce03e80cd17ce05f402c826504de2fb402281f70106005c003841b07af026405a8bfc83ef005c003809b1dce026421b8bfc80fb03345f3817d064a09bc5f680cf04ca02f400b801d000e300c0fb809b1dce02645fe8433086a10c45fc8c0117f616ac36584eb00fa1fbc3cb933b1026174c16f8bee80fb3b9c5fe8435180210c45fd84eb00fa1c743e581250a8a04f42b181a11c922fa20fbcc031e1a03345f3805904ca05f41378bed008a3dcc38087cd1db2007c0fb8c011eee16ac5fc8997077e0f5c5fd83d321522ff27bbc6cb064a09bc5f680cf019a099400e80072676174c16f8bef1f9e342a0fbcf73003e3ed45fc934b04de)) (q (ReplayFast.packedGroup 6 0x2045f683850b562fac8b1873b0eaa426c1ad8f3117e502061f580810eaa1e2c05dc41f00a23b4c027808917ee004c1e383870416169c1da4081804a2fa484d881506b62fd45f982db1ea501f61c693a28007000c1ed407b817605c2001c01f07862fe406b8be70006106c2158425180205f45fd40038f1a01ec0408c030246000c60080d3035e01f45f28265017a00440ba81c6810300440408e5717e102061e18bf901aa2fb42d58003180201ec06981af00fa2f9413293af03a2040203dc1af01aa2fb41e18bf900fa2f9413281d500f6075c60185ab23122fd413f828517e22fbc9d787371de22ff43a087911be616e45fd855b17ed01ee04b81af01aa2fb40018c0107862fe403e8be5017a01ec7738e4517fa2fc4173828104f6041c6018bef0e1616ac04041d7835e03545f6807d17ca099405e828d050e2fd45f78181059a3dc20eac1af01aa2fb40018c0101ae2f9c03e8be504ca02f42828bfb00ba07540eb8c03051a2fd40c08f5e83af075406b8be7000630042828bfb09ca06bc06a8bed07862fe403e8be504ca16ac8c490bd17ea17641428bee83ab025c0d78003180201f45f280bd00f63b9c7228bfd17e20b9c140827b020e300c5f787050f2a07520e8c1750f1906be1e18bf900fa2f9424c8bff0022395206ac0d5035e09f45f88e4500fa2f941448bf50302160a0d7c003180203541418bef0516300c02d826504fa2fc4722807d17ca010c1448bf503021c0c3cc81d50df21cb43808775012e02f400e800703a22fa41ae829f030215642b085630d9206bc07e833883ab035c5f383c317f21394282881317f5074606a828317de016c132827d17e2391403e8be500860a245fa81810e061e641458c03012e000c60080d717ce0f0c5fc81d509322ffc2c081d11c6a2fec272881283ab035413e8bf11c8a01f45f2828917ea06041418bef00b6099405e801d053d035606b8be701aa007c0088017003a2ddc104820b0b6e0ae20e8c43b26f5063e21d817d8a0a0fe2069c017000e026c7738099086a2ff2001c01d00062fb4069828903ae000c5f680d3051201f45f2818307862fe424d80d717ce099405e817d1e02016c782417d803a063a069c00317da00745fa817d01a639145f8827d031f0b2c2d3820a81a72fd40c783c317f202f403e8be502fa3e9438687910e0e000c5f681830936035c5f380d30086099400e8f0104e200145f783b90506169c091821118060bb434d86cb1175063e1e18bf9017a01f45f2817d1f4a1c343c8870700062fb40c1849b008609940c78f0104e209ca0c7c0d717ce03545bb8e4517e209f417085a7059505f60018bed059e2fc472282c900fa2f940c1801d041a160c104400380fa2f9400182cd03aa2fd2001c17d17e20f0c5fc818f180616ac0e8807d17ca060c24d8265017a0b2c0018f0083ab05f45f883c317f2063c60185ab03a214d400382c917e60db41ac929305fd07461e18bf900fa2f9405e827b04fe2fbc5fa82cd05be3e920c7c17d17e201f45f2818307862fe424d80d717ce099405e8007050207dc0918f01031e0b345f48bf506e202dc09781be8247035c5f3801f0245063e0be8bf1050207dc03e8be503060f0c5fc849b04ca02f47728f01268e0b24166818f17e905f603e8be503060f0c5fc849b04ca02f40088e45004a2fa40be81c79dca045c72a8bfe82fb016c5f780d717ce0f0c5fc807d17ca02f41858bf5059a3e943b88fec8247016c02e8bef17f610f42f78139080104067fc81fd0771035e1e18bf900fa2f94021826500b205ec0ea8bf1020239142d380d71802126c21587030f220edc1dc83c5070e431c5fb40d781ae300c1e18bf9038e035c601812317ea1b6c00b81d517e205f40038e4503a2026403e8be502f601640218265017a1bec38c812709ca3e1a091c1d517e209bc5f6807d17ca0b3409141d581ae300c00b8007050207dc9dc81d181ae300c03e8be502f601641e18bf90086099420d843d088610dc3818bfb18022ff43c881d08203035c601807d17ca05ec02c83c317f2010c1328bf11c8a07543818791020210f4221843717f630045fe81d18716126c71983b282032fc4722807d17ca05ec13280590086075438187cf04de2fb40808bf3059a2fd4164817d01ae300c090801f0022005c0038201180208140e883c317f201f45f2849b02f6007c364854709ca13ac1fc8bfa840b0f0c5fc807d17ca001c09080d718062fc40be8101059209bc5f682cd17ea2fcc1008c010936005c04c8e4502f6099402c804303aa1c0c3e786fb0e3202f400f82050d92151c27284eb17f617bc20042059f7617bc7674201802e026400f801122b2352c1b3906b114a0c520eac07d17ca09bc5f68101059a2fd41648bf102fa035c601812107862fe400f8011002e001c20d842b084a02646008bfb0db645642f781d1a0d6475a080cbf102fa0f0c5fc812317ea086c5f8812317ea391406b8c0304de2fb403e8be502f6016409083c317f2010c13280bd002e001c3808f011db2126c24c8c0117fe110c7d99159276e22945fe8bef07d60404685412382fa391409183c317f2005c003841b083e0f5a0bece4501ae300c1378bed00fa2f940bd83c317f2099405e801f000e025c146828717ea2fbc1668201084e049c215842509ca30045fd84010c66158206bc26f17da) (q (ReplayFast.packedGroup 6 0x8a088c0330221158636f85609b47108c2284d59806607e26aac593031a162a05dc6e10b1a02ec2c54d0d820210f480e4d0b807207e2682c45f0c9933b630385a3044a17d264dc31b044e3a82638c43d257930660319204904f01644134c03a6062d7a600c34317ff0c641874a3f9e920bca512c0f712b5260629289a8920728fc4818a250b6a26024d1c5211345179e33885e70a1d2bc636f91f30dc11bf602d82670df924be9618af1096a24ba5fec34300592fee5b0851f20812cde961894915ce132c59b4bf98c0629725fbc26518311e4e7f58558879f12ac72d8793079d2fd60458095037d18de1aa863697e7188436e4bf18d0e14e47494bef8eba279a5f6c4cb023d2fae37087d717d314d48ca49e78fa61df40d389e71d3d2f9e6b18db10426364a4f3d2130ae5019e03389e697cb10f41fc4bdd80be0582482c3611e5a3c5a47cc8f9120a03844dc4b798436039c4994b778a32052c39387231cea3a046f74b65993606fc2c6493b8336454a47bc8f701c23cd247bc93b01ce23da5abc0e10a4609bc32f8e8e9663489c3934b2da69a124258bd1430a110b1687582c4962304848254747819e3cf215dcb2f16ad02ee05c80ba830b06143a3428785760a1a583c0a5275927e628a89f895ff0c6c6d14adb8642341246cc60511b11fe600e87f8956f0c847df4a438a4640924f3c51f20051c162968704936702cc79441678552059a4c3c13f2635023e30293188037006c04747998c121e624adc52920610e2e0a9838a926b18149af492780ae4d22250c4af094122961a8924090cf1ac490b481388763562405c31d220d200e291913e8ff7148c6aa47f980222c42124c31f04911f3634487fa8f97146c93947a38a624b22047c00f011d1e6618f907a8f2f2494493479586323eb23c8c51521b51e3e2aa93088f1b148c55b47898a562c5a3bac319216d1dc60fa81f903b24cba100c50504011d5607780f1007e41e23a9c38f07511d1e13c8f4c86d30da43634731822e1cc2144c289041d1d0e2668e5f1d790f0e40e89e70f8a0f0c27747418a564aa239dc60926d91cde3b582d08e5f0c9474545038cea19b475685030ded1cb618c926a8e3f0f648ae471b8c4e479a38ccf19235d1c362a98fd08e171824154854520f51c260d18d028e0b134c246470389a6042c06280d123c11c062978321210e077a328c69b14c20adc1a792908c7314bc73f44f188ce43dc27880d9262518d62978bdc81f303ec07c8ede817710dc05d46258976261a30ec6e30c860dfa30dc67b20fd184e2f482e08bf71fe47d041d7863e075a2f6cdad18d608cc6da45d980d2149470782468b870c7429581331e41170618e93168b7312dc52145b79e26249c56d893509722bfa2dac0fd02350bbe17682ef05120022213c4271d5916ce18c93688b5f1f742d745838b2a194488585f48abf146c946455b8a620c740b745479ce200b22a2c1f503f218247a244e99f2e3eba24ec3e30749125631d9138886716f499a442b8d32153c31a86dc884f0df41bd91f30dbd0eee03382331a910e561ca83ba884b28141cf89fc881326cc07380e1127110060558ef487bf148c91043db8c42479a1ebc43107f10f0e2018409103d0ee60b5803702d10ede30392b8876b17fc5b74123863e048a1cdc0c702750e5e01b8efa8717031c0c3813a8237038408d917d22010e1629c90888673180c52842eb8bf210f48ab42e7965e2d9216fc133230234f49ab42db8c1244aa167c55703321db2165c607044e0c6c13042b987360ffa14fc34320150a1e873908b067a033486582f284fb187c97b427b8c4a1cba138cb3104e21a0c3428a810cfa09ce1a786de84e309c4598426f8a4609ba138c6830d02189c596426f81c64352132c01f002a03ba10dc0e501c226b2103d1c9040e131c2668afe842314dc86142098d860dea103d1c9166e47242608b06840b07f44ad893b09522522100c1931bf507f60fe92a5126907f625f91fc83ef19b433a82ec83bf0c8482341d785520dea0eac69703a3354417641cf856648b20e3c23f1f2a0b020e0c469200106be7208a3a820f0c74083419581463b320bec2d3092e1fc20b8c0fd097640aa03ac07502c9041e821810714d10566159917f100e3812091c60926cd041e6a79110820b06642af41018c0e089c2fc40d7863a19ec1cb40d58d62184a069c6730cd60baa05dc28d216902060638158805b0c841bf40258322446a004cec10415000e0168c0300062fe41ee8007a2ba001600a804e800700b4601800717e2077c7838bfd1dce00945f4800317ca05d4021841f000a2ffc1f590c71e122fdc5f583c700121bf43c580bb01aa2fb410981948013016c4338bef04260f7a002c41f02ea045c1e5849901ae0014004402d800e2fc40ef8f0717fa3b9c0128be900062f940ba8043084600b45fc808117fe045c9d6849920f902065fc8f0717fa034c5f693af0101035e08b83cb01ad00b61ee935b1e0e2ff486390aa800f00945f493bb000e00b460140079e0e2ff40128be9000e07040808bf91fa62fea016d39f1fca2fdc7838bfd004a2fa41ee8bf9005a3f4c60081cf17f5040621e82812771035e0ba84990209035620f83c71ead034e1f5802517d23f4c5fd841f238e014402780bb17e202240458013002a1e3c136820b0f9a169c9d3408197f2) (ReplayFast.packedGroup 6 0x482c5e791fb053e1a4c80787b701e2175417a867906b61b241178609260e0aa47a88e23031a3fdc04d87990d52478c084853309f61e5c6608cb51926320c0bd8336979f15445c991ab20511ede1a1938d06321e7c0d88f510f6d2f1e2a986e297270ab45c94ba5974a07ea29dc2ad054a06d4814853b01310a1e3a0869b21ce44b4143855102752eee32186e2974b0d0c5cfc76d0ba12e761a1938d005a2b6c5ce81b1200e40a436f4b9d86864e340168adb036240a43dd910d0dc619ac21a88d926ed2e4e73890290a751eee1a187bb1d5909be232826e8acb17a409d82bf0ac9267e31a85db0aa23dea3a0c54b1e1107ee0fd8adc8bb714bc4cf447b815a3bd20fdcaab08f607ec9878aec83f711ec2ed86930e82448401f8ae313fa477c23281fb21aa2c662ff8af48e8311ec2ed86790d2644845768ae313fa11940fd8af50e82382457441fb807e08048078a41064a180c0fd4aef8c42089c5c942018c42407411386730cd63f1c72682010db91eee8fc86de8bb711ec8908b19007e2bdc5768ae308ca1eec958831d0c0617fc5208af5044e295c0478a6f0b2a415a23dcaab15de11ec8ef847b135224a40ce8ae30a4643cc92887b305620acc3958a6f273a052c1a7927b148111ee2978679063a3a74349889f0a422b8c57a8afb15d20fbc49480e5095e27e492885350562176c23d4b9389221b725bac52124292bee297854b200e1e3c23d4aef95ee148490a892895bf152c97c4ac1a43e47a2539c19d06c924b67cb901c8ffb14dc38c47bb95ee2b8c8ef92468dd31a6c370835708f50c0e310854b166e0c0c7c6866d011e0c2c99b46b585664c046d946b387da24d22f5d2031ffa4a6226cc0ad02d512467e38a73011d10a6302859d126a3fac71383f900421ff21f8c66d20b214047e543a992d224a21c9c31b1c8900fe01f86ad15f10e261138ac102010e1e18e92ed14d1071635a86b31d2a1e1480941279d82418a01fc03f0d5e049c56f86b50cb22b94928892c824f049c349803f15de07143108b3715da4c3c56e41c5824e1a4c01f8aef0f76188430285c1166e4a4c29a8aed15ba26a40e28aaa83cb0c748bb41c58d6a195c0738afa824f1abc57a803f03ca2c6409380d9038a2bda093c1e5007e2bbc35786b107521b141d2812709f613e426c8b1914c22f645ea83890c4224d47e38be31f6237dc2148bd717760fc47b58392824f079401f8b1907524be470d803f15de0e9436081e50d62188436e86e909b219ac83a84ff17262f545f08be3011e2f5c5d2842f1bee0e1c060817f17760e4c7b781268753079401f8b1903ca00fc26c8b9316ea3a7401f831d23bd0e466d6932d0045079657781e50607149c2a586710cd614242f58b3683cb2bbc293854b0c421814371808f166e0c0c925403f95de07942368529007e00d424841e583ca2bbc33d846d0a5200fc248906307520e3c1c8895b0a1e152c27086931c763f1a5b2c607205d2b9e7cb86768fcf3a548ca87a3864a14d47c642bd8a6a28920f2c6af15e900fe57787e715ce1a4c06c87bb007e129c4948aab0d6a1964161875d13ce2bb201fcaef0a5211b433d848b007e2d9418e81331d4643a43d1838f057a07925b2caef0a5211b488a850f02721d52573c6930a52134c5cf47e781b22bbc294846d0f761ad43598c011c7a39cc2a587e7266e1e3c97c8d5116ca129c17d8bc7179e2e7424d81e715cd39ce57784e1222a3006577852908da256c534850f0a9604e4270875483cb42dc18a86d903c92e7e2a590ff01762cda316c62d25ed2cde2a586dc95f7120c74c919495df1ac45744aeb840217ca539c5a126611eee35786b106863c343dd854b15d6403c78687bb0a961ac43578aeb0a9e15441a1938d063219bc6008229013206f473947bb8d621eec3578aeb1e1a29cc337866b0daa1bdc10090ae94e71ac43dd86af202a2baa3ddcf0d06864e3418c85530aaa29cc3dd492f925e2cda539ce710c4218141bf88190c991eee78685550aa614d41a1938d06321ad4357864f15de29cc57d87bb20123aca539c6af15ca0d0c9c691fb125a12d417a86af125a2b94539810f01fa1aa45cf4f0d86863c3478492f9208a42541a186e324161abc3108aef15ca2bec3dd8a7309c224b407e8b9e9e1b1abc3588f8d15d53c2675686630cda0d0c371831923ea411429393b50a113c1630386c69c3718b489a473f8d62386a1b8c3710e7d3bde7d5810a9ac30c8477b4d1f9a3e35942b68d609e033a740064efb8a6a1282484c0fd05662422778c5271d393bbe29490609dcf0c748d34edf864a4b1a76cc4e507f1336625a8cd89da30acc9284a978d622a5a767c4b30e3113c628a84f09d8316048c04ea19d42357a75ec6950d553a862d58d669cff14b42c54e5f8a5a4e6272dc6751b5a395e11583149ca300fc9304e458c0e41248264e4188da380a71dc30d0ced38ce86591ea9c5b182c70c4c9d8a62124a411c82305a9321e1a7900e9847308c6434c319862050c0a08c9c9863000c09f8c30937b27244de853f13b538a6030922a9847308c0a2813f181d383e293852d08ed36be6d78c67014e31626d7c09f014236ba1c6c085009908c61188c3886770e341ea833a9837015c02e8c1a8a03140421d90589bf70c6c1874df380b6015c02e8c4e9bdf14b42494205840e08126d6c47508e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x732193c567064d166629289e28407146c7948954839b1d9c07e8e8b05aa073413a82030e721b9c2cc846b0dd504b6043812c9407148428e8a0288e3043478f847123c13cc62928f309cc314942908e609f2b039c9cd4f938a3248a27c8ca85097624427c3c6830d0a2a127bdc52511e13dde4b289110656247219bc35d066d300e1d1803d09252e3e5c78c0296731a143408a9896372c6c25f8b389ee717fc5ad41358636007c0089185216e088409a80988c7b03dc28642db810e0d240d882db005a064c31e86e2962714845894bcf8db62f3a7b8c42724060d2491890de9edf119c87d40df8a3a037a7a1cb23098e25920fecf4303f93dae51d8a389ec70bf41bd49918a4a26422a6c1b50a99264628e89909ebf29143008b1e9eaf1484292898a9e1b14847864f538a4a26727a6c52513253d1629289789c0b14944ee4b9d85522e7258bc527162d096e702825a970b148c0738b84962f19ac58b4f3f8cf60eb2055c0ab04bd3cd62a58f349e7b3e1c2c74f3586121b822b2c1930ac93cc628b89ca890312048694f2d81e2000a6ffc51714e9120632b8480957307bc8cb41959bfe20443c28ab9085e4ad4400817903293ca634282b301ca131c8844f19a202390c08992b4962f19c42a58b17166d3c4e15381bd063e0dfa787c039007a05ba1aac3550c564552732c52f1cc93c3629289729e1314b404a844325a115362a6858e818b35440624e059f46097a5ebc69b14ae398c17943578d360d5c5eb49319c0a24c45804f018bfe0fbc8ff4ec18c164552704ce091dcd37ee11383251bf53ace29386c69d472cec5ac8d17163907de0fb80089807300c5a3412d83620c84295812d1f9a4d5a742c6710a1139ce4f1806914bd30ce7318c329cdb14f45064e618a2e26b272cc087248530ce873813718651c2e18f870a9c8f19ec236867688ab115422e809886970d2c1a6809883a30adc8f581d11c8d342e12d8d0b04bd393629e8a4a9c8b115c04c4e3b97363b6a70dce59091918de36085928bf719fc28985391cc1176e23685fa885710ac31b81b30bb5382698291808f1f44b422191e68bb3144c3c743178c061762179c2b7069e4be417985511aa2042c18b801d22dd381625d84ad126d380e291923c9ba7148c28a89ca8bb714bc2ed858d0aa2114a6e0cd5105e536ce1a78ee69b5b0c9459345fb8cf617ea67cc6ad1d89336635686af16dd03160628c1e858b119407382c50905332e0d1853d1d9d324e3578a1e97ef0c6c9434ad785662b5a5cfc0d926c124ee30590a4824f049c75146f59c9e24ec37a4b2d863e3a7257dd34b19e12bae17e836695c32bb4553cb2715c51c0607e92f08ddf14d409091d88c7714e46814613837600b21b3c1bb21fa1c0431a429f97ee48ea084c1090dde184c18c83431d0e0a7c31d9366853f1a4c14f83670686403c75687bb1c6a064c7a8879486cf19ec29684d31c5e2a9c1b3837520b63a1a553ce2f1f4e191431d8e852275184e377869302121754553834f25f21db48078ae10c261c0c15b834f0d2619ec55a846d104239b408582f305c20bb2381c2b7032e064c72382f28c270adc1a786930cf6134c2a88e2f0e060bcc3098e4695c344ec06b4aa9a51e0bca553c6ef0d26042485184d30f2629bc49489a915da16d457149a78d2618848079293033218243108fc5201e124414285ea8ddf1bbc57b474186860c6434d912d0e82479a48ac6210c0a403c7c6866f0cd62bac18849099ea218847c68ccb14cd1d069b9908a8ddf1bbc08489a70e821e4c18c8909122929c65708a6e8e830d0c9c683190cf614b436387411d3a1e545388b931e1e2a96701813b07362cb2538c343063215449ba86e31fbe0dfa4d3c1090dde0d0c33d93070a220c644d3876d121200fc903803f252e29c24d3c345173d24be33d90a0922b26a4576851f125224bc86e47938e761e4a484c1090bfa186c30185ff1482080457a47938cf614c457d42cfa26e0b3c3c947fd8a6a3b3a3c7c4b30ff91c663018a408ddf24a457b89090dde04f44d386ef027a24240e181090e322aa40cf84cd0f1d1c66377819d027a24240e1892f09c234dc17d92f90a6a2bb438c8ae28f1f2aa42708aa50e321ff429a8aa725f214a43c7891492131bbc292890898cb44f427a4909821214b4377867b007e2aac57b8ba515c606743418e05201a3cfc403875d01c20b1c1d6823914811bbe48486ef134e1bbc4848511021219ec39d8afb863a3c02377c9091352227c5d286b715f61bba484cc65135204246498909125e00fc8538af6921304244848c938bfa035a484c92f007e2aac5378aed0d362422632c9a9021219ec5658ba51482180c01f8af722d22b8a2dac19f096a16d2532c0e124fd245648a8aa514ca043c66c4c61a6c61d524d3c5250a3a269a600c12b054d2f8e0db81b11c6a3064099938a97c333ec67b840319f1102e2058be1080e100c6304be19b82103c632440b98ce374c2058dc297b3099c6c24bd78aa21b825ead11521d12e9657b892909762b8a377c03f15ee2b8c3778ae892131f644f3490389a64b2a3cbc691121102ee34980bb252507ee88a895a82132b740fd831906864e345d28e8724162f3c14f8693201e1edc8fd82f50baa19e48ee810903ea1e540c993731ce20dfc0cd8ff70f2e136c62f890282130c641a1938d1d0e) (ReplayFast.packedGroup 6 0x114c2c94cf1a3b62c82484c9090c4211561a3834908aa299a527c069149d23f626684b311f9331e55891ce99172d744f081a315a1305e48384bb1495116e799845b0091078e106934103c6023a39fc4670e7d291e6788af6936f291c03489b6974b305c6458002872f19ac047407380e60e5c2c945a18bea17dc2d083f88aab155466340379f5600dc16549f78d3e27dc5d24dd18d061a0459d4da3833a052a6d0c60314bd08b6049822d1b4109be257826e86b30c3c1ac8da1861e064418a447392b6254a22dc45b0b250fde099852b08e60fdc2874097812e4afa6ced15b1f1d1cde34586cf0e6e20aa68dc6ad247d33c61cf8b20998b180c5224bcd9bd243525d3cf3916a12e1e0c18d1a968b495428542e78d62435a15dcb2f05ce0aec29b8b4496eb0e7c58a496d80d240624a8cba7179a331230ed1bf0c3925264a489510a7e25b25b0c52d1c952c466cf8d9d078e3682582c015077d0db62fa85f700ca3e5a152c2a506da08b45ff45bf837a40a21cac5bf07292bae59f8b4f0a7e2dc2572c49b1ba12a267d890b1252529f64f880fd13fd0f3e1cf83ce8a0b14742824a6d9aaa3ea2517cb41097625924fbc4cf096e250a4e1c46d03da0e3c28749958d063d6a490c5231325244e2908a788ff314846ff47399f8229e2130c06300be0982307c6092209170e28e8f268b5b3ef47b39371013114165a3851913a50ca68ca8b1116c10b4e234930081ff0ca407f82d289472bac33b447d8a0a064c77042038bfe157a0f6c46d1bca4762015c02b03da080c48984bb1511080e0f689610056131c26784bb03da1a145828ae50d46201c3ae82032206270a101c4a7220203641f28c9c83db00ac7c8802b126207b4101802b0d0a1a8c403875d1012129c9609101152e0364831894e83db00ac26784bb15c600ac0f684bb08fa1a1435188051c0e201c10186af258247c429a8d4d16821f6428b854b165511f601584bb1575080e101847d0d0a1a8c403938911e111f601584bb04061a1435188070eba16b20f6c1ed0055080e015820309461a1435188070eba4404357893708fa17fc90344a39ed60c9a101c02b04061cec26384bb0d0a1a8c4088785100a1d9c403875d05664874880811502320b541b2821313fd07b626681ec840700ac34f873b124100ae015820313ee29b425184df145d128e0158203122629b4353880f0e2a128c3008994894700ac10189130e762dd453e420380562584101802b0d0a1a84403875d1b45080e10186850d42201c3ae802b143e28ec52d42038d0a1a84403875d066200ac39d8b1e805700ac48882030056128a26fc6a7101a1d1414981ef042d128e53586a7101a1d144fa9359145a0a4c10b42038406137c353880f0e2a128c01585c30d6e48544c58601833a038408f45c3894600ac3578f57239d159e2968f3e840719ec101802b094617fc3578991239d137e0158a6a894700ac2518b7514f1128e01586090d4e201c19186af0c3617fc9568a9288e301448a4913325650e1e296902e81b7004c027402b8d0a1a7c17f86a1100e1d740158b870d0a1a84403875d243a036c8e89103120e28ec47f40db8cf6036c101c52d0759036e34f81c3183634dc1f584e0805700ac34f82ff01b6003434286a1100e1d7488080d9056620143b386af0bfe40342978b130e721fe4169810d064a33c418e85c30ace04cc1c3921b0b02483a06dc69f01b63ed41f584de81b71abc97d82030a3a2c52015c60f0d0a1a844028767100e1d74159873b00563044525890725be3a2c72182d5064a297c0ff876d14b100ae307873b001a1a1435088070eba440490e88050d3e0bfc43888ff141a00ac06d84710c020ebc2514f6b86463e62307c6850d42201c3ae860f1f422472307c6850d42201c3ae860f1ed53ed687c8aca9ed73dac4fd460f8c12247406b860f15753e86881899c8903180c290839f090133ae08790951e3e021c0c480748c1f056455945ad937e440c4a143b18b2e183c1d885ac8c0320143b3860105661d1c494832b1d15128e2cb86af0a62201c3ae8805063a44049808fa101b211a493384a3026603f44a746018b2e1abc29888070eba2024525860122023e8406c831d24ce04cc54b8b2a805700ac8cb44a38a6220143da88070eba128c2318b0d1d9233ac094c10d021e033c0944fa1900e1d744028b0d260100ae01591a09b47277c881896098373e849679223159104d600b81348a9b149c2a64703869a1c0a57cc0a71b4506b605281ac95d719bc575438986360e222f3c6c10bcd1fe600f87f88e8f042457c42e380b2306a07cc2e30e8d010e02180f882fb1a240be4fb386164dca7d7c6af20410bae17585f483ab0bd40ea479f86421e7a1b1c51f06c50b7e29582de870b144c1c24fad80be4e1a452c09311490bc61cf82f0839f1a140e743bb851e0eea7b6c0a31ed90a6e133829a9f57181c9c24e158a2e38520d6c17903593e9628f8ffe9f47424c8c240db85661d9c2d380fd1d1600ac72183250eda238a015c02b0ece0acc99c86af01b53e864ce88f1034e274a7cdc39f247247045954f998c12186a79acb3d03822d32575c6751e6a4cda39cc52125011bae28e8a928dcf129c2c9820486a30d4c1a890ac8c4b134457545678266460481f801d019229fa238c4d108e218920e6d1a520ce3e643c840db81b6)) (q (ReplayFast.packedGroup 6 0xb7e113838927162fdc21e8c0083bf466491785fa8343182c5fb408d8c0e2d82032c08d1b42288c52f81ef00ca2d7c53b81de80cb019404681a106ee0b7c04681a106ee06ec72f844486ef2c8c2908b2312ca3d0c90c41a1811a297c51181ef1b4216640d08b5f03bf19542598b40834302342cc81391ce6278c52f8a2303de368409f8b7d14ca259209fd125219a10047658ef51dde3cf209cc9e316463d0c551408d80ca04fc34e808d0272077c2664139811a1a7478b88070f7e1d7433f86ad082206847938f451e6230441588e472116439c09c859d1865068634e86b725823dac2ce893507da304432f82b11c8e439c56a8338811b02340d08a4505bf1a740efc67b064214c474e908b21ce04bc32941a18a424854483408d9e2e203c3eb854d0bfa077c0d0837701190686520934f05bd04fe032813f0aea068422284f10f250686032813f0aea3c5c403875d0cfe1ab4222860303423c9c2688f451e6207bc4b5457588221336301928526fe2c4a208c67f0d5a26243018f26827f077c33d844506ee295428e8411064214c409f928488230ddc52a851d1e2e203c3eb88070e4a1ab40d08985120e067c07084cd082215da1bbc87f06ee1534278c1bb1cbd0dde268852d0cf617f4960813f08b2397c1bb8fba888b1a7c2e842df94aa13247268e8c83bf29142908f17100e1eac48391e91495023652a8907130a25ec525406585be077c0468064866714c474e408d811a111478b88070eba19fc35683330c06170c5cc921d15250cce52a851d145a295478b88090d5a481c18c867b258204fc2ce89350c3e340429483ed1c4e4d045288de10b8d0b7e2ba844503be037c7e382de83bf0ccc2ba8a230d3e0bf40ef84f08aeb15d451146158a421f622baca050a423e3a199c333088b2a7c7da8a5e86670ccc34f844505fa077e1b381df1ac2129c2ba44458a5a19ec2224575864a209429a892f0c9247ba2a6d32913090cce16f8f17100e1d7430192851476244a16fca45145a3ca448342d5948a26149508a2c80cb0b7c032808d9446285c28e8f8e80cb0194550833280cb0b7c0328aa11e2e201c3ae867b011a1114190813f05aa28ec375928485ab3c5c4028767120e28b452c82b303fe4b7416a413f9d3a4b02046cf17100e1d74298813f011a180c4c2910314590cce54f8eb514bd04fe28885310a5204fa0d0cab10fb104fe94283390c064a1478b880f0fae20143b38e07100e1efc3ae898514aa28b452c887d17e214e48cc81ff23520acc06e82790666185416a813f09663b940d0844f0ae904fe2fd9067080a04fc7a7449589923a3216fc49514461254032869f05fa0b7c52f896513c639cc07081ef19463b2c61c44f19ed6023224ac0650a5a19ec34f82df088b1f8404642df8c4a1742046cf17100e1d749428f4d1ef6440c985406580ca2a84222808c84f70c847b1408d80ca02345018f8f1445023603282df0d3e09ec278800d0a9a023424a454d81be473c286c6b116a1125619082fd092a1742278c06501be09ec942412d9d621d62046c6050a560234096449586f60a241f58be684f71adc24a412d855a04b47f48e7104f619947e642df95420b7c222cfeb0e710b7e4d78fdf23da2c8c55189e280cb2a8434f82df05fa01940ef832506ce129c29781bb06421a7c35088070ba2111429a845923dd11163df87ab235a2c8c2788b5080cb1a7c2e88989088a0fac03244c7a50a25920dad38d06fa06d47384495998a48548164445898e4a147a14369803a04ea16fc69f0a4e0bf41b4832121fa06ec09681df1ac209fc16f918102664abc8eb83b920d50da6498869f0ba211642a6852700ca11142c0854905fa0c641c1837d21be191c9be8368888b149c34f82fd0ba211642a680650b1e06f41ec80610a1a32f428484450cce125265ec3f501ed143618c8e71155a0dea032c0f10d3e0bf465e406180c20194286473981be1ce2263ccc5098e40b239cc7390d46201c3ae8f3f14764a145114f3f9e7e29527f5ccc50d4612fc4038b990eba487439c4fe9864245da65ecca719793f7e662860314aa1e344c24fdb863a295a7ecc76f1831321e34d8c869fa70c9414791bc9b830adc6e08310938714a409c89c2882310440a84e338d360c6c1a78e3314ad0fc61f885f29fa318848aa445389a2114a7e7d391267a142a79ec52d1e79399e7338f4905d1065e0cb91d89f9b0fd42f94fcb868a1a6c2134fc78c064a127e1c1ff1869187622b861c9f8302cc1314fbf86320d0c48a4eb59d6a28ea7dec1ef1476264432a4bbb972649142a88bba8b7f06d42df4fbb8c9a164c6aa81bd04f50bae11382ea9f731b14131403b9f5600ec1654fb583de3b5a7d4c64f20a12c962928b2495532aa48b54fa1a196495a7c8c60314593e3e33f86ad1ed63c9a4bdc4b512f53dae30189ec9eb701b494d4f579a0a026279fc4bf1489116e22d9132999b1cf46664f398d86193422c85d0999b3e0412f49ef880243342c94435886e10d4371497d92fa01a44f74aef9ce23f7c5e3459b969e0fbc5b642418482166c8d146d98c121b6436d85ea872f089c1cb8aee8c67333409d46318c6618c404c4ee1a3ca00b22d6c6090b592af628e8abc9bff17fc5b64de98c0a433a142c60901120a8c142825a939f149428b89ce9bcb165c50e41899e06043c0c48f5088a7) (ReplayFast.packedGroup 6 0x3f2a0fbc6970cf207dc17447398d5a4bba0eac2b7067a075487346f5a29a0ffa377c0eb15cd1bae29880ed1ca24d821d1c0ed07464d8230fc4d31d4d065e6a881970c3d1a36262918c895712ac346468f856e405a346c4650d1a444a25ec44d097913b622b84ed0c99187e294861e8ccf0adc1a790168c5f438c6be461f88da2d12300c69b069e0742098c68f0bf218bc82c406380c62f72030c52b026201821c8c43f08821b8a0bdc17b170e33520bdc17b02fe33ca16fc2df19350a8630082a107211876010924e8c0306ec5fe4549826614ac82183b91cb51036206880a898f07d401d42fb8c160a3c17d44a3844e0d62206c22b1f450bee6768d0a857b1ca40a741cf8a7a26ea0e2c68515ae019a0b8c22704b504e648481f480cf019c0b88ab1057a1a0c79386590d5e04e45ad89df2516258209cc1c5190e00ec0b88067156207140e782bd0d063c9c35892850272278c2068b50857b00ec0338171156207140e78549250a2ccc4df8b411d2a0c9415e8b3d0d5e3c9c3b68dd0857b019c01d8171156207140e789bf0a922ccc74a8325250a3f445a041cf95762b2425992b123da1abc5698c87159d07160b88ab1007600ac39c81cf057a0bec35686b1168e272c5a881a3096607143d18ece85f73e1c55880671e4d0af60e7803b1f0e05c455880670d3e0af417d81c318362ea2206c6ad1562019c5af8037034612cc52f8ecf20361bbc7d242bd8ffe408c88f900d1cea2c5456c8a92839f3e1c0b88b33137e2a14159928b128505c601d869f02e210340e789891e62149456f89bf13be278c3418f17100a381c15e93111d263814192869d06020742206c1cf0a4a128c0b889bf0d061a8c40887850dea261447884bb09be3d120e7c17100ce073c20686831e4e1ac430e80e1098e2b7c4a7440d8c3a03844a141cfa50a26fc4f186831e4e1ac456f89ca82e305c401d86010c3e1494033840d039e00ec01592070d622594181894e881b3e1c0158a9f06061034547461f8a4a3e1c01d802b00ce2d0454282b3060618143108b2b07e21ac48069229191a129c06c91e1160118060b8852500ce4a120b8c03b094600ac4c989bf0c023cc40b883030b3105c6159832b02e23dea300c993056626fc01d802b00ce18044f192070d620c0c4e546018d5a47b4195817d102d128e39c803b15761a0c4ce8f5300ce4ca43008ad30d36128c2068ac487e319c41f846019566245c55142878a5a3a72033c6eb0c0617fc35b803b050e019c300861f167a0ed44ef8f73069e068c3fe92e68c3f0adc3338037210a405c0fe8fd28c032b3c51c820115a5019e01d82b70c0217f478b88110f0a187c32989df00ce3dca30fc6b70c3e29546658a4a8c032aec5678a39159236b480b42878dd617fc3cf82870c02199a3cfc5fd167a4b044ef8e030636186c58f46018dd617fc301879f050e187c78b880f0e2a305c300902c8f3f00ec5678287147105f6703876702f91d0625987e68dd71bac01d802b0c061d0401b8a2d1496073c8164741807600ac01b861e8dd700ec39c8f870056180c3a0879f03fa1a94402880f1022381c3eb87850f6e4ccc3758b01162a26643f38b228f6f274c4c989bf133208044f1479f8c0600ec3a0802b0eb30c6c0c847418c3e33147018a4a8e7300ec4ce8abb14d6073c48e4067856e019a37ac2b70ca51bae53c878d15250646842819117363bc20c8c1911f5619cc00a83768a931df43bf8fa90fb1019e0d1831b0cfe3c5c48290c5100e0c94147872522d6098c0908066850f0adc0c8c2cb1f56413480b9085050e00440c8813b26ba34342a483f51d09199e6438da08b671a6c1ab86211f8a16ca329d01725fe4212251c67b08da2c5c25145b386aa16cc36e46498c062952319c937073e24a230fc6031309073e25d81ce8c3b49fc32786591d6d17ae2468e1b26a2122a2e3c0e5158107b629481ec87631a341d845c38d5a1bd22d9c6090bd515de28a8b728aeb1abc780454d88862f8a14fc43b053d10a630f8428860b0c147d944f1810a3c4a276c08b1e11133628c8c64814b0294276423b8d6e08ea22ac74121cd0b3e30282ce858b148c1624391a1fa267a1b8c27f06e101860308390882304f45bc4287815a3eb20dac52918c2418a01dc03b036a0a1c1a3c78f23ce0f6c3db912c850f00ec0da869f050e182415490e5156e09ec1a4834720523e1422a86990ba10a1e0da8287001a0a1c01d81b506860c8448a4287807606d487e8287068a479c3c783570f3d0a1e01d81b50d3e0a1c87e8321179e1042143d0fd050e0d240dd83210822153c22fc2fd21bd104687e81bb064247bc22f861c850f1db4143440189862a8a16ac22715fe47d20dac03b036a059c3cc834304423d449ba8ff70c5210d453342878dc6153c2a88e711e723d8a0dac03b036a0a1c89691e70d361a7c18c908b21ce3ecc33d81fd01e2329c26e8b90850f06d401d834306322ac434f89150eda4b043ca8b3908020b540fe82871926331a200cb3925ea3c9a16ac67b06864e3418c81370a524d9c57782fd04110a1e0fe86a1100e1d747de82d4836b1a7c01d831906861db49c6828708022e4c04a82fd0369100617e85b2871319ec199406596263c9a01dc0650e7a1e6201bc2271f5600ec01b8011002a3bbc1bb86730c6641321bbc1011a1a0fe2046c67b0119))) (q (q (ReplayFast.packedGroup 6 0x361c0358041010b101c1c78d8e805305dc0ba8d8901f23382013c0a9188e002c3378675010a2ee401480271a8632b40648ea4813f02c4694800b0ce619bc0438bb9022e3bdc670409d828a0272020c00b010a08dc6a1804120d502762b08cac801702d46c880a9188e002c2078d8a8017002c19d8d8c801702a462380b11a5202746c9800b016a36443bb8d8b080e363c1c79355031e1394688814102e6027c09280bd01863d24670409f8e421e9c583409d8152311c04e8d8b016a103c6c8409d816234a40598d870152311c02b80b51b2202746c6841f008e002c04d808b006a0f8c2038d8f071e4d540c783a709ca34442448173195a261c060871d1b2e020c37c8bd8813b002c0458bb907b20e547d8400b801602d46c88d950ada1eda005c0b51b2236541ea8d8d0152311c0528d290ef209b405b8d8700ae011c05a8d910842187404d808b010e103c37c8d8b1b0a0e3c8ab826707f6174c0058ef90e921bec8a7817f19c2472c688400b8466099c1c78047043a42640e5800b1a86369423a809d013e05fc0c18d11019a338204ec78b0766126c04e8f4719c1029602b8047016a364430e80a504da02d46c880b31b0e099c6c28779016a364437cc40f18e20e3c6c5426d9b2e09b42a3c0b31b0d09b602b8047016a3644210861d013609b457c87a10df2209c0c1854687ab0f543e8c0a9188d0f461e88d928f6f02c46944779880e363a1eac0b51b22103c2038d8b1b1e0f5471e461d816a364404583c50c3a364c1e683cb1b163cbc6c6461d8c3a022c3bb83d11b151dde05a8d9101521d4e2078c468c3b0f1405a8d911b1a02a41e38c470c3a362a30bc035016a185c6c8461d806a185e20387531b1d158609e81411a22031c8dc45479a22354467044398d3628fc9054241863a0adc0998ee7062a0c9410c8240885b04cc1c9441b85fa1eda20ac97301c223ea1fcd09f183215821fac3231d390dae23380e71f3d0c1e73a8783058e08e41b242bb8ce62454183808e826b04d404c813b04424e2a156c51f01c2440c0cf87e084cb12d43e840ab9bbe2b9467a40498b22316c2c585270b2239fc29780ab16e6099407880670b9e23dc058825d009200541fc895084cb03c4033843d0b9e097447b8950815719042c5852f0d8a1b042c881f5015607646ac422989ae02ea0a1c4b91d5503060a180c100b2011c216826d01061c7476c8124843f0f1456041b789ca155a0c2c0d300190606362836b0b1d04de6b38db5046e31aa069c9ab03ea00ec0db908b0452439c18c833d0c0a034c2f7821f056e1054738813707b60ab40c289ab03ea08ac0ea835b180209940c08d8307ea186c15d43f581e223dc65542659766356c36384ff251e0de46908d6b07f209945be8948843f1934774837e8303174c164821f03010ab620a83191a9e39ac7388f56843f09e42178f590d9642020c0c2790ba60b245db86c709fe4a3c66f8181066a1ddc3bc821f085a389c6bc421f84f20adc30b821f0a8d06de0c280d321ce022c04a83f51f9204ea0c2d08b01a617bc2f889ab03ea1814114822b056e1054873833d063207542e9835b059204ac0db841b11b210e421d8431007647bc60082ad0fde06146c18d7f0c3a349a3f7cd211ad635a430ec56d16b9061613c85470fde1dcc19a818502ee34922a3c2790c32185c36585a71af225ac2d58d46855b42ec0ab8bb1227106de2a381b70131034e18c908b04560adc49a896b067a0ab4335861d01a50ab630285f306320cf4156833d0632188c845822921ce38a495342ad855a02c41bf4c0b81da37f2604c4fb0aad300651081ef14b92ff6111800c97c708647094bdd8d7237e47934ba981fa3a2c73e876b0a6a1dfc83447f18a7a2b8a168c68b05a23afc3f849a1834e2682411c2b303fe208c51d49e783fe085651d8293042925a628d80e50982279c274c75d0f5613a230ec31903b513a6161865f12d1076e15b8fa11b81059e192868e8073181418c82270552059c64d8d0b23c6187401c81dd03b613a4686917486ef18741bb4ba7a12238421c6c00f07192e560588e2a81eb0c6c11380f4971f302c1668c4685c30a2c2de82e081e705bc0b580c701e52e1e4fd81ef14712df6652811319b52de62e7913296e70f948634b61972a29125a2c73b03e92bfe33d8333863a0cca16fcaff171e2d0216ac31b06860b7c16a46fd8a2e15d204fc09f0df92c5e9298e3e95ff2e3c5d342e5821a043c00882e495df062c0c6920a95cf2b9c6728c09081e338a573c1171a62309c2078d2e923324644a0424185260902321c64326c92b663048ad895bf4d048f28160941745341fc49f393e603f45054ad98e7a3f040284ad780a229fe05a931e845b08b409d8a7e95ab09fc7434acf85124cd47434ac187820efc0458c9895471a5c3554aa19f6242c436e4a65877e3732501ccbb196e0f1c65c49af894e0d9c102431785260c5a4cfcba518520f1c6188d09186230746484999974a307c1e48c2892d7432c829830e8f6f1edc1be41cf8a72073a12dc26522bd02ae055825a922f14e474d91a49227405c6ff49058a463e52229c52d08a521fe356850c902f1d1c29c8ae890170c6c53047fd919638ca3f0ce7702a11f4679d87d120c91e8e302852d0cf61e8a3dbcf6506f51e8e22c84d11cbe3f5c7dd479f9a2e3a644bd42e9863e) (ReplayFast.packedGroup 6 0x29040658add01ca2b1c16341278196148456e40cb8e8e049c55580cb14de0cac34580b9027e26a44c0817115ee05d41108aec82eb1c6429684d30b8505c609f898101721c649428746827f049c065867b063a14c409f8af71d3a00aa09fc5310e8e049c55580cb14de0cac3c98ae309a60acc0b840cb824e2aac33d80b914820adc09f8af70d2e27f449482930e32032c4d4831d0a62035c0fa81ef1d3a090457a864715d21bd41f78d5681970a4c01f8525019504fe15b87471e2e202433f80b9148219ec01f8719043a3c9c54b89a90a3a2ba418e8aed1de2298a093c0b9050a049c537861f098e2bda093c319050a186c3028af5017229043a381090592049c57b8175135204fc2e4806915e627f40fa860d03fe07bc62293351869049e15987470d160a1405c8719007e3cac75b8517130203640938ae8850b02e45208719007e2bb428e86b90eca29c43a3803f03aa3cac57b40b9913e1d1c304828515560bec57b903d0a2200e457a80b915ba048c23a40b9850a2aac05c8a6f05f62bdc19f89a901ce227c304903d00721444159803f16323a3a19fc89f0c1240f401c8af50a2219e418d85c101ae3a442168ae915ba2bb43e08467261e1eb41d442fb850a2aac154831b0c121d1c17d8af51e2e201c3df848901ae2b742168669092e14d422b8aed0c2647bc19f83411335125e4028e070e8e3ae42bb8325258e2ba2216c60901ae2b7418d93070a2245dc2168f6f15d112263a382fb1e2e201c57a9389135110b6847845715d90bee13e8444850b02e4537874706560bec57b8ae102120d6c015848914de1d1c1d680a503d60a143398e2d20390a162448acb063610b414290168913089c33490ed08590bee3a380b914de0cac18d8609007e41c428884970912388414782fa892f1d1c05c8a6f06560c6c3048af5092e26a42e080d71d222ba456e8aed07de459478a9262892f2c6457a831b20e2144433c8747017229bc304849715da3acc23acae90aea11d224bc747065600fc4d24489817229bc4fe8747065618241598b1904fa2bcc6f5876b05f61dfc75742fb844e0c6c8428d0b03d638b467640b985f602e455542fb81a6075424440b9856e0c6c3a3849715e61a1c05c90710946144417d8af50c1a165c2848325061e08647d745098e8e00fc76242fb863602e4838851109461d1c24b8af30d0e0adc304803f044e405c1928e2105f63b1205cc2b715ee12246fd80b88947125c57982b70636182433c84a315da423c7598b190322089c82692d70957478c09d44a3863641c415b86091632089c80b904d064a128c417878506c60d7c4d4828f02ba326a251c74721722fc43058ae909fe17da24bc27d0b92122657b8af5163202e419287470cfe1a8c404880727122a5c4d48ee715d111d62e48af288af1fc43a3417589a618d431c852f03760c8433c913902ea04cc0958f6084431fc43844171975224a205cc7470636182401f87f7235a182c29a80b915560884576861b15ba05c45b387890cca2ba480e851516323caa0b8c31b0c12186c56e87470fee182c33f86a310221e14403803f135230ac1af828f1a0a05c458c4221954e1d1a05cc2b705520cf4873908b14ce45e411080b91c52115c5768e49258e205a200c0df08022c5221ccce915b10ba617a82e8885b0c6c25144078bfe43c21fdd39f1aa50f8e17c814087bf496c6e043d983d6019a1ead2510cb24b621e8ccbb0d52333a181c30307a218fc8ce43d3949e27121e8c30307a6062c87f80b120510c0e181854b0a4e0f4459b43d38606152c29386e107a319b407b85088767067c4e643a78aa610f44ad43958c6224b21a8d2ab24bd0cee294902e857b1d8c09082bc81a320841a782b7236a034421c428b9eea3c0c1bf40198516006216ccaad069600aa157c6410dc509b616c810c84cf1484879918d073e2b8a12fc2b3095509661cf83de84ab0adc55442338d0e310a09bc60d026d087629287ae8397161c2be80490c9906b61a0917883574d644fa41a9944607bc52f418fa3a22e640d18b8683071824099852b075a2984803866917361c343c492c706a2352c7ad864c82533c7c95b812882ff23dc796417582d60ee47f04173a29203ca0afc1a3228e1a9c1928beb101d05060ff800a825b0abc76d8f68824b14fc56240f98c8e3e9a077c06f04bd03361a78dc08197096453940c98a5610b2061c5c9159d03060af810b01a2123a05fc3d31d9102f648381ef11fd02962978066813f20547b68750813b0974565802e810b0c6c838406b814606a2013c2551a15002e0058d9107d2009a020c0f101de032c245400b8e7a1d4c6c5800b1c5500a6388811e804f0144005c7d1016a36442078d8b001602d46c8808b080e455c6c7400b89ca1f440058027027a02c46948145008232b2013c7b70152311c05a8d91004e3654210800b013615b40bc806b1b1203e4670840f1b1602142a187c90f9e1c1c39a80bf035632b408b80291b2502160138d950116126c24b83d11b1901ae0138d95016a364403581ad06ba151a035c0271b2a02d46c8861d025901060188e52804f009c3bb8d8a80530f8c89940278152311c0138d9307c6185a013c0a9188e02c469480b51b22021c013809d0ef1009e0548c47016a36440148085004d00a605a8d91013e02c4694800b005215bc0548c470166)) (q (ReplayFast.packedGroup 6 0x270a09bc0cb12f1043e06f85b51da22c52067cea7003a00140658137021e23fc24480f11e1a47a43d48767031225bc07e82b31d160c646418325019d06260028ea7019604dc08788ff1e1a47a43d98765091203c488082c703d61cf400180690f3227a208dcea7021a3dd414580c4821f23fc24480f112e629f44f8811b1906066c086810f018a00447aa413791fe04dc00240cb800a23fc065813789720e4a067d095019e0c42065c189026e14c40654189897a3a9c0c483210cf233dc2a5853122c241e474e866d0cea1bd43228be08a97173c2124189821a06240088cea897b23fc0028ea701fa27d2246c1f5190632a407e81aa800b0014506448b80d20ab222bc6b11f2510ae1cf868c800b172400244159aee35c41e38d7a856b10ac0fa40058b9e0012145c10d0516004415a43bf91d20384072898a876f0dd4711400592862b8c59d80051d4e0edc1df81ff218e014456082e502060224058820f1622046408a8cd6877f03844c643b796763a9c1db8ae3273e431c8a48051226633a41728103011202c410784bd077e07fc1098a83099632a21dfccb119660f3465743b7800a26fc57190c722920144899804f1582040c04381bd0022267c9ae8ad68703067c5f64367a18e44cc2494005800a172459d420985123b82002c5cf0009049e39e8f9d04c5032e19086791d3a41bc322863900190016002801d0b4e2b8c1df81270a6214bc2db83211d4e4e7c86391490872032c028913319d202d41b78289162205940ff830b18be289a0e5c1ff1509049e19084708203098c019877080e30504506401d8b9e007475e803f00e2283447f83af0972049a038c0710b9e00fc00e8ebd1c5e3a9c0808a85153e244454983af0a7a12e46e68fb11bb504062e78101003a1aac3368ebd1d4e07fc2ba800b0b6e12a4362848a82030c64104401d9d7a3a9c54c810100e200743558ebd1c5e2d6459d8b6b0a7a072c6ed8e3920f248d475141cb96762d64258839282033af40808a591d7a287408081f51d7a01c45ac85cf03de00fc6b184b11675040608081378b9e0e92080c6ab0cd604dc0e583b70a52455c08041cb826e01c475e8e2f0b9e18248c781d70552206481d413780e21cec724918e81d319e49838609231e0aa40e540718b9e4e7c0288ad7037a434200ec0e9003a3af4204836700e238bc2e7813701ca2c7209bc93912ce255c22b892a81d31aac06c866d091a123c362820880e3007435580d90cda3af40388b0301d22704070894480e33af400e80e5128900762a586ab0cde3af47538137003a0e0403889fe87031aac06c866d0a9908267f28b950705007635580d90cda153400e407183fe01c4005401d803a04f409b854b0d5619bc75e8ea700e2002c0ff841480e337dc1448bfe803b04dc35580d90cda3af4753856f0ac215dc2198df7051208348f284a9002600741c082091f160c7c038836d091a260c4da860d0bd915de2b78561026e152c35580d90cda3af47178ea7001607fc4b9870520c627542ab8ec31bb612d447f4561826e152c35580d90cda3af4753832106ce03a458a853d0952002c0ff88fb14fa12d42b0456f826e152c35580d90cda38bc2b7836701d22c54503893d096a15d22b7c1370a961aac06c866d1d7a38bc75389b912fe12340ff86c5001612a614491e506f504de7178479026e03942bb856f095115de717894a8953039409b8e2f0aee12a44ae457781ca04dc2a58e2f120215d675e8ea703fe002c144820f041a47940448013070208247c5837b1c5638c495c807118d115be1b388f8826f15bc1b384790a963af4753867901ce039447f81ff001610cc6fb8289229608348f28013003a0e041048f8b06f60db4725807111ea04dc473456f81ca250c2a580e508f23af475385cf007e16dc1d788ff03fe002c6e6843305123ec46ee456195f6376a2a5c0d90d5619b42a5854d96e6123a2a5cea714f23a9c072890d0b9e152c753803f01ce264c1b384571525152e7178ea7153d12ee073899288571cf4019870a864f3dfc57842d783de292a05cc0b909760b5c82f8a2e81730c9c4fb84bb0d5e0b5c25385ff0172019c79386831f0e374445a842a8a8f1a6c18d8a61069e295c97c81931fb21b7a25dcb3d0976258216bc931064e152c253854708da0b5a2a5c517165612ec4a745478a8e152c29285171375152e2a384bb0a4a145c4764547864e0c0c253898920c603642cc806703d649922a1c53713a109fe81480990dbe09fc326450985022b52278caef267d12f65738d3319ce044c65a44a38c12022492e82a30c5619342bd85cf1eb90b4615993150656461c10982d087a344cc1e844978c1207d2020c0410925072e2c281ca807300e4596448981ca1052242c355214512062e785ea85af41e409982d68727173c01f438f863a14c423690e9208604cc1c7923b0726499a1b5c6b106d511d628b8f6e80d705dc03540ef864603ba22dd14b15bd115e1cf84bc885b180c592426d8606269a067c0cf04d90ea628a8484867f130c24040318062116a17dc5510db10bce34d82f285d706ec2a642d78a4e3f3a142c3230b59088616b8fa0843f181c17540ff8d2203fa0bac08709e105c628f82370472275a09fc0e10a3e251a093c21f1b99032e9cf8adb00a102e60f58bdc807f049c05c803f0e321ffc73a89290172) (q (ReplayFast.packedGroup 6 0xc0c8a04225989231fc2d58c728423173c108831d1d221bfc1128521114d089628b8bd51181084618e8e9109a6094445341498292237c00284d3114e00142538211044a099c41842518a421bfa112c005094e084411287b30eca0cc412882678642148437f8e9084a307544264225800a129c07284d704cd084629182090e4e39d43d680e723ed082602c8057148506d629286fe832f3fec3e3872b148505260a48197036a21140cb8149036a231c0f488ab0412067c3c9885e841305240cb81b5118e017410888b883d303942608d12836b06d442182090a261bfc002822503d213540d841e98a26017402c822509e614d46fa8f4f000a015c26d88bb125e44b40f48852844b01643e087c70f721cac09f822511ae0a5c128805d08d214dc1a8814303aa220a14bc00500ba135445081d50531089614b85cd04490a661a88884844b08945714297878a0894128c8a101ae214a112c00500ba0d4426d81d501ae2132104c05d00b23fec3e087ad244a210a0dac8af107a06d445181d5111216d442a904f125d06d628d91e90f661d940ea8331111106c602c805d1ff637d445041978292234c0ea883f117a065c19081b50a3221620cbc8bd032e3e9c28b86fe832f22c400284a700b214440ea81b111161a4c7568535032d06c646a81d5111622c42888005094e016429f81978da620fa0a4c1b111be052441f81490cf2065c8278fe91061065e18c851f0dfe4d9c41c805900ae039c52187270f5a345c41d414983aa19e40cb847901be1bfc7f481b50292218442991931099052602c8057033e038c0a487270f5a345c0f4c2ad110d06d602c805711163c7442c419783aa0c640da8b151116065c9b388b10dfe03f40f4852510b107a602c805700b604cc8748cd304a230120dac1d5063219e40da81dda09e4d9a0dac05701be221437f82ad1fd22142067c2ad108d02b6099852b0642015402c805d00ae016c89c87890cd22e845d18b7b0876033c63880ad015e19320d8c8cd03620c641a18503117206d442f813314d2401c821855506261b7c60c82eb0bde1cb20dac05900ae147c37f93671156039c7448a4283631a4c02c805d036a07740f4851f0dfe08240d880f103aa3ab481e83bf09f613e4647420983d2147c37f8057055a1a4c02c805d06323ab481e936709f613e4078883901ce323a0f4c1d506862134424883110a61a4407e88230eda235a0eec6790642413c8bb41b5a09e19e402a8fe9036a212c18f82e926ce213442888310d263ab429a8e7b10a506d60d8851f00b2015c0ee814f036a1c9a0eec0e101ce20e20dac7ad1cea0014253805522020b0c32f8483110a0ba443b41b18a5240f20c6c52b20dd054e0d3906682370c7423683f70266041c086c6eb20d503ee1c78eee819700840fc404196b625843a189de8043008430385a30081031630381f903ba010611285f517ca17e2016c1b1005900c65c486c6803b063471b40058b92001407d801d0082031475382e50e7a031c01880fd181a2dcc7838cf7081e33ea063c5cf273e316c8bd40318e7a0ad43cc800501f6007402080c51d4e0b9401893590b9e0a2c66e913300a2316c6bb8e590936032a020c5cf1d4e1cf400e80fb06b6431c0278ce9020647142db803f0026083458880410f3202f46b8840f1881010662d8103273e1cf41e88c7b1af636dc69f8145052d007600e804116e6458464e846f01da031c1b781530ee9031e2e48041064214c433c8e9d018e01045b99161193a03b41908fd524023a9c10481e901f62ff2063cb450083031c39e80331f021dc45b98040818f043407d80051d4e046c5b980c716f206d44a9848f08c64adc14c8cdf1b0212641458d78853302f44a78e1d006e2582063cb73023604340da8ea716f2124c24786c10d8a4adc07d8031000a0074753873d1e0e0a2c14c80c705be098c642837901c2032c25a89d28533320407081ed14f50a2e1ee91c483db26f429e8542831315ac3174137973202f40cf91d0823704343498eac821b19e400e810d0d8203ec294876f076e155c8bd80fb021a14a400e918b0aad043607d848108da1dbc5b98eeb092503ee2e781030b9e2b5c62d8051273e1b0436285270b220dfc20e8d04819f2ab418840cb99a233f40898d40818f474405e93590b6a2e62062c4af096a2c52039c0f10e7a3ccc0794031800a033c47f8073097200fc2e684b501960a2c0628a170a5a00c44bc80e122021d6c50e80cf000a23fc03984b5097200fc2e68a17011a284c50f8de5018d00c64f7897911fe0384018806913d900c60188002818f1ac416940c58516033c00288ff00e612e401f84b5019614a4236907920c606241ce83a101b21d5406391010a1e07b43b083ed0f3a03144bb842d13d5031687a87a280e7032c07d80cf0fea0314086852d00e61e62086c13701f603140c480d911fe001475389f5056616d48808a110eb611a43b387b50f2e3a2c3e68535064a482c50d40fb818a0c7c09b80cb023604dc47f8005021a04dc06788ff000a3a9c0708c8301f60a6464f819f13e64d146f74299803a23fc09b80e1018a08bc1ad836f06f2330465a826b066a1dcc3ab8298818b04dc06780cb11fe00147538b79018a0384246410d81fa038464140c5a56e04347ba80c5224a123a145cea713e9062606580cf0cf214a43aa9079165a) (ReplayFast.packedGroup 6 0x199c97c82f30bd20b8413940cf804a000402c805701aa033c42a8a4311450356000814900b2015c4278a43111d033e000805900ae033c0a68209033a20e2067c8511062039468984af10a502067fd84f508d2228201ec03d000221840a4889b004a232402c805d00ae22ec23484cd033a211a01ec025118200f405488b300b2146473486cd00eb0c940d0403d8152009402c805d00b600f43f487c5010201d428c829c8103016402e88c509ee22da01ec8df00ba016c01e88da80eb2304012c14900b2015c06b811b00ea009418d81dd111e290c0738b30804b035c03a851f0dfe237c012811b0cf2052402c805d200a068c39387291cea1e0c90e836506c207ac147832524160c6c817826309f613e40b18d0680eb009408d80d700b2015c03a87630e520354040407581aa4402012c11b01ae0094067807511a9033e02b80ce8237009408d831b0292226c06b807511aa40140ee8727115a1eb40738d17117501d618d80d711be06d403a411b91be19e4181811b11160c6c08683ac8237237c06b86790a3e1bfc19d80d70a3e1bfc46f867902920c6c817810d1102221480280e70e4e1eb468b888681af0094000886106060c6c42c81dd01ad043653084fb25f1035e0a48001109e0094430830310b2237c349885112d220c206ac30301c220fa012c02500ff052444b402580fe009446f80a9200a1c8c7038679075a09f446b8687018a19cc15b901d0c164a7444640c5844e181c826901709fe0c9488585f68153000442d40818a4a053a03fc0250c0e237c18d88cd00eb149c7d3403da32200f2012c02511b60c6c35680750bfe237c000805900ae41c4293852910b21fec58a40758002147435688df00ba17fc03a88530a7a178401e4075a0824012012c31b0d5a00040a4805900ae213c44c85ff0c124d9c3fd888e8007145c27a400191be052402e8211004a035400088bd10f2147430186ff01ae228c17885cf11390006000802500b2017435880750a261bfc06b807f10e6000c442407f804a000403a85130dfe035c358807f10ee180c0d7886880ff01d428986b100b201747fd87c5103a180c43e407580b2017443d888b0a2e1bfc06b8b151ff61f0473a8a3b10d9000e301929480030354012800d0cf21a5c15b800100fe000c040914d00e902060008081061601fc06f86ff018a009418e805d00ae02a4636810d185e055c7d3410d80ba015c1ae8c5d016604b2054c08100fe037c37f831d02ba3e9a040c0810e7a0b8a040c0030cf20adc34b914d00fe0354012800d000201d62f884771041000e0018001264e0adc34b80d5004a003418e867900aa004400f840d069a04bc02a80751416026405482e280eb04bc008808b22b601d203fc5310006000415b8697063a43846a8830b05da17240ed40798d2e076a001c025001a000411582b70d2e19e402a8003181603b4377400380060c7406f86ff0e7a0b8c0ad8fa680070094006800104560adc34b80d50cf201548a685f1104239e4605847680030adc06a831d027a01e4000805700b60c547ed92d7061e01fc16e800301020e2c6f98c07184a204c62a87310d52314a001c02503ea0c7415b830f004a035403f82dd25ae015c02d873d180e30dc99f80570006016c6128113017901fe15b831d062a3f6c34b867900ba015c02d8da71896453440981551b560f5c03f88cc81ab04cc012800d07ee0c7433c805501aa1a4c8bb85e70dfe037c236810d1c8d0356012800d063a015408d80df01a9031618e8895018a224c28e80d58dfe4c5a062c0c51102225401288750a26016402e86ff01aa223c7fd87c11cea28ec43240d5863a0352062c895004a21d418e883710ca07bc06288930a2607a437f888f01ab14c47d340c5856e22546d992e911360364356851d24da1eba03fcd2b1b5100f62e488d6804b063403f8679018a009434991292282282c11382970612249a012c0c5007a063403f867900ae016c06a8225004a099c4938c55061205bc77f8a0b19361a5c467416f80fe015c001832300b610c48ad8c5102de30942b68531162a039441f42678616089c0b2915b1dfd089603f818d018a03547138057007a000c33c829705721fac1ff8eff04ce0e6421e915b11c620840b28299061a1bd434a88d71bee08944a980e516110a6602b805b18ae31543658c4c852f0b2c5fb914306ed035602c805700b64a7c73582271825031603f8057007a0634191805d00b6313c171830b044e04ac6368ab5018a456c0b78c2f0a22238c06a8c0918ed035602c805d00ae016c3658c79086e31d42b688bd053a2342062c07f00ae0174171805b189e0c2c636812b031a0c8c02a855d18ee41c47b388e302ae3174617835d112614e444a403d80fe00f406282e2807b063403f832301aa0a5c01e83ff018a05ac29892ae818b056c837403d85960fcc01e80c4852f3bfc16580211fe5035602c805700b60e2c8ad8c13044e3bfa03fc29700fe0352125d04d044e0afc1898353072901fe34986c900da0c8c117867900f201fc02a805900ba016c0c1860920e2128c1cb91411c163454683824b1a323e141a983371a39035614b83230c121cec98b88e301aa17fc46d88cd112e413415b829881ab016446688c1114e14e406a429d8bfe219a14cc059111a229c14e88c0852f05748374267a6c23bbc23783fe84a3))))) (q (q (q (ReplayFast.packedGroup 6 0x1a0c78b8b40832b1a9c0c6cc87017106160fa806682eb432c1418e630b7a18241548f5114ce34140c38e44813f2f7432786591df90006000809e82df00040ca416380023b72021c00100850576000917081070004041415b80023b32092c12515a505662a783f882af0c9413d415582aa067c0ce8ac282ab246c0d1894c829b0d5c17b40e9829a03a2080d1490201053e31f9292829b1aa4002414989b60014851407b80f64d920a3c6a9001504e62698004826b2d4402a81090237173c5a7410fa6ea45ea02ac10f00aa0424461811b00ce04e4096c06703d614145a692f501a9046e1a38a8f129e284c5a382b31c3e2cac40381590eba2c2c608873b14a1015634f810908b2015419081bb21fa14bc8f78bcf248a153c8f3845e80ab019c0f58343271a015454789cb165648743b187650f62204448286a716161e8c05c410f82360424087802b0d3e172c17c81e3151e2d2c0a08a12821f1a6c1a78d9b190e0d548aa876d25ce4b04314870325ea2d2c3408f270a3a2c4c798810f168d046e08d869f06021ff208dc3970055043e0d9845281ef12ac87340f580aa061422a40ed9da22a32075c41101be0efc06b89bb1da223b206bc93314ea26b40878afc81ab17fc5ee40cf81ca13a2056cd49077608d46a94077863201c634d869305fa016e02d86990d3612a4005837d06f602dc349807100ee075c77a81f500762da460081ff12fa30e2042c553216501de05b938d0cda15548148bc71ce101c602d866f258e016c34c869b0952002c1bd837d0d262a7418180b703361a6c34c805d150a264c4c88ecf09664ccc29a8a790dc647641d382811c51016e1bd837d271a14ec02d405d96b201dc50b405b80b60dec29a82ae80b71a4c0388a210d321a6c34984a9001601c41be819b03ae016c02e81ff146207bc0fa8d651c6a1b541c88ea080ff4c34163407186fa066c34c869b0952075c349805b00ba002c03881ff00fe2abc767407f86fa066c34c869b0952075c349805b00ba01c4005807783fe2a4a038c37d0d321a6c0eb819b0d26016c50b8abd1d9d0176349869b0d322da4038805d1432176450a4071952a1764548405d8d321a4c5b48b590bb212cc55c8a5280b712a402d8b69141e29347da8a8680b701c4542405986420d0409581ad02d205ac69e938a80af0d0c371807b22f501561ab91e7068a44b43c7869b0632422c06982b700ee30640ba8bd6807b424c09a403786aa2f5a012d2d71876194c8f180f480071ab418b40018002000c40380848007000c04280008007016c3df875d0e9600f402b802503d60b1c16080d90cbe3bbc01b805900ba000c43c402580ae000402d87bf0eba019c2988b0d00fe0c7401280551dde04cc1fb80ed015303ac8358e570045015e01e800100b619ec1ce80a900ce1e6c012805d00ae21f430184190c0a423c28e88cc81531d2c0f5803710f900f6012805b0636181c9b3803d0002016c40887850eba009405481eb0ca6019c33a82b10ce60b0c10f8b9e81531d743df82c10cbe01fe02c805d0006230202dc79b0e96009402e805700b6229c290807f10fa180c12184170fb20a3c22386ad1bd2238a03fc8a700ba01643df8ffb0e4a009402b8a431182032442d403780ae016c9d0402591b6000401b87e51012009201bc001007a0d6c015803700fe235c34e86af00b2017402d88e31e2e17fc40385e30f7e165432d8e0d11820adc7238615114d01fe02e805b0b2e17fc2f1403780fe235c01b88070fc6000401e835b0056017402d88db0b2e0d3c76085e480ff000401e835b119600aa01ec001007a01fc000803d1e2e225c05488e280ff2234342807e81530f6c38d80b91d76235a042c07f0d0622ca03fc6a3000100f644b880700fe1d2c02b805b010a19ec091852910fa0c6474e92c1007a0912042c7250002015402c805d00ae016c4538a4310b6148429581330dfe44e45bd8789015a19a45d18ba108760fdc9638c2105b2093c55b407f900e1efc3f1807f00b2016c46088db1c1a196c203407f900e01fc0f5875d01a64874446407f8076000201bc001004b02e4353400180fe0004012887c800302a401b8001033a20ca000c0370152237c02c8057000240140a6814710da146429180d910d641dc43440018e4e39d401b800110c602a48818832806f07bc14980010152015c02d823f0102067401b883481031d343c08f368003000401ec1ef10e1000646f85c9004a07d446f86970cf2000402c805d00ae016c46b803d186e30fc60790cb186a020462285ab187a173c83a40818bde0c1407b403d804a000478540378566015c02d829303de071a012c00100ba009401e8081010a033c42a885910a614dc6fa84690f8239d42a3884d243a38740f5803710b9033e01e8081004a015c06788bd0a8e2224156883c819f0524040805900ae033c44a88910a6e11a47f1819f106d033e01e808111be016402e8057019e22c423484cd033a20fa067c51900b2017480281a30e461ca47408783203e13ca042c081007a00942a380a9010200940a4808511462c5444781b10f7a4012042c05900ae290c0428727111239d4950408580b2017402b81968103237c04085110109020646f86790dfe0e1c02c805d019e1c9c3918e751d02020446f803d0d26009433c800110aa228c073910106362224452865114c2) (ReplayFast.packedGroup 6 0x409a056c02d011e1a7c042809d190e0be4056899313ba26744bc81ff042a05044c28289041a078480b40ad8f1a039c549923716b1028620089d2813b021404780df0b96042404e805b032a201c972802d011e02ac01e84010f1a057c559409d813a06544088785101e1f5c2e58109014200b404780ab010a2c5455987e713610286047809d010a172c08480ab01be44c407380a10cce2612050c195100e1eac19f409d810a023c04e8a79152612ec5c5409d810a023c2e5810901560f648cb405f863a017c036806f049604bc0958394810b00f4050805b0c421b7480781991f8a175418e809d0a5604cc3868099010a37a47f880af02d50216295808509b10276050805b015a00f42ea802d011e016c01e86210dba14d4807832501be10a459c809d0d46203c40487d7018e12fc2b884471bd20a3c8de8a39158a1ac43d740c78c922a5c5a340ad81920e5a050cc87014102ae261938081430284047802d0646060c2a340a1811e003204ec6a3013a201a047c08f007a02ac0ca880701420d541ab803d240614bc19182851596183c5cd81b301323c3c03685448157480c297830300b6188480786050dba16842a8830b07f206e4682831d09b102860508303190e4b0429092f50fb10286181809d998a2c4c3ec86b11615023e03381f5011e366c304808f06aa00f4901835706063d9c04c8d050c4e019c85f834f04a9023e181803d00b6403c9018fc50c421b742a882fb0922022484f40559326380c542403d811e015401e83030d361b2404e84c3026a1ac428a80a1095a292c5428603240d028605680c6813b031c056808f007a0c0c34d80a1013a465c7c840a1818e1814047803d0cc607ac8478066813b19548cb87f8811f031c302866b0c4217cc01e83030cc6069422c8de9011e0f849aa8f8d06e21642047c0c7007a069418186c9078a04d430286210d3219ac2f9899707da1a6c0478df7037a1a4c5b48055013a258c17e80e5095e002c4fc85ab0a6a32fc78f80aa813b031c01e81a508b237a43028621078a1a6433585f3132e1a6c0478df70d26174c02a8663013a258c17e80e51b9632e469e840f18c502762b186c91b32378c6f3842304ee18643c387a108a2028404e8c6e834b1a4c01e83030bbe1a6406386050cd618842f989970d36023c6fb81bd16d201540848a47074a0ebc6cc8bd11bce16a40d241bd8d262cfa0d2ca9d04be2cfa063c1bd0d261a6c02d8a9d007a198c56586930d36016c181869916d2031c5a981a500aa4c043ad92a113c106f6349869b00b61a645b480c7007a0c0c5a981a518021ad4349869b00b600f418185df00aa2a2c2e3896280b700b401540558d262c8434d802d005600f41818663162629e458586b11dae481c0f58cc5014a0fd4033403d807a016c01680550cfa1a94403875d0d3629e490e81eb16021efc58a802b0cd6019c31086050be60fb46fa90071615015606f803d00b61a6c0de867d26661a94403875d0f5601548038067166a264a02acf9b00a906f6233869b005a00ac33e86a5100e20243d587bf090606f430284670cfa3c6c073869b0cd618842f983ed09ea13bc6fa8535150a3d2c7c682b30f8506f6272802d00562a5c1cb8648815b19ac33780ac819b007481a40c78b2e2db2056d0170dae407202dc693007a2c843498b3f08ca1a6c54e82b30d322da433e80ad04022db435785970cc21d94950805a815b1a4c34d8a9d0566288459f8c0114ba2fe41628a3b13c239d48038a97169d016e34989e1167e11945ae869b0d32198c304831b22ee2d3c29b8b4f14422a744708b690f9638740848b6d03c624241f1403d83fa1a4c678401d86864e3418c80ad060606ec0de803d1d5a1b7c452801c807b02b40dd80c7005a0c0c02d8dff068606f44b19375063219b433786f7073604ec008801f1dc60ffc06688f702fe074401e8435075625420e8c02d16a6273c4db83d3095e2f32066c303073614b48398aa4815b031c1a18319015a44b475680cd26ea0d0c0568319225a031c20d40ad86860c6402d80ad0d36479c0e88dc10b7a0882056c0c706860c6405682eb0dbe0336066827a815b0d0c9ba8319083501c66a480ad0462316202dc07106860c6402d900e80e30dbc1ba8071201d043e358932a80ef3c940ca402d898e00b45ce8076819b0de402d40578dc2110c36f402d80ee43f40dd84c7005a015c8f7854f054e45ea02bc077098e00b415081bb21fa15fc02b402d837614bc87e8349177600b203bc4c703ba03340f48343271a0aa45338f51021e16fc03b41e986860c6421a82a908ba043c01e407780ee1eea0eec44506861db2066c34326de0c6434f807103ba1b7c17e80d321160adc06683df04463e220eec071084d073e0f689bd039e271a04fc5ff013d057694e8d4d085e0cac15987850eca1bcc1af8361243a3974051817902b9076e3018fb683af28ec8468f36838f14447d389a2836b0c7420641b1856644043cb875b0a6a1d9c39786e080d705dc135806b0e66020a0d6c6830949006e0ca88110f0a201c3d5875d098e07d4033831d1b6604cc00d8ee70a560c940d88a3d035a38248a380d903360b1c0d488250a6a152431e41b183ea019c01f8195100e1eac19f860316c22acc1208a04835b28d451b92391465068629e8494832f065440387d9250a14320cac1950d46)) (q (ReplayFast.packedGroup 6 0x44043935c809701cc02589cb033a2b12025c07300d6134c078821b0d520f1464b8bf50b12072402591c3140501ae4e5894f168e01ac050807302aa02c405b8b5101c21ab415b80c317da0e4a061c51f01c21c4438a872512161e0c09f927904760d84090926914a102de05080b10d9204d44e58b47129e132c07083810e2e1f6c5f492f8814302c403580a10d921a4c09a89cb168e14144a78a8f09962fbc88140a181622d4405089c9131e23b4159832b0e0226ea050cb51016e2a344878a8101c212d405040b780e605545a880b10ebe254c68140b180e62b12035c073158a02c45a4807300d601fa058cb4f00e600c45a8807f1396065440787d70a3e068c82e8b2a80e7030c2e980b700e602c45a78195100e1d7403381eb05820ac418c908b03b23fd411640c380e6034c5a640b780e6439c0588b4f00ce09240c380f68163075403940ab85162dcc7838a0280e701cc03fc1c5151d01ce0398b4e80fb18345b440739656253c039807f151d01ce002807309a6129c4d68a751266104403e407f9ba63b42039c005094e01cc03f894f151e16d44e5407380e600fc5408b29137624fc881819f01c21d8c38a8bec814314f434486ad0a3e067c2da897b21061f4c19287250eba251c0a882c3024208f4158916b145101fe4e48a8d129a038403ed10301fa1d8c38a811c80e700141e284d509ae04d407580d700e601f406f8005094e1ab497585fd0a664ae203ec00509aa135c06b83c5026a1ab42538a81165226ec49f82b3055a2d5c2098b8480e7001426a84d7078a04d4253807301ae03ac03e80a100fe11945468797129901fe07580d725e601fc0f78a288143037c59489bb15fa24fc06792ba80fb1b2406f8b09039e254c59580c301d901ce4ba88ff141228440618a0080d714140188197030a0c6c018819510120adc039806b01723dcc1da84e7080a17ea035c18500ce0adc035407380ce0adc096806b8d1e41341a684aa8063023c0188c87069e4b9c8aa869b0e0618a4033806b0ab2006429483ad0bb501ae1a7876d06aa321c85f82f28063019c015808f03ea0804310860706063e64129824d09da168200ccf07003200c435d864c80331afc35d8019006607d40fc81d91999006603e83eb00e6028406c806b003219e433d88f7040a19e439e8fe70601028603580310d7e19e435d8bb518021cf413140738d7a1afc33d80730d7600c435f873d04c601ac33c80e280fb316c03580310d7a1afc33c867b0d7633a48a4817304c623dc07480e280d7006403580b100621afc33c86bb024e131c180406b8cf6023c305806b0a6a028455f807d11f1028605086bd0d7e19ec674817300cd02861f5807d01d22e4403585350cf6023c30586bd157e0fa42c98b1a80d701ac03ec67b0d7a1afc079406b81420fa403e86790cf6137407480a100fa19ec047860b006202ac05b80ff17822eb45ef8bdb014e10845d78b1501ca039c42b89db00d61fca07fc67b08fe2eac58a40b781d219ec33c8205172102ae33d80ab17562c541f280b7171902ae1f28bd2814301f401f80ff236e19ec0558bdb175e028207fc0b5086e118203ec6bd0b1e0f9c2c64019803201f433c867b07d608145e5407d8c7e01f40038bc480fb2f2401f93a5078e2f0a00cc63f0d7a00641f5807d178a16ec38f8fb1002a012c2c7407d80320fac01f8bc90cf60f1c24e8bc280332f2435e85931aaa2f2c2c580b1088630645de807d178a0f2c07f803f0016172c00c407d80fa0f745e18107879a00fa07fc0b100622efc5e480a70ac6107c1e584510f4a1bb47ce829b176103a633d80f0816f12b44754031a73e03a407f80b706f200c205bc0b71c7606fa07fc0e90cf219ec7f291c707d21cf407f8379135e2f2a07fc67906022dfa074c6bd0d7e19ec07480f38e7a03ca074c67b01e219e407486bd0cf219ec05991731e0e1b9c5c840e991ee3e0403340318d7a1afc33d86bb01e200c2071cc01170500c665380308187038c3cf40a386560acc23282c30eb61d8c3ae817d0f621df424183610a46028a056c46d020d028e19587690efa20a472e8e8b01fe0d7c6a6929d04ee028c2a0816280df1a4c36187ed056e0d3c1ef406d80da01bc34782b706964134686812f1f2d009618d82b7044e009204ec08f11522c8433c8a05013a173c0618acb148a2d840fa80e915660a4c1fd808f16421aa405640e9807a001419086a91ee1030e04e803d011e2c841818b0b01862acc00284a7126e03c46538b0108d203a45b081f50362328c17a8a78818726c404e83031cc202b42538937194e067408f87110e4a1d746d19103058e048453c880b16c102b604e803d011e2c842e7810906062c2c2e48b1d16022a841d780c304da094458f83ef015a37b2061c3af16c207d46bb80ad897224da04ecb15013a0f149068b01015a29e4502808f164200f406185c9163a2a840ff83af018f051c6cf409d811e027459040ad811e2c840568ab3222e0012056c937140a023c5908679069e4be46438e870eda14d458f860b163a165c05683ad0636202c08681210bba2c2a056cb1f0d5e2c5406f8a451ebe4a8a04ec5cf0211023e04e805b032a201c042808f01be4b94056809d01724cca056c02d013a023c01e8b15156602e40af409d813a0214047802d007a02b458a8ab313622c740d186812022) (q (ReplayFast.packedGroup 6 0x15c0fa407b8912239202bc05700f60c0c3498f8300663bb42c9852d026a07e203dc05709ae33a2031c57f029d015e03182ab00c61a4c02b80051c5e05342e792031ece003c026405780c61a4c02b85790dc2480c36086c504c214241a9809880af02bc3498091012a153c02b807b0146163c0c0832317e902be26b838d0a121a4c04c83270c864912051c6090145018e3498063015e05840aa80e3020608a43709293017610dc2c78ead06360c2c5fa924d02d902ee03180af0d26058407181030dc20d4c05d4103860615440ac40e3815e055453f80af02aa038c18184d7009e02bc0aa803f18b6471489990c70206021c9c180110276267c36188f122f6298417b80ab01ca134c04e40bb8132427c90440af815e14bc12e40af815e135c8a440af8212018c05d854f0aa200140af80af01320014349848482bf29b42c941558d823ee20a3cee70085050e26080e5122d006600c8b9681eb006407a413f803239ba09ac019162d002600c8008825b00648a6412780323aca091c01922ed047600c8e64823700642b2410d80320792084c019159503fe00c82ee81fb006474e40f780324c1a079c01913c903b600c932481d7006484740e980322d9a071c019205d035e00c837281ab006489c40c380323892058c0190ced028e00c86c681432a745ae8b3f0b6a2782042cd2519fe13ac691406f802600542d2404b803201bc025802b007e021405080a30a5a2d9400c8a85096e46bc4048303008602c484780b78bfa2a5a058ca2d0606010c35880b081470214037804b0f2600c2050c01900de012c0e2833300550216037804b0056021457f81c4810b01bc042804b007e2a7c51686ad150a12dc8d78809014614b405080b1843a264a050c0190141028e25b91af101e1f5c0d08a92810b01bc025803f010a071454280190636071454f802b096e46bc4028e0700ea0a1c549407580561b4403a8b42810b1cec025407f94be468c511404b80de00fc2dc808f00fe20143b388070eba0214025822f0162028c53c8f19156502c603f88110f0a20143b38e07100e1d7448888411eee24746a6921d23a62004134821302dd012e04780850cfe1ab403f88070eba012c09e88110f0a201470380b1122221047bb8937120e24746a6921d06be1fcc919817904720a54148842f0abe058a058c08f00fe20443c288050ece201c3ae80a3156629e4721912702264402051c08f00fe201c046c521019d02160478a9f12ca3ca4591404b994e012c8808921226101fe8198f1080df131c01f807f00de019c0f5808509923b5c549408580ce07ac0168085232e2a7a042c06703d640cc403875d010a200c90e8a9314f2113409185fb0085021603381eb232e264a037c07f00de00fc0168b5f1c02203c3eb88070f561a7c042849480df01fc34f82fd25861cec81988051c0e1a7c01f83a509c637140378b74810b14d453b803f12ca10ac59184e103f60b7a03fc01900fe14bc983407f80fe00b466c806703d63b5c54d8f4d01a901fe00c831f005a00fc303808d1e0a3acc052804303d6021433f807f0de226c203fc019063e3c1405281eb011a00fc03f8ed714f102164f18b2300ff130c12c406f80320c84154860903be45dc021404ba20229e2021c06f0086012c1908085000a01fc26d853108e101fe0428043009614bc190800509a606ec0b9406f958a253c051807f00de0acc1958701165501be0378a8e814701bc547804b014614c403f894f00860acc1958b4709a62ea459540a3929e01bc03f8a8f117e2c2c07280a31655026e265803e810b173c021407f80de2a3c03f8b5100de0d6c02587931206010a03fc04316a2253c3498135161603942628b2b25b606c2037c01900fe012c0378acb14a101fe037804300962d1c528807f165602145a8873b0b92027406f8b4b089a0ebc1e74085968e2cac4a7804b13421e4c585407f8726010a037c043142608bc025806f10fe0c7415b833900e614442e7847080e707bc1498ba71c4101be6438019008608bc025806f13c9010e0258b4f00fe2d4409a80850e7601cc058868111862a3c528819506aa201c406880510121d743ef87b5190e0ce45a692f50ffe165c8a28357031a1ba42a7894f165614d404c83af132a050c1d8846b013616c424f81ad0c22074c16081f1008502c6039807f16a22a3c4658b4a80e70064025807f16a22d3c042853100e60b24050c0a1005501fe00c807300962d3c03f802b158a2a3c1958605211e2d1c5938b2a80ff2d3c03f80b10ba601cc56280b909be284a058ca5100fe2d3c05886b720bd02c600c804b0c12423c5a786c9168e14740cb407f803202c403f8b4f0d92012c05b8b0f13ca17f42908196816f006402580b100fe2d3c0ca88070d5a181484780df06721f62058cb4d00320ccc02540a1863a3a7203fc01900960c8c03f85311d3a2d3203fc073158a00640258323159618245a78b4d16162d1c01084bf044e1a3c7e98d0a80e72d3c263801911862d3c0168b51260e14440398039803200e202cc1bb0c6a18e402c8f608097012c4a74073a0be2d32025c04b00ce07ac03f89cb0e9e0652025c04b023600fa025c04b169e272c0708271099e0f64966406b80320eb2025c9cb078a01cc025806b0a5a0d9a039c0f1009601ac1e28073098a2c2a039d149009e014462d8ad7183e) (ReplayFast.packedGroup 6 0x20242ff87ff152e14840218a051f320adc531406380c600ec0f58ed713e9018e0158a1713ea005c0e2405f9dde010a02cca99159a05745b5405780861ac4032403d8e4a26c459181510d5a08f201bc0df14d632248878a38805f192425f8cc4804f0f1434983af09622a840634025873e00fa010cd3b1be1000e001802517f1000e0108003004e010a001c03713c214640108b71004a29740018ad1005e034c54e86ad012900de4b18025006e2d743c980ae806f00840018ad1007a2bac021802f01a62a7459f8319037614bc25080591642129c05a851702421b4a017cb3f006e010c2348021005d00de0108026804b0084013802516da010c01080a0804b000c56888e10071000e0128a5d0042017c021809913c20d6c0018c8b17f2043c0544003804a008402f804300062dc2012c03700d600942968b20806f026402b8037044e2784010805f00860d6c5b88b5d165e322c3848b77153a04846164025806e181c0108b710122089c04c89e100be010c1ad806304fa1df441492d50b0600941b58a9c81432cfc5758f7c81330c74010805f16e22cfc5758689006e0264749882f0f0a181407480c316b9026601b8021063a2dc405d807d8a5e03f201bc02100be010c59f8469005f2bac70e8b6c80432cfc03e804312c600845ae84b5005e276401b89e101c20264568819d056e0d3c05583d51246037459086590a5211b416187d5065101f6017802113b22d7401b896313c2038404c8ad1033a1ac413280a3056e0d3c090916b14b9008601b8963005e2784070809915a20674181802100861ac428c80dc806f258c01789e101c22a7405083030042115c021402f805e37fc053800d063a026403e803705fd01f603e802f16da0ff46ff80a7001a2cfc2cd852f063a258c3008a9d02522d52053c02f00fa010c358813d12c604742cd8b211626046c97e853525f22a72051c0f712b2275a04cc09914ba0d6c364834301ea1db400e8103153a2da48bd89e108f647940348a21180207d47e1402780fa009c4ec8b5d00be2b445b886ad13c223844b180a317f200e46ff40a381c248a44918a9d09fa251a013c02700be2b44293831901fa149c035846d00fa29744f080690a4a289460080a7053e0b1c15e850e804f2c840138b710d5a01f44f0896304de2cfa02fcb7100be028a06ece4f12460c940a58151024225648b68a5c814f01f402b40a386b601f44f088dd16ba322c4ec80a3064a0cac197832d153a0adc59f80a700ae02aa053c53d0d121ab4272890b0e723a5c68d86b90efa129c10284230eca0d9483180dd014e0364041939517f502ae03e89e101ee244c52e40a98efa02aa051c07d06b6322c5ae83610ef6381c372407d80fa00f45b88303063a060c051407d80fa00f402f8ad080fb00f40718ad0807b02a41ad803d00f902a601e832116ba14ac4b188e1015e11b4099800d0dd63c841fb80a880fb2b441908a5d12c601f40dd8a9d0566288417e8a3b06fa1d6c19287671d162cfa08ec73b13c103de35b823b24f21c9c3948e750f060b1c0b883648043258c4f080e10d6e17f4010852d01aa2b440ce806b14ba08ec0a887270e520c1a010c021004f149c0358bf88043258c0218b2113c203842fe8bf91bfe008418d8227032207ac16387630f620ea4209802702fd01f656880f715a24dfc56883210a5e238402180fd02062db436490e7067a422c15b8aeb1aa2048410c81751c2a3c8c03e40f78a5e03da08dc73f1641040e568832111c22dc405181bb01d20b6c1a18b9322f5038e05d8b5d167e1b44417878501873a7c4b140bb96ba1ab4192832b153a0adc77392c5008644640908b3f1e761f1440e8bf9012237fa05acb3f12c60c7429881bb023a439c9ab81690772095c54e80d90c260acc1928e8b233e1da2057c563015e2dc40518b210a3629740728bf907662782057c0b50d5a2fe42b18207164202bc590851b0ac6081c5fc80bb13c21ab429587d92506207c4148ad1089a0c8407e803f16da4c442e58b6881771ab448f40b58a7a2cfa057c04308ce146c1e140ab9e6e2882051c02f001902661a1801d1ea10126304857d018616140248a66812b06bc5104091864a0cac3478a9c80c70c6c09e875d2712043c5b685fd0322186c0f592751641000e5108a5d18020a4c6618a9d056e018c00189e080c71ab418e80eb0bfa145c039405f9442149c0358a5d17f230041498cc300062a7412089e080af27840708962807b0c6c3048122805f0c7401780430a5603f2017c03d005e297201ec8e10c5a017c33382d516d2116c54e82f902822882017c5170d62139418e8603167e11a4017834f153a1a44302862101d61e4c1f882bb007a02c42ca8e16805f0c7430280eb1229005e30280ea801f003c26b802f00ae15e42c08017007e134c354828b2266280c653831d02e5015e007801709ae00fc26986a92266316c055912f194d00be00784d709a60e9200bc063001f2dcc145800f0b9e316a007c693002e38c405a800f0c7e3a1c94985d51ef1005e2c986c50a5e164404c83030122005c2a78057005e18dc7178005029a1a4c2e7827f226602cc0518d050db6046a048c05723a2024404a8392814726641c940998b9e164c7178005029a4d742978057005e024401f91331332474404ac415012a35bc1e48d74812b0f2c1e68d6c8123)))) (q (q (ReplayFast.packedGroup 6 0xac020879302910076016802b006e010400e8049005e00fc0018acf004e07d45668b87159226745358a39089a01a40ff8d45219a30d2013c02f007e012401b8041005a00ac567804b004e29645ac89dd0346075a025c1ab13262a4c51681a300d2180c1498081048d009e0ff89e714aa009c5254049808200dc01589f513da25e450b848b11fd007601b802b1f7e0d0c3ca80cd003a45ec320864701ae1b7c37184fb0cde064c1b482a4808320b40178c87005a1744027801300de3e24068403981e2070c60d8ca7193d00de00185cf006300c415580508063000c304831b0b9e0404035402f8b9e000a016c5c9000500ae0078002803f113401f400d8346028a001c00d0005006e00681c6802f11b4021400d8056003418e80170712023a00bc02d003e00e4015831d0036003400b869f0c0a03a401884c703ea0be401790cb001628ac02e83eb100a20445f38e070966072c02c402f807200b401884c70d3e007c006802b05f207d418e860501d2006c59c8017006e19d4337867301da17d41f583e5027e45845f3852b005e015a01bc31d061e0d6418a8097051a04cc2d04031805a131c006802b003e00b4147831d0c0a03a400d8b3914561e4c086881100ae21fc3c28da10c0600dc4008a2c805b007c015831d001a089c01682a305520d643398641203900b61138607210a03bc06480ca803f00ac18e800d00fa00343028195100e1efc015831d056e00340698039008200c4115801f0a5604cc9638325005a14d47798060803f003400d802b0072065440387bf0082007c01890cb056e034c34f82df005a0c94962812b18f900b60ca88110f0a00b200fc19510221e1400680d300560c749cb8011003e06d416f8325005b46b40164031832a20443c288070f7e003406982b7007200ac18e8017062a0c3c090812f02660c9402180310c1617d42fb836d0ce20fb41d18ffb148a468c5594041863a4e5c15b80c9044e01b4826804325ae326c090812f1ece188c686892d0bee19c41d183ed228a3fec2798b230a722c5201cc01b088900c60ca88110f0a1fdc016c07f15a500ae016800d0056199c0c2402d80620034015802d038a006c5358a8513262a645499249101e20443eb87850e8100c6015808f030a0034181852d0062012c26880671806032a018c185005616cc006402b801a061401590e5007100ae015803113c62c8c7a19332805700ac0ca8811001a06143038227056e0c6c01889e315a60d8c7cc8b5e8063003401581850d1e0c9418d82b7044e06544088785100a381c00d8dd10c0e1fdc8d6860b19da342c147835f1576049406280fc805707140c28a8500aa2a7c0158a79100a381c18d80751f322a4a015c01b24922a6200dc01b0b96012a00dc2b700620034302801b03ea03ac033401b8d3a167405889350a022fcc1f68463032a201c3df801b1c8e010c8a2802a80371a742ce80b1126a14045f98463032a037c02085cb003500c6018800d0c0e167434e80b1009204c402d8109126a03f4033812d23c6383a024c6070092340202dc24d0646019a024c109024e09340334031801a06542ce869d0162118c018808f01be010449a85072099010640387bf00860b7c35984ee8063167434e80b108c6065440387bf1c8e010c8a28935059e0fb4015c2df09dd0036015800d030900ae018800d005602e45a086830d42201c4f1938916dd00ae006804900562d6c59e853d008100ae304800d0092277c78b8567163e148c18d802b056e049c79a404980b601ac28880a503d6027a015c06b0636012c01584590092299c49d8f5080b717fc0068ab1250900ee76f8042801b016c021803b1e2e2024006852f00d602dc079405b80763c5c4028e07001a14bc0358133098e00ac0488ee680770034297806b0062005c52f805b008602e45a086830d4220443c2803b1dce4dfc19291a315a5016e00680310a5e01ac07985fd063a336428b8077001a14bc018869f009600ac54f8459037618948f7896516823bec591400d80623364006860900c6016c01580d50e760aa4295804300ca2a7c5b78b230d0a080a032c02b0d3e055c92c405b806200340318195056e201402d8e07010601940218ee70a5604cc048c32520aa18f2041c2b700b606544038cd925c22dba032c8090646070427383ef1679018e0188b5f1e2e201c3df8b5b001a182403180d50e7614ac58a804305be11d2031cf7316be3c5c4038cd900560adc3ec805b81be02b48a2403b898e00aa018c08f00621cec006808f00621cec02d819510120c0c02192c1152d005e00b89f500ca288c01d806703d64b4a00bc017007625e40ca80d3100e4e2450f401780ca288c33f803b12f2005c28e89fb038a068c4fa9285204e3dac2ff806280cb00ec018c02d006100ee00b851d012200ec511808f00ca079c06c80fb00861ac48e7403b81220c7400b851d2066203c3eb8083008614ac0998e6d104a15cc04a8325033627ec189816b1e8200ea04ac0830086024481988051c0e20946a683251dce27d2041c0912066203c3eb88051c0e201c3df87ab10de005c2b185390bf6466483388250892113c0bb827901061c740e687931409024647e801680cb1cec7b5406382ce287a00bc01712f2285c0318195100e1d7403381eb03ea0b1c07385671409005e0318a17002e0c7450f86af032a) (ReplayFast.packedGroup 6 0x82c15b8fdc801300bc0108009128625944aa805d0a7a00546e78e3d017e460c6ea8dc7080600da00ac001002e136a004c02100122d0404e8b5f034e000426d8015004601dc0374015800214d402f80148013000426d802100120164056805d0a7a00cc00bc1b70079002600084db000a02ec01a81b70102005c02580091cce010c1848d5101fd00d600084db0042008c01a8093007900d603b803c8047008c69c81a716660174019d1c51b9d008e04c8004804300140008b3b16b2029c5b5895f1342069c29e8b1d016e026400acd391cb20142002c2e50009002e02a80ca800b00b40024007834e00a2002c005000e007400083e7006e1cf47698e5500260054106802f22e60224043808b01860a141de80350356357c01f8d5c800f1cf401981f51f020c8c2a24005800e000401180b7015600b48e2914922664e7c0288ed319d2013c1f3803d1b5e0224043808b002200dc9a985c5003a083c60a817b0186002c4ea8021008a01a46968d1f04ea084c002822f02b500d6005800100420b345c7840f0199008e017800709b60002003c02d0002026c0038023077e10240608035001607fc03d4035a29237dc08889b300e2058447340238002026c00380f101820252010cdb9007e36ea003c001018200ac1f38c5b22923b4c899912f02ca11f420540019e0e00b401b802f000200d4011804d0092011c00380c5035603241958021084a0e946dc8dc5012e019c1e08dbe809300bc0008037005e00d4011804d008e001c0d580c905ae0124168402383e63b1c7fa803301b6008a026cd6300ce041c6af8ec91ab9012629a853f009100860108e7f0b2614d40cd8d0313e900d6017802d1e0e00dc026803501ad013667480012292055456b4035820e019c0598053009a2c146df4007800e02e40504007818a2dac0628a23000e00d4044802f014202ec84b820c806b00d410780478176028201ac0c51446001e00581ff018a028405d8a9e80030004783803716e6019c08380a1017603146df8085012e034a000c02d018a00bc05080bb01ae36c406a863f000e10cc01b8dcd083e011c01f8dc51c5600d45ca80db018607e469b8dbd17ce000206bc02f0c9600dc0598053009a371400a803f14c903560178f07006e193430484971ac6007c5cc40d380ce36fc220843f1b8e37242b48b5e80f300841b340778a6e14fc5af4025804a02c2002c00500ed000e03c8002812f001404b40d1800a306a066c5d70005032e8378002819300145c340c7800a25c2062ce2f0005030e0028a488183135c00140bb8d2e000a05cc695000502de26a8002816b00144fd40b1800a2aca057c005133902b60028ac8815700140e140a9800a2472053c005159902960028a6a81471aa400140a18d56000a04fc005147102760028ad28137134c0014093968214e45994083800626c4522805520dd01fe00789b080db003c4b940638006173c04d405f800a367202bc2b7258a04843c8805680b3001455d40498092162a01bc0030b9e00da021c04300b210ec0824041803a288a01bc0371bae47146e58063218e370a01bc0411b8600dc036863280830e9401bc005000644cc65d806d09a600b403f8dcb16e6017c0209149006e319c69a81450ab6001448c805d11e501060368041010501fe0018e3d09a601b47d88a8908e63762036c07f1a6a01b46eb8117023233bc40d8cba80db0fac03f9133009e014465d8011010e042c036407f8006024c62d809909ae01fa04cc0050006316c88e933f2686062c2e681f681273ccc7ba8c5b197633bc08a83eb1bad01fe0018dd7154601fc65d8f1f19de045c7998d3480ff046408a8d351eea33ba037c02f007901ae16387610e8a085a030c01f24dd00f6863913300bd00e600282f6801f009c007800515661d7c49b400f94f200140018039162a003c4c48b011566173c49b819d00c201ac0138ca70a7e047c03e8711007a2912035c005000600e458a85cf001e26245808ab3056e24dc0138ca700c2047c34487110e1e1c9401e8e071b46291493e8e9280b70adc347806b209a1d641a691e326b900e60028b010ac600bc02d84db0071001600180050d52000c2e7800300fe024c078802d000a136c0378095a18e0f9c028804f196e32ec0458015007e0ef465c4093800600bc190807f000a136c29780f91ac101fe001800509aa01fa048c0572589023e962901700ae2d6c00e86fd16bd00a607280cf005101060208ed512b9010629f8040810b000c2e483c0808314e44a040218006173c899828b0006431c247853104b6023c002852d0386012c00e81b71e0e09740288087011639040608ed9004201040fa81b7137e47440308c81010a044c66e4021800607d400281c3017a308c01088ee811f1b1421c4041974a307c0318c288043021402080211b0213ac6874083836e3762040c0931d5101fe00286a918b6471c18c838280fb01240354077970e2e640d481ab031e18ea03ac52100ca0094243406f80ea01bc653407581b24de2037c139000501b667781131a6900fe1e3803e80d3112c01f4067879600fa032c4c5007d018e1e4803e80c312e401f405d875e00fa02dc4b1007d010e285804280b3143c02140578266010a02ac52b0085012e29480428093149c02140418336062201bc00f09e1009e04e8b22803b000c2e78693003a)) (q (ReplayFast.packedGroup 5 0x3c4015802f002200941d2800d199100060088001000a002400e800f0026037c00b8003004e2d7c26080068007004411786870006006458a81a700c60e1404140198056004400180df019e1f4c41490b9064a00640a9800a80330adc04740178022004c007801d0002274c03f89e3134226fa009c011001e002400080050212329c03f802b0022182403f831b00fa016c00d82e70bfe277a007c01d000200144788965001e00644b086fd0015003e017801112aa037c49b8925001614e4319806080030044000801d027a003c00a89648003004409e800f01ce148c000875d0f564b8c161865f090600bc01586328003000c34388290d9e00142d38009064a0002002c011002601fc0028985013e241c00ac02b002900160088005002700440098041003a297c4b28027013a06a4072829300d5004e34380030046005c05a89ed002627d40108b631c3208e42908cf8802723fc01580130d9e0234414401391fe00ac0728325028e14547b58012802f0024018802300660c9401a80e5002d00d605e890705260c7415b809117c60c3a00bc023002e0b1c3b187b1005e01d200bc031004600cc19281ef063a0adc00b809117321bf429780fd14b500ce001868704661b3c14988291056241c3ae87dd01ca0b0c163865d24e100c601180030d0e00c419280c9015203942cf40318192008c01880a50152039416387630f6200ac8d281468063008c00186ad056607fc944809f14761d940ed40238022000c0588033004600c2019c011140900c60188011198900c600880b100061ab45228a7905260c7415b823300e6145c01d402b805e0192011c1ff06564a7439b882b0cba16ba000c31b0001008605a832b13e9005e15b80911d06015a00ac523033a00a2009cd730cae19648774011805e003403c40038c16000c302802f1e0e4e7c3264003801a183450f8003005e01e2001c02f006207d44b0800d163e296c03280e503de44cc654400180060002006c0a30001002601c8000800b00340158009000a329c11780f1005e07d4008806d1446019435689790a4606740098015047208dc93b40158002028c65440138a4606741b280cf0ef9004611781f5005e00240028ca701e20a4c00891d116c2067403287131e6d00469cf8ca0801b00240028ca701e202ac0068013045e04dc0084013845e07d40f78c94801b08bc0fa80df018e2e0464a91d1001a2e62008c0ab045e07d40688c948013001447f8293194e23c40f782c70ec21d344b64005815202d465381ef058e1d8c3d880b100b2448c0574001803a000400480c1005a0012004c02d0011001600280bb00a2013c04480130022) (q (ReplayFast.packedGroup 2 0x194004800b0c12145401481a701d62d62004c00112be039450e8a5903de0b1c3b187b100e9001e0088b1c800b0004002802d13b900160008005005a257a002c01100fe0054001c001005a029a000c011000a00040588003003a02a404e8521001604240568143005e007a001c011000202c405780e70152) (ReplayFast.packedGroup 0 0xbc0168001000e0014001800112be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32503 : (runProg 6 (evenMask 217) (s32503,get4 s32503 0) p32503).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4143 := (m.poolC true [19, 35] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4165 := (m.poolC true [19, 49] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4677 := (m.poolC true [49, 52] [2] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5939 := (m.poolC false [43] [57, 60] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6219 := (m.poolC false [10, 43] [60] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6279 := (m.poolC false [12, 43] [60] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6435 := (m.poolC false [18, 43] [60] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6603 := (m.poolC false [33, 34] [60] 0 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6659 := (m.poolC false [36, 43] [60] 0 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6691 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  intro h26 h28 h30 h38 h50 h64 h68 h76 h84 h90 h93 h102 h107 h114 h116 h120 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32503 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z3841,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z938,(R Z5149 u84 84),Z938,Z938⟩,⟨Z1923,Z6898,Z1923,Z1923⟩,(R u62 Z2781 62)⟩,⟨⟨(R u7 Z309 7),Z4319,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1165 71),(R Z5473 u107 107),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2157 u58 58),Z7039,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R u57 Z3020 57)⟩,⟨⟨Z514,(R (R Z4767 u76 76) u84 84),Z514,Z514⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z5755 u50 50) u107 107) u114 114),(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2332,(R Z7297 u28 28),Z2332,Z2332⟩,Z3388⟩,⟨⟨(R u7 Z722 7),Z4925,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1657 u128 128),Z6111,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2487,Z7561,Z2487,Z2487⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3878,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u93 Z1051 93),(R (R (R Z5181 u50 50) u84 84) u114 114),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u7 Z1986 7),Z6931,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 Z2853 120)⟩,⟨⟨(R u7 Z338 7),(R Z4555 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1210,Z5502,Z1210,Z1210⟩,⟨Z2212,Z7084,Z2212,Z2212⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨Z599,(R Z4836 u76 76),Z599,Z599⟩,⟨(R u126 Z1542 126),(R (R Z5777 u50 50) u114 114),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u62 (R u38 Z2365 38) 62),Z7402,(R u62 (R u38 Z2365 38) 62),(R u62 (R u38 Z2365 38) 62)⟩,Z3449⟩,⟨⟨Z773,Z4987,Z773,Z773⟩,⟨Z1740,Z6246,Z1740,Z1740⟩,⟨(R u121 Z2550 121),Z7623,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z4025 u50 50) u76 76) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1098 u30 30),(R (R Z5252 u50 50) u114 114),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u71 Z2022 71),Z6955,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u120 (R u116 Z2911 116) 120)⟩,⟨⟨(R u1 Z392 1),(R (R Z4627 u50 50) u114 114),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z5624 u107 107),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2255,Z7141,Z2255,Z2255⟩,(R u126 Z3207 126)⟩,⟨⟨Z654,(R (R Z4869 u76 76) u107 107),Z654,Z654⟩,⟨(R u93 Z1582 93),(R (R (R Z5806 u50 50) u107 107) u114 114),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2418,Z7483,Z2418,Z2418⟩,Z3506⟩,⟨⟨(R Z806 u76 76),(R Z5024 u107 107),(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R (R Z1816 u67 67) u107 107),Z6518,(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨(R u116 Z2649 116),(R Z7742 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,Z3737⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4119,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1127,Z5308,Z1127,Z1127⟩,⟨(R Z2078 u102 102),(R Z6993 u28 28),(R Z2078 u102 102),(R Z2078 u102 102)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u26 Z452 26),(R (R Z4688 u50 50) u114 114),(R u26 Z452 26),(R u26 Z452 26)⟩,⟨Z1376,(R Z5673 u107 107),Z1376,Z1376⟩,⟨(R (R Z2293 u76 76) u107 107),(R Z7217 u28 28),(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z692,(R (R (R Z4890 u50 50) u76 76) u114 114),Z692,Z692⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5848,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2453 u107 107),(R Z7526 u28 28),(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3568⟩,⟨⟨(R u65 Z851 65),(R (R Z5045 u50 50) u114 114),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1858 116),Z6691,(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨Z2743,Z7781,Z2743,Z2743⟩,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z964 u67 67) u84 84),(R (R Z5157 u84 84) u107 107),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u38 Z1930 38),Z6906,(R u38 Z1930 38),(R u38 Z1930 38)⟩,(R u126 (R u120 Z2813 120) 126)⟩,⟨⟨(R u71 Z321 71),Z4339,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1172 71),(R Z5477 u107 107),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2177,(R Z7058 u28 28),Z2177,Z2177⟩,(R u57 Z3030 57)⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R Z4780 u76 76),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u93 Z1485 93),Z5761,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R Z2342 u125 125),Z7302,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3427⟩,⟨⟨(R u71 Z736 71),Z4953,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u1 Z1666 1),(R Z6130 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2498,(R Z7588 u28 28),Z2498,Z2498⟩,Z3644⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3882,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 Z1064 93),Z5214,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1993 7),(R Z6936 u28 28),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u120 Z2859 120)⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4568 u50 50) u114 114),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u120 Z1223 120),Z5591,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2243,Z7091,Z2243,Z2243⟩,(R u116 Z3117 116)⟩,⟨⟨Z626,(R (R (R Z4843 u50 50) u76 76) u114 114),Z626,Z626⟩,⟨Z1559,(R Z5789 u107 107),Z1559,Z1559⟩,⟨(R u126 Z2380 126),(R Z7413 u28 28),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3456⟩,⟨⟨Z779,(R (R Z4996 u50 50) u114 114),Z779,Z779⟩,⟨(R (R Z1761 u102 102) u114 114),(R Z6311 u28 28),(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,⟨Z2626,(R Z7647 u28 28),Z2626,Z2626⟩,Z3707⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R Z4051 u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1103,(R Z5277 u107 107),Z1103,Z1103⟩,⟨(R u38 Z2032 38),Z6968,(R u38 Z2032 38),(R u38 Z2032 38)⟩,(R u120 Z2920 120)⟩,⟨⟨(R u65 Z421 65),Z4647,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1341,(R (R Z5632 u50 50) u114 114),Z1341,Z1341⟩,⟨Z2259,Z7148,Z2259,Z2259⟩,Z3211⟩,⟨⟨Z674,(R (R Z4874 u76 76) u107 107),Z674,Z674⟩,⟨Z1589,Z5821,Z1589,Z1589⟩,⟨Z2429,(R Z7502 u28 28),Z2429,Z2429⟩,Z3524⟩,⟨⟨(R Z810 u76 76),Z5029,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1820,(R Z6550 u28 28),Z1820,Z1820⟩,⟨(R u120 (R u116 Z2697 116) 120),(R Z7747 u28 28),(R u120 (R u116 Z2697 116) 120),(R u120 (R u116 Z2697 116) 120)⟩,Z3753⟩⟩,⟨⟨⟨(R u38 Z267 38),(R Z4151 u84 84),(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u7 Z1135 7),Z5435,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u57 Z2095 57),(R Z6997 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2953 121)⟩,⟨⟨(R u26 Z460 26),(R Z4736 u76 76),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1388,(R (R Z5681 u50 50) u114 114),Z1388,Z1388⟩,⟨Z2304,(R Z7249 u28 28),Z2304,Z2304⟩,Z3321⟩,⟨⟨Z701,(R Z4899 u76 76),Z701,Z701⟩,⟨Z1634,(R (R Z5855 u50 50) u114 114),Z1634,Z1634⟩,⟨Z2459,Z7534,Z2459,Z2459⟩,Z3574⟩,⟨⟨Z859,(R Z5058 u84 84),Z859,Z859⟩,⟨(R u116 (R u68 Z1863 68) 116),Z6886,(R u116 (R u68 Z1863 68) 116),(R u116 (R u68 Z1863 68) 116)⟩,⟨Z2755,Z7809,Z2755,Z2755⟩,Z3808⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3864,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z969 u67 67),(R Z5165 u84 84),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u38 Z1940 38),Z6919,(R u38 Z1940 38),(R u38 Z1940 38)⟩,Z2838⟩,⟨⟨(R u71 Z326 71),(R Z4435 u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1184,Z5483,Z1184,Z1184⟩,⟨Z2187,Z7063,Z2187,Z2187⟩,(R u57 Z3034 57)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R (R Z4807 u50 50) u76 76) u114 114),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5766,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨Z2348,(R Z7322 u28 28),Z2348,Z2348⟩,Z3433⟩,⟨⟨(R u71 Z745 71),Z4959,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1695 65),Z6154,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2505 u128 128),(R Z7592 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3651⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z3975 u76 76),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1077,Z5220,Z1077,Z1077⟩,⟨(R u71 Z2007 71),Z6941,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z2865⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R Z4595 u107 107),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1235,Z5610,Z1235,Z1235⟩,⟨Z2247,Z7102,Z2247,Z2247⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z632,(R (R Z4859 u76 76) u107 107),Z632,Z632⟩,⟨Z1571,(R Z5795 u107 107),Z1571,Z1571⟩,⟨(R u126 Z2393 126),Z7439,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3471⟩,⟨⟨Z787,(R (R Z5015 u50 50) u114 114),Z787,Z787⟩,⟨Z1782,(R Z6362 u28 28),Z1782,Z1782⟩,⟨(R Z2637 u52 52),(R Z7693 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z3713⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z4083,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨Z1112,(R (R Z5286 u50 50) u114 114),Z1112,Z1112⟩,⟨(R Z2055 u56 56),Z6977,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z428 65),Z4659,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R (R Z5641 u50 50) u114 114),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2279,Z7167,Z2279,Z2279⟩,(R Z3234 u64 64)⟩,⟨⟨(R Z678 u30 30),(R Z4881 u76 76),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u93 Z1594 93),(R (R Z5827 u50 50) u114 114),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2437,Z7509,Z2437,Z2437⟩,Z3545⟩,⟨⟨(R u1 Z823 1),Z5035,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1846,Z6603,Z1846,Z1846⟩,⟨(R u116 (R (R Z2716 u84 84) u114 114) 116),(R Z7753 u28 28),(R u116 (R (R Z2716 u84 84) u114 114) 116),(R u116 (R (R Z2716 u84 84) u114 114) 116)⟩,Z3758⟩⟩,⟨⟨⟨Z294,(R (R (R Z4167 u50 50) u84 84) u114 114),Z294,Z294⟩,⟨(R u7 Z1143 7),Z5449,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2119 121),Z7017,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z2961 121)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R (R Z4745 u50 50) u76 76) u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨Z1392,Z5691,Z1392,Z1392⟩,⟨Z2318,(R Z7253 u28 28),Z2318,Z2318⟩,Z3337⟩,⟨⟨Z705,(R Z4908 u84 84),Z705,Z705⟩,⟨Z1640,(R (R Z5862 u50 50) u114 114),Z1640,Z1640⟩,⟨(R Z2475 u64 64),Z7542,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3609⟩,⟨⟨(R u26 Z881 26),(R Z5092 u84 84),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1897,Z6890,Z1897,Z1897⟩,⟨Z2764,Z7833,Z2764,Z2764⟩,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3874,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5173 u84 84),Z1023,Z1023⟩,⟨(R u38 Z1949 38),Z6925,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R Z2849 u56 56)⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z4455,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R Z1204 u56 56),(R (R Z5494 u50 50) u114 114),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨Z2198,Z7074,Z2198,Z2198⟩,(R u121 Z3055 121)⟩,⟨⟨Z559,(R (R Z4829 u76 76) u107 107),Z559,Z559⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5772,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u62 Z2358 62),Z7347,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3443⟩,⟨⟨(R u71 Z751 71),Z4983,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1703 65),Z6174,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u57 Z2524 57),Z7605,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4011 u76 76),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1089,(R (R Z5241 u50 50) u114 114),Z1089,Z1089⟩,⟨(R u71 Z2016 71),(R Z6949 u28 28),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z2877⟩,⟨⟨(R u71 Z369 71),(R Z4615 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1276 121),Z5615,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2251,(R Z7130 u28 28),Z2251,Z2251⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R u93 Z644 93),(R Z4863 u76 76),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1578,(R Z5801 u107 107),Z1578,Z1578⟩,⟨Z2404,(R Z7450 u28 28),Z2404,Z2404⟩,Z3500⟩,⟨⟨Z799,Z5020,Z799,Z799⟩,⟨Z1791,(R Z6410 u28 28),Z1791,Z1791⟩,⟨(R u116 Z2644 116),(R Z7733 u28 28),(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4095,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1123,(R (R Z5298 u50 50) u114 114),Z1123,Z1123⟩,⟨(R u120 Z2073 120),(R Z6982 u28 28),(R u120 Z2073 120),(R u120 Z2073 120)⟩,(R u57 Z2944 57)⟩,⟨⟨Z440,(R (R Z4677 u50 50) u114 114),Z440,Z440⟩,⟨Z1370,Z5664,Z1370,Z1370⟩,⟨(R Z2289 u107 107),Z7198,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3256⟩,⟨⟨Z683,(R Z4885 u76 76),Z683,Z683⟩,⟨Z1604,(R (R Z5838 u50 50) u114 114),Z1604,Z1604⟩,⟨(R Z2449 u107 107),Z7518,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3550⟩,⟨⟨(R u65 Z843 65),Z5040,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 Z1852 116),Z6659,(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2735,(R Z7760 u28 28),Z2735,Z2735⟩,Z3763⟩⟩,⟨⟨⟨(R u7 Z302 7),Z4223,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1149 7),(R (R Z5467 u50 50) u114 114),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2136,Z7026,Z2136,Z2136⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z497,(R Z4750 u76 76),Z497,Z497⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5697 u50 50) u114 114),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2323,Z7279,Z2323,Z2323⟩,Z3382⟩,⟨⟨(R u7 Z714 7),(R (R (R Z4915 u50 50) u84 84) u114 114),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1649,Z6031,Z1649,Z1649⟩,⟨Z2481,Z7549,Z2481,Z2481⟩,Z3613⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),(R Z5120 u84 84),(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R Z1919 u102 102),Z6894,(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R Z2770 u125 125),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z940,(R Z5150 u84 84),Z940,Z940⟩,⟨(R u38 Z1925 38),Z6900,(R u38 Z1925 38),(R u38 Z1925 38)⟩,(R u62 (R u38 Z2792 38) 62)⟩,⟨⟨(R u7 Z317 7),Z4323,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1167 71),(R Z5474 u107 107),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2159 u58 58),Z7049,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u57 Z3021 57)⟩,⟨⟨Z515,(R Z4772 u76 76),Z515,Z515⟩,⟨(R u93 Z1475 93),(R Z5756 u107 107),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2334,Z7299,Z2334,Z2334⟩,Z3390⟩,⟨⟨(R u7 Z723 7),Z4927,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1658 u128 128),Z6114,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2489,Z7565,Z2489,Z2489⟩,Z3618⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3879,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u93 Z1054 93),(R (R (R Z5182 u50 50) u84 84) u114 114),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u7 Z1987 7),Z6932,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 Z2854 120)⟩,⟨⟨(R u7 Z342 7),Z4559,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u120 Z1212 120),Z5504,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2213,(R Z7085 u28 28),Z2213,Z2213⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z620 u29 29),(R Z4837 u76 76),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u126 Z1546 126),(R (R Z5778 u50 50) u114 114),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2367 62),Z7405,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3451⟩,⟨⟨Z774,Z4989,Z774,Z774⟩,⟨Z1753,Z6270,Z1753,Z1753⟩,⟨(R u121 Z2551 121),(R Z7633 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3691⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z4027 u50 50) u76 76) u114 114),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1100 u30 30),(R Z5268 u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u71 Z2023 71),Z6956,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u120 Z2914 120)⟩,⟨⟨(R u1 Z398 1),(R (R Z4628 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5625,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2256,Z7145,Z2256,Z2256⟩,(R u126 Z3208 126)⟩,⟨⟨Z657,(R (R (R (R Z4870 u50 50) u76 76) u107 107) u114 114),Z657,Z657⟩,⟨(R u93 Z1583 93),(R Z5810 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨Z2423,(R Z7491 u28 28),Z2423,Z2423⟩,Z3508⟩,⟨⟨(R Z807 u76 76),(R Z5025 u107 107),(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z6538 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2651,(R Z7743 u28 28),Z2651,Z2651⟩,Z3738⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4131 u84 84),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1128,Z5309,Z1128,Z1128⟩,⟨Z2083,(R Z6994 u28 28),Z2083,Z2083⟩,(R u121 Z2949 121)⟩,⟨⟨Z453,(R (R Z4691 u50 50) u114 114),Z453,Z453⟩,⟨Z1379,(R (R (R Z5674 u50 50) u107 107) u114 114),Z1379,Z1379⟩,⟨(R Z2294 u76 76),Z7240,(R Z2294 u76 76),(R Z2294 u76 76)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z693,(R (R (R Z4892 u50 50) u76 76) u114 114),Z693,Z693⟩,⟨(R (R Z1630 u30 30) u64 64),Z5849,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2454,(R Z7527 u28 28),Z2454,Z2454⟩,Z3569⟩,⟨⟨(R u65 Z853 65),(R (R Z5046 u50 50) u114 114),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u68 Z1859 68),Z6699,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2744,Z7798,Z2744,Z2744⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R (R Z966 u67 67) u84 84),(R (R Z5158 u84 84) u107 107),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u38 Z1931 38),(R Z6907 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2825⟩,⟨⟨(R u71 Z322 71),Z4343,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1174 71),(R Z5479 u107 107),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2183,Z7060,Z2183,Z2183⟩,(R u57 Z3031 57)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4803 u76 76),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u93 Z1487 93),(R (R Z5762 u50 50) u114 114),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R Z2344 u125 125),Z7303,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3428⟩,⟨⟨(R u71 Z739 71),Z4956,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u1 Z1672 1),Z6134,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2501 u128 128),(R Z7589 u28 28),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3883,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1067 93),Z5215,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1995 7),Z6938,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u120 Z2860 120)⟩,⟨⟨(R u71 Z362 71),Z4583,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u120 Z1224 120),(R (R Z5592 u50 50) u114 114),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2244,Z7094,Z2244,Z2244⟩,(R Z3120 u128 128)⟩,⟨⟨(R u93 Z628 93),(R Z4844 u76 76),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1560,(R (R (R Z5790 u50 50) u107 107) u114 114),Z1560,Z1560⟩,⟨(R u126 Z2384 126),(R Z7424 u28 28),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3458⟩,⟨⟨Z780,(R Z5012 u107 107),Z780,Z780⟩,⟨(R (R Z1763 u102 102) u114 114),Z6330,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,⟨Z2632,(R Z7649 u28 28),Z2632,Z2632⟩,Z3708⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4055,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨Z1105,(R (R (R Z5279 u50 50) u107 107) u114 114),Z1105,Z1105⟩,⟨Z2035,(R Z6972 u28 28),Z2035,Z2035⟩,(R u120 (R u116 Z2923 116) 120)⟩,⟨⟨(R u65 Z422 65),(R (R Z4649 u50 50) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1352,Z5636,Z1352,Z1352⟩,⟨Z2260,Z7155,Z2260,Z2260⟩,Z3231⟩,⟨⟨(R Z675 u30 30),(R (R Z4875 u76 76) u107 107),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1590 93),(R (R Z5823 u50 50) u114 114),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2430,Z7504,Z2430,Z2430⟩,Z3528⟩,⟨⟨Z811,(R (R Z5030 u50 50) u114 114),Z811,Z811⟩,⟨Z1823,(R Z6554 u28 28),Z1823,Z1823⟩,⟨(R u120 (R u116 Z2698 116) 120),(R Z7749 u28 28),(R u120 (R u116 Z2698 116) 120),(R u120 (R u116 Z2698 116) 120)⟩,Z3754⟩⟩,⟨⟨⟨Z268,(R Z4159 u84 84),Z268,Z268⟩,⟨(R u7 Z1137 7),(R (R Z5437 u50 50) u114 114),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u57 Z2097 57),(R Z7000 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z2955 121)⟩,⟨⟨Z473,(R (R Z4742 u76 76) u107 107),Z473,Z473⟩,⟨Z1389,Z5683,Z1389,Z1389⟩,⟨Z2310,(R Z7250 u28 28),Z2310,Z2310⟩,Z3323⟩,⟨⟨Z702,(R Z4900 u76 76),Z702,Z702⟩,⟨Z1635,(R (R Z5856 u50 50) u114 114),Z1635,Z1635⟩,⟨Z2461,Z7536,Z2461,Z2461⟩,Z3575⟩,⟨⟨Z864,(R Z5066 u84 84),Z864,Z864⟩,⟨(R u116 (R u68 Z1864 68) 116),Z6887,(R u116 (R u68 Z1864 68) 116),(R u116 (R u68 Z1864 68) 116)⟩,⟨Z2757,Z7811,Z2757,Z2757⟩,Z3809⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3866,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z971,(R (R (R Z5166 u50 50) u84 84) u114 114),Z971,Z971⟩,⟨(R u38 Z1943 38),Z6920,(R u38 Z1943 38),(R u38 Z1943 38)⟩,Z2839⟩,⟨⟨(R u71 Z330 71),Z4439,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,(R (R Z5488 u50 50) u114 114),Z1193,Z1193⟩,⟨Z2188,Z7064,Z2188,Z2188⟩,(R u121 Z3045 121)⟩,⟨⟨Z547,(R Z4809 u76 76),Z547,Z547⟩,⟨(R (R u93 Z1497 93) u125 125),Z5767,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u62 Z2351 62),Z7335,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3434⟩,⟨⟨(R u71 Z746 71),(R (R Z4960 u50 50) u114 114),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1698 65),Z6155,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2506 u128 128),(R Z7593 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3653⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3979 u76 76) u84 84),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1079,Z5235,Z1079,Z1079⟩,⟨(R u71 Z2010 71),Z6942,(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z2866⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R (R Z4599 u50 50) u107 107) u114 114),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R (R Z5611 u50 50) u114 114),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨Z2248,Z7103,Z2248,Z2248⟩,(R u62 Z3181 62)⟩,⟨⟨(R u93 Z635 93),(R Z4860 u76 76),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1572,(R (R (R Z5796 u50 50) u107 107) u114 114),Z1572,Z1572⟩,⟨(R Z2396 u102 102),Z7440,(R Z2396 u102 102),(R Z2396 u102 102)⟩,Z3472⟩,⟨⟨Z788,Z5016,Z788,Z788⟩,⟨Z1787,Z6366,Z1787,Z1787⟩,⟨(R u116 Z2640 116),(R Z7694 u28 28),(R u116 Z2640 116),(R u116 Z2640 116)⟩,Z3715⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z4087 u107 107),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1113,Z5287,Z1113,Z1113⟩,⟨Z2061,Z6978,Z2061,Z2061⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z430 65),Z4667,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),(R (R Z5642 u50 50) u114 114),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2280,Z7176,Z2280,Z2280⟩,(R Z3235 u64 64)⟩,⟨⟨Z679,(R Z4882 u76 76),Z679,Z679⟩,⟨(R u93 Z1595 93),Z5833,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨Z2441,(R Z7512 u28 28),Z2441,Z2441⟩,Z3546⟩,⟨⟨(R u1 Z825 1),(R (R Z5036 u50 50) u114 114),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u116 Z1847 116),Z6614,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2719,(R Z7754 u28 28),Z2719,Z2719⟩,Z3759⟩⟩,⟨⟨⟨(R Z295 u102 102),Z4195,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u7 Z1145 7),Z5450,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u121 Z2126 121),Z7019,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2962 121)⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4746 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨Z1393,(R (R Z5693 u50 50) u114 114),Z1393,Z1393⟩,⟨Z2319,(R Z7254 u28 28),Z2319,Z2319⟩,Z3339⟩,⟨⟨(R u7 Z707 7),(R Z4911 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1643,Z5871,Z1643,Z1643⟩,⟨(R Z2477 u64 64),Z7543,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3610⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5095 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1909,(R Z6891 u28 28),Z1909,Z1909⟩,⟨(R Z2766 u125 125),Z7837,(R Z2766 u125 125),(R Z2766 u125 125)⟩,Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1044 u29 29),(R Z5177 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1977,Z6926,Z1977,Z1977⟩,(R Z2850 u56 56)⟩,⟨⟨Z334,Z4467,Z334,Z334⟩,⟨(R Z1205 u56 56),(R (R Z5495 u50 50) u114 114),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2207,Z7075,Z2207,Z2207⟩,(R u121 Z3057 121)⟩,⟨⟨(R Z569 u28 28),(R Z4830 u76 76),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z5773,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u62 Z2360 62),(R Z7359 u28 28),(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3445⟩,⟨⟨Z758,Z4984,Z758,Z758⟩,⟨(R u65 Z1704 65),(R Z6194 u28 28),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u57 Z2525 57),Z7607,(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3672⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4015 u76 76) u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1092,Z5243,Z1092,Z1092⟩,⟨(R u71 Z2018 71),Z6950,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u120 (R u116 Z2905 116) 120)⟩,⟨⟨(R u71 Z370 71),(R Z4619 u107 107),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1277 121),(R (R (R Z5619 u50 50) u107 107) u114 114),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2252,(R Z7132 u28 28),Z2252,Z2252⟩,(R u126 Z3204 126)⟩,⟨⟨Z647,(R Z4866 u76 76),Z647,Z647⟩,⟨(R Z1579 u29 29),(R (R (R Z5802 u50 50) u107 107) u114 114),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2406,Z7475,Z2406,Z2406⟩,Z3501⟩,⟨⟨Z800,(R Z5021 u107 107),Z800,Z800⟩,⟨(R (R Z1813 u67 67) u107 107),Z6435,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨(R u116 Z2645 116),(R Z7734 u28 28),(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4099 u50 50) u114 114),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1124,(R (R Z5299 u50 50) u114 114),Z1124,Z1124⟩,⟨Z2074,Z6983,Z2074,Z2074⟩,(R u57 Z2945 57)⟩,⟨⟨(R u26 Z443 26),(R (R Z4679 u50 50) u114 114),(R u26 Z443 26),(R u26 Z443 26)⟩,⟨Z1372,Z5665,Z1372,Z1372⟩,⟨(R (R Z2290 u76 76) u107 107),Z7206,(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3257⟩,⟨⟨Z685,(R Z4887 u76 76),Z685,Z685⟩,⟨Z1606,(R (R Z5839 u50 50) u114 114),Z1606,Z1606⟩,⟨(R Z2450 u107 107),(R Z7522 u28 28),(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3563⟩,⟨⟨(R u65 Z845 65),Z5041,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u68 Z1853 68),Z6674,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2738,(R Z7763 u28 28),Z2738,Z2738⟩,Z3764⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4227,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1158 71),Z5468,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2140,Z7027,Z2140,Z2140⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z500,(R (R Z4758 u76 76) u84 84),Z500,Z500⟩,⟨(R (R Z1443 u76 76) u90 90),Z5703,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2325,Z7283,Z2325,Z2325⟩,Z3384⟩,⟨⟨(R u7 Z716 7),(R Z4917 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1654 u128 128),Z6038,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2482,Z7557,Z2482,Z2482⟩,Z3614⟩,⟨⟨(R (R Z915 u90 90) u114 114),(R (R (R Z5121 u50 50) u84 84) u114 114),(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R Z1920 u102 102),Z6895,(R Z1920 u102 102),(R Z1920 u102 102)⟩,(R Z2771 u125 125),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z942,(R (R (R Z5151 u50 50) u84 84) u114 114),Z942,Z942⟩,⟨(R u38 Z1927 38),Z6901,(R u38 Z1927 38),(R u38 Z1927 38)⟩,(R u126 (R u120 Z2800 120) 126)⟩,⟨⟨(R u71 Z318 71),Z4331,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1169 71),(R (R (R Z5475 u50 50) u107 107) u114 114),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R Z2161 u58 58),Z7050,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u57 Z3022 57)⟩,⟨⟨Z518,(R Z4774 u76 76),Z518,Z518⟩,⟨(R u93 Z1481 93),(R Z5757 u107 107),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2336,Z7300,Z2336,Z2336⟩,Z3424⟩,⟨⟨(R u7 Z725 7),(R (R Z4931 u50 50) u114 114),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1659,Z6115,Z1659,Z1659⟩,⟨Z2493,(R Z7568 u28 28),Z2493,Z2493⟩,Z3619⟩⟩,⟨⟨⟨Z35,Z3880,Z35,Z35⟩,⟨Z1056,Z5210,Z1056,Z1056⟩,⟨(R u7 Z1990 7),Z6934,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u120 Z2855 120)⟩,⟨⟨(R u7 Z343 7),Z4563,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u120 Z1217 120),(R Z5589 u107 107),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2214,Z7086,Z2214,Z2214⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z621,(R (R Z4840 u76 76) u107 107),Z621,Z621⟩,⟨Z1553,Z5784,Z1553,Z1553⟩,⟨(R u62 (R u38 Z2368 38) 62),Z7408,(R u62 (R u38 Z2368 38) 62),(R u62 (R u38 Z2368 38) 62)⟩,Z3452⟩,⟨⟨Z776,Z4992,Z776,Z776⟩,⟨(R (R Z1759 u102 102) u114 114),Z6279,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,⟨(R Z2556 u114 114),Z7639,(R Z2556 u114 114),(R Z2556 u114 114)⟩,Z3694⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4043 u76 76),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1101 u30 30),(R (R Z5271 u50 50) u114 114),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2024,Z6958,Z2024,Z2024⟩,(R u120 (R u116 Z2916 116) 120)⟩,⟨⟨(R u65 Z415 65),Z4635,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5626 u50 50) u114 114),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2257,Z7146,Z2257,Z2257⟩,(R u126 Z3209 126)⟩,⟨⟨Z663,(R (R Z4871 u76 76) u107 107),Z663,Z663⟩,⟨Z1586,(R Z5816 u107 107),Z1586,Z1586⟩,⟨Z2425,Z7496,Z2425,Z2425⟩,Z3512⟩,⟨⟨Z808,(R Z5027 u107 107),Z808,Z808⟩,⟨Z1818,(R Z6542 u28 28),Z1818,Z1818⟩,⟨Z2656,(R Z7744 u28 28),Z2656,Z2656⟩,Z3739⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4139 u84 84),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1129,Z5431,Z1129,Z1129⟩,⟨(R u57 Z2086 57),(R Z6995 u28 28),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u26 Z456 26),(R (R Z4733 u76 76) u84 84),(R u26 Z456 26),(R u26 Z456 26)⟩,⟨Z1384,(R Z5676 u107 107),Z1384,Z1384⟩,⟨Z2295,Z7243,Z2295,Z2295⟩,(R Z3263 u125 125)⟩,⟨⟨Z699,(R (R (R Z4893 u50 50) u76 76) u114 114),Z699,Z699⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5852,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2456,(R Z7528 u28 28),Z2456,Z2456⟩,Z3570⟩,⟨⟨(R u65 Z854 65),Z5052,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u116 (R u68 Z1860 68) 116),Z6884,(R u116 (R u68 Z1860 68) 116),(R u116 (R u68 Z1860 68) 116)⟩,⟨Z2745,Z7800,Z2745,Z2745⟩,Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z967 u67 67) u84 84),(R (R (R (R Z5159 u50 50) u84 84) u107 107) u114 114),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u38 Z1935 38),Z6913,(R u38 Z1935 38),(R u38 Z1935 38)⟩,Z2836⟩,⟨⟨(R u71 Z324 71),(R (R Z4347 u50 50) u114 114),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1175 71),Z5481,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2185,Z7061,Z2185,Z2185⟩,(R u57 Z3032 57)⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z4804 u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u93 Z1490 93),Z5763,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R Z2345 u125 125),Z7308,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3430⟩,⟨⟨(R u71 Z740 71),(R Z4957 u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1689 65),Z6138,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2503 u128 128),(R Z7590 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3647⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3885,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1072,(R (R Z5216 u50 50) u114 114),Z1072,Z1072⟩,⟨(R u7 Z1996 7),Z6939,(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z2862⟩,⟨⟨(R u71 Z363 71),Z4587,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1228 120),(R Z5608 u107 107),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2245,(R Z7097 u28 28),Z2245,Z2245⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨Z629,(R Z4845 u76 76),Z629,Z629⟩,⟨Z1562,(R Z5791 u107 107),Z1562,Z1562⟩,⟨(R u126 Z2386 126),(R Z7434 u28 28),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3469⟩,⟨⟨Z782,Z5013,Z782,Z782⟩,⟨(R (R Z1764 u102 102) u114 114),Z6334,(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,⟨(R Z2634 u52 52),(R Z7651 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,Z3710⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),Z4063,(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨Z1107,(R Z5280 u107 107),Z1107,Z1107⟩,⟨(R u38 Z2041 38),Z6973,(R u38 Z2041 38),(R u38 Z2041 38)⟩,(R (R u120 Z2928 120) u128 128)⟩,⟨⟨(R u65 Z424 65),(R (R Z4651 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1358,(R (R Z5638 u50 50) u114 114),Z1358,Z1358⟩,⟨Z2261,Z7158,Z2261,Z2261⟩,(R Z3232 u64 64)⟩,⟨⟨(R Z676 u30 30),(R Z4876 u76 76),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u93 Z1591 93),(R (R Z5824 u50 50) u114 114),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2431,Z7507,Z2431,Z2431⟩,Z3531⟩,⟨⟨(R u1 Z814 1),Z5032,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1829,(R Z6558 u28 28),Z1829,Z1829⟩,⟨(R u116 Z2700 116),(R Z7750 u28 28),(R u116 Z2700 116),(R u116 Z2700 116)⟩,Z3756⟩⟩,⟨⟨⟨Z287,(R Z4163 u84 84),Z287,Z287⟩,⟨(R u7 Z1139 7),Z5439,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2115 121),Z7003,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z2956 121)⟩,⟨⟨Z484,(R Z4743 u76 76),Z484,Z484⟩,⟨Z1390,(R (R Z5687 u50 50) u114 114),Z1390,Z1390⟩,⟨Z2313,(R Z7251 u28 28),Z2313,Z2313⟩,Z3326⟩,⟨⟨Z703,(R Z4903 u76 76),Z703,Z703⟩,⟨Z1637,(R (R Z5858 u50 50) u114 114),Z1637,Z1637⟩,⟨Z2463,Z7539,Z2463,Z2463⟩,Z3579⟩,⟨⟨(R u26 Z869 26),(R (R (R Z5067 u50 50) u84 84) u114 114),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨Z1871,Z6888,Z1871,Z1871⟩,⟨Z2758,Z7819,Z2758,Z2758⟩,Z3818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3868,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z992 u28 28) u52 52),(R Z5167 u84 84),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R u38 Z1945 38),(R Z6922 u28 28),(R u38 Z1945 38),(R u38 Z1945 38)⟩,Z2842⟩,⟨⟨(R u71 Z331 71),Z4443,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1196,Z5489,Z1196,Z1196⟩,⟨Z2194,Z7068,Z2194,Z2194⟩,(R u121 Z3046 121)⟩,⟨⟨Z550,(R Z4826 u76 76),Z550,Z550⟩,⟨(R (R u93 Z1498 93) u125 125),(R (R Z5768 u50 50) u114 114),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u62 Z2354 62),Z7337,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3437⟩,⟨⟨(R u71 Z748 71),Z4962,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1700 65),Z6158,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2507,(R Z7594 u28 28),Z2507,Z2507⟩,Z3663⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3991 u76 76),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1082,Z5237,Z1082,Z1082⟩,⟨(R u71 Z2012 71),Z6946,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z2868⟩,⟨⟨(R u71 (R u68 Z367 68) 71),(R (R (R Z4600 u50 50) u107 107) u114 114),(R u71 (R u68 Z367 68) 71),(R u71 (R u68 Z367 68) 71)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5612,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2249,Z7124,Z2249,Z2249⟩,(R u62 Z3182 62)⟩,⟨⟨(R u93 Z637 93),(R Z4861 u76 76),(R u93 Z637 93),(R u93 Z637 93)⟩,⟨(R Z1574 u29 29),(R Z5798 u107 107),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2401,(R Z7448 u28 28),Z2401,Z2401⟩,Z3475⟩,⟨⟨Z794,Z5017,Z794,Z794⟩,⟨Z1788,Z6386,Z1788,Z1788⟩,⟨(R u116 Z2642 116),(R Z7696 u28 28),(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z3716⟩⟩,⟨⟨⟨Z194,Z4091,Z194,Z194⟩,⟨Z1114,(R (R Z5292 u50 50) u114 114),Z1114,Z1114⟩,⟨(R u120 Z2062 120),Z6979,(R u120 Z2062 120),(R u120 Z2062 120)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z431 65),Z4671,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),Z5648,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2282,(R Z7178 u28 28),Z2282,Z2282⟩,Z3254⟩,⟨⟨Z680,(R (R (R Z4883 u50 50) u76 76) u114 114),Z680,Z680⟩,⟨Z1597,Z5834,Z1597,Z1597⟩,⟨Z2443,Z7513,Z2443,Z2443⟩,Z3547⟩,⟨⟨(R u1 Z827 1),Z5037,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u68 Z1848 68),Z6615,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2725,(R Z7756 u28 28),Z2725,Z2725⟩,Z3760⟩⟩,⟨⟨⟨(R Z296 u102 102),Z4203,(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R u7 Z1146 7),Z5465,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 Z2128 121),Z7022,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2963 121)⟩,⟨⟨(R Z491 u90 90),(R Z4747 u76 76),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1427,(R (R Z5694 u50 50) u114 114),Z1427,Z1427⟩,⟨Z2320,(R Z7256 u28 28),Z2320,Z2320⟩,Z3341⟩,⟨⟨(R u7 Z710 7),(R Z4913 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1644,Z5939,Z1644,Z1644⟩,⟨(R Z2478 u64 64),Z7547,(R Z2478 u64 64),(R Z2478 u64 64)⟩,Z3611⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z5096 u50 50) u84 84) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨Z1911,Z6892,Z1911,Z1911⟩,(R Z2767 u125 125),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1046,(R (R (R Z5178 u50 50) u84 84) u114 114),Z1046,Z1046⟩,⟨(R u7 Z1981 7),Z6927,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2851⟩,⟨⟨(R u7 Z336 7),Z4483,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1206 u56 56),(R (R Z5497 u50 50) u114 114),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨Z2209,Z7077,Z2209,Z2209⟩,(R u121 Z3059 121)⟩,⟨⟨(R (R Z570 u4 4) u28 28),(R (R (R Z4832 u50 50) u76 76) u114 114),(R (R Z570 u4 4) u28 28),(R (R Z570 u4 4) u28 28)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R Z5774 u50 50) u114 114),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u62 (R u38 Z2362 38) 62),Z7364,(R u62 (R u38 Z2362 38) 62),(R u62 (R u38 Z2362 38) 62)⟩,Z3446⟩,⟨⟨Z770,(R (R Z4985 u50 50) u114 114),Z770,Z770⟩,⟨Z1712,(R Z6195 u28 28),Z1712,Z1712⟩,⟨(R u121 Z2544 121),Z7608,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4019 u76 76),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5248,Z1095,Z1095⟩,⟨(R u71 Z2019 71),Z6952,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u120 Z2908 120)⟩,⟨⟨Z387,Z4623,Z387,Z387⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5621 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2253,(R Z7133 u28 28),Z2253,Z2253⟩,(R u126 Z3205 126)⟩,⟨⟨Z652,(R Z4867 u76 76),Z652,Z652⟩,⟨(R u93 Z1580 93),(R (R (R Z5803 u50 50) u107 107) u114 114),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2407,Z7476,Z2407,Z2407⟩,Z3503⟩,⟨⟨Z804,(R Z5022 u107 107),Z804,Z804⟩,⟨(R Z1814 u67 67),(R Z6454 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨(R u116 Z2646 116),(R Z7737 u28 28),(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z3733⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4107,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1125,(R (R Z5301 u50 50) u114 114),Z1125,Z1125⟩,⟨(R u120 Z2075 120),Z6986,(R u120 Z2075 120),(R u120 Z2075 120)⟩,(R u57 Z2946 57)⟩,⟨⟨(R u26 Z446 26),(R (R Z4685 u50 50) u114 114),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨Z1373,(R (R Z5666 u50 50) u114 114),Z1373,Z1373⟩,⟨(R (R Z2291 u76 76) u107 107),Z7211,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z687,(R Z4888 u76 76),Z687,Z687⟩,⟨Z1614,(R (R Z5841 u50 50) u114 114),Z1614,Z1614⟩,⟨Z2451,(R Z7523 u28 28),Z2451,Z2451⟩,Z3564⟩,⟨⟨(R u65 Z847 65),(R (R Z5042 u50 50) u114 114),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u68 Z1854 68) 116),Z6678,(R u116 (R u68 Z1854 68) 116),(R u116 (R u68 Z1854 68) 116)⟩,⟨Z2740,(R Z7765 u28 28),Z2740,Z2740⟩,Z3787⟩⟩,⟨⟨⟨(R u7 Z306 7),(R (R Z4231 u50 50) u114 114),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1161 71),Z5469,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2149,Z7031,Z2149,Z2149⟩,Z3018⟩,⟨⟨Z503,(R (R (R Z4759 u76 76) u84 84) u107 107),Z503,Z503⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),(R Z5753 u107 107),(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2326,Z7287,Z2326,Z2326⟩,Z3385⟩,⟨⟨(R u7 Z719 7),(R Z4919 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1655 u128 128),Z6047,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2484,Z7558,Z2484,Z2484⟩,Z3615⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z5132 u50 50) u84 84) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R Z1921 u102 102),Z6896,(R Z1921 u102 102),(R Z1921 u102 102)⟩,Z2772,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z943,(R Z5156 u84 84),Z943,Z943⟩,⟨(R u38 Z1928 38),Z6905,(R u38 Z1928 38),(R u38 Z1928 38)⟩,(R u126 Z2807 126)⟩,⟨⟨(R u71 Z320 71),(R Z4335 u107 107),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1171 71),(R Z5476 u107 107),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2162 u58 58),Z7054,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u57 Z3029 57)⟩,⟨⟨Z519,(R (R (R Z4778 u50 50) u76 76) u114 114),Z519,Z519⟩,⟨(R u93 Z1484 93),(R Z5759 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2339,Z7301,Z2339,Z2339⟩,Z3425⟩,⟨⟨(R u71 Z733 71),Z4933,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u1 Z1663 1),Z6126,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2495,(R Z7578 u28 28),Z2495,Z2495⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3881,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u93 Z1058 93),(R Z5213 u107 107),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1992 7),Z6935,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u120 Z2856 120)⟩,⟨⟨(R u7 Z344 7),(R (R Z4567 u50 50) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1222,Z5590,Z1222,Z1222⟩,⟨Z2242,Z7088,Z2242,Z2242⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R Z625 u29 29),(R Z4842 u76 76),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1558,Z5785,Z1558,Z1558⟩,⟨(R u126 Z2377 126),Z7410,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3454⟩,⟨⟨Z777,Z4995,Z777,Z777⟩,⟨(R Z1760 u102 102),(R Z6310 u28 28),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨Z2613,(R Z7646 u28 28),Z2613,Z2613⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4047 u76 76),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1102 u30 30),Z5275,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2030,(R Z6961 u28 28),Z2030,Z2030⟩,(R u120 (R u116 Z2917 116) 120)⟩,⟨⟨(R u65 Z418 65),Z4643,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z5628,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2258,Z7147,Z2258,Z2258⟩,(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R Z673 u30 30),(R (R Z4872 u76 76) u107 107),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨Z1588,(R (R Z5817 u50 50) u114 114),Z1588,Z1588⟩,⟨Z2427,Z7498,Z2427,Z2427⟩,Z3519⟩,⟨⟨(R Z809 u76 76),(R Z5028 u107 107),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1819,(R Z6543 u28 28),Z1819,Z1819⟩,⟨Z2665,(R Z7745 u28 28),Z2665,Z2665⟩,Z3741⟩⟩,⟨⟨⟨Z247,(R Z4143 u84 84),Z247,Z247⟩,⟨(R u7 Z1132 7),Z5433,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2089 57),(R Z6996 u28 28),(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u26 Z459 26),(R Z4734 u76 76),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1386,(R Z5678 u107 107),Z1386,Z1386⟩,⟨Z2296,Z7244,Z2296,Z2296⟩,Z3319⟩,⟨⟨Z700,(R Z4897 u76 76),Z700,Z700⟩,⟨Z1633,(R (R Z5853 u50 50) u114 114),Z1633,Z1633⟩,⟨Z2458,(R Z7530 u28 28),Z2458,Z2458⟩,Z3572⟩,⟨⟨(R u65 Z856 65),Z5053,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u68 Z1862 68),Z6885,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2751,Z7802,Z2751,Z2751⟩,Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z968 u67 67) u84 84),(R (R Z5160 u84 84) u107 107),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u38 Z1937 38),Z6918,(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z2837⟩,⟨⟨(R u71 Z325 71),Z4431,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1182,(R (R Z5482 u50 50) u114 114),Z1182,Z1182⟩,⟨Z2186,Z7062,Z2186,Z2186⟩,(R u57 Z3033 57)⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z4805 u76 76),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5764,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R Z2346 u125 125),Z7316,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3432⟩,⟨⟨(R u71 Z742 71),Z4958,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1692 65),Z6142,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2504 u128 128),(R Z7591 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1076,Z5218,Z1076,Z1076⟩,⟨(R u7 Z1997 7),Z6940,(R u7 Z1997 7),(R u7 Z1997 7)⟩,Z2863⟩,⟨⟨(R u71 Z364 71),(R Z4591 u107 107),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1229 u84 84),Z5609,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2246,Z7099,Z2246,Z2246⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u93 Z631 93),(R Z4847 u76 76),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1563,(R Z5794 u107 107),Z1563,Z1563⟩,⟨(R u126 Z2390 126),Z7436,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3470⟩,⟨⟨Z783,Z5014,Z783,Z783⟩,⟨Z1773,Z6338,Z1773,Z1773⟩,⟨(R Z2635 u52 52),(R Z7692 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩,Z3712⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z4071,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨Z1108,(R Z5283 u107 107),Z1108,Z1108⟩,⟨(R u38 Z2045 38),Z6976,(R u38 Z2045 38),(R u38 Z2045 38)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4652 u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1359,(R (R Z5639 u50 50) u114 114),Z1359,Z1359⟩,⟨Z2262,Z7163,Z2262,Z2262⟩,(R Z3233 u64 64)⟩,⟨⟨(R Z677 u30 30),(R (R (R Z4877 u50 50) u76 76) u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u93 Z1592 93),(R (R Z5826 u50 50) u114 114),(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2435,Z7508,Z2435,Z2435⟩,Z3534⟩,⟨⟨(R u1 Z817 1),Z5034,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1839 u52 52),(R Z6559 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u120 (R u116 Z2709 116) 120),(R Z7751 u28 28),(R u120 (R u116 Z2709 116) 120),(R u120 (R u116 Z2709 116) 120)⟩,Z3757⟩⟩,⟨⟨⟨Z290,(R (R (R Z4165 u50 50) u84 84) u114 114),Z290,Z290⟩,⟨(R u7 Z1141 7),(R (R Z5448 u50 50) u114 114),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2117 121),Z7009,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z2957 121)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R Z4744 u76 76),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1391,Z5689,Z1391,Z1391⟩,⟨Z2316,(R Z7252 u28 28),Z2316,Z2316⟩,Z3333⟩,⟨⟨Z704,(R Z4906 u84 84),Z704,Z704⟩,⟨Z1638,(R (R Z5859 u50 50) u114 114),Z1638,Z1638⟩,⟨Z2472,Z7541,Z2472,Z2472⟩,Z3606⟩,⟨⟨(R u26 Z875 26),(R Z5071 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u38 Z1879 38),Z6889,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2761,Z7831,Z2761,Z2761⟩,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3873,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z5172 u50 50) u84 84) u114 114),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,⟨(R u38 Z1948 38),Z6924,(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R Z2848 u56 56)⟩,⟨⟨(R u71 Z332 71),(R (R Z4447 u50 50) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1203,Z5490,Z1203,Z1203⟩,⟨Z2196,(R Z7072 u28 28),Z2196,Z2196⟩,(R u121 Z3048 121)⟩,⟨⟨Z553,(R Z4828 u76 76),Z553,Z553⟩,⟨(R (R u93 Z1499 93) u125 125),Z5770,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u62 (R u38 Z2356 38) 62),Z7338,(R u62 (R u38 Z2356 38) 62),(R u62 (R u38 Z2356 38) 62)⟩,Z3439⟩,⟨⟨(R u71 Z749 71),(R Z4982 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1701 65),Z6166,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2518 57),(R Z7596 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z3999 u76 76),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1088,(R Z5238 u107 107),Z1088,Z1088⟩,⟨(R u71 Z2013 71),Z6947,(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z2869⟩,⟨⟨(R u71 Z368 71),(R Z4607 u107 107),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5613,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2250,(R Z7129 u28 28),Z2250,Z2250⟩,(R u62 Z3191 62)⟩,⟨⟨(R u93 Z641 93),(R (R (R Z4862 u50 50) u76 76) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R Z1577 u29 29),(R Z5800 u107 107),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨Z2402,(R Z7449 u28 28),Z2402,Z2402⟩,Z3498⟩,⟨⟨Z798,Z5019,Z798,Z798⟩,⟨Z1790,Z6390,Z1790,Z1790⟩,⟨(R u116 Z2643 116),Z7723,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4093,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1118,Z5294,Z1118,Z1118⟩,⟨(R u120 Z2064 120),Z6981,(R u120 Z2064 120),(R u120 Z2064 120)⟩,(R u57 Z2943 57)⟩,⟨⟨Z436,(R (R Z4675 u50 50) u114 114),Z436,Z436⟩,⟨Z1369,Z5649,Z1369,Z1369⟩,⟨Z2285,Z7189,Z2285,Z2285⟩,Z3255⟩,⟨⟨Z682,(R Z4884 u76 76),Z682,Z682⟩,⟨Z1598,Z5837,Z1598,Z1598⟩,⟨(R Z2448 u107 107),Z7516,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3548⟩,⟨⟨(R u65 Z840 65),Z5038,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u68 Z1851 68),Z6639,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2731,(R Z7759 u28 28),Z2731,Z2731⟩,Z3762⟩⟩,⟨⟨⟨(R Z298 u102 102),Z4215,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨(R u7 Z1148 7),Z5466,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2131 u107 107),Z7024,(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R Z4749 u76 76),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R Z5696 u50 50) u114 114),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2321,Z7268,Z2321,Z2321⟩,Z3373⟩,⟨⟨(R u7 Z713 7),(R Z4914 u84 84),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1646,Z6030,Z1646,Z1646⟩,⟨(R Z2480 u64 64),Z7548,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3612⟩,⟨⟨(R (R Z913 u84 84) u114 114),(R Z5098 u84 84),(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨Z1914,Z6893,Z1914,Z1914⟩,(R Z2769 u125 125),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3877,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1049 u29 29),(R (R (R Z5179 u50 50) u84 84) u114 114),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u7 Z1984 7),Z6928,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 Z2852 120)⟩,⟨⟨(R u7 Z337 7),(R (R Z4492 u50 50) u114 114),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1207 u56 56),(R (R Z5498 u50 50) u114 114),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2210,Z7078,Z2210,Z2210⟩,Z3071⟩,⟨⟨(R (R Z572 u4 4) u28 28),(R Z4834 u76 76),(R (R Z572 u4 4) u28 28),(R (R Z572 u4 4) u28 28)⟩,⟨(R u126 Z1541 126),(R (R Z5775 u50 50) u114 114),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u62 Z2364 62),(R Z7401 u28 28),(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3447⟩,⟨⟨Z771,Z4986,Z771,Z771⟩,⟨(R u38 Z1723 38),Z6219,(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u121 Z2547 121),Z7614,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4023 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1097 u30 30),(R Z5249 u107 107),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u71 Z2021 71),Z6953,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u120 (R u116 Z2910 116) 120)⟩,⟨⟨(R u1 Z389 1),(R (R Z4625 u50 50) u114 114),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5623 u107 107),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2254,(R Z7136 u28 28),Z2254,Z2254⟩,(R u126 Z3206 126)⟩,⟨⟨Z653,(R (R Z4868 u76 76) u107 107),Z653,Z653⟩,⟨(R u93 Z1581 93),(R (R (R Z5805 u50 50) u107 107) u114 114),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2413,Z7479,Z2413,Z2413⟩,Z3505⟩,⟨⟨(R Z805 u76 76),(R (R (R Z5023 u50 50) u107 107) u114 114),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z6494 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨(R u116 Z2647 116),(R Z7741 u28 28),(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4115,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1126,(R (R Z5302 u50 50) u114 114),Z1126,Z1126⟩,⟨(R u120 Z2076 120),Z6988,(R u120 Z2076 120),(R u120 Z2076 120)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u26 Z450 26),(R (R Z4687 u50 50) u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨Z1375,Z5668,Z1375,Z1375⟩,⟨(R (R Z2292 u76 76) u107 107),Z7212,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨Z689,(R (R (R Z4889 u50 50) u76 76) u114 114),Z689,Z689⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5842 u50 50) u114 114),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2452 u107 107),(R Z7524 u28 28),(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3566⟩,⟨⟨(R u65 Z849 65),(R (R Z5043 u50 50) u114 114),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u68 Z1857 68),Z6690,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2741,(R Z7767 u28 28),Z2741,Z2741⟩,Z3789⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4232 u50 50) u114 114),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u71 Z1163 71),Z5472,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2151,Z7035,Z2151,Z2151⟩,(R u57 Z3019 57)⟩,⟨⟨Z512,(R (R (R (R Z4762 u50 50) u76 76) u84 84) u114 114),Z512,Z512⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5754 u107 107),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2330,Z7293,Z2330,Z2330⟩,Z3386⟩,⟨⟨(R u7 Z720 7),(R Z4920 u84 84),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1656 u128 128),(R Z6062 u28 28),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2485,Z7560,Z2485,Z2485⟩,Z3616⟩,⟨⟨Z926,(R (R Z5148 u84 84) u107 107),Z926,Z926⟩,⟨(R Z1922 u102 102),Z6897,(R Z1922 u102 102),(R Z1922 u102 102)⟩,(R u62 (R u38 Z2780 38) 62),Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32503 ok32503)
