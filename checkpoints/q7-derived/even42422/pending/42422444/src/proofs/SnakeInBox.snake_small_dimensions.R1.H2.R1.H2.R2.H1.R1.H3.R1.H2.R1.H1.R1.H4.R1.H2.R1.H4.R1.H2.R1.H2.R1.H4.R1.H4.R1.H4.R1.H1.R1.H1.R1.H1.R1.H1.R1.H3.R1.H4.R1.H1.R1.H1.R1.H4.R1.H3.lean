import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s32394 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342681) (lf 90117) (lf 90117)) (node (lf 1351717) (lf 1008900880973791272) (lf 1351717) (lf 1351717)) (node (lf 98531217821732469624815622) (lf 136354743648356) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 131407143297191) (lf 1071957877390688292) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13490069641) (lf 85770966990876) (lf 13490069641) (lf 13490069641)) (node (lf 59926672416805) (lf 8412580083304722071596) (lf 59926672416805) (lf 59926672416805)) (node (lf 1605772) (lf 1103489671180615706) (lf 1605772) (lf 1605772)) (lf 15973810352)) (node (node (lf 1812111379) (lf 13422362631) (lf 1812111379) (lf 1812111379)) (node (lf 12282388643) (lf 119858981978166) (lf 12282388643) (lf 12282388643)) (node (lf 52232775720983) (lf 1103509466550960216) (lf 52232775720983) (lf 52232775720983)) (lf 3260675)) (node (node (lf 8043492070650799079562) (lf 94568469331996) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292319) (lf 128656283091016) (lf 12819292319) (lf 12819292319)) (node (lf 122610177917086) (lf 7969660049559096819724) (lf 122610177917086) (lf 122610177917086)) (lf 3375405))) (node (node (node (lf 1204359) (lf 3424613) (lf 1204359) (lf 1204359)) (node (lf 1368103) (lf 1053947873035026472) (lf 1368103) (lf 1368103)) (node (lf 4899528713) (lf 1103492968507588616) (lf 4899528713) (lf 4899528713)) (node (lf 66527500738601) (lf 972878685722574886) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 95118293082253) (lf 1116978478823964700) (lf 95118293082253) (lf 95118293082253)) (node (lf 103915460010125) (lf 9150539918246993887276) (lf 103915460010125) (lf 103915460010125)) (node (lf 16040714439) (lf 1103478676869480486) (lf 16040714439) (lf 16040714439)) (lf 2007267)) (node (node (lf 5704491029) (lf 125351037157387) (lf 5704491029) (lf 5704491029)) (node (lf 105015777091751) (lf 8412616123096857378880) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426865737) (lf 7305604282303086018568) (lf 66526426865737) (lf 66526426865737)) (lf 3244301)) (node (node (lf 1302559) (lf 8265006121918684200988) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 8634103163766457532500) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 15772459235) (lf 7969885229540465754124) (lf 15772459235) (lf 15772459235)) (lf 3359031))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 57727112241189) (lf 123151745466408) (lf 57727112241189) (lf 57727112241189)) (node (lf 128106595147973) (lf 1103492968776024076) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925227) (lf 1071957878195994672) (lf 1925227) (lf 1925227))) (node (node (lf 647215) (lf 1105960) (lf 647215) (lf 647215)) (node (lf 11879702699) (lf 9150593961442522431532) (lf 11879702699) (lf 11879702699)) (node (lf 5839151171) (lf 1103492971191943216) (lf 5839151171) (lf 5839151171)) (lf 8121147447)) (node (node (lf 10256777044239291965446) (lf 15033171979) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16711622839) (lf 8634085138372831739968) (lf 16711622839) (lf 16711622839)) (node (lf 51133398278219) (lf 882806691161735176) (lf 51133398278219) (lf 51133398278219)) (lf 3227927)) (node (node (lf 14966841503) (lf 8486457122796149047324) (lf 14966841503) (lf 14966841503)) (node (lf 1613893) (lf 15033172054) (lf 1613893) (lf 1613893)) (node (lf 13134550210374361710628) (lf 828753600967917590) (lf 13134550210374361710628) (lf 13134550210374361710628)) (lf 3227973))) (node (node (node (lf 73735) (lf 3187075) (lf 73735) (lf 73735)) (node (lf 96218878664867) (lf 15435874344) (lf 96218878664867) (lf 96218878664867)) (node (lf 12175328513094792527882) (lf 1103503964429336596) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1957999) (lf 7969885260326791331908) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574581133446) (lf 1008906381149601846) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 91880723694654925561987088) (lf 8486403093894271664182) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 51133264076821) (lf 1103509464806129726) (lf 51133264076821) (lf 51133264076821)) (lf 1121531563521933496)) (node (node (lf 12416360585) (lf 1008892084880736284) (lf 12416360585) (lf 12416360585)) (node (lf 104465551409306) (lf 1026930672914841672) (lf 104465551409306) (lf 104465551409306)) (node (lf 6510321749) (lf 7969903241739952013320) (lf 6510321749) (lf 6510321749)) (lf 3178789)) (node (node (lf 1335331) (lf 8634085118581622439964) (lf 1335331) (lf 1335331)) (node (lf 15369576645) (lf 9150612001129799385178) (lf 15369576645) (lf 15369576645)) (node (lf 108203214782563847118798886) (lf 7305658340891777351716) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3244369)))) (node (node (node (node (lf 155659) (lf 3490139) (lf 155659) (lf 155659)) (node (lf 6778331173) (lf 1116987273641295912) (lf 6778331173) (lf 6778331173)) (node (lf 127007486173379) (lf 1103458883646619656) (lf 127007486173379) (lf 127007486173379)) (node (lf 8781695141208057757862) (lf 8560181053094384680996) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 221195) (lf 819740897712504839) (lf 221195) (lf 221195)) (node (lf 11068532859376786292772) (lf 7822320301741961707564) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 778319) (lf 1103475378200330276) (lf 778319) (lf 778319)) (lf 1007735)) (node (node (lf 10403094675) (lf 116557292945492) (lf 10403094675) (lf 10403094675)) (node (lf 3422855189) (lf 123157516910646) (lf 3422855189) (lf 3422855189)) (node (lf 52232641372183) (lf 828739306377019400) (lf 52232641372183) (lf 52232641372183)) (lf 3326211)) (node (node (lf 1279072873654468628) (lf 819740899860201500) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 21475369022) (lf 1026937269984608340) (lf 21475369022) (lf 21475369022)) (node (lf 1585320401457348696) (lf 6051225687487578062860) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522861))) (node (node (node (lf 1335435) (lf 3359079) (lf 1335435) (lf 1335435)) (node (lf 88859811120682653817520134) (lf 1026930672914726952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973286981) (lf 1103512759717183496) (lf 5973286981) (lf 5973286981)) (node (lf 13282196222757367775272) (lf 7969885243834116915238) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 11611119757) (lf 100059182333963) (lf 11611119757) (lf 11611119757)) (node (lf 846773498580074636) (lf 1026915279752052780) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 6510157841) (lf 1103490771497566246) (lf 6510157841) (lf 6510157841)) (lf 2023635)) (node (node (lf 14295408787) (lf 704523) (lf 14295408787) (lf 14295408787)) (node (lf 100617327796375) (lf 8412670166292385923136) (lf 100617327796375) (lf 100617327796375)) (node (lf 123709622493385) (lf 7969732104954111623176) (lf 123709622493385) (lf 123709622493385)) (lf 3211535)) (node (node (lf 4228112407) (lf 105563585773596) (lf 4228112407) (lf 4228112407)) (node (lf 5570601027) (lf 126458065109076) (lf 5570601027) (lf 5570601027)) (node (lf 15504007331) (lf 7305649324896429572116) (lf 15504007331) (lf 15504007331)) (lf 3309887))) (node (node (node (lf 4630814725) (lf 3359091) (lf 4630814725) (lf 4630814725)) (node (lf 26940786647049) (lf 704552) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147913) (lf 1103512759985618956) (lf 128106595147913) (lf 128106595147913)) (node (lf 109412288176133265261609002) (lf 891820490707484740) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 1302673) (lf 954857688062918700) (lf 1302673) (lf 1302673)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 102157552558725185994768402) (lf 134702926594110) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16712130791)) (node (node (lf 12282224791) (lf 15435874315) (lf 12282224791) (lf 12282224791)) (node (lf 12819341467) (lf 125357211287616) (lf 12819341467) (lf 12819341467)) (node (lf 104576584816600607743361050) (lf 999900281473581064) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3162395)) (node (node (lf 1843359) (lf 1026906483659030556) (lf 1843359) (lf 1843359)) (node (lf 55531042021381) (lf 15301640278) (lf 55531042021381) (lf 55531042021381)) (node (lf 128108474179749) (lf 972878684648833046) (lf 128108474179749) (lf 128108474179749)) (lf 3211591))) (node (node (node (lf 1122439) (lf 3416479) (lf 1122439) (lf 1122439)) (node (lf 129204227498147) (lf 7084369473998944649260) (lf 129204227498147) (lf 129204227498147)) (node (lf 14698537163) (lf 134702523662358) (lf 14698537163) (lf 14698537163)) (node (lf 1648378493358686254) (lf 8560289158177139441734) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 139277) (lf 954868679756480523) (lf 139277) (lf 139277)) (node (lf 11879702701) (lf 8265096208204882935862) (lf 11879702701) (lf 11879702701)) (node (lf 12544200349672429731860) (lf 1103500669115629636) (lf 12544200349672429731860) (lf 12544200349672429731860)) (lf 1007723)) (node (node (lf 1777849) (lf 1116978477548240924) (lf 1777849) (lf 1777849)) (node (lf 12953559213) (lf 8265123239698251857992) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 8560289124092278980616) (lf 53332690034775) (lf 53332690034775)) (lf 3260711)) (node (node (lf 3422871587) (lf 8634103132980131954716) (lf 3422871587) (lf 3422871587)) (node (lf 125907571875973) (lf 136354072559706) (lf 125907571875973) (lf 125907571875973)) (node (lf 128108608643239) (lf 7010528450110397169700) (lf 128108608643239) (lf 128108608643239)) (lf 3375445)))) (node (node (node (node (lf 548883) (lf 3318163) (lf 548883) (lf 548883)) (node (lf 125905692565667) (lf 1008906378532012072) (lf 125905692565667) (lf 125905692565667)) (node (lf 1035941177416278150) (lf 1103472077786349576) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 1908841) (lf 828755801064947750) (lf 1908841) (lf 1908841))) (node (node (lf 1269899) (lf 954848888546885643) (lf 1269899) (lf 1269899)) (node (lf 97318390292645) (lf 8633977040986658373676) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1103486373316771876) (lf 7449731147) (lf 7449731147)) (lf 1007715)) (node (node (lf 14161207443) (lf 1026937272333533268) (lf 14161207443) (lf 14161207443)) (node (lf 20669825044) (lf 126456051843126) (lf 20669825044) (lf 20669825044)) (node (lf 53332287348821) (lf 7305577260705321746440) (lf 53332287348821) (lf 53332287348821)) (lf 3178761)) (node (node (lf 10537361557) (lf 8486322014807327686684) (lf 10537361557) (lf 10537361557)) (node (lf 12953575613) (lf 8412697198885266473044) (lf 12953575613) (lf 12953575613)) (node (lf 6913040483) (lf 828752500785184780) (lf 6913040483) (lf 6913040483)) (lf 3309873))) (node (node (node (lf 1597603) (lf 3309929) (lf 1597603) (lf 1597603)) (node (lf 127005875364007) (lf 116554004594728) (lf 127005875364007) (lf 127005875364007)) (node (lf 48933166948361) (lf 1103472078054785036) (lf 48933166948361) (lf 48933166948361)) (node (lf 16712016103) (lf 828759099868315690) (lf 16712016103) (lf 16712016103))) (node (node (lf 253969) (lf 9060401192) (lf 253969) (lf 253969)) (node (lf 4228259887) (lf 11543429164) (lf 4228259887) (lf 4228259887)) (node (lf 184724396556304) (lf 1103512761730449446) (lf 184724396556304) (lf 184724396556304)) (lf 1728691)) (node (node (lf 14295408773) (lf 14630469639) (lf 14295408773) (lf 14295408773)) (node (lf 7010591510958326464662) (lf 1008911876090413120) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 14564368585) (lf 7969741112153366380552) (lf 14564368585) (lf 14564368585)) (lf 3326223)) (node (node (lf 1302679) (lf 8412616103305648078876) (lf 1302679) (lf 1302679)) (node (lf 13624713411) (lf 1008926169741606998) (lf 13624713411) (lf 13624713411)) (node (lf 1876069) (lf 891813891221798932) (lf 1876069) (lf 1876069)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3252619) (lf 13221568645) (lf 13221568645)) (node (lf 10920940892388331929636) (lf 1035951066443415592) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 128107668906121) (lf 738671711003901972) (lf 128107668906121) (lf 128107668906121)) (node (lf 130857656139978) (lf 999907981276201030) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1433739) (lf 1008900880973791239) (lf 1433739) (lf 1433739)) (node (lf 16040452263) (lf 128654404042796) (lf 16040452263) (lf 16040452263)) (node (lf 14698569923) (lf 134705074077790) (lf 14698569923) (lf 14698569923)) (lf 1693419988264484952)) (node (node (lf 1237129) (lf 16643981323) (lf 1237129) (lf 1237129)) (node (lf 12819259563) (lf 136352327729216) (lf 12819259563) (lf 12819259563)) (node (lf 122610245001371) (lf 7969849198544423469064) (lf 122610245001371) (lf 122610245001371)) (lf 3293467)) (node (node (lf 1843357) (lf 10469687324) (lf 1843357) (lf 1843357)) (node (lf 11953940565910847266820) (lf 1117021358502264918) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1099004218327990436) (lf 828752501724708890) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3342663))) (node (node (node (lf 1122313) (lf 3539325) (lf 1122313) (lf 1122313)) (node (lf 15772016811) (lf 8264961094718503436332) (lf 15772016811) (lf 15772016811)) (node (lf 15772377291) (lf 1103500666028621846) (lf 15772377291) (lf 15772377291)) (lf 16040943791)) (node (node (lf 9731940489) (lf 954873081225707592) (lf 9731940489) (lf 9731940489)) (node (lf 11879686289) (lf 9150539923744552026166) (lf 11879686289) (lf 11879686289)) (node (lf 119311307415701) (lf 1103500669249847366) (lf 119311307415701) (lf 119311307415701)) (lf 893021)) (node (node (lf 10404098780955983101962) (lf 7379472334386467536924) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 35738356211759) (lf 8634085142770878251080) (lf 35738356211759) (lf 35738356211759)) (node (lf 105784551419033653416149022) (lf 6124985642184786214924) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3457321)) (node (node (lf 12013838499) (lf 126454307012636) (lf 12013838499) (lf 12013838499)) (node (lf 125908377182341) (lf 125359358771296) (lf 125908377182341) (lf 125908377182341)) (node (lf 135805324288199) (lf 7010555471708161441828) (lf 135805324288199) (lf 135805324288199)) (lf 3490133)))) (node (node (node (node (lf 1138821) (lf 3490145) (lf 1138821) (lf 1138821)) (node (lf 1026915284114751620) (lf 1116992771199516712) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 48933166964805) (lf 134702523547656) (lf 48933166964805) (lf 48933166964805)) (node (lf 66527500755017) (lf 855785095410728998) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 80999653353768227677749252) (lf 1026906486007955484) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 103915460059277) (lf 8043735273822407524396) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198023) (lf 1103500666968145956) (lf 13893198023) (lf 13893198023)) (lf 811059)) (node (node (lf 1220629) (lf 14227767307) (lf 1220629) (lf 1220629)) (node (lf 11437512784544503578662) (lf 7822320312737077985344) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 6493929528659879837704) (lf 66526963769431) (lf 66526963769431)) (lf 3293449)) (node (node (lf 12684861589) (lf 7379562406379015110684) (lf 12684861589) (lf 12684861589)) (node (lf 106115557171377) (lf 8634085149367948017748) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913024035) (lf 828753600296828940) (lf 6913024035) (lf 6913024035)) (lf 3424565))) (node (node (node (lf 1409359877) (lf 3457387) (lf 1409359877) (lf 1409359877)) (node (lf 1035927981531652230) (lf 1035944469373550632) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 7047028745) (lf 134702523580428) (lf 7047028745) (lf 7047028745)) (node (lf 15638241481) (lf 891813893100847152) (lf 15638241481) (lf 15638241481))) (node (node (lf 647179) (lf 126452897726504) (lf 647179) (lf 647179)) (node (lf 7449468971) (lf 119858310889516) (lf 7449468971) (lf 7449468971)) (node (lf 6107603027) (lf 1103500667370799146) (lf 6107603027) (lf 6107603027)) (lf 2007253)) (node (node (lf 47832447049751) (lf 1026943867054456843) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076653869361651826838) (lf 12885606464) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16711950553) (lf 828759097586614280) (lf 16711950553) (lf 16711950553)) (lf 3277077)) (node (node (lf 12819095707) (lf 109961632350236) (lf 12819095707) (lf 12819095707)) (node (lf 14161600707) (lf 1026943867054456918) (lf 14161600707) (lf 14161600707)) (node (lf 57731139018789) (lf 6493992586751244533782) (lf 57731139018789) (lf 57731139018789)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3449251) (lf 11074183301) (lf 11074183301)) (node (lf 10994466657705893576714) (lf 1053967664244621352) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1044953874296258696) (lf 134702523645972) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1071985919098699946) (lf 999917876880851032) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1695879) (lf 11543085063) (lf 1695879) (lf 1695879)) (node (lf 35737416622121) (lf 8412580088802280210486) (lf 35737416622121) (lf 35737416622121)) (node (lf 48933972369429) (lf 1103490773108179006) (lf 48933972369429) (lf 48933972369429)) (lf 136905775456441)) (node (node (lf 14564139159) (lf 900805692213231644) (lf 14564139159) (lf 14564139159)) (node (lf 104466222563498) (lf 8486457146985404858440) (lf 104466222563498) (lf 104466222563498)) (node (lf 120410617757850) (lf 7453376393276635529224) (lf 120410617757850) (lf 120410617757850)) (lf 3440925)) (node (node (lf 1843345) (lf 9150566931048665137180) (lf 1843345) (lf 1843345)) (node (lf 14295802051) (lf 8634085152666482901082) (lf 14295802051) (lf 14295802051)) (node (lf 61029942616103) (lf 7453250302382673575962) (lf 61029942616103) (lf 61029942616103)) (lf 3244363))) (node (node (node (lf 79791760605864921497911300) (lf 100064618266635) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055131685) (lf 9150404810258172526636) (lf 26941055131685) (lf 26941055131685)) (node (lf 1654980) (lf 1103472078994309146) (lf 1654980) (lf 1654980)) (lf 131407411994799)) (node (node (lf 11879456905) (lf 1026930675263766600) (lf 11879456905) (lf 11879456905)) (node (lf 450611) (lf 1116992771199778870) (lf 450611) (lf 450611)) (node (lf 1098995421161226388) (lf 1103500669518282826) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3162371)) (node (node (lf 10537361555) (lf 8412490002516081475612) (lf 10537361555) (lf 10537361555)) (node (lf 12953575607) (lf 9150611991234194735176) (lf 12953575607) (lf 12953575607)) (node (lf 1008928926708908190) (lf 7010429357724455305228) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3244331)) (node (node (lf 15235080355) (lf 819749693805658152) (lf 15235080355) (lf 15235080355)) (node (lf 56630687899719) (lf 9150621013826612281444) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407143526567) (lf 882806693040783396) (lf 131407143526567) (lf 131407143526567)) (lf 3490135))))) (node (node (node (node (node (lf 155653) (lf 3359067) (lf 155653) (lf 155653)) (node (lf 6778298403) (lf 1026915279751708712) (lf 6778298403) (lf 6778298403)) (node (lf 98531217821735768226848774) (lf 128658296356966) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 135805189808295) (lf 7305766427282834440228) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 900799099506311300) (lf 774704900767711239) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 59926672416781) (lf 8633941012189639344172) (lf 59926672416781) (lf 59926672416781)) (node (lf 1695823) (lf 1103490770692259866) (lf 1695823) (lf 1695823)) (lf 1949872)) (node (node (lf 5570207763) (lf 13422878792) (lf 5570207763) (lf 5570207763)) (node (lf 12282388627) (lf 8412724203990356328502) (lf 12282388627) (lf 12282388627)) (node (lf 65426915254343) (lf 1044953869060997208) (lf 65426915254343) (lf 65426915254343)) (lf 3285391)) (node (node (lf 1286173) (lf 7084369465202851627036) (lf 1286173) (lf 1286173)) (node (lf 864796144030826654) (lf 136352864600136) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1843297) (lf 8191020978444014092300) (lf 1843297) (lf 1843297)) (lf 3391789))) (node (node (node (lf 1335431) (lf 3457381) (lf 1335431) (lf 1335431)) (node (lf 56628540153895) (lf 12885426216) (lf 56628540153895) (lf 56628540153895)) (node (lf 57730333745223) (lf 1103500665089097736) (lf 57730333745223) (lf 57730333745223)) (node (lf 57731139051561) (lf 999900283486847014) (lf 57731139051561) (lf 57731139051561))) (node (node (lf 11611021453) (lf 10470088732) (lf 11611021453) (lf 11611021453)) (node (lf 846773498580123812) (lf 116559775957036) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 16040845519) (lf 134702523793446) (lf 16040845519) (lf 16040845519)) (lf 2007251)) (node (node (lf 5704425477) (lf 125353654517846) (lf 5704425477) (lf 5704425477)) (node (lf 101717107859607) (lf 109964048269376) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769417) (lf 7969687068957837836296) (lf 66526963769417) (lf 66526963769417)) (lf 3293453)) (node (node (lf 2080595991) (lf 8412580074508629049372) (lf 2080595991) (lf 2080595991)) (node (lf 1597507) (lf 9150611997831264501844) (lf 1597507) (lf 1597507)) (node (lf 15369789635) (lf 6051207677487115059220) (lf 15369789635) (lf 15369789635)) (lf 3408183))) (node (node (node (lf 4630618117) (lf 3309935) (lf 4630618117) (lf 4630618117)) (node (lf 26940786663433) (lf 125351037157416) (lf 26940786663433) (lf 26940786663433)) (node (lf 110514274869385) (lf 1103500665357533196) (lf 110514274869385) (lf 110514274869385)) (node (lf 59930565173323) (lf 7969885249331675054128) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 81605370723245044590002182) (lf 327691) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11879702695) (lf 123156845821996) (lf 11879702695) (lf 11879702695)) (node (lf 5839151123) (lf 1103500667773452336) (lf 5839151123) (lf 5839151123)) (lf 7986798679)) (node (node (lf 84023517546408279781031942) (lf 15301927012) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 16711688377) (lf 9150593972437638709312) (lf 16711688377) (lf 16711688377)) (node (lf 52232909840411) (lf 891813890416492552) (lf 52232909840411) (lf 52232909840411)) (lf 3277079)) (node (node (lf 1302685) (lf 116558702215196) (lf 1302685) (lf 1302685)) (node (lf 55530236715075) (lf 1035953265466703958) (lf 55530236715075) (lf 55530236715075)) (node (lf 13134568224772871192612) (lf 7969741119849947774998) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3260741))) (node (node (node (lf 188423) (lf 3219847) (lf 188423) (lf 188423)) (node (lf 11745468587) (lf 1117021358502264872) (lf 11745468587) (lf 11745468587)) (node (lf 12175328519692063694858) (lf 1103509461987557396) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 61030076833871) (lf 8560262135479863541828) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1187857) (lf 1026920777309929483) (lf 1187857) (lf 1187857)) (node (lf 11215841098488869093392) (lf 8633977046484216512566) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 48933972254741) (lf 1103512763341062206) (lf 48933972254741) (lf 48933972254741)) (lf 1121531563521802424)) (node (node (lf 14563844233) (lf 1026906483658653724) (lf 14563844233) (lf 14563844233)) (node (lf 1581245) (lf 1053952271081717832) (lf 1581245) (lf 1581245)) (node (lf 6510321693) (lf 8191327221019652587528) (lf 6510321693) (lf 6510321693)) (lf 3195173)) (node (node (lf 2617548835) (lf 9150593952646429409308) (lf 2617548835) (lf 2617548835)) (node (lf 13490495621) (lf 125358956118106) (lf 13490495621) (lf 13490495621)) (node (lf 108203214755541699262988326) (lf 7969741127546529169444) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3293521)))) (node (node (node (node (lf 286731) (lf 3539291) (lf 286731) (lf 286731)) (node (lf 6778363941) (lf 11543085096) (lf 6778363941) (lf 6778363941)) (node (lf 927851487757353094) (lf 1103463281693196296) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 9076843046387410583718) (lf 8191327236412815376420) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 352267) (lf 819740903148535836) (lf 352267) (lf 352267)) (node (lf 11068532859376786292748) (lf 8043681230626878980140) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 909391) (lf 1103478676735262756) (lf 909391) (lf 909391)) (lf 974947)) (node (node (lf 12013707411) (lf 116557561380948) (lf 12013707411) (lf 12013707411)) (node (lf 20669939748) (lf 8486529194683838267446) (lf 20669939748) (lf 20669939748)) (node (lf 103367511432038939215151174) (lf 7305541231908302716936) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 3416479)) (node (node (lf 1279072873654468620) (lf 8043600157037493141532) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 175926223028272) (lf 1053958868151484500) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101321433) (lf 6272586616372495335436) (lf 15101321433) (lf 15101321433)) (lf 3178801))) (node (node (node (lf 1597579) (lf 3408231) (lf 1597579) (lf 1597579)) (node (lf 88859811120685952419553286) (lf 1035937872303685672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047028805) (lf 1103463281961631756) (lf 7047028805) (lf 7047028805)) (node (lf 15638257893) (lf 8191246172719034187814) (lf 15638257893) (lf 15638257893))) (node (node (lf 6346382602072256233604) (lf 109960223064104) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1433647) (lf 1035922479141011500) (lf 1433647) (lf 1433647)) (node (lf 184724396556360) (lf 1103492970520854566) (lf 184724396556360) (lf 184724396556360)) (lf 2023603)) (node (node (lf 117108525670547) (lf 1138774) (lf 117108525670547) (lf 117108525670547)) (node (lf 105015642742935) (lf 8486457142587358347328) (lf 105015642742935) (lf 105015642742935)) (node (lf 136904298930389) (lf 8560027915313891016712) (lf 136904298930389) (lf 136904298930389)) (lf 3244303)) (node (node (lf 6375596055) (lf 7822320292945868685340) (lf 6375596055) (lf 6375596055)) (node (lf 5033746499) (lf 9150639019429028773972) (lf 5033746499) (lf 5033746499)) (node (lf 15772442819) (lf 7969732111551181389844) (lf 15772442819) (lf 15772442819)) (lf 3326271))) (node (node (node (lf 9463472261) (lf 3391859) (lf 9463472261) (lf 9463472261)) (node (lf 57727649128485) (lf 1026940568519524392) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906181) (lf 1103464382010146836) (lf 128107668906181) (lf 128107668906181)) (node (lf 109412288167125515646877738) (lf 972885284000301124) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 1433745) (lf 954857684640038923) (lf 1433745) (lf 1433745)) (node (lf 12819226795) (lf 125355869110316) (lf 12819226795) (lf 12819226795)) (node (lf 14698586323) (lf 134703329247300) (lf 14698586323) (lf 14698586323)) (lf 16712130743)) (node (node (lf 819742003734659206) (lf 15704342535) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12685041835) (lf 126456722931776) (lf 12685041835) (lf 12685041835)) (node (lf 104576584825607806998102042) (lf 1044936277747367944) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3195163)) (node (node (lf 15101075615) (lf 1035913683047989276) (lf 15101075615) (lf 15101075615)) (node (lf 11953868501719538221060) (lf 1053968763756265558) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1099005867797004484) (lf 999900282413105174) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3227975))) (node (node (node (lf 1237127) (lf 3441021) (lf 1237127) (lf 1237127)) (node (lf 15772000427) (lf 7379517379178834346028) (lf 15772000427) (lf 15772000427)) (node (lf 15772278987) (lf 1103489670912180246) (lf 15772278987) (lf 15772278987)) (node (lf 13503516619794991923246) (lf 8560289168072744091736) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 3288473609) (lf 1008911878707740736) (lf 3288473609) (lf 3288473609)) (node (lf 12953460911) (lf 8412670160794827784246) (lf 12953460911) (lf 12953460911)) (node (lf 12544200348022960848916) (lf 1103509465208782916) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 1007707)) (node (node (lf 14564139145) (lf 10469310492) (lf 14564139145) (lf 14564139145)) (node (lf 12953559197) (lf 119860189937736) (lf 12953559197) (lf 12953559197)) (node (lf 53332690001999) (lf 5534689831825006821388) (lf 53332690001999) (lf 53332690001999)) (lf 3309863)) (node (node (lf 87650737709102135901454371) (lf 9150611967044938924060) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 15369674949) (lf 8486529217773582450784) (lf 15369674949) (lf 15369674949)) (node (lf 135805726957799) (lf 7305676355290286866468) (lf 135805726957799) (lf 135805726957799)) (lf 3391829)))) (node (node (node (node (lf 548899) (lf 3342687) (lf 548899) (lf 548899)) (node (lf 125905692565637) (lf 1026920777309929512) (lf 125905692565637) (lf 125905692565637)) (node (lf 1035941177349128326) (lf 1103473177297993736) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 66527500755045) (lf 828759099599880230) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1400971) (lf 85770967367708) (lf 1400971) (lf 1400971)) (node (lf 103915728511147) (lf 9150485875051465343020) (lf 103915728511147) (lf 103915728511147)) (node (lf 6375989319) (lf 1103489671851704356) (lf 6375989319) (lf 6375989319)) (lf 1007699)) (node (node (lf 12013756563) (lf 1026937269984591883) (lf 12013756563) (lf 12013756563)) (node (lf 1499191) (lf 9150639002936354357302) (lf 1499191) (lf 1499191)) (node (lf 48934106603593) (lf 7969660047360073564168) (lf 48934106603593) (lf 48934106603593)) (lf 3211529)) (node (node (lf 10537361549) (lf 8633895967397272535068) (lf 10537361549) (lf 10537361549)) (node (lf 106115691389105) (lf 119860995244116) (lf 106115691389105) (lf 106115691389105)) (node (lf 7181475939) (lf 7010501415318493364236) (lf 7181475939) (lf 7181475939)) (lf 3326257))) (node (node (node (lf 7158066364012550996100) (lf 3359083) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 819750800901554310) (lf 981901273039798312) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 57729259970569) (lf 1103473177566429196) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 891813892698193962) (lf 15638257865) (lf 15638257865))) (node (node (lf 647185) (lf 9328836648) (lf 647185) (lf 647185)) (node (lf 7449485359) (lf 8265123224305089069100) (lf 7449485359) (lf 7449485359)) (node (lf 1513262256589701136) (lf 1103478677137915946) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 1108019663920054450)) (node (node (lf 117108525670533) (lf 14630838362) (lf 117108525670533) (lf 117108525670533)) (node (lf 9076653869361651925158) (lf 1026926274868330560) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 16711885013) (lf 6494019600652427411464) (lf 16711885013) (lf 16711885013)) (lf 3178773)) (node (node (lf 1564831) (lf 8486403079600620503068) (lf 1564831) (lf 1564831)) (node (lf 14161584323) (lf 1026940568519524438) (lf 14161584323) (lf 14161584323)) (node (lf 59930162520101) (lf 7969885233938512265236) (lf 59930162520101) (lf 59930162520101)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 3375481) (lf 10000375941) (lf 10000375941)) (node (lf 10920940888539839889416) (lf 1117015860944044072) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 1044953874296258756) (lf 1103473178103300116) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 130857656139946) (lf 1044943977549987910) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695883) (lf 1008900880973791243) (lf 1695883) (lf 1695883)) (node (lf 16040583343) (lf 136350985551916) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 134705745166440) (lf 14698569875) (lf 14698569875)) (lf 206716307161192)) (node (node (lf 1515671) (lf 774704900767809564) (lf 1515671) (lf 1515671)) (node (lf 12819259547) (lf 954873077937373256) (lf 12819259547) (lf 12819259547)) (node (lf 122060489244874) (lf 7305793433487435923464) (lf 122060489244874) (lf 122060489244874)) (lf 3326235)) (node (node (lf 15100780689) (lf 8265123215508996046876) (lf 15100780689) (lf 15100780689)) (node (lf 13490495683) (lf 15704342614) (lf 13490495683) (lf 13490495683)) (node (lf 1099005867796758692) (lf 7305649328194964455450) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3457353))) (node (node (node (lf 40134926016521) (lf 3383707) (lf 40134926016521) (lf 40134926016521)) (node (lf 15771984035) (lf 8412535047308448284716) (lf 15771984035) (lf 15771984035)) (node (lf 129207314768067) (lf 1103503964563554326) (lf 129207314768067) (lf 129207314768067)) (lf 16040911055)) (node (node (lf 1187981) (lf 954873077803057163) (lf 1187981) (lf 1187981)) (node (lf 12953460881) (lf 116560447045686) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109380) (lf 1103503967784779846) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 208915397443676)) (node (node (lf 10404368996933625331722) (lf 7822194192156302082076) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 35738356211743) (lf 9150593976835685220424) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195727) (lf 6272559594774731063308) (lf 123710025195727) (lf 123710025195727)) (lf 3522857)) (node (node (lf 15235063971) (lf 9150638988642703196188) (lf 15235063971) (lf 15235063971)) (node (lf 8412670170696942895236) (lf 126458870415456) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 135805324288167) (lf 7305703376888051138596) (lf 135805324288167) (lf 135805324288167)) (lf 3539285)))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1204357) (lf 1204357)) (node (lf 125355399856260) (lf 12214255656) (lf 125355399856260) (lf 125355399856260)) (node (lf 40136939708425) (lf 1103486371437723656) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500754985) (lf 882806693175001126) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 9887580933094851559428) (lf 1026906483658555403) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103915728511141) (lf 8265096202707324796972) (lf 103915728511141) (lf 103915728511141)) (node (lf 14966972619) (lf 1103503965503078436) (lf 14966972619) (lf 14966972619)) (lf 679987)) (node (node (lf 1946329107) (lf 123154362794070) (lf 1946329107) (lf 1946329107)) (node (lf 11437512784544503578646) (lf 900825484362317888) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 828744803935240200) (lf 66526426882121) (lf 66526426882121)) (lf 3326217)) (node (node (lf 12684861581) (lf 7822284264148849655836) (lf 12684861581) (lf 12684861581)) (node (lf 12953559225) (lf 9150593983432754987092) (lf 12953559225) (lf 12953559225)) (node (lf 7181459523) (lf 828755799320117260) (lf 7181459523) (lf 7181459523)) (lf 3473717))) (node (node (node (lf 2483101701) (lf 3539307) (lf 2483101701) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 1053958868151468072) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 57730333745161) (lf 1103486371706159116) (lf 57730333745161) (lf 57730333745161)) (node (lf 136904835899593) (lf 909828291610361904) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 385031) (lf 126453166161960) (lf 385031) (lf 385031)) (node (lf 4228243495) (lf 8412724198492798189612) (lf 4228243495) (lf 4228243495)) (node (lf 5704933443) (lf 1103512761998884906) (lf 5704933443) (lf 5704933443)) (lf 2023543)) (node (node (lf 10256632915856606773254) (lf 1053965465221333003) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9076653868811560468630) (lf 8412697187890150195264) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885001) (lf 7305703361494888349704) (lf 16711885001) (lf 16711885001)) (lf 3326229)) (node (node (lf 14966579355) (lf 954848888681562140) (lf 14966579355) (lf 14966579355)) (node (lf 15235342531) (lf 1035951066443415638) (lf 15235342531) (lf 15235342531)) (node (lf 59930162274341) (lf 828752501456273430) (lf 59930162274341) (lf 59930162274341)) (lf 3457347))) (node (node (node (lf 13221666949) (lf 3473785) (lf 13221666949) (lf 13221666949)) (node (lf 90068884478223274941366282) (lf 1117018059967332392) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1044953874296242312) (lf 1103486372243030036) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 7315742821) (lf 1044953873154637912) (lf 7315742821) (lf 7315742821))) (node (node (lf 1433759) (lf 11543085067) (lf 1433759) (lf 1433759)) (node (lf 35737416605737) (lf 9150449851752004452406) (lf 35737416605737) (lf 35737416605737)) (node (lf 51132995625029) (lf 1103492972131467326) (lf 51132995625029) (lf 51132995625029)) (lf 136905775325369)) (node (node (lf 1220745) (lf 954848888546983964) (lf 1220745) (lf 1220745)) (node (lf 104466222563482) (lf 9150539933640156676168) (lf 104466222563482) (lf 104466222563482)) (node (lf 6510321755) (lf 7969885227341442498568) (lf 6510321755) (lf 6510321755)) (lf 3490077)) (node (node (lf 1843393) (lf 119857237147676) (lf 1843393) (lf 1843393)) (node (lf 15369543875) (lf 9150593986731289870426) (lf 15369543875) (lf 15369543875)) (node (lf 57731273252903) (lf 891813891624452122) (lf 57731273252903) (lf 57731273252903)) (lf 3342667))) (node (node (node (lf 9740205152082650513412) (lf 9060401163) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 26941055131661) (lf 100067101294636) (lf 26941055131661) (lf 26941055131661)) (node (lf 13557596300) (lf 1103473178505953306) (lf 13557596300) (lf 13557596300)) (lf 1076488969238724782)) (node (node (lf 1450129) (lf 1035937874518523976) (lf 1450129) (lf 1450129)) (node (lf 417827) (lf 12214517814) (lf 417827) (lf 417827)) (node (lf 1098997070629994644) (lf 1103509465611436106) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3187075)) (node (node (lf 14698127515) (lf 8486276978811053899804) (lf 14698127515) (lf 14698127515)) (node (lf 12953575599) (lf 125357748158536) (lf 12953575599) (lf 12953575599)) (node (lf 123160269373598) (lf 7231790286609372577804) (lf 123160269373598) (lf 123160269373598)) (lf 3260715)) (node (node (lf 12013887651) (lf 864785690750451752) (lf 12013887651) (lf 12013887651)) (node (lf 56630687948871) (lf 126459138850916) (lf 56630687948871) (lf 56630687948871)) (node (lf 127008828350631) (lf 891813892295540772) (lf 127008828350631) (lf 127008828350631)) (lf 3178841))))) (node (node (node (node (node (lf 286725) (lf 3391835) (lf 286725) (lf 286725)) (node (lf 3020234789) (lf 1035922479140667432) (lf 3020234789) (lf 3020234789)) (node (lf 98531217821735768159698950) (lf 136354877866086) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870068535266394310) (lf 7969885242734605287460) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 1138699) (lf 774704906874748956) (lf 1138699) (lf 1138699)) (node (lf 59926403915789) (lf 9150449846254446313516) (lf 59926403915789) (lf 59926403915789)) (node (lf 647243) (lf 1103500666297057306) (lf 647243) (lf 647243)) (lf 15973810352)) (node (node (lf 1812127763) (lf 13422362635) (lf 1812127763) (lf 1812127763)) (node (lf 1466531) (lf 8486511180285328752694) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 1103509466953613406) (lf 48934106488855) (lf 48934106488855)) (lf 3293443)) (node (node (lf 15944730714125) (lf 7379517370382741323804) (lf 15944730714125) (lf 15944730714125)) (node (lf 1581121) (lf 981901273039814740) (lf 1581121) (lf 1581121)) (node (lf 6510338137) (lf 8559955859918876213260) (lf 6510338137) (lf 6510338137)) (lf 3440941))) (node (node (node (lf 1597575) (lf 3506533) (lf 1597575) (lf 1597575)) (node (lf 88858040197222780681601030) (lf 954873077803057192) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 48933166964745) (lf 1103503963624030216) (lf 48933166964745) (lf 48933166964745)) (node (lf 66527500509225) (lf 1044936279760633894) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 10537246853) (lf 10469212171) (lf 10537246853) (lf 10537246853)) (node (lf 846773498580123788) (lf 981879282807259180) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 1071978770998051014) (lf 101166210834470) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 2007219)) (node (node (lf 10182981046450943836164) (lf 136348502523990) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 135802102669479) (lf 954868679890862144) (lf 135802102669479) (lf 135802102669479)) (node (lf 12691792317210438565960) (lf 828752500516749320) (lf 12691792317210438565960) (lf 12691792317210438565960)) (lf 3326221)) (node (node (lf 4228112411) (lf 8486367050803601473564) (lf 4228112411) (lf 4228112411)) (node (lf 4765294659) (lf 125358553464916) (lf 4765294659) (lf 4765294659)) (node (lf 15369789603) (lf 7453178241490100633620) (lf 15369789603) (lf 15369789603)) (lf 3244351))) (node (node (node (lf 2483200005) (lf 3342703) (lf 2483200005) (lf 2483200005)) (node (lf 57727649128487) (lf 126450683002920) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906183) (lf 1103503963892465676) (lf 128107668906183) (lf 128107668906183)) (node (lf 61030076604459) (lf 891817192172601406) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1187979) (lf 1138728) (lf 1187979) (lf 1187979)) (node (lf 12819243183) (lf 8486529189186280128556) (lf 12819243183) (lf 12819243183)) (node (lf 6107586627) (lf 1103503966308384816) (lf 6107586627) (lf 6107586627)) (lf 7986798647)) (node (node (lf 10671546515) (lf 15301640203) (lf 10671546515) (lf 10671546515)) (node (lf 136352328261814) (lf 123158187999296) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825608357357961290) (lf 909828288926007304) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3293463)) (node (node (lf 15100797085) (lf 981870486714236956) (lf 15100797085) (lf 15100797085)) (node (lf 55531042021443) (lf 1053967664244621398) (lf 55531042021443) (lf 55531042021443)) (node (lf 13134568226422339960868) (lf 8191102048734865047574) (lf 13134568226422339960868) (lf 13134568226422339960868)) (lf 3342661))) (node (node (node (lf 319495) (lf 3375485) (lf 319495) (lf 319495)) (node (lf 129204361732267) (lf 15704342568) (lf 129204361732267) (lf 129204361732267)) (node (lf 99740291233317385788735498) (lf 1103472078725873686) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13503516619794991923246) (lf 8191327255104513048646) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1140957193) (lf 12214919222) (lf 1140957193) (lf 1140957193)) (node (lf 11215908654132681310224) (lf 109963377180726) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 51132995510293) (lf 1103490773510832196) (lf 51132995510293) (lf 51132995510293)) (lf 9187586568371679461560)) (node (node (lf 1515657) (lf 1035913683047612444) (lf 1515657) (lf 1515657)) (node (lf 1548461) (lf 1117002666804428872) (lf 1548461) (lf 1548461)) (node (lf 6241820701) (lf 8560262102494514708488) (lf 6241820701) (lf 6241820701)) (lf 3162407)) (node (node (lf 2885984291) (lf 123155772080156) (lf 2885984291) (lf 2885984291)) (node (lf 125908377215173) (lf 126458467762266) (lf 125908377215173) (lf 125908377215173)) (node (lf 131407277777123) (lf 6494019616045590200356) (lf 131407277777123) (lf 131407277777123)) (lf 3342673)))) (node (node (node (node (lf 548875) (lf 3162463) (lf 548875) (lf 548875)) (node (lf 6778298373) (lf 900819985864507432) (lf 6778298373) (lf 6778298373)) (node (lf 8486430125394151096454) (lf 1103464381204840456) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9076870068535266164902) (lf 8560262117887677497380) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 614411) (lf 819740903416971292) (lf 614411) (lf 614411)) (node (lf 11068532857727317475340) (lf 8265042159511796252716) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5302214727) (lf 134702523777060) (lf 5302214727) (lf 5302214727)) (lf 974931)) (node (node (lf 14161191059) (lf 981901273039798283) (lf 14161191059) (lf 14161191059)) (node (lf 20669939732) (lf 8634103147273783115830) (lf 20669939732) (lf 20669939732)) (node (lf 103367511405016791359471638) (lf 7969624018563054534664) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3449251)) (node (node (lf 10478164980977407000588) (lf 8264961085922410414108) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 175926223028272) (lf 1117009263874195540) (lf 175926223028272) (lf 175926223028272)) (node (lf 15101313240) (lf 828747003226963980) (lf 15101313240) (lf 15101313240)) (lf 3211569))) (node (node (node (lf 1335443) (lf 3457383) (lf 1335443) (lf 1335443)) (node (lf 88859811120685952352403462) (lf 1117002666804314152) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 4899512329) (lf 1103464381473275916) (lf 4899512329) (lf 4899512329)) (node (lf 136904835916005) (lf 8560181054193896308774) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 139275) (lf 116557292929064) (lf 139275) (lf 139275)) (node (lf 3288719403) (lf 1053936877918928940) (lf 3288719403) (lf 3288719403)) (node (lf 1513262256589701136) (lf 1103500667102363686) (lf 1513262256589701136) (lf 1513262256589701136)) (lf 1859795)) (node (node (lf 10537312389) (lf 1008926169741606923) (lf 10537312389) (lf 10537312389)) (node (lf 135802505322663) (lf 8634031095177303195712) (lf 135802505322663) (lf 135802505322663)) (node (lf 15101272277) (lf 828753600028393480) (lf 15101272277) (lf 15101272277)) (lf 3260687)) (node (node (lf 6375858207) (lf 900805693153017884) (lf 6375858207) (lf 6375858207)) (node (lf 97322144410151951708749891) (lf 128657088397396) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15772442787) (lf 828753600833699860) (lf 15772442787) (lf 15772442787)) (lf 3350935))) (node (node (node (lf 10000343173) (lf 3506547) (lf 10000343173) (lf 10000343173)) (node (lf 57727112224777) (lf 14630469672) (lf 57727112224777) (lf 57727112224777)) (node (lf 119310502109321) (lf 1103466581033435156) (lf 119310502109321) (lf 119310502109321)) (node (lf 109412288176132714901618730) (lf 909835988728627270) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 1695889) (lf 94563771711499) (lf 1695889) (lf 1695889)) (node (lf 16040452267) (lf 126455380754476) (lf 16040452267) (lf 16040452267)) (node (lf 14295916739) (lf 134703463465030) (lf 14295916739) (lf 14295916739)) (lf 16577781943)) (node (node (lf 1237141) (lf 15704342539) (lf 1237141) (lf 1237141)) (node (lf 12685041819) (lf 9150639008433912496192) (lf 12685041819) (lf 12685041819)) (node (lf 122610245066955) (lf 1071957875511640072) (lf 122610245066955) (lf 122610245066955)) (lf 3244315)) (node (node (lf 1286289) (lf 1053928081825906716) (lf 1286289) (lf 1286289)) (node (lf 11953940559313576148996) (lf 1117019159478976598) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1099005867797004452) (lf 7969885235038023893014) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3260743))) (node (node (node (lf 1368199) (lf 3473789) (lf 1368199) (lf 1368199)) (node (lf 11745452195) (lf 7822239236948668891180) (lf 11745452195) (lf 11745452195)) (node (lf 14698504387) (lf 1103490770423824406) (lf 14698504387) (lf 14698504387)) (lf 16040943847)) (node (node (lf 139273) (lf 12886007872) (lf 139273) (lf 139273)) (node (lf 106114751766673) (lf 8486457137089800208438) (lf 106114751766673) (lf 106114751766673)) (node (lf 12544200349672429617172) (lf 1103512763743715396) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1007725)) (node (node (lf 972878684649324680) (lf 6715389547731715719196) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12684992669) (lf 8412724213885960978504) (lf 12684992669) (lf 12684992669)) (node (lf 53332690001951) (lf 5682263784414951669772) (lf 53332690001951) (lf 53332690001951)) (lf 3326247)) (node (node (lf 11208532131) (lf 125354795368476) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 8634103170363527299168) (lf 14295801989) (lf 14295801989)) (node (lf 131407277777095) (lf 7453250307880231714852) (lf 131407277777095) (lf 131407277777095)) (lf 3424597)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408225) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 94569074278532) (lf 1035927976698888232) (lf 94569074278532) (lf 94569074278532)) (node (lf 1646665) (lf 1103475376321282056) (lf 1646665) (lf 1646665)) (node (lf 57731273498697) (lf 7305703377987562766374) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1663115) (lf 85771235803164) (lf 1663115) (lf 1663115)) (node (lf 97318390292621) (lf 109962706092076) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1103490771363348516) (lf 7449731143) (lf 7449731143)) (lf 1007667)) (node (node (lf 14161240211) (lf 1053958870097805396) (lf 14161240211) (lf 14161240211)) (node (lf 30239992635415) (lf 128655075131446) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526426882133) (lf 6051207670890045292552) (lf 66526426882133) (lf 66526426882133)) (lf 3227913)) (node (node (lf 86322065875085) (lf 9150404801462079504412) (lf 86322065875085) (lf 86322065875085)) (node (lf 12953575609) (lf 8412724220483030745172) (lf 12953575609) (lf 12953575609)) (node (lf 6778806339) (lf 7453223273088327909388) (lf 6778806339) (lf 6778806339)) (lf 3375413))) (node (node (node (lf 1089541) (lf 3391851) (lf 1089541) (lf 1089541)) (node (lf 1035923583015338118) (lf 1008922871206674472) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7047159881) (lf 1103475376589717516) (lf 7047159881) (lf 7047159881)) (node (lf 136904835915977) (lf 972878685991010346) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 253963) (lf 119852807553035) (lf 253963) (lf 253963)) (node (lf 3154468903) (lf 8412697176895033917484) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 134702523826218) (lf 1728595) (lf 1728595)) (lf 2040053)) (node (node (lf 954848892909928580) (lf 14630469643) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 9076653869361651925142) (lf 1053947873035206720) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136904298930377) (lf 828755799051681800) (lf 136904298930377) (lf 136904298930377)) (lf 3195157)) (node (node (lf 1826975) (lf 8633977032190565351452) (lf 1826975) (lf 1826975)) (node (lf 15235326147) (lf 1053962166686400598) (lf 15235326147) (lf 15235326147)) (node (lf 59930430971973) (lf 8191327227616722354196) (lf 59930430971973) (lf 59930430971973)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3408249) (lf 11074117765) (lf 11074117765)) (node (lf 10920940892388331913224) (lf 15033172008) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 972888033719779464) (lf 1103475377126588436) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 130857655943338) (lf 1071965575314260038) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 1302663) (lf 1026915279751708683) (lf 1302663) (lf 1302663)) (node (lf 1450033) (lf 7379562420672666271798) (lf 1450033) (lf 1450033)) (node (lf 981901281160872082) (lf 134706147819630) (lf 981901281160872082) (lf 981901281160872082)) (lf 206716307161176)) (node (node (lf 1777815) (lf 819740897712603164) (lf 1777815) (lf 1777815)) (node (lf 12819194011) (lf 8265096218100487585864) (lf 12819194011) (lf 12819194011)) (node (lf 122060489244826) (lf 7969876220142187741192) (lf 122060489244826) (lf 122060489244826)) (lf 3375389)) (node (node (lf 15101075613) (lf 8412697168098940895260) (lf 15101075613) (lf 15101075613)) (node (lf 117111478853827) (lf 16643981398) (lf 117111478853827) (lf 117111478853827)) (node (lf 1892455) (lf 7453223280784909303834) (lf 1892455) (lf 1892455)) (lf 3162443))) (node (node (node (lf 9740061023700435124228) (lf 85770966892555) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8633859947400709554314) (lf 8486322023603420708908) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8634058124478159274122) (lf 1103509462121775126) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 16040911023)) (node (node (lf 11879456909) (lf 109960223178824) (lf 11879456909) (lf 11879456909)) (node (lf 864788446912544912) (lf 1008906378532274230) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098997070630109332) (lf 1103509465343000646) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 2007229)) (node (node (lf 10404368998033136959498) (lf 8043555121041219354652) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11732417495893667069982) (lf 123158724870216) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 123710025195679) (lf 6493920523659648335884) (lf 123710025195679) (lf 123710025195679)) (lf 3162411)) (node (node (lf 11476983971) (lf 128653330300956) (lf 11476983971) (lf 11476983971)) (node (lf 1630279) (lf 128657893703776) (lf 1630279) (lf 1630279)) (node (lf 128108608413863) (lf 7969786163542802956324) (lf 128108608413863) (lf 128108608413863)) (lf 3359063)))) (node (node (node (node (lf 1335429) (lf 3375461) (lf 1335429) (lf 1335429)) (node (lf 1026915284114751620) (lf 954868679756480552) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 5973286983) (lf 1103489669972656136) (lf 5973286983) (lf 5973286983)) (node (lf 57731273269289) (lf 891813892429758502) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 9887652990688889487364) (lf 1053928083772227612) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 97318390243469) (lf 8412670155297269645356) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714443) (lf 1103509463061299236) (lf 16040714443) (lf 16040714443)) (lf 13651140118577370775602)) (node (node (lf 5704425491) (lf 123154631229526) (lf 5704425491) (lf 5704425491)) (node (lf 11437512780695877238806) (lf 8043681241621995257920) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 53332287332425) (lf 7305586267904576503816) (lf 53332287332425) (lf 53332287332425)) (lf 3178765)) (node (node (lf 103914386137229) (lf 864776896133988380) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953559217) (lf 123159530176596) (lf 12953559217) (lf 12953559217)) (node (lf 7181459491) (lf 891813890684928012) (lf 7181459491) (lf 7181459491)) (lf 3506485))) (node (node (node (lf 4630585349) (lf 3162479) (lf 4630585349) (lf 4630585349)) (node (lf 26940786663461) (lf 1117009263874179112) (lf 26940786663461) (lf 26940786663461)) (node (lf 99135754527523827993837576) (lf 1103489670241091596) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16712016073) (lf 972878686393663536) (lf 16712016073) (lf 16712016073))) (node (node (lf 385055) (lf 128652189450280) (lf 385055) (lf 385055)) (node (lf 7449468967) (lf 8486511174787770613804) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 134702523875376) (lf 5704933395) (lf 5704933395)) (lf 8121147495)) (node (node (lf 10256777031044682629126) (lf 1117015861950873696) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12953526455) (lf 119859653066816) (lf 12953526455) (lf 12953526455)) (node (lf 1117015867454554312) (lf 7969786148149640167432) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3162391)) (node (node (lf 12819095703) (lf 8265096193911231774748) (lf 12819095703) (lf 12819095703)) (node (lf 14161633475) (lf 1053965465221333078) (lf 14161633475) (lf 14161633475)) (node (lf 13134568226422340206660) (lf 7305649325995941199894) (lf 13134568226422340206660) (lf 13134568226422340206660)) (lf 3178821))) (node (node (node (lf 13221798021) (lf 3506553) (lf 13221798021) (lf 13221798021)) (node (lf 10994736874783114616842) (lf 15301640232) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1663051) (lf 1103490770289606676) (lf 1663051) (lf 1663051)) (node (lf 7315742765) (lf 1071984267011932264) (lf 7315742765) (lf 7315742765))) (node (node (lf 1695903) (lf 900819990092513334) (lf 1695903) (lf 1695903)) (node (lf 26941055115281) (lf 900819986804178998) (lf 26941055115281) (lf 26941055115281)) (node (lf 46734814781461) (lf 1103500668712976446) (lf 46734814781461) (lf 46734814781461)) (lf 136904835801273)) (node (node (lf 1515669) (lf 85767678656540) (lf 1515669) (lf 1515669)) (node (lf 104466222497946) (lf 116561655005256) (lf 104466222497946) (lf 104466222497946)) (node (lf 6241869909) (lf 8191246156226359771144) (lf 6241869909) (lf 6241869909)) (lf 3522845)) (node (node (lf 15101075601) (lf 8412724189696705167388) (lf 15101075601) (lf 15101075601)) (node (lf 125908377182403) (lf 123159932829786) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029808136231) (lf 909828290133966874) (lf 61029808136231) (lf 61029808136231)) (lf 3178833))) (node (node (node (lf 9740205152083120300038) (lf 125353386082315) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 24741897609229) (lf 7379562415175108132908) (lf 24741897609229) (lf 24741897609229)) (node (lf 1654924) (lf 1103478676064174106) (lf 1654924) (lf 1654924)) (lf 16040927409)) (node (node (lf 1204243) (lf 1053952273028038728) (lf 1204243) (lf 1204243)) (node (lf 417811) (lf 8265123229802647207990) (lf 417811) (lf 417811)) (node (lf 48934106587207) (lf 1103512764146368586) (lf 48934106587207) (lf 48934106587207)) (lf 3195139)) (node (node (lf 14698143899) (lf 8633850931400998748188) (lf 14698143899) (lf 14698143899)) (node (lf 12953575583) (lf 9150620998433449492552) (lf 12953575583) (lf 12953575583)) (node (lf 1008928926708908190) (lf 7305577262904345001996) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3309867)) (node (node (lf 15235113123) (lf 900814488306286632) (lf 15235113123) (lf 15235113123)) (node (lf 98530627489893313900199942) (lf 9150639028225121796196) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 135805726941383) (lf 972878685588357156) (lf 135805726941383) (lf 135805726941383)) (lf 3227993))))) (node (node (node (node (node (lf 548869) (lf 3440987) (lf 548869) (lf 548869)) (node (lf 55528357437477) (lf 1053936877918584872) (lf 55528357437477) (lf 55528357437477)) (node (lf 127007083520195) (lf 136355146301546) (lf 127007083520195) (lf 127007083520195)) (node (lf 9076870068535266394278) (lf 8191246171619522560036) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 106507) (lf 774704900767711243) (lf 106507) (lf 106507)) (node (lf 11068262641749675245580) (lf 105564659515436) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 647239) (lf 1103473179177041956) (lf 647239) (lf 647239)) (lf 1900720)) (node (node (lf 10134659219) (lf 13422911560) (lf 10134659219) (lf 10134659219)) (node (lf 1466515) (lf 9150593966940080570422) (lf 1466515) (lf 1466515)) (node (lf 47834326425623) (lf 5460866824533992112136) (lf 47834326425623) (lf 47834326425623)) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 7822239228152575868956) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 175926223028272) (lf 1008922871206690900) (lf 175926223028272) (lf 175926223028272)) (node (lf 6510321753) (lf 8781316788803793485836) (lf 6510321753) (lf 6510321753)) (lf 3457325))) (node (node (node (lf 1204363) (lf 3539301) (lf 1204363) (lf 1204363)) (node (lf 88859811084653856798556166) (lf 1008916274136809512) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729259986953) (lf 1103509461182251016) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282128667113555558440) (lf 1071957877524906022) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 11610988677) (lf 94560953106443) (lf 11610988677) (lf 11610988677)) (node (lf 846771849111306380) (lf 1008900880974135340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 6510207049) (lf 1103489671985922086) (lf 6510207049) (lf 6510207049)) (lf 2023651)) (node (node (lf 10537312403) (lf 1106006) (lf 10537312403) (lf 10537312403)) (node (lf 135802102669463) (lf 8265096213702441074752) (lf 135802102669463) (lf 135802102669463)) (node (lf 12691900407449987481672) (lf 7305649318299359805448) (lf 12691900407449987481672) (lf 12691900407449987481672)) (lf 3162383)) (node (node (lf 6375596059) (lf 8633941003393546321948) (lf 6375596059) (lf 6375596059)) (node (lf 5033730115) (lf 9150621005030519259220) (lf 5033730115) (lf 5033730115)) (node (lf 15772475619) (lf 828752501322055700) (lf 15772475619) (lf 15772475619)) (lf 3277119))) (node (node (node (lf 4630683653) (lf 3482023) (lf 4630683653) (lf 4630683653)) (node (lf 57727112241161) (lf 136347495612456) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125705) (lf 1103509461450686476) (lf 119310502125705) (lf 119310502125705)) (node (lf 109412288176133265261609034) (lf 999903583229689918) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1187975) (lf 819749693805658123) (lf 1187975) (lf 1187975)) (node (lf 16040468655) (lf 8634103141776224976940) (lf 16040468655) (lf 16040468655)) (node (lf 6107586579) (lf 1103509463866605616) (lf 6107586579) (lf 6107586579)) (lf 7986667575)) (node (node (lf 12282159251) (lf 15436144742) (lf 12282159251) (lf 12282159251)) (node (lf 12819341483) (lf 8634103152771341254720) (lf 12819341483) (lf 12819341483)) (node (lf 104576584825608357357961242) (lf 972878683709308936) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3326231)) (node (node (lf 1581215) (lf 1008892084881113116) (lf 1581215) (lf 1581215)) (node (lf 55531042054213) (lf 1117018059967332438) (lf 55531042054213) (lf 55531042054213)) (node (lf 128108474425541) (lf 891813891356016662) (lf 128108474425541) (lf 128108474425541)) (lf 3162439))) (node (node (node (lf 581639) (lf 3391869) (lf 581639) (lf 581639)) (node (lf 11611234467) (lf 16643981352) (lf 11611234467) (lf 11611234467)) (node (lf 13893198019) (lf 1103473178237517846) (lf 13893198019) (lf 13893198019)) (node (lf 1648378493627121710) (lf 8560262136579375169606) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 3288473613) (lf 12214255627) (lf 3288473613) (lf 3288473613)) (node (lf 106114751783085) (lf 954863182332723254) (lf 106114751783085) (lf 106114751783085)) (node (lf 12544200349672429731908) (lf 1103492972534120516) (lf 12544200349672429731908) (lf 12544200349672429731908)) (lf 1121530463204868280)) (node (node (lf 1777801) (lf 1053928081825529884) (lf 1777801) (lf 1777801)) (node (lf 1548445) (lf 13422477384) (lf 1548445) (lf 1548445)) (node (lf 1826911) (lf 8781623031379431981064) (lf 1826911) (lf 1826911)) (lf 3227943)) (node (node (lf 2886000675) (lf 8486529180390187106332) (lf 2886000675) (lf 2886000675)) (node (lf 117111478853765) (lf 128657491050586) (lf 117111478853765) (lf 117111478853765)) (node (lf 128108608643271) (lf 828755800930730020) (lf 128108608643271) (lf 128108608643271)) (lf 3277139)))) (node (node (node (node (lf 286739) (lf 3244383) (lf 286739) (lf 286739)) (node (lf 88255274378863047984037892) (lf 954863182198259752) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1035937878814244998) (lf 1103466580228128776) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 9076870067985174806694) (lf 8560289139485441769508) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1155211) (lf 900805696441352220) (lf 1155211) (lf 1155211)) (node (lf 11068532859376786243596) (lf 8486403088396713525292) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 6375989323) (lf 101166076616740) (lf 6375989323) (lf 6375989323)) (lf 974899)) (node (node (lf 10403111059) (lf 1008922873824018516) (lf 10403111059) (lf 10403111059)) (node (lf 169328146415636) (lf 125356540198966) (lf 169328146415636) (lf 169328146415636)) (node (lf 1777753) (lf 828743704423596040) (lf 1777753) (lf 1777753)) (lf 3514795)) (node (node (lf 1279072873654419468) (lf 8412535038512355262492) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 21475369008) (lf 14227783764) (lf 21475369008) (lf 21475369008)) (node (lf 1859683) (lf 6272631652368769122316) (lf 1859683) (lf 1859683)) (lf 3244337))) (node (node (node (lf 1597587) (lf 3228009) (lf 1597587) (lf 1597587)) (node (lf 127005875298467) (lf 13422362664) (lf 127005875298467) (lf 127005875298467)) (node (lf 57730333745221) (lf 1103466580496564236) (lf 57730333745221) (lf 57730333745221)) (node (lf 128108608659657) (lf 8191327237512327004198) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 139271) (lf 116553870016523) (lf 139271) (lf 139271)) (node (lf 3288719399) (lf 1116987273641639980) (lf 3288719399) (lf 3288719399)) (node (lf 184723188547600) (lf 1103503965637296166) (lf 184723188547600) (lf 184723188547600)) (lf 1859763)) (node (node (lf 14295474325) (lf 1026940568519524363) (lf 14295474325) (lf 14295474325)) (node (lf 135801968320663) (lf 116561118134336) (lf 135801968320663) (lf 135801968320663)) (node (lf 136903762026697) (lf 7305658325498614562824) (lf 136903762026697) (lf 136903762026697)) (lf 3293455)) (node (node (lf 1302683) (lf 8265042150715703230492) (lf 1302683) (lf 1302683)) (node (lf 13356277955) (lf 136353669906516) (lf 13356277955) (lf 13356277955)) (node (lf 8634112179769926238370) (lf 7453250299084138692628) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3539315) (lf 11074084997) (lf 11074084997)) (node (lf 57727649128457) (lf 1026943867054456872) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 1103472078591655956) (lf 128106595131529) (lf 128106595131529)) (node (lf 131407411765419) (lf 972886383511928902) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1302667) (lf 981879282806915083) (lf 1302667) (lf 1302667)) (node (lf 12819226791) (lf 9150638997438796218412) (lf 12819226791) (lf 12819226791)) (node (lf 14295916691) (lf 134704671424600) (lf 14295916691) (lf 14295916691)) (lf 2039929)) (node (node (lf 10134659209) (lf 16644104312) (lf 10134659209) (lf 10134659209)) (node (lf 12684976283) (lf 128655746220096) (lf 12684976283) (lf 12684976283)) (node (lf 122610245066907) (lf 7305766411889671651336) (lf 122610245066907) (lf 122610245066907)) (lf 3277083)) (node (node (lf 1581213) (lf 1116978477548617756) (lf 1581213) (lf 1581213)) (node (lf 11953940565910645915652) (lf 15435874390) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9003056068993060733092) (lf 8560262110191096102934) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3293511))) (node (node (node (lf 1630343) (lf 3506557) (lf 1630343) (lf 1630343)) (node (lf 129204361715875) (lf 819749695953223724) (lf 129204361715875) (lf 129204361715875)) (node (lf 15772246211) (lf 1103492969447112726) (lf 15772246211) (lf 15772246211)) (lf 16040943823)) (node (node (lf 401425) (lf 12885426187) (lf 401425) (lf 401425)) (node (lf 12953460909) (lf 8634031089679745056822) (lf 12953460909) (lf 12953460909)) (node (lf 119311307530437) (lf 1103492972668338246) (lf 119311307530437) (lf 119311307530437)) (lf 1007709)) (node (node (lf 1269787) (lf 7084324429206577840156) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 8486511190180933402696) (lf 1564735) (lf 1564735)) (node (lf 52232909938767) (lf 6051198665889813790732) (lf 52232909938767) (lf 52232909938767)) (lf 3408169)) (node (node (lf 11476967587) (lf 8634112140179386712092) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 9150612004428334268512) (lf 15369543813) (lf 15369543813)) (node (lf 131407277777063) (lf 828759099465662500) (lf 131407277777063) (lf 131407277777063)) (lf 3473749)))) (node (node (node (node (lf 1106053) (lf 3440993) (lf 1106053) (lf 1106053)) (node (lf 125355869642914) (lf 1053942375476805672) (lf 125355869642914) (lf 125355869642914)) (node (lf 4899528773) (lf 1103478674856214536) (lf 4899528773) (lf 4899528773)) (node (lf 57731273498665) (lf 7969786164642314584102) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1155085) (lf 981870486713761803) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 954857684774584364) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449862223) (lf 1103492970386636836) (lf 7449862223) (lf 7449862223)) (lf 811091)) (node (node (lf 7748434236364146507923) (lf 14228185172) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 34638307581975) (lf 136351656640566) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 6124994647185017716744) (lf 53332287348809) (lf 53332287348809)) (lf 3260681)) (node (node (lf 10537312397) (lf 100066027552796) (lf 10537312397) (lf 10537312397)) (node (lf 12953575601) (lf 8486511196778003169364) (lf 12953575601) (lf 12953575601)) (node (lf 7181492323) (lf 8781388846397831544844) (lf 7181492323) (lf 7181492323)) (lf 3391797))) (node (node (node (lf 872488965) (lf 3441003) (lf 872488965) (lf 872488965)) (node (lf 1035927981061849222) (lf 1026937269984591912) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 5973286921) (lf 1103478675124649996) (lf 5973286921) (lf 5973286921)) (node (lf 16712016101) (lf 8560199070791429079082) (lf 16712016101) (lf 16712016101))) (node (node (lf 385035) (lf 123154362794024) (lf 385035) (lf 385035)) (node (lf 4228243499) (lf 8634058105779951190060) (lf 4228243499) (lf 4228243499)) (node (lf 5839167571) (lf 1103490771766001706) (lf 5839167571) (lf 5839167571)) (lf 2007269)) (node (node (lf 1237015) (lf 14630871130) (lf 1237015) (lf 1237015)) (node (lf 9076626847213796245654) (lf 1116998268757917760) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272265) (lf 7305676339897124077576) (lf 15101272265) (lf 15101272265)) (lf 3227925)) (node (node (lf 10671579287) (lf 9150485866255372320796) (lf 10671579287) (lf 10671579287)) (node (lf 13624729795) (lf 14630469718) (lf 13624729795) (lf 13624729795)) (node (lf 59930430971941) (lf 6125057705276382412822) (lf 59930430971941) (lf 59930430971941)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3424633) (lf 13221601413) (lf 13221601413)) (node (lf 1400875) (lf 1035953265466703912) (lf 1400875) (lf 1400875)) (node (lf 1044945627757707400) (lf 1103478675661520916) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 129207784521898) (lf 1071967774337515594) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1433735) (lf 1053936877918584843) (lf 1433735) (lf 1433735)) (node (lf 26941189365801) (lf 8265006136212335362102) (lf 26941189365801) (lf 26941189365801)) (node (lf 1744981) (lf 1103489673596534846) (lf 1744981) (lf 1744981)) (lf 206716307046488)) (node (node (lf 14563860617) (lf 864776894657396764) (lf 14563860617) (lf 14563860617)) (node (lf 12013887643) (lf 8412670170690432434248) (lf 12013887643) (lf 12013887643)) (node (lf 122060489179290) (lf 8560172030501967134728) (lf 122060489179290) (lf 122060489179290)) (lf 3391773)) (node (node (lf 1581201) (lf 8634058096983858167836) (lf 1581201) (lf 1581201)) (node (lf 125907571876035) (lf 8412724223781565628506) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029942616135) (lf 828753601236353050) (lf 61029942616135) (lf 61029942616135)) (lf 3195211))) (node (node (node (lf 9740205138888510980100) (lf 9060024331) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1417261) (lf 8633895976193365557292) (lf 1417261) (lf 1417261)) (node (lf 13624713357) (lf 1103512760656707606) (lf 13624713357) (lf 13624713357)) (lf 131407411994831)) (node (node (lf 1187977) (lf 1008916276754251848) (lf 1187977) (lf 1187977)) (node (lf 1466419) (lf 1026920777310191670) (lf 1466419) (lf 1466419)) (node (lf 9002984002601856041108) (lf 1103512763877933126) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1999036)) (node (node (lf 120407194837147) (lf 8264916049926136627228) (lf 120407194837147) (lf 120407194837147)) (node (lf 1432179319744348190) (lf 8486529204579442917448) (lf 1432179319744348190) (lf 1432179319744348190)) (node (lf 123160269373646) (lf 828743704692031500) (lf 123160269373646) (lf 123160269373646)) (lf 3195179)) (node (node (lf 12013854883) (lf 136349911810076) (lf 12013854883) (lf 12013854883)) (node (lf 47833655337027) (lf 136354475212896) (lf 47833655337027) (lf 47833655337027)) (node (lf 131407143526599) (lf 855785095276511268) (lf 131407143526599) (lf 131407143526599)) (lf 3408215)))) (node (node (node (node (lf 1597573) (lf 3391845) (lf 1597573) (lf 1597573)) (node (lf 125355869642884) (lf 1026926274868150312) (lf 125355869642884) (lf 125355869642884)) (node (lf 7047028807) (lf 1103490769484300296) (lf 7047028807) (lf 7047028807)) (node (lf 66527500738633) (lf 909828290939273254) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731940485) (lf 1053928081825431563) (lf 9731940485) (lf 9731940485)) (node (lf 103915728511117) (lf 8634031084182186917932) (lf 103915728511117) (lf 103915728511117)) (node (lf 14966972615) (lf 1103512761596231716) (lf 14966972615) (lf 14966972615)) (lf 2023669)) (node (node (lf 1946329093) (lf 125353386082390) (lf 1946329093) (lf 1946329093)) (node (lf 101717107957927) (lf 8265042170506912530496) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526963769429) (lf 7969669054559328321544) (lf 66526963769429) (lf 66526963769429)) (lf 3195149)) (node (node (lf 846763051944411276) (lf 8043645193033766928412) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526449) (lf 8486529211176512684116) (lf 12953526449) (lf 12953526449)) (node (lf 15504023779) (lf 972878683977744396) (lf 15504023779) (lf 15504023779)) (lf 3522869))) (node (node (node (lf 1409392645) (lf 3244399) (lf 1409392645) (lf 1409392645)) (node (lf 22542605918217) (lf 14227767336) (lf 22542605918217) (lf 22542605918217)) (node (lf 119310502125765) (lf 1103490769752735756) (lf 119310502125765) (lf 119310502125765)) (node (lf 1117020816129425608) (lf 1044936280431722544) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 647199) (lf 136348770959400) (lf 647199) (lf 647199)) (node (lf 7449600047) (lf 8634085127377715462188) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 1103490772168654896) (lf 6107619411) (lf 6107619411)) (lf 8121147479)) (node (node (lf 10256777044238822162438) (lf 15033491552) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 136902151184567) (lf 8412724209487914467392) (lf 136902151184567) (lf 136902151184567)) (node (lf 1794139) (lf 855785093397463048) (lf 1794139) (lf 1794139)) (lf 3211543)) (node (node (lf 14966579351) (lf 8412670146501176623132) (lf 14966579351) (lf 14966579351)) (node (lf 15235375299) (lf 1117015860944044118) (lf 15235375299) (lf 15235375299)) (node (lf 13134568226422340206628) (lf 6494001593950499291158) (lf 13134568226422340206628) (lf 13134568226422340206628)) (lf 3195205))) (node (node (node (lf 1105927) (lf 3539321) (lf 1105927) (lf 1105927)) (node (lf 10994736874783047434250) (lf 1117019159478976552) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 12175256455500754599946) (lf 1103500665894404116) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 7315693613) (lf 7969885257028256448574) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695919) (lf 100064618528822) (lf 1695919) (lf 1695919)) (node (lf 35737416572945) (lf 8265042165009354391606) (lf 35737416572945) (lf 35737416572945)) (node (lf 51133264076869) (lf 1103503967247908926) (lf 51133264076869) (lf 51133264076869)) (lf 1121531563521933528)) (node (node (lf 1777813) (lf 981870486713860124) (lf 1777813) (lf 1777813)) (node (lf 103366039781530) (lf 1008916274136924232) (lf 103366039781530) (lf 103366039781530)) (node (lf 6241869853) (lf 8560181037701221892104) (lf 6241869853) (lf 6241869853)) (lf 3359011)) (node (node (lf 1008911880251736208) (lf 8486511165991677591580) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 14295834821) (lf 8634103167064992415834) (lf 14295834821) (lf 14295834821)) (node (lf 108203214782563847118798918) (lf 828753601907441700) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3211601))) (node (node (node (lf 13490004101) (lf 128651921014795) (lf 13490004101) (lf 13490004101)) (node (lf 26941055082509) (lf 7822284272944942678060) (lf 26941055082509) (lf 26941055082509)) (node (lf 13557596300) (lf 134702523695130) (lf 13557596300) (lf 13557596300)) (lf 1949928)) (node (node (lf 1543675923) (lf 1117002667811340360) (lf 1543675923) (lf 1543675923)) (node (lf 1499315) (lf 8412697182392592056374) (lf 1499315) (lf 1499315)) (node (lf 52232775721031) (lf 1103503968992739416) (lf 52232775721031) (lf 52232775721031)) (lf 3227907)) (node (node (lf 14698111123) (lf 9150359765465805717532) (lf 14698111123) (lf 14698111123)) (node (lf 12819292335) (lf 126457259802696) (lf 12819292335) (lf 12819292335)) (node (lf 123160269275294) (lf 7453151215494289850380) (lf 123160269275294) (lf 123160269275294)) (lf 3326251)) (node (node (lf 8338730055520019054755) (lf 954857684640038952) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 98531217785703672605851654) (lf 128658162139236) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 135805726941351) (lf 1044936279626416164) (lf 135805726941351) (lf 135805726941351)) (lf 3277145))))))
set_option maxRecDepth 524288 in
private def p32394 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x13c041472d8c66020a061c72d01851d9622480828e831d9404e473990821ce2395c0610186018439588510e823e8409d4fdd84ee0b8a7edc08b1ec53f6679a87109faf1ee43db838e9fab1d2c3e44fd39d72183a7e8c08f1f9f025423e4fa387563e8a792c2b51e493f363ee84b29f971f243ebc8630fad3f2604982c101c13f1e07d80e08e4f0184061872710c21c4403c8005043d3f1617880e09f873d6c23e4fc180c23f027a5c0c31e9604f23e5c0c30e4e1cac43088510e221f2c7e0c077000e0ff223ac09508e93efe03682c301c13ef621684ac9f4b01847d2476b862e1daa7ddc4a30b013ee621084ae9f6f00dc04e4fb58676054c199472f81861cbc7d9c811108619a27d8c2c30d053ebe16086829f57121403083ab1f553eb60308fab88420ffa780c0c31e021c9a7d3cfa701853ea607980e09f4f1cac38a80789f4b001c03b47318e62030a7d1c64508c93e8618982328f8f3c043e34f9f8e2a1f827cec7270185087e10f82269f373e6c061484b90d2212c34e4f4f8b0612ca7a0c061047e00ec03a478f8e2a1e3a797cf4100f91dae0308f4f10221dac112800f000a3cba7a7c0610e321d147a74f9b8e5a1e9e42087a69f333d343a64f33802a030c79986fc8efb20443be4f97858e19ea3e0c8510f813e5610b821b1f2707bc15247d18f5a1f423b2c76501853e4602a82971f1f07bc10a47298e52030a7c6c2c70cfd3e2e7b8838e9f1303d417a4f8785de0a9279fc1ed1e7d3e1603080e5013201dc7c1c7150e413e06082813a9eff156c25f85690a8d3df62b48bf09e3b01b478e4f7b81520a9a12cc08b04b13de616d838e9eef19cc33f477b90821dea7bac7e50f5a1c92391c77d10221c8a7b9c0f5053a0bd27adc08f01ea0a747ad4f7190ae1ec27b7c2c304653db63698f6b8de6215443488669ed31e6c3b8c8470ee13c8e0618f2300ed1c3e38787f09e3b0b0c78e4ec59d8a1622402c8691009215e42c88569ecf1cbc06147eb90d21faa385c70b0de53d160798f448e6b1cd443187129ecb0b54341470781e21c1a790c0c9019e3c823bbc0c31e661dda3bac8610ee91d9e42887668e2b214438a4f5d80ca090c7ae4f6380c6030c7a581429ec30ec42404f5f9e0a1b4a3c6c7770f1a0b8a7aec03900e91c7e431871e8f171e2c1714f5b80aa02aa7a9c8630eed3d260328f528ecb1c9c430871c8e0f023c02580aa8df71d943b586fb0e0e1c443e78f489eb31cac0614f499e9201e27abc8510f953d563b588110f9d3d4e0f382269ea30eac28484049e9f01d4001813a8f1b218c3c647038e06030a7a6c8510e813d2e3a088510e551c0e381872c8f231c1c3c84f49800e0ffa7a3c05504293d1604781971e411cf6430873c9e8701d47a0c0c31e473c8c3884f3f859e01b419082329e7b21043a7474384122ee2381c7030e8604ea795cf2b0ec93cee0d1813a9e7321843b2474b90c61d2a79bc49b0b013cd643087c69e67218c3944f3181920bd23b4c74310821da2797c13b00ea3cb639e8f2b90c21c42794c8630e693a7e04a8e9e9e4f1c1c3b5483590d220d210fc76b01861c1c3974217842e007410f4f2583ce08923c5c0c30f163c8e43087269e43014c0554f1f80da0b3c78ec1ed04653c6e35f8ab09e3301bc1d7840e9e2f007c018821490cb21943794f15893e1602789c6b907be13ca788c1f703f21aca6e1c2231b853c3e2998f0d8d6a0d0c371470f8e1e2172785c6b90ded3c261e084809e0f1af430c86d09e0b21543cbc8690f2d1c3642b870d0f620e1a781c2d5070d3c0637d87dd095d3bfe36183f90a153bf63658efb8d6a0d043714ef98d961ad419f86e29dbb1ad476e4ef79d4600ca77ac05504311e8643987a09de7037c2bf4ef186ce1bda777c53b1db13bb61b38eeb8d6a1bda774c63d0cfd3b9e28c8aa88f331e641c4870d0f613a9618686f31d4a1e62772c2f904460c62771c7590fdb21643f64803900621cc3aa4ee190e6200a76fc80310e6214a76ec6310dbd3b6e07d82f49db31ad431e86de8feb21cc3fa4ed786b60d7418282749dab1d64769c8590f310bae17982eb01c13b460fe82cd04e93b3e3508e889d9b0b2413a4ecb87d611e2263c4b9098e3b261e580150f7a218437c4ec788e211e2762c85710b2205a2e5c6b70b953b0e2898ec1896e139a75fc1f103de0d7a75ec35b06be024c0f782cb04e93aee24f8e989d73025424c83b708e93ade6af841f1ab53ad61b2835e9d67127c0df85789d630da437b4d5f886a10746af440b80de102a757c7cd1d5b21043a14eab8bce17c43594ea981a603640194ea78de62084752c85910d53a8e0f881f30d653a86037849908153a7e24d84749d3b19fc34382c71d37128c0704e99836a15e2406c86110193a5e06380d503bd1b9e35a86e69d2b036c0ef4e9380d203e40414e9180d2113c041457b895a1f1c43087dc8aef15ec06e85769d1f1bcc1c3886710d21eba385c86b0e1a1e64433870b10aa39da746c6a31d170db437b4e8986d61bda743c6d30b7e3a1642a881f90d2207a741c6a30ded3a063008e729cff156c2a34e7d822a060273dc6c10da939e626684cf006539de36a8e758d1e0c2a739c1f5059208ea738c55b0dd615a425f85449cdf39bc28c851b163d39be58d852316612b767378add0a462bd2737c5190a362b7a736c22304a1) (ReplayFast.packedGroup 6 0x1bda836c55d20d942467b88388a11f074c0e280e0a11b14b42c6508b825e13d20c6c121031942263c4828ca10f09ac32950858de61a2436a50838b421732840cf6b0da141fe1358358a0fb0bbc341507b8a5e3b6283cc1ef04e941de046808b20dd41d642b8836a0e73dac36a50718112021c0c548079efe201c42b86d4a0df164c325506d89721522835c0650f9e3d5c7938f590016089a7d4c08f1f5141a600d8214a0cf0ebc21f840aa0cb3d8423a50638e3e1f22830c3ab084e39f61ff8fd900f1153e24f81af1cfa153c0e98578a0bf018c28488511d5e050a82ec6b70435416e01e80eb049e10cc03c50598b4e194282bc03d08360ffc82acfd900ed39f62a78e7ca0a7175c332505181f23a460288e90843b1acc75180330b460872827c1a9062e04ea826c0e900860272825c04f08a2020a7f9c71100f121a615a81e7062e21a22fec5ad1fe517de017810b021a104c2fb85fd0d6540ae01b902aa09308fc79243bb87760ee43594fe181160adc7f050479ea6097a822cf2b044d3e0618b8f810ed208921cec39d0ded21a6434825ea0870b1407d839705e93afe75f821aa083078c7a08f2b0449395e24584871cae39342f6903f8882103281ec06b037a03821ccc3990ded40be01b842d205d40ee21b903980ee1c6c3f284b2a06f061404d50358b42172a819c38306ce4082818c2c705e93f9e0358fe6a05f21ac03b502d85723d62815c71d013540a615b87490eea409c007825ea04f06940b85025853e1bda811c38320430bfc1af501f86fa038274dc1c11d3540762d38656a0370e941fe50198cde038280bc3b307e53a6e1698e9aa02b127c20850138b42195a808c7370e41403e1d7900d893e102a805c031043540262f68412a00f3ab4380500585421bda801c3af0815400640d87310e221f4403c800707f93ffe09e873d0e653ff628481429ff7138c0924ff99022199a7fbc1250e731ce43804ff5875e104a7dec5d508253ee6751821c9f6f1c5403c4fad89420ebc206486d81d610dc436486990d21de27d1c3a507fd3e7625080e09f0b0ebc22083f29eab015407982a11ea3066c0554eb785a60e0a73fcea70b85357e2e483f28ff31fe43af4873875e0fca438c71f01390ed63db838887670ed41d986b290df069c40d486d891612ba3c6c2ad04f207943c6825a90d71c4c38f809a90d31d9c792433983361bda198c3310d560ce2433cf5507fd1cae036872a8adf06b42b74741892e19a2263c0870e81087e032821e898b1314263486381de3ee237dc0670df521860768fbc90b302347d14851891e3d42427c0871f0921263088eb68e5b01a4396476580de1d92423c4871f5921160438fb6908710dc6af407980c201e203ac06100e901ee030807a80ef018403b407d80c201f2326c6e90c99192e374864a8c931ba432446478dd2191a2a5c6eb0a951516375854482e302240b8422580ca089204ec0870139096e045825a82eb02240ba440180ce10021ffc06707fd0266043809888c3023423043fd80ce0ff2202c0670809100e033840284530194114422d80ca08b2113c065044d08ae032822a8287018c0a1413d80c604f209fc063027d050603181408277018c09d445f811a117a231c08d08c5026e043809a84bf022c12f4465811a11922a4c6eb0a91151e375854690831bac73f425d811609720b9c08902e5208642c8820907b21a4424478390d21e0a3abc8690ead1bfe42886fe905f214441747fd90a21ff239bc8510e6d206e4308f9c8df3218437c47d590c220f23dcc8610fa91ede3dc87b68f3f1ee43cf47898f721e223b9c7b90ee51d763dc875c9033206c40c4809903620223fcc81b0ff11fc640d87f08eb7206c3ad43ad908e0eb241cc847107120b6423882c8fa7211c3e94823908e208a384c8730e1107ae43981ea906721cc419482990e620a23d6c7ad1089204e3d6881290031eb440047e58f5a1f923e2c7ad0f89204640888429063204441844c9908213223ffc8410ffd1bf643186fc8f7f218c3df476390c61d8a379c8710de5213643786f29093219c37947e790da1bca3ddc86b0de51a76427869c8ebf213434e470990921a72264c7e709910eb63dd83ac83d71d7c0f540158e120052382c70500291c0638080148dff1bfc00a46fd8dfa005237cc6f900290dd60d282b706e93c960328f249e7704140318f3a9edf01b47b74f7f8dd63dfa768c0931da13b360498ecc8b9b1adc2e64e8180da3a02119c06d046508ee036823a846f01b411b423580da08d211cc06d047109d604982748dbf1ad436f44f58d7213d2206c06f0819052e035814a8157023c05545d38d6e174a2e7c6b70b9d174635b85d089f71ae427d44f78d7213da279c6b909e513e635c84f8810701a404146e18d6a1b82372c6b50dc91b8e35a86e29cfb024473e418181220602207c06f081d104603784109dbb1b2476e4ea1876e3a82749c04f1d2539ce0368e729fe716ac0194787908e1e1a7aec0eb1eb93fc61b482a29fdf08f41714f81834a019418b8f809f371f74258456f8ade050c3a287a906ed15be2b78f9b06ed104e03784129fdb06d42c04feb8b161dee0da857e8e9f1dec3a747a990221ea23edc7ad0fb51d2643087489fd308247434fe7836203827f2c1ed04313f8e06480cd0b013f863bb825e9fbf0b3433d4fa180d2)) (q (ReplayFast.packedGroup 6 0x3f2c22f4e6b8756117a1cdc41511560e6c29e8e6aa38f068c88f4e6b883a39aa1cdc41d073639ae8e388dc873739ac35c86f706ce0e6a8ecc85523731e5c185439b9d2e1ae41cd86f6a023082c32f85c49cd7105c21086b900d235042789185095201a40358d1b1a1e03fc35c84d71d2e060c19c8d09007e026c80881249cd301a4043808d1a1211dc6a2487b90f63d2a6b1c2bd055e353433e8d38915722ac6b186dd237214cc20a806f00d2009400b8e691cd6350a734c41500d2009400b8421082e39a28ebce2f1a85475603780691a86107c6a551d38ac2162273ec013000a39f28e8c2f50d0d358e8dc91c71ac546e6481853b11553bf601e8077079a1efc3894e6b884210b431b83f31c9139a68e88d409c5f10842168e489b8b418c04d4d698d960cfc3704d6380de01a46b18e69087235726b1c421083e35a246ec06f00d2358c2108e649157471c46e806f00da01a400b80231ac638bc7328421115608fc1238e0b237239aa455c06f00d222aa46ec06f00d2237445b88b10a2e22ae70a88aa91bb3bf403780691c2a3714037806911ba107421b9057a38e35726e2d0571b89474631b83f2a0af01bc0348e1511ed36de2828db69c570e9482b4dc580de01a46e28e158c7a11626f0cde1049238526e2d1cf01b20354037806d11e2371470e91d11c55371606c80d500da01ac47a85051b8237148e8c57902ba42fa8e7c06f00da01a420e84371a5d23de8e788f70a26246a8e7c5110a3a23d28e6c23d047e34f28e5d15b061523ee3c782e291bb237476e88faa3931efc1e551c781b203542bf4769845a1da40a151c586da02a415451c38f2e0c328e0c29105e937be121823f1bdd23ee11188faa37f167c30551bd80de01a46a182431c7146ee00b8eff8046086a3fcc6c30ff23bfa8dcc63704353f0638b87cd08423f028dbc2af043d1bee37d8226a36b1ab435881fea36709d48d8c2ff235f0d941ad51ad874a10641fe51ab83c646a615e8226a34f12b47dbcfb70fc14696242845f07961f043ec51a3894210328d0c5f5224d467e06680cb0cf5467607d839703be162c0b6519b9e2208ca8cccef10155465e2a18174a32b06b415f8376a327018c0d58f66a32303cc0c980aaa31f0efc359518d856a08b28c5c11102951dfe078808285bb023432281e705ba089c8c5876c85bb0b7412dc25b0efe462e3d6866485bb0b748aad1550cc9424684886d6a1bf3ea48324dab8fce20e43234da986c6437a6d1cda91b5614146d1518980da08d401480e0a30f215440f85bc9007200c0c5518586c61bda8c1c6bd0da114be2978f12a3030f1c8bfc5930b794536346868f229945f634786d2a2f706cc87b517988e211fa8b5c59f22d545de2d082650ca50fa61b680a905490f5e1eb83e9006545d632f820705b60a3a8b9c52d217d407604a809320391dce413877304a145c67088e1f0c8a389a263c037098d45be3dd8ed3061541168228078a2db148c2b19072a2c702540499162a2d718bc2e550fda1fa16228b4c5390dc5459e105830e8ebf1d7c8b2c7f109cd458e3538656a2c30c343cf885f0da900660478019012600a410d82a6a2bf14a4279515d8b7e456e411879a9f0f0da47c3515985f20c328abc08f012204bc0cf515590223d9a8a9c6b70ded45462c985bea29f12e42745147812a02448a3514d89d2452e18691498f3e1fca8a3c4cb0ab1451600c80290429450e0478093054d45062f286b2a27f1f9c41185bca0c31234830513d854e44ee00c802904353e1e04780931f0d44e601b80771f06211289bc70f09d144d628f84b92137426c3dd5133a186139a898c2c903ea08d2897cf2d027544b61619126850b1e5c41e8285062107ee0fd81fd0d6544ae73885190ad2201440a8588a253022c1568f66a24f07b411a512580ca078c37c503f875e40fa891c0fb073e0bd2890c5dd0805447e0828f4a891f0234247881aa23b093c712511b857606b47ac511981f6445e0d980e0a22b03ec889c1b501c144462508410a21f0e243d787b10f2e443642b8e76a2173a1436951098b26170a883cf6b1cf5415682a83fc8f1b19143c65105806e026a881c1a3020a05c2880c2c505e943fe7cf84aea1fb206442650fb81da12147a54ffb808e3fea87cc6450ccd43de04982cb01c143d63298eb88e6b10c4271873500ed43ce07f81051ad91cd639a81249e97018c7a550f181fe06147ccc1a302e23e6409e50ef8b92086a876c05d006543ae0f2827d04b143a636686b2a1cf0bb41b490e581460a92871c1b7021e052a866c4992199438676987b0a1bf0de417f8358a1bb16442df50db896e144427450d98d9618dc37050d787be13ea86ac6ad0b95434e2658f12a1a30b2c1c150cf899613ca866c3b70819432e4108836a1931b7c35385cca18f18dc84150c585f21e7c18550c38fe22132860c55b0b1142fe26584f4a17b196c83b50bb899613e285cc6390b9542de054817b033d42d626583eb09f142ce1f284faa16303ec2c681b51d3942be3f388390c951e064198780a15b0fac2e850ab84d63ad2854c50f0b19427628a909d09d1429e2d08650a14b11c42a950a382f61552850c5a50065427e330867ea13b1fc442e86d4a1371fb4274509990aa1b5284bc5a50b4600ca838c56320e13c2628f8f0909cd425626585529f8b0ba47e2509386ca) (ReplayFast.packedGroup 6 0x358c7a548df80d201ac68d80ff00da34b406a80c709ae04940c1852d03be0e5c1988d3f062e237a470c8b700d2026420b8e691a8121ee034806b1a3601b469682af01de21ea1cdc8b700d202641cd91f691bb22dc034809923ee343c0358d1b01fe0e341cdcd490b160e6c49f48b7884202621c6c1ab0a1204f204cc06f01323474717809900de34741c684391ca50e360378d1d013201b470e8017004603b41c687111e8243bc6fd438d9a3a0264687806b00de371c07f8d2101da0e342c58e510356122445b8ccd018e005c3a486f706920d9c1b28ddb0156440c0c28d9c871b026468e806f1a1e01ac6e380ed00da387402f838d1ca206ac24488dd1c72342c1578f5d23c21c4246ecd1d0132343c035806f1b8e03fc076838d1ca206ac24488b7199a035406383971de2077a45bc06b00de371c0368e1d00be0cc472282bb062e21e4381438d9a3a01bc0358dc71a421844287806d1c3a159c45588dd127a22dc1c6836f062e0cc4470438d80de38e4722839711d60e347b886d6916f02640378d1d0ace237403688b71c393486687806b1a3a01a408c816c9a3b0264687806f1a4205a468e84371c8534760b484151a6647cc6878099007201bc0638025002e03ac6ac80ff1a6e356c8e78243055e3d7438987191e521d8c3c8905723ce078c68e83f30b62083c13b91989a3b031c00b84d7024a060c68e4d5b80de479269bc06f23ca03ac01c806f239e3d7438887130e7a1c7c82b8d37086e368269bc06f013602740c2920d04f634dc6e983551bd53566037806b086e373269bc06f00d636f470180ff209d34ce04c806f02d234da690c41500de34846994d37886e3982699cd33073e01bc08c80d901ae035406380251a6e1bdc33e912308fa0db4149829b03be05a48e791e7047e220409088ad22e613d423a86ad0ca534de0378d369a9f06a47194d3782d24792699c06f082a3444690d1f323f934767ee80aa9a1701bc03691bd1c390ce611f8df2833701bc00b802320ba325204cc06f00d2343c6a1819b00de01a4908806900de02642718d53067201a40378c1f0dee01a4037806b1a3a03fc0368d2f243604f43a287a91a1634841a48d4f05760c5c1bb4d0b80d201bc0358d1d002e01b469780c7011243c468584770156356414c829f090a34ec69980ef223d0ce620a809903a223da04cc06900de04646ad80991a16307c06380170672424c055433980d201bc04c8d0b00d201bc60f8338813301a4037806b1a3a03fc04c8d2103463ffc90f4099807e01a4037806b1a3a03fc0368d2f01ae035401081810306049439987370e7a1c84827813d1a9e02c41aa80991a6e09dc13d91231a75356e28790bf1211066e687806900de01ac68e8c1f018e005c90b8d5b0a02144c6ae9219243a353c0cd8d21240e15441b2919908f9066e034806f00d6347407f806d1a5e413c39f8f2903363d4c15d80c7002e487c6858f5501560a6469382771a6e078c12c521f807e0614092419b80d201bc0358d1d01fe060c0cd8125007e342a90ec06900de0d24690806900de01ac68e80ff183e031c00b83652332342c01f81852206049439b874ca43701a4037806b1a3a06a40d18d4f0692348290cc06900de307c37b521780d201bc0b48d42a42b172c909c6ad09f1482e1f5920aa42305a46ad4d33855e0ad4699520f8042005c2968134a41b09fc04e520b8b3e172a904c85b0dad204e2b888130e8d344606b80c70732409417a4d0f9a1e05a4688520781aa0084902c367030136c63cf83109a1f36c40348d110842057c6874db19a2201bc0af8db0a4071afc36a52018da63c16782830ca3ff03ac12182af10363d2c388800300e936ce38880749a27308c37b4d11a3fe01bc6888421086e36ca688c06f00d2344c68851ff82ba47de03791f7084210dc72751fb884210748fd51fd885a33928fdc06f00d221246b251f983ce087a2e2c65f04160c448ad85c49e930ad47a45041847e41028fbc06f00d2350c20e8d46a36f08f48db51f59ebe45628f9c025002e1ae435b83f2a29f15748a751f1882e35028f7cd5b1cc310b473051ed8d1e0c328f5c85523d31e5c8ac51cf80de01b48e78e28a3cf10dc70251e5886e10e473348b7848622da689c41d1a25478e3e68f571d5a3d64004813ca3771e6c3b88252a33b164c32d85be9c9b167c2e64e3385761daa306c7970621182630686a70c11357e01280171abd237620a88ab00de01a41cd88dd1a8610dc7178e4f1c6636c4278853c9c672374037839b00d2350c21b8e4f1c5e10e4728806b1b8e01b470e84a70952105445580d5023200e407f91bb0e221c4c38c873d0e3e3ca43c8904f1c8a38cc6ce8e4d233a060c09284d70a793936035806f1b8e01b470e80c700be005c71c91bd055e0b8c13b80ab08ee3934046881b0346064c6ed4e3380d201bc6a1803902320354035809b108a060c0c28ddb06aa4674719827b1c7146ee034806f1a86394c0368e1d1e8237ec82bc5c92375397e2e4829d0431237682b84a9073605740b4842d087210dc20a80d901aa01bc036806b004a005c67888dd1cce39846e68e291b6615e401c80ff217e0fcc2e48e051e821c44389873d0e3e413c72f83951d2e1bdc0c1819b01363682285c69b0d1e142a8f0c8771035477e2388650a0af0e6c034806f20ad47760548480a3b7))) (q (q (ReplayFast.packedGroup 6 0x48491049118b1a143c48886d71755275e35b89d70d6e48424ebc9d7165921261be81de9087212442149d7934e2d1c5108121041224523aac9d7031a1d54770906d17cd446614c8f612231485e8ac90e1071d48468778b489ec33d8423a5119a232099c14c8475003e086c14c8475004a485c1b282a901460d9437b917b2421488e0778f00a44312e44ea4f61852a3d8290fc65b0b263fa63108fe89ee30e3c7b886d2a3c312dc8f0521d8cb62cfa90dc01f0435485e14c8475005e483a4ebc9d713e641b476f86d286fb0d9413182ef241a11d4012802f003e483c1be9217055148662f58fdea42f0bbc133911904350df6177920d012a028c0708eb106fa484635291aea41f06bc0c0520d893a1a0a14cce8d0531481e165908ea13b12dc84e4e8d82f63a342aa51fb8c6e17328fbc1ef0ba147ae0908dbca3cf0f1c76151e58c7a1a1a14cc299239d24462c68481078224428f0c1212139475622583f2a39f15543519092a13b1afc84e51bd80ba12028dbc3e3090146a63cf830ca34b47ac73d51978fe61e7c8ac4f0585f204847828e7aa31b0fbc8c3c2130ba1318631c83e108ad0a6644e82989223143c27684e7024212dc4e6489d86ca1bdc133817f08d211b404a858d113a222e063888a913b143c35b835502de095c04a845d11ee017c034806b00da01bc9078911113a3b8c0908c6118b6312c6298c5d181606b415d84930a1203b420d87caa30323dc445c0330146222a890c3ef090142be37490ae9dab3b54188511f82422452447c099111d3b8e09084ed1dc6062244ec89921de227248ac4ed22920c42478c09911e1244648a90ef122123fe37488ff1749446e166868096cb147428f851116c944663418687059a43c6315867a983706bc0ef44c78c663f7a14cc29908d211b404a827706ca05fc1ab835504ce1bdc26388f70066222e240805d05e20aa2263c69f002e01ac0368135067601bc036806b00d2017c24091f3082a43c4263888b0242245a445c06d00d601a4427888b1836304c18b8c0c898f318462d8c531816122407481ad0576131a878cc3b181230ac61f8c45185a30cc0d680ed092603fc28482bb1e950a66234846d014e028c14c48f784c605f40704299853223dc8785109835e0382878c257012a11740bf8267006624548779153122143be37488ff8cb623fa47bc29922a60a6414a88f6a1b713a485bc69b06193dae42b875891ff164c85748f7812a23dc37b48f99ed61b5a47bc6b50d0e1a0c166867b0c6606bc070809911fa23e447a88ff11ee1ba432d90898d7e41ca83bc2cd0d05417e1a28ccea0af1464839505581da469a7f0c1a51fc123ae30988ea9f8303b47e05053874e4692817c06522353ffe0d5905e9f6312548294f8185763e022fbc4a10bed218e24588629abf1abc6af4d5981f63562699c6bf1a650106020920c9f33069c8cb4f5d8cb646027aac49522413d46074809a9da30b1488c4ecd820a3e6275bc367216d39f6074902e9cd30adc12c4859891a2162428c06710a1213e01b884e9a3f017468f4d13890a344a2bec1bb0af922de0dd88b69cc3196c8844dc783823ada6dec56121b51d9607c8764908b0394422477f80961dfa49dce61010e022c46989391b7a24ea44fc0870116227c4438dc711353986469820b1271397e2ee86fa9c8b05ec2ab4e4382f6380e2aa86b106bd37ae25182cd01c1378624f90669bb7082c1464dd38a52163268dc17b1a3537360f682329b8f41dc1059089107536f6146878120ed368617f83329b3b08244534d678c2e081c32f90dc9ac70b0c11c4d61805a006c10d47cb8f96000400690549abf0d6c1b083651da1357611c82d11f61356e0798f509ab30e7c0ef4d5183da08da114ce7d04513526357860a9a7f03ac37dce7d0df534f60f3918c9a6f016409a4d338a2a12dc2864d218d9a167c30248499a422122691c35f05223af2421cd21108635924d8cb57024226c2690c42123c9347e14885c91a3b07bc10c4d1b89961552689c3a708bd34461c1836306bd343e2f691a29a1b07d476643399bc2090c19c457d893615442be4d0b8b5611bc3284d099a12081410489789a13254c1058962927b09ac151491b858608d2487c057015523ae35e8591230e1b4a470c8e1121e146448448e18a3e145448d48798b22184c3698855103e212c37685bc873717748d44099813221e41cd842100d601a420e8d1e91bf157425c84e691bb078c8db48b78aa20602456c2150ba121e643c839b82d20e6a440c393070521ee4568121110121e604c842110f20264282892690f30e6c04c8d0f00d247ec20b84871aaa237443c88b711be06a443d8d5091bf03fc034805f0e06021c0468d0d08ee358243dc0690346348c1a4887a90f301a404c839b1a1e03fc243887900da34c406b80d506260c5c1c18d5091bb01b40348d31055e0af469e867d1acd22de0348c2301d203bc6868d111a7921e603680691a62017c1cf83951a7a354415780ef062e06a4381833d10f121ee0348d1287370264687806b00d2005c01188b71a3603fc20b848723aa35041cd81ab0a1221ec69c88dd007e01146848e5f1a4923764708069116e1054687806b1a3603fc8fb8099090e105c6a0839b0356142443d8d3911ba1cfc79491d500da34b402f88df1abe34940f186fd0756351423b8d0901d2) (ReplayFast.packedGroup 6 0x198417f81211d1e2b4c7748311061a082434d89fd078e13aa50fc6e90242159495392850cba1eec3798ed30eba287c47b816f0311287e50f820506214a9e17f845d15963a3e37485650cba1bcc3ae87bb1da60484188830d0d3242bc12b827d04f20634747816f06de0d82952c6e90242159485492a38cb61eec76988570fda0c44186869b0d1e13ac2dc86d2a15304842b290a924a704842b2888b24a648ba950c2cd06b14a7e30f8f5ca53b18c494dc3410dc148de0908565246e42a6854922ea53314d476c52978a2a2bda771c6bd1dc548ae9158646a52b0b5434252938c6619fa948c50f1db948c64f889e50d7a48c2947c20b251b0be4185528b89c63982721c3671c85463e1de918e9b6336c437952898c6e19fa943c62b226e18243428d211e394a165408ac925070d8c7755281896a05bc2aa527f8a2a147c5dc527d84160c421dfc031003e0efa456c0df019a22b2862c36702f63a0c2aa4e03a18a1bca63cc2d50d0d23de1b182ff06f20d6a456c2f524190efe1df83b11159222e28f887d824248ba3aac4690eaa0d9404a888b1c0605f40bd887d18f223dc447c88f173923de2b0856511ed21f643e8e8d8d6e3ac247bc09518f22792447c5631385222e447809506ca437c2368267111611a47418555122e23da447c7550aca158404a836521be11b4133888b08d23a344f2858d1d06155447b8537111d49ee8ad830ea46f48dc91752798a3e48ba93bc613230548be8a6922ea4eb08042e952738c2219fa346c6f3109a20f4839879f0fe2215434686d71cee139c2dc89eca4cf0efc2d752658a7a3882926c6bd0c3647d2915cfd71075473e09090af0d2e48aa89bc59f0c56173286fc4d302fe155285bc20921b9408e10491369ec314544e44ee38c261b4a349c79d0f3e1fc4379869309d5267e85b84ea90ff49345f7480b88a6014422c475586ca0a64721837d9b560df21c5c18120450df614c887f1ec200941b2809508ba3bac86f858d2126473c28786a51d6a0d640b7926503020dbc1be802f093a14dc341867f07e60b543088481012e1d545d686e9165e0e2c74787af0cb61d5c0c589be8eab1d54374880b07163a3c3d7865b0eae20140c6906d13a9202e374899f20da202c404875d109a063432d89a2933f2cec4cf8b1d078e3b8a3aac9f50eaa04848a651d98cb620f28e7c1af03660d728c0cb3d1ce22ce2872c2ff07020d6286fc3650532437c1af86a52125437e14c887f24ce3d861b282ef05460a94906900508ea1a940178eb51dff0d640dc818090ff21fc6d5c6b72125320e3108c8090ff025414c846906ca380c0be887d18f23a5c04a829908d20d94701817d02fe11b47e2887f054607c41be835899031ba42c9865b18fb3a9c2df4c7b85f2476263cc3650b1a424c352869f06b20df4035806d01ae0e0c44ec169066d0df67e2837d05a61a0a43fcfc50066029c152487d88d20d9404a8eb105de439c35186a505460a942aa8359014e05f41bd8eff01c1212637485930cb636aa1becfc521ca038214cc37d247a0a6422e8257129a43bc4a2437d90fa0df443f802504c621240d790de90ff22748e7437d86fa21f643e8eb9053202b400680b9016a02dc04488491ec211d41d88481052e1a0c34390931fbe17bc6408c8318f231f42ea8c7b082e08f483583fe86fb21f4933837d10fb0d948a991cf02fe11a4236826706ca0a6412b809508ba460443e90ef10fd49c60668474a4df189430c8a56a4db288436a526b8d822bea934c0dd07053b7e76f8548a4cf06bc0ef8181019a00bc23a512b979244ac5f152658036007c0c080dd08e9498e1d8925ea4c30da4775525f8a6613ca5dec5230a362ef292ec6b92125496e04c890291fb026447e52598a623c4a927c3ed0901415e35f9056a4571ba43dd90af1da61fb42c7922aa477037c23a4bab8a3e3c2436b48ff82320c323f4c2f9061d0096012923a88cf0b541c7429985322eac12b923d08ce1fa447f924ea4af3e2c36a52558a322e22929c515177123fe22e88ff0152117425c90ef24a207445f852518a3e3c2436a86bf1791493e1b68eeb08ba4912837c65b20dd49362888bc6a48b43bc60047e9a47a095c3f4507da47e41f23f4c45d21de2f8a233c29917562f9c5d6923f247a02a41b6845d09724914832846723ba163433f83c10a1e112c27383f30fd2016c770819f249705bc836524589724914924c0a917fe2fd428f8f090dae491e3108a64a48b0db4921ceeb180d49060e180e0a47f127423a83b123b948f61b69152a477036423a4f0990aa1fac78452278dd2165c35e884b244d48e63f88824a46f147c91ac515177945ae1f0916aa4670cd40dbc1b7021e0602918c51f20e548be36a90db90aa1e5c3f590daa45b4524274522b8d320c3c275820107821742914d1d90dad489e42a86d2a44b0dbc1c451ed907a1eec42a8ed323da1b4a908c62d0b3e4842861d0c309d548864328ee11ce22f4a908c6c90c0944de7698310a2331e541854bab8532212488c4b538a32148c5a949d793ae2fd2510c60d10a9275e6038be713ea147c36b84b9024244da488c121242d212624e846701ba03341be836504ae1174775868305aa0a5424083c11092163437b867f0a1e1a9435b861108960fcc00d8181235e0dbc4eb838b0f5e1ec43f58857122243bc5d284ed09ce)) (q (ReplayFast.packedGroup 6 0xdf40e588f1215215940c1837d0396465c6008e8f8d6a22b474751978aca11748c1c8490cc249cc8bdc6e90cb61eec4108c811eba082c54a8ee915a545b61058c80a29703cc05550a983961594090818306fa43c447890a8a1e31ba49514a818cba2a0283ac475003e41940ee80aa9d1f11d48328e8f0ded3e2e34f86a10c093b0e1df863708ea127433f4e8f803e356a4d3c52123050e2e0c0838a91e30efc456847487170e2c1ae44eda29613b219fc2ff1b520de4365833f1a1a0cca464c20914151d561fc86190a361d5244cc56113191d563aa86d4905320a4429475590b620b42ef421d85f21b1438441cb8396087486289c2843b072c86f84690eaa025444c86b7043a4614464858d0a1e3a3c83a81c9165e2a8c04a88f101c23e343088baf147e1b5c16d8f8a9193072c44c86b7230a1d5486f8ec3165e23245d68b9d0dd219742b190f091930254236863711924284100868705aa0e3c3d78797251a269c53650f18c6e1a1c16a90d9871e20f43d74ec391321adc8c281cb165e22640e580950eaa437c10e845d1d8542862e985cd07de4282781c36f1e053b0e5d68aa3173a2ebc5ae86e90cba158c29186f30fce1eec8b687b70f3e20e442b868b071e192c13c8e769133072c3aa88990b1a14e42c6850f08ba1e065d68aa3174a2ebc1058781104e208c3cf885b1ced22660e5875508ba2262721d255172927f68ad831091332eb45518ba5173a1ba432d820b0ac622624bdc621147d072e3aa81cb13fa25ec35b918508d2390c2c6850f1d1e41d476189a89f1b3e343434ec3930227dc4e886bf0daa217c3db8f7912d5390e3aa81cb13fa025486f821d12f63b0c7214f979f2e1a1a761c98113ca27d432e85610dd21bcc426879f0fe227942b089b90c6e27444d38ec3132e0f0493a928c9c871d540e589fd012a437c10e897b130227944dc89f713ea158428e86e90cba1bcc3dd92310f3e215c89b82011ced27f61b3846902f6390c2aa86b122f508761f08639043a172c2e9836702f61abc75e497b92f616340e586b7230a11a4747875520ea143c0908565245e301c4fe8ad2a0eb18dc94490310d0d3a3e06580fb0d0e43c434149fb85fe1b3419b497b8eaa072c35b9185024225ec4fd4c7ba32e36f24fdc565169e2a1c5a286e90cba21343f88dbd167125ee3aa897b012a437c0e58183043a11744fd4b5f896e29f6916915893f704842b289fb17ea2b0c374865d0de61e7c8ac8b0905fe3a3a4fdc9fb14fa14742888b6694fb04844fe8c070c6e04843f98bd293fb1594374865d0de621343ae87f103124a0427449fb95a62ac431b81210fe736f43f986870f6e119a4d3c34121b125ee09080950eaa437c0e58183043a1594445922f107714542908b5e843b0f8431c84810b961c1c3578c6100de1adc1f086390902172c2e986ad0d4e015410e41cb93f611a42368755039620ec2c690c514fa25ec4fe820b18f627cc94189a698f7197c04a845d0b261e0440e882710661e2432386610cfe1a0c16a828f012e120422583f3002e47944d44a7d8b1a117453e8c7b0a7227ca63dc58d0a7225fc1058781104e1edc7bc896894fb163429c89ea93fb25fc941896e92f743144d1928313d520ee0e589fb107627d41b392429077072c4fd84690eaa117441d897b06ce05ec7218eeb0aaa095c358906f06b620dc1658ed304ea008c0e690f7070243bc2b08b07251e2b024bdc45d130248ac105865b0dd222663f388230f012216365929a907727b41b38eeb1801072e4fd81cb218a27d2346c20b076b31ec73d41cb93f611a43aa8095076a20ec2c690c50a1e22642c9865b012a11740e5820b0f02207441986470cc21a3433f41cb910a25bc0e582eb0d1a1a1a44cc9a3113227f241dc9fb0eaa431441d923708ba48ac32d86e90fce1eec424882310ae198494f927712f6082c3c0497b92e24a4c4bd483ba18a27b21dac9fb0eaa11741da858d0a1e43144f6865b0b2629f4346c5930cb6184436b8855103e41d21dac46908ba485c346836702f6390c2aa82570d6241bc1ad883b06de0ed2346c68d246f145428f89c68d1b196c374868d245715844f244e58daa215440f87971cc21394188521793da05ec72185550d620d9c8bdc35b059609d401181cd22f547960e582eaa0eb34242df4aada0de41d473d4a7d8cfe1a1c33082d524551e062c9865b1cc216fc1e08611090219fc34380970cc20b543238781051d27ee3aa89fb246e29f45568c070d6a46145a74aad97fe2b44105865f0242301c18881210aca1a4c1e38b151702479416a921694fb04842b28a7d155a4a14567928315052ab65fe9283168d29f6556858d0a1e4a849528a07041629f2952c20914f94a862878ac714b2081453e4aad824215945428aad250b082c32f8c07042e0c443cf86f30682323a556c121157e281c10483110f3a1fc46de8aac950b2b1c52c82051ef2438418849fd86c646140ee89fc94fb04842b28311122a1e741e0875b0902025c0c749fd8d4a072c17580e10d060dec95049fb8dd21d540908565254a27ec4fe865b0f763b4c93e8a1f8242456453d49fd93f61ba40908565159619743dd8ed322b22c3a4fdc6e90242159422e8a1f0cb643bc42487bb04ae198476988211b5227f493e8a851dd227ec53e86231eb927f637485650cb61eec3f68ed31092) (q (ReplayFast.packedGroup 6 0x24ee27c925d1e8a120244fc59f0c56172a441c09709011c8e35e8bf2878700941e187231a3627da391c02522f60f0c39188830ac64234560889f168523467508608913f082c8ea87af0ac63de452948839a3627ac2b1908d17dd1c8e0128d1b22f6132c1e1888324b21c8c4db91830c4625a2391c45d099615540b7865b0dd21eec426884921de20843ad82b90316062408c811f09f20f0473080e9041643ac391809c910730041e1d17b1cee1bc40128d1b1276227c265925908ba2a9c1e1885511a2161c36b861f13710f0e2c984cb103e1e5c41a91d520de191c101820b041a0ae4441897104b2187c3bc917f07820f0c27c86ff02320bf41864aa79a3627b249dce770ac60094265917b24b21bc422e923711a324ec2c6917b1cee0094265845d0de2496449d84f3078242fc08c922d04162344546851b154d24ee287852d11a324ec468820b23aa215436b861f16e9475626591d491a3164c26588d1151a187c36b8855103e1e5c41a85bf0b7a41bc3238203041a0f041e182b909f2096408c8779061a0bf437f5237804a39dc91f858d246e39da921c51b177148fe2969236a47b081452752378ac62fc2918c1191a1248b64fe8e60a3ab207c3cb8e6123aa0c4273bd17b004a39dc0128d1b215e132c37487bb1da6215c41089ed23ee143c27983c11a123982857c65b0cba25e273bc4cb24b239dc5a48a8722da187c5914a818cb62a0273bc4cb0aaa05bc374845d242e1eec4268ed310ae1d6c8578e770a1e42fc08c81889cef39dc36b820b0c3e2a52857c4cb0aaa05bc916811909ea143c857522d8dd221343ad8188a15f1ba441e87af109a1d6c8398acb0d16062c857827b071d485e32d92078cba2b2a8fbce77041626028f2c20b158547561e0811909f1473e8ae8310a32f0bfc1bf8358a2f749740125165823242fa747c51913a10a6608c850f09e9072e28c8b8a804b00945d682992506459414c81cb1d1d45964e98298a26b2e948b68aa2a0eb1ad417f86cb0d650a6683a829922171adc8c24bd997b209d2386c70d0da541d60e58ec305313d7675c859f0c564a1c2e5849d07b611d23c0c61916b90a6683a81cb004a3d742c6850f08ba2e4c3c082990abe07444e1429988ba212414c909ea0eb00940e590751eb9426617f8360a0eb2e4c22e90750ab62e7283ac65b0dd22e7442688091ce22e3a7ebc65b221645fa7aec02517493b0e6d588f09d4f197c41e470b878e3d748b28824867f3a9c8bf41d58466183a012c02503aa0cfc35a8ec283ab0cfc01281d503a227d20eac025067e072c0ea870b0d6e3b0e77889f497b316948fb470b97fe0df65ec8be715a2301c5fa86eb0cbe082c28f870a83ab072c0128bd92132072c0128bd906fa2f9c0ea8c0697b315742b08bd883ab12e49244025804a0cfc0e58fd71d8641d40ea8e8ea0eb1ad4778845d13da320c8cb8611213e21227ebc02513a71ad484941d583aa41d2012c1cb004a1adc6d59134804b072c4e9833f22f6009406f80cd093a48347eb867ea30725fc8b689ea9faf184416a91830de215745f18ab913b6164c10581d50b7e2cf47eb8826a30718448c1919793da45b44c0518383aa0bd2012c025012a11d4832801f01e6356c8cc919101561a941af920706b5275e41087b085330d9414c837d0152477415383b113ad45ee4e9833f039645ec2ae81d113b545ee4e9836503960a641be858d23ba02a41d8923f054e19fc4ebc05d23a9274e0e589d70d6e274c89ad18511e143c632e884c93a7275c19f81cb21e242642ae923d13a543c62b09098a1b312e48995099a47a0df283ec2f910964262810c2071d0d3b8e3108a4c93af275c19f81cb08ba41f464186e91dc627dc6008ad3248a0d9c32d820b04ae1eec4328ed31dc24a348368b1702de4082771c4b919061ba486c865b109243bc87887bb10ca0ae408e88571dc215148368497034e05c43a888111dc619a286cc6e913da2b2c5f883670cba147c43290731dc21a2c360906d215e2c3c0b78257204141f664186e917ba2fa45f18ab90a3e196c105870a93af0cfc0e589d705de43642ae856120fa274a86cc37d05320fa24ebc6e90396320c1be829913ae0fa46008b5105aa196c86c510d8f5e0e3a641c55d0ac22f724ebc36503960df414c80a9054e08044eb8bf1190629524ebc51f13ae196c374870aa1533b4c88649d797c612e492849a78a2a2f0219fc1cb03060cfc4d390a9077e11d424e928911e241d433f86110aca060c4eb50a9867e15940e589a7024242a2542ca85168d42a65f38bff15a21bac105865f1b61426e31e86e6934f15940c1837c867f04842b2818303960df48549075134e0cfc1df8475093a19fc94486390dd22fa45698bf7170612e432e851d21350cfe09086e90aca117489a865d0f7621943f68833067e1984424864718021a5c2cb84e925222fea19fc6e90cba1eec769867f0c2245ec6008a5d067e08143f48b0ea26b11748c18aca934f060c83a8eb908ba44d41df8475093a4a1c33f86110c7204843748565232e19743dd91cf1da6215c12b91591b522c444d38ae4a32f49e4561507586c6025483a918501be037490686a5072e3b5c1ac8181005a09d289ac45d02421ba42b291350cba1eec4328ed31dc2456493e8b0f17c6492c47b51358dd22b2c55c8ac30cb644d2854c5650306) (ReplayFast.packedGroup 6 0x472c8a84bdf8dd61ba45ef525584461782928c3df1b41463e24e918f08e93e760378f9ca497082c8b752498b96017410a50f18dd243c2403c6bf100d48fe22e83c108f13b5e29d8ed6a477015c0cf5237840a2932868c35f21a20d6a918c0cd0afd48863748c06a42f0f0485c51f785f23a928eac1e50dfe1de412c51c383de3daa8bec6f90f7a0f32420c4b9108143a635b859f21d1278637489e0a2433e5c3cf830b0d2a1a3c83947818f0244828bdd17d061544865ac862514712bb636086bd15d92d962d2821496a70294890438785b60e1a067c0cf169d20ee41d8b6516a645ea5cdd09f06b12dce01181ff04da038241dcb9b10762dca5cdcb871736146c5aa5183812200a47614b7396e6144c5df4025804a11e28bdcb8d0a2e2d6a87dc6c10d7a2c4286fc35b06ba024c84f50d98122024c1ae509f860a0c1c01950858122023c0cf5023811a43ea7cbc85f21093dae16082749e0f1afc3608af49daf0d0c3734ea38a32148c5b34da1825e14c427d4bcb91ee36a40b78d0d1efe36843668bca91ff12d434d88fe9cdb08141854d1b896a13ca5f0c60b0c0e2d8e250840a969f036c0e08ed6950b1adc77848ff91fe13e2510cea3042927be0b7854893c31bac5f349b5840a4a324a5c6eb21b124ee0fc818e91fb09fc18848f19d0e215434c91b890931a3c8e5475d80a602aa08fc025211a047a295ca210dad047e8bd852b032a047c22e8be717ea22b4375855b244114ae012811f0e1a1ae484988f0823f0094846811f004a132c68d81950d72424c424852b13c227a44be820b0a6614bc4da8edd219a27bc4e682170a2e0fe4702452b8e1a132c2aa86b9212605bc5fa852b11fa197c3ae81890eb2408c50348fd8eba2a12456cad10cbe2ffa295c56315a22ffc105875d0a5606223aec1190a6642fa295c7590eba3b4c3798695061d07e63ac875d1da61bcc34a830c8313158c0c4411f832a009438684cb1a36155492c88fd08da437c04a81f917ea14ac1f6803303c20f04265855502de117408f45958a32148c5b143f78cbe0f0a1d6c9e90cbe25f208fcb4f180e2ffc4fa894d12962e042b1861f0a461b5c42a885b10ba217c3ab88190f6e06240c5858907120e3c08d811f01d206b424482b10e521bf45e9859509820fdc1d6452b804a132c49d41f9899649640b783eb113e13e427981190a1e301c4fa8bf51702300c78385631ed606220cac025032a07e4295858c83f3065401281f91159278e25f8544915b1ae44568475077a498a456d185212622b20fcc025032a1ae48498849242e009426585550d72065437b834d0dd211744f187e7107207e431886c90d66163c84f864683f300940ca86e913c61f9c41c87bb104220f43b784cb0aaa212423490df03f21a9c3658e6d0b262f841e085bd0c223bea736c6b90dee0d3c1a6909324c602544a1925f07da00cc10b8d5d03fd07e635c86f7069a0d24849845d0d66163c93381f90c8e198492f83c11df61a0c30882d522fe39b41a08da09cdb2fec52e8acb161e08147364efb9f2e19fa4f1c025032a346c35c884917c2278c1e090931df6158c2999231217d3bee29990bf0232479491649e393c62fc2701c6cb0a663bea5f0c4cb24bd278e2b189ec9093132c1f5925e832b009484680250d723bc40ca43c38416380a0cac025032a0f0c4f1925d13b21c3422e88490cc22f8426684752303037c06682f50d052f8622e89d91092198432d86e90f7620845f083c11cc24586105820914112f8627c84810d062f6e02980f50155278e012925d17c127664ec8bdb0abe278a4ecc55b0ac627625f0c0250e1a06541e186e908ba23c45f08bef1592156c32e88651dc239c45e34f5d8d723bc2761c35f06b60b2c13a4195804a1c340ca4e8f85f245825eccb030ab62bfa386c6b9230906560ca802507863b0c35c8ef10e191c8e35f8bb68e1b009492e8025211a1c34374865b0f76215c76991f71d1e2792386c9e50ab6276a0cac025211a009476183c30e461c344d4925d169211741f58f5d17b2120459e8b4b0d7a0652386c02524ba0f0c76191810e460094374845d0e1a2fc45f18acb0cba21947708e7117911c3622e83eb1eba2f643868481032a3b7e35e86bf179d06561b38195096a1ab435885cb06be18440b78edf0da5460601286b9212623c44f64723804a49748c08723168a156c59e47238e46156c8c183eb17c5460e2ad918317c62f661df923b17b1460e2ad870d86ce2f8c55c8f5d09022f9435e81950d5a1ac42e583590c220dbc3868a4c8e471c8c1f58bf08e47460c39184cd08ea037c5ec8bf08e471c8c5f8518386ce460a0cac36709e613e42878119032a1b541af885505ee470a8c1cac317e23d745f986bd0e461ab435885cb06b218441b78a550e1b0b6c386472389e613e428781190e45460647889d50ab62772761c025211a009476183c30d72424c8c186e90cb62134404845d23aa460422e88490cc2196c37486f30f6e3d941c751d588ba21243308ac324e645b28c1c55f0ac62f72761c3c3004a1ae48498ec2a1d71abc1ac4ec3804a4234761845d11e243aa895cec50da943ae8958bf09d87157c7618be28787009435c9185078539de310896a96873a143684aa7823245621e1c3c3154e0092391c89f1686215439186d496871e5c1888ac3040a2952553c4cb07d6))))) (q (q (q (ReplayFast.packedGroup 6 0x49063668a930d6548261da8ae4a40f00e403b51ff96fe186c5174d399a7234946f78ddea39f08148c1c2db050d45b616d8250a2a308141284c83a536320a89aca3f11be2932878d19f0d0543be20f84391a852b06546851f15112a862d086571f1e1732549c30121dd14765498ac10a3a2a82844cac3157215a45584d39a11234e2877c30300654316168823485bb0af416e50a980ca47fa844c249047a34b282bc93f126615a44935021922e14444934e3f9a9638fc1218e24a03f39e4019812b09e93e5e054847c9a73384c6f78d388f97019c3e54e85821604343594e618a761b7a0e6c1cd24812d165a28e13048e34e2722c34106652f2e76f86d2968b09141278d2c81430284152494b86f6407a456c1d1019d219610591ce90932d1423e48419702146c5e947859632146c59244df84ae137a325c17b0ab1191e0ad845489bf117432541d3819603241c140259eba00920cac5930c8d009695b8865004a074c4208849179500960ca802503a62ae432d86e9097215744564025832a196c26f855d097243c44a588090049137e432819503a6196c10591210e46137a0cac1d3154621942c9865b032a025c105897b0c221a1c16a828f21521e1268dc2c507052fd6366860697974ac45684b738dd22eb2432d2b710c92db6365929890cb3bb44324b4f8a6e116a432c865180d074e067836702f6074c0118ec290cb033c569894f17aa2ebc25b820b03a62fa42ae819510ca2e0c1e392a090cb3bc40c98864832b11f40ca8b4589364192432c0cf06ce3af429b8c9883a70d9c0bd90c506b60d7c0e985730aea43da424cbe70aba2eb2403c7d70fbd18d631a86de8f130d9c8c180cf02f63b0c0e9802301c211a42b98e44819f3d740678807150a21245ca855d0f122f5a424c0cf100e2a1443288491dda2fbc5dc851b24a22db2432c849019e2a144038eed17de49fc5ca4849819e2a144038bed0dd22aec32e8eed17de42245dc4807950a033c5ff80cf150a21242ad8865100e2f8a432c561019e2a145d2484990ca1ba40678a85240e415c5e440cfa56e033a144c8490b7d033e7ae80ce83fb0f7c23c40cf83fa2fd4067828903fa2d3a58bc65b0dd2082c3dd8ed310424aaa067c0cf168a164c32d828903fa05ec47b8f0716e5033e067865b051207f45ce8ac319062c5a067cb45019e12d414481fd02f623dc78385930cb61ba47f4907d14212d160fe8289168a2d3e32d86e9173a2b0c64187bb1da620849454b45851207f41b3817b06b60dbc5a78b4496e73fa451a851514812d3e4d38b9c968b2b0c5a2820b221d2d361e08d1a955b0f6427c48c98cbe23224bdd2090b7d1e263c480ce83fb3d740fe48c984161eec2e1c8211da60c4418581190d32170c27c48659eba0a22403c4cb019d0f0e32d915086fb146440341fd85122a140fe837d0ac2147c420897b13c20f0c1bc88c917ce20f443288551dc249dc19e8bca9193147c5a68aad11923a125a6c51f0ac22c5e8b6862113c2293425c88ad90ca252c7708024878727842b088ad15a20f0c58a48ad93c2147c2b08593162e45b44f088ac962f2ae425c8b1692f72a14420828906fa147c2b081fd02f623dc4bd8ad11f2e2c524bdc0cf096a05ec47b82890a3e1584374859312f645b458bd07d14f525ee0bd88f7150a210414488ad8c42286c1e18a0a9083196c456437d85122a145d6837d253625ec89a437d975a164c9548aa303fa0a240bd88f715e61b0451f8621204107f61448eed03fa278494d88410a3e0df432d86f310ca1f9c3cf8ee110462c5c25c894b004b0f0401284790ace11742a24b17a5162ae2556c621141523ae1c182d3059e1822420d29b15462eb44bd916c83fb0a2454281fd0ac2147c4208ad1115a4ac2420c28903fa147c2b0836702f60d7c12b86e90cb643bc22e8e450ace43f20fec36702f60d7c76181fd004634341ad8ebd23064aa44208af3070207345b984690ab2391423c86a9093e3a6c1e0860f11d62ea2420cbad06ce05ec1af825723060c4c8688b4f0aae2e3c22e851915590a261448eed150a3002144ceed17ee073c14447898d463bc2144ceed15a63bb495a8561159e4884379879f05120bfc9478b1685133bb46038eed256a0a2456792210ac21f9c41188651dc21bcc3c4836716a22fa41058e6107822d340b788410ace00925a6cacf06be095c9438a6685133bb45a6828915a52d3635880ce85133bb49108acf256a1584379878902f60d9c1af825705122d349438a6285134ad42b08a851dda48845678367230605ec1ad835f04ae3b0c011820b22da4914379861108ba1e247228289039a3a6c94a4acf8cbe196c56752b78d4a3bc295aceed175d4a2e32f820b24fa4a2c89052b381de12ba958c20b224148264119208a55f18845074e859d0a1b5a956c0ef05661e2a83ec6c120f93e5e10582f906161e7c7cb44e58922117a26fc4e509be138491652ab9cc2138c18852a98cbe196c54f51518da23a167429150a54f1b2431886e0a54b1b1c5e052a3a29213aa950c4e724723982641cc8317394a7610588c8a53715842ad8b92a52318f476b528784160b6c14452858d924a722e1c3c10b854a06097853309e949e62c98648a4eb0824933433f8dd20cfa067c17b06ce15648518469019e15fa933d28d22b64542931c6eb0dd22ada92fc20b2397) (ReplayFast.packedGroup 6 0x48c40ef8e9b19dd48c60da923080ff1ae435a883b082a3d34756871700fe038c07b9207183d01fe0da902311264cdc03f81dea0471a8c06992eb0af101fe0da80e10906128c24d807f19b233be1cb868280ff33bc0468cf70d721ad441d80ff00c61a8c0d482bf1eb2408c2bb80e901de307c2ac8c3f197e01fc1779190a66f06d477949098d72271c0908b8691271ae4484812111254cd635c8b2502422672999c5050a0233ca998c6cd067549563629254a2a34adc6b186809ed33da48a8454d8aca3a921dec3bd0a9a11d2997c20b05114cb61048288a6570fac27952f189464bc2962c1bb25894a7e94f852116854ca602d84f286bb09ac1ae83590d5e044c45b8656a597169c96553278cda416272fc4951cbd4c960728078a647159441e4a2184120814539404f809e288298dc03b26354c86127807ca63f00ec03b4679820a04f2137c67904de194a98ec53f03010b863c782e0a637092403a53198a0a149298bc3ab091a0ffa98ac03700ed362e04580891b1521a66bc8d6b1ae221a46b9527ba4f64042989c7c50e494c460fa82c904654c3e5f58b9f0a3e2fe2986c499076e104a835d06b07fe0034009821ea60f018c032831ca00f0c7418c8063200d4c162388558a5f72e942968bf0a56f0b4411c48f18ae61632144c8f10d160a22478c8f10da548be0908565245d23ee07588fb00f143062b490c08e1f1c3c90151d38ab60ed42db9106a257121425750fd845e0852851c56321f90c6618c831d035204f2845d20d0cde194282bc55f107920e62c9882310724bec2df502180ba4ada7fec5431bad3fce2ee85d91ca534fe1578d3e9f4f01847d34f0f9e2208da786c5f5207d3a5e07782e3095e1f943c94e298356140495a493f892646b2499c4870a0a46b2493c3b71d7243d42d38412922f12341d583fc91eb043c45b473580721cd21c8c3910ded23b60d58ffc91cb0e9420c84e30795228e2d0865290eb45246de481581d601e22c4c5670b11035611f8ff280bf017c06a8815124e05a42878875240621543f580991146240a43ac87511ca480c42a87970d7e01b403488ed251a080492b82d51a72230243ac06d00d621d2455c5a7210d205640a894e90eb0bfc19b481581aa14ec92d40d987be115206ac09901aa017c48180d90132240c493893f00de01a428c86bf2406215442e87eb1032205482b90bf10ea245a40ac5892256156c48b90bf126503560ae80d481b33b644a740d5902a249c02f893f01aa14644a78f0f025e3a5a06ac92701b203542bf8e2911e92056493811900be24fc01080172042245c09a8dbd0fe21fac42e8815115638a48e948ab924e036406a857f01ae0d9c901894f11563c341a090570706428c6e1c17b0d620d6a47ac06f00d6372c72c85051ca1017e35488f51b864a0449f902100bd370e9828e9691eb24fc02f88f5129d2386287908b11c1017e02f8dc31156253a6e1c9271b86017c4a74e2980de01ac72785091b91370e36586c911ca0264481853b128e01b40358e291b85017e98288ed00be415c98648758ac24c1c760405fa61a1aec49f86d510be1edc1c780ef00be0e2415881ad09121aa42b388550eae21d404c8f0090eb41c443a530d927e1aec36a885d1032026498286a912064c348e98916a61b14c48458e96a6170d9c1ad439b892a078c1cd48f58a3223d2984c12122b121d6851887491eb026447a86a92611228e298893f122e36f409081cf11454c262878f1311c14c1e1e08454a60b1a7c8c24dc39b862302714c06f00da142428089471182088c714530387ca42e2895c5610a3e44aa980c06f00da38742848e22a5ff080429552fd9a5a17746a14ff3807644947f952fba2fe080412b82a2a5f30bbc34352f780de01a463052f590aa1fac76052dd8d9a4b74357833aa0ff0d9483f5213a426174293cd08704d643aa8d9c2cd03f646ca862c60121893f062438fc0a3c702a423f41958cb606528bfc65b24f124f632d917e81cf0d9449e404181ce01028b4c6cb068245a22b7c0630add1d0615f87408e07018c3814e57890a395a433c06323c50e6e2ee88670735471e216803d00ed23f604491c6850b23f4141c6ed05060a1488648fd907a1eec3d78ed311fa0e3a176c2ed05ce0382979c52d09e94bc61639114a5df158c2c441c58b1a071474e52ed811e025423f52eb812202542ac52e9a19a11e2973c6750d094b9635486ab022d4b8e2d183dd0b954b865ea8b830a262eba96fc5ff0d654b76366860aa03f427c73c901f00654b6e2d282110b994b662ed8a2aa5af06cc8684327864e1aca96ac671257a1a0a58dc6710ca51e163c285150a422c6a969c3f917a94b461f58480a59f0f7426684f8a59b0fac44f52cb8cda194a964c09101260d7a71ace351c7a09ec6cf52c7a33e1a1295bc095256d4b160e0835aa587189430c8a60a573037c95c52c18b424afe76d92bd85820b1c3294aa18b42173455092bb80ba172a513c61b144d3cc606d8f30a573033417a4f5180863d42924c6af03e24922834c02d20d14ade1d880328f5728d41118b968ccf199c3d687aaa56b03fc09e52b1860e052a3ccc79906154aae74f8478a5430b3c11a529b85a619ea94cc49f08194a5619d8344a51714248e3528781ea43c293bc46d08f105de0bb8554a48b1774715501fa03e04ac0bc8155022d)) (q (ReplayFast.packedGroup 6 0x6c40d78116a3e73dd425751c983be33be29b8cfa944b33bc51251bb8d6a0d1466941d783ae10ac214842d1a02309c0b58cd283af10548dd877f03ae33f46758439183933f602b8cfc83af075c20f8439183d46ee33f84150d4a1bd417891bb237211f4153864f23e612747e492c5023d46ee6758439086a3074674816b199546e635b86b900ba11f41d883f2a35b3d2c43391a980220ff28c3d1871bfe389411f8d4aa30f461c12382411a49461e6ef824d1a5945ee6b19311259538fe75a81b906b12d165a28e3ea1bf492410b501394e2082c5814fd58ac2158c4ad4fcfa57a19c43404ef381f2371602880829a93007401883f299c30254049809106c21ac42ac454d8242153266fc3eb25d9336615b870299af1aac3578604998f14dc22c4cbd81ca44e25ddc09301220bfc75a4b8b8d5635225a1c0950126195a428c8511faa3e6259bd1bb061d2a5e1f086390902174c7ad8686924b433423e492387d6484a48ec65b24e9242649e8fd7104e1a3c8d448fd964e158c4cd48e1968624f244ac61f253d21e61b28295058a0d7c0dc80e08f631bc43c7c62126591d0e2b18561137d161e019817f21bd1386049809520250fc61f8918689b3169410890ac872b0bf408d830c85cf158c41e42e18d6e4d0a0ebc1d7184d09be7c1884483af108467a41c5884233c209ecc6d18d603b4715407f83ae22540e2850f02321adc35c82e1197a01fc0b68c6919a648f407b844f0892138c666933f170e1614646848119a2085c054813c83af225435a86a311262384492407f80fe0e7c16a81c50d6a1ae40eb8b8d267e2c941c787af0f621e5c42b917a83af01fc1cf82d5038a1adc35a84e303ae147c5e38b37148e08241c787af103e09868dc86990b81075e44a807f01f6059465e82e10a1e1ad45df8909123a09840e18923121501fe663807f038a075c27086b70d6a09845e38a4704121adc35a8bc70d4232048458bd084c313642718cbd112a071435b851f24fe21e43198bba83af1adc35086b50d722e345c4933f0512196c8458b8a80ff225435c807f03862424779851f171d01fe6638165197a0b9c17086b904c200e407680770e221cf403f844104de2e3a03fc2e7007203b403b871b0fca1c4439e82e1112a01fc6368487096616142bf8c7280ff225435a80ff1c52476c09f8313068a073c0eb839500fe04f466f426f8d6a138c08e8c6b027e476c18991ad19ad098660b80ef04de12041708c0d197a0b9c44a86b70dea11047e78c1f0b0e1d0c4848c11039a085c02e821b04c20a922c3cc09007e305c44a81c502321adc37a86b90b0e16146128dc5027a3bcc0eb851f266a28c45c4933f05b630446408a9700ba086c5c58269054909be1708c0d197a0b9c44a850f023203cc7d482ab04de110460f848711fa303c0c98c1b027a24242c28cd884df22540e2850f0d6e1a8435c8455183a138c5c4933f170e30442c38055043600c4209826f19022e2a172c78f05c9331e0b282e705c2071435a8c2718ea331c01c80ff01d6338265ec8951979338603b87110e7a476c09f8ce1062646b61ca834492171a7c35286b51da20e7c7df929485cf225435a86b905cd1cd67df860683d3078c0f4830a85c3225435a86b905c20b9e20a883a85c31cd40eb815302a2306401c81b100d6225428786b70d7203b403b87170ffe0b9c1e084e30a4a16146688cbd08aa127c485933f01c232341708216997b1ad435c883a85cf054c0a88c19007203b403b871b0fca22540e291ac85c30aac1c286f504ee0b9c1d08cbd059e03ac651807704860b8239ac6b9112a1ad441d841502a6054460c80390362071435b80ed00ee1c4c38d871f0fca46b42718b8d17124cfc39a81df051203cc32f904d187146b635c86b5107610548d68ccd135b121c25747358306054c0a88c1900721cd403b801123921c4a48fcba3041228f244ac50f03a2224c0e28ef32692138c26c85210242247c43c89ad112a4cec4e5534983a23bcc287889303b207240e286b70d421ae45c4890b267e0a2432d8b8b0b1a4b54070849b094619429a3c6c11ebe4a329a2c0ed00ed48f60b68ccb089e334a81cc0ed2071402e02e900b07e547968f2923d15751d0e3a18a40a6870a7410b53418d320c2a99fc6b70d7228c41048b88a67b1adc35c8b95041228d299dc63319f53f667ec8916a65f197c99748798b221af4369887910aa0c2440f85c0a673028c15453379fb201ea6e2c1831812371499b8c209b8b03a46e28916a66f1bd42be819ea3b706a495a51ad99a6110466550b181da471a48fc6b7123d2c6e3508b1aa0471ad435c8b5b024226da19fc65b067d3bce35a86b9171a04844e74cfd8d6e1ae44394ce7826e05b2491c67f0942116248fc121139122ce978867e838b184428786b519ce247c4588a471166048428f895d038a290248fc6b5123e2f520e2c1d90389247e308850f0d6e147c3108bb91246247c67dd0b10d0d339e35a86b919ce2e32677c12112b1339e35b86b9171218845184cd982da30941ca8d5919be33140d480eb0f9504f60da8ef3036a077c81186b90d6a20ec20a889301fe038424184a3093633bc2bb853f19b206a409e87471d5a1f448d68403122e339c67e8fc10bae30842278cfa99b3336c1d591db122d239602388e480ff224c67981b5204601fc95a81a919b2) (ReplayFast.packedGroup 6 0x10b467e8c929473029c4d8806f01da0a7414a8c890116018435b86b905d228e464e867d1f0a327c23c848b0572126478081a11f5128e64d8806f01da0a7404781270c222d8433f848925e2326a4d8c0ed053a01c409386b9192a108451c867d193a2f3422b8c091362313c607c053026926c635b86b9204626c43108a2498130a5435281931d692f362108487053a015c5b0c6b9015212bc09a87e1189e1c549034a39853a3254210848701da0a546448c9f147211dc64b86450756294652284ae94730a7414a8c89193e0ae43508653192a108424380ed0116023c1748c93007a0e945288c97147201b49228c86947328e424d911494a344ac3228a458fbe1f5c2304a39993628e46488ed1023e129251cc061035a3c8a48fc41523721202427c05b0269075624290fe827f176c643413d8d6e1bd41788fc51f92023c89e4127827a057409e813f05de0bc435b8d61191a00ec0ea8021004e3f14241812702be077c66782418b0611320eac0dd027a041c0848c7f0d6e3584646813f0042009c01682e91da231a434f86a5066a33241198ca3047e078c7c0413d827a1a94351923c827b09040aa86b71ac204fc1208021004e3f140768483005e006c09e8c4f0072213c24186b70d6a1ae41f98c93085a07548e3413d8d4a1a8c08b80fd0d6e04fc12082e90042009c7e280ed090600bc00d802d0d6a1ae401d891f07e604f40eb807703ab1c6c3f28f4f0a7904f624186b70d6a19f431f813d03aa1c4498f8f41238e108465385f519c9075635a86b70c7e1754241873d0faa28e452281d5093211e20eac5d50d421a7c0ea8313027602f43344a458baa33b46588e2b0bea33da51ccf390e7a08fc82791ab1e92338c1aa8cba827b175463b8c6b027a471c2fa871118ce3ce411f91aa923f04fc01d8483109f10543b2d0ff00ed0906120813f00e21adc6b080fd05de326401d85b90626051c0b68c710dfa04ec7568717268a04fc017801b0d6e1ae420a83f3085a33a237ec313017a02c40d4904119ba0c8465645b98d6a417a120c13f05e20ba4177850f0d6e3584010802704ee09042c1858d222a120c2dc8c4f007611322dcc039089b03b481d42418d6a1ae441d84150d6e358435286a30482045c0a98c8d028a3162120cc1b0306064c4278c2b186205161cd807e827f1adc6b0801b005a0bc4174813f010610540a2867d0eca18cc2289051046a05940a8824087371adc35a839b267a14545f7820914a50e6e35b86b50d72144428c891e84831adc6468ccb19aa333c6348ccd19460e9428285dd073608245e1414585e2006c09f808305de1adc6b08021004e1a8434f86b50d720ba433f86fd0ce603840a2844d148a182c51c8443088e0d146468ccb199e328c2dc8241146e296c28a8a42948b19fc0a28673005a1a7c3528f6f148a059419a4a458042009c768444d8342175420a80fd237631d4189813b0e8e1f4451c860119ea121c20183ff0a0a0e94680844d19d528e634f86a50d464cc419b81b902c2045a37ec2ef05d20bc409f867f0042009c016869f0d4a08d437e91bb028e0cec19b8c751d3605840b58d0518c63404280807e8dfb0ba401682350cfe1adc6b0802f0dfa28e464385db113a325251cc6fd05d200b411a82ef027e1a7c3528a3914a229140a3816b066d291617782e9005a08d437e82f1027e28e4528867f0042009c34f86a502a20cec19b8e9b02c22d842ed8c67195a314c522807e96c331b46788c5d266601fa528c6b5068a33342ed8ca2947319fc017889c8dfb19fc01786fd113b128420946fd827e1adc6b086fd113a05ac646489d8d6e358437e8c95027e008401386b50d7233ec64c930f02a23194282889c8dfb0bc409f8021004e28e467d86fc9473006c04186b7089a05ac0ab816324ea332c6688c69199a16e42848bc28dfb0ba4016823505e204fc35a86b902a21bf46788a3919511bf637e86b50d7222745228c6718e228e61208a3914a2147c52f4a458cfe008401385090a0a33fc6568e9d1d3606ec0f1824119ba3e04642489d979a188452247638ec617642ed8cf68ec732c42eb8ca88dfb1adc35a86b914ae4c3c1208cac895714545b0413f85de006c94a8147181a00bc01686b70d3e1a9435c82e9027e0fcc2558f850c66112c60f823518460cdc282815d00fe302a255c6b90d6e04fc00d802f07e6227417782f1252a051c606831301fa0084013867f25e2309424481ab02761d1c3f284af095603a42c28c09184602a40af91c8827f227417782f1252a051c606806306261adc6b08c1101fa0084013802d05d209dc60e8049027e309c33f85b925e230940d5813b0e7e1c7c3b1904d18120a5460a808b03ca1bf410783a50482307c8628c12827f307494a8147181a0084013802d0d3e1a9433e8c29091604fc319823506760cdc768816902ba11546118c0b093e01fc2808c24827f4a540a38c0d062603f435b86b50c7e175494f8c1f074a0ffc3e487cd0e3e3ab48268f3b027e0e346048c0f0a0a30940c98c1b0b16308a94fc1470042009c34f86a50d6a1ae42fa833b066e3b440b4849f1846163441d489d85de006c94a8147005e1adc34f86a50d6a1ae420a81d707e618fc60e84170852307c61185f511394a5635a8345183149d601080270d4a1a8c74e81bf0376045a8e4c021004e1a9435191c9247b))) (q (q (ReplayFast.packedGroup 6 0x33766b5832b1af133663f28f4f0afd335624284871afe4c346be4cc98726371a65dc2ad04f2096265cc50918a932d60d58d6b02a2123e2478d0699633cd46228e811ce635f42ea85ef0806109c6c24cad8382193c2ac8580994f35dc79f8d6e993f19f46c24c8580d203e40704c6389fe318a63fc08b056e3d6263bc487090a12242458d7d1afe360c6c389b1261931d611f8d77064635c2633c3b321d931766bb83231ad5312e33e8d8698930abc07784a3093a360c6248d7e985f10746174c49811a121c033890b18923d5c7ac81ab18951dde1ff85db1b09123e48580671aea03bc124803b00f21c4479c8c5d1ae20abc0f18c29044a361c18984a3093a360c6bf848f0356069c3bb8d6a98bb242c6ba80ef049200ec03c871b0fca1c643c887111e6a31742ea8c5f1b0e128c24e8d831afe245c28484ff1ad6318e0aa8d8098bf35d412480ef056644c417182791ae5317624180ef1f5635fc24e8d87105f20bc2594c5b81ee341c4858249007601ea62ac14b1ad5313e250867e989b0e7c6bb4c49922e3124625c1511ad531262828c2e9217108420e8c2f1a0d20fe13c8fee8fab30cc6b881ed01de1f543ee883f1eae204424a8067084212cc41785d52262449c6b982cf225235e40d48d6b046e0c8c6bb482f884212544238fab0806242c6bf856d105e360a621c415083e310a12dc2b904b50ef624d83bc988f4c44622c3211aed310e7508d7c987b110c6e24c3b811647e261cc3551ad930ce61488b0985f3604616c16b1aed30a607782bd0486306e2108e5e979b154475c4065855e019410f8f670f1607840f3881104ee35cc332834706aa19041a88ec296c300040059044936306d424f806f1fa219d44d880e0947302342428726936306d424f81d90afd21ee03e8d068ed71dac6b540bd985602f46bc81a5035235b46b58ef111e902f624d80b1017a4a6c320864f095e35cc82387de905f121c43d82b3090e1994320882f034230ac1d18e9f0aa235b40d281a31af235ac167839106560e0a48fc1531aed242e00682b301de121c0338f0091e344c46b947938f26093c458cd07112705946bb47938bae107c2438793105f0ffc7ab882e8f27107c2438793105f1f849594793874a35ec0098007056603bc3c982e304ee175c20f84870e2a1d9c4178079044e189c6838d710b6201447f28d6f04f235cc68686411f6221ee3ea87dd25651e4e20f84870f261f949594777a1c635b22f5c5eb22811d3e2208d0e8b73105c2108d54853b02ac240426f86ca38fa0e1c1c31bca0ac46f441c3855a0adc6f8413d81da3edc8954127824e070c137815d02d2054c6058c23181a01fc2828501183e3094037813c84df049c0e18c1883af18fc33f41c385de070c0eb81670b71075e17786b503860d140a88c6902b63164034807f0a0a14046668cd1027b06d409e41c382ca070c0b38cce8387056c62c806900fe054434f86a518d20cd4282850103663334668813d893e04f20cdc0510901051625090c50c0200c4209412785de1ad40e1834503ae0a54047819b024e1a94178827702ba05a40a9814503920744137829d1d691bf60458cd8853b1a9437a86b903020d644788321121601bc43d8893047e319c6548505195909be35286f518be3154625826f189a06041ac88f10642242c629806f047e317428288b084df07941898f3b0e7e1d147a98f271cd20a720a2c1c30d6a0bbc0a9816902ba0d1418981d7052a066c13b814518be3154625839b03ca09bc0c181931d9a313214ecc5b06424124629426f9ab206840d9814118b61cfc7a98e68828b070c35a82ef02a605a41a2831303ae0a540cd8277028a32e463881e501fe1bf409d873f1ea602a46ac81b31cd233720e1c6b9024e075c0cb829503360ba41778277196a079462c826f0306064c0e18c7f020240cc6648e690e9e409a137c1d7011e066c01d82f105d20bbc13781551fce06c466784830482077a137c6b9024e075c0cb8295196a023c0cd82f105de3164634807102da0794045806104ee03b413781df034206d40d98cd11992122415b87771cd109be03085830b1633442448f9b19a206ac07f808b0e7a206c95a838d056e0ad415c9301199a332466a84a11da1065e0cb8c0e83af066c01d8201024e1bd417882ef054e075c07680770e221cf414e8c3902d205746158c4300fe0e6c0e886b5068a0c4c0a9826f185a3cec617429d81da075c51c426f81260d540d78c1b03021a7c35286b5068a05a40a9833b11e23efa0ebc6b50d6e10540eb863f0cfa066c076843708420a7413786b50d6e18fc7a0891f0bea33c40b48ccc923f328c0b48cac84df09dc137429d8baa312461f85f5186608fc7a08f2b2355066e14e89b1123e03b414e89b10d6e44ec1748b61179a30f48e3871b0fca12bc2418489090e31140cd9114979b0a744d88b6101da1adc35c805d043607b46198bcd189219fc2458f85095e30fc3f085dd1eae1c54604cfa5108d2f3614e89b10d6e017410d81ed186611f401180ed22760bc4174867d093a311c7f3813d1da2091c61681a11c6630ea5b0c277197928e613b913893630a7413b8c3101ca44e414e8c3101ca021c37a82a700c21adc35a82f104ee10540eb863f0cfa327c210848b192a066c2fa847d190e211424c82bd0e3a3f240d0881a853b0a744d88a39082a) (ReplayFast.packedGroup 6 0x43e05d82ab005a08cc05d810f1b0e0afc2004143865e050a087c0bb055603f401687530942128c24e8d7d1b0635fc1ff823b0626242c0878d6b0a1223b4197ceaf122d043e01680bb05560ffc11d8c2b021e0444197832b1af246cc47843ff8ea612846be849d1afe0eac2518d830176030407e802f003600840138c2b0baa17bc6c2841f07fe1f243a5909f1f321ddc08a8d6c90a33ffc6b54753804e0aac01080bb005e006c0168c2b213e1d4c11a87778bf24b7a3a9c02f01760aac07e80730222134c08a8d6b08ea35b46bf867b0baa18046be885108c716046c141e3a35e34341b040bb85560084013802d00e635c415782b51aea35cc05d81e31f8a09d20f1cd71056a35cc15d8d7906aa02ec15e8d8700e6078c6c18cad09a616020f1cd71056a35cc15e8d870c9e35fc32082bb1af20d546b680c101fa150c7cc87530fb6118a05dcd71057a361c24e8d7f094235f41d584a31b06008415a8d73055e35d415d8d79018202ec05b80fd005e006c013909f06aa0d1c6b685431f321d343a98f570fb6119468986411af6348c6b781e30dfe00ec6839051185e1dda642c1ab148b247c6b541bd80c216142448c7510361f7443041418062104c986889d081e120c24f8d7f1b0e360c0468c851ae207d46b986450282111422484411b02341c6bd8585074e2914430414183ea35cc15c81ed1ade360c63a8d851126341c126803b028206ac0d68d6b037a35e2642c49f1b06120c0f08c851b0a22c43d6c5d9057a091c113876d0f5a37a2642c415088a11242208d811a0e35ec2c283a7007a218482a87df047e1f5c6b7846103de310e3228d7280533a8423e4023805a01cc62a848b18ea17540318023005235c40fa85f51ae6361404582b91ece206c40887dd0cca19146bf8c43095d00a60118c7503c200a403982bd19aa022c0468d731afe0b040f784991ade3214683823f044e3ce43888f4099ab0af4031848b18ea07840398f590ece08b418b8d771af20b1444040238052008c0d581a91b0635e424f8ed091e30adc6b943b38352018c63a8cd507661c4438a8f350e7a04ec0048011193e361c0a28d7d090e211c63f85d511e10ece63a8c2b238e35ec1d98077082a108421c8d7d1b0a17d42074cd58352018c63a8001000e000c01d813b1ade1d1c7a6912d0fa217544238d7d0c02361c64fc48b057e3d62616cd790352054c6b5481584862052193c30302220c9a604c485095915ee2108495181206b40d58d791ad630b42ea857a985b108424a8c2d0af731d40aa8d8109fe16142bd4c2d8bba35c41958d629813108463a849500ce0ae404580c310361cc475687110fa230b460485dd1ae244b46b18d6f062600ec03c8ced1ad614248d488ec9813022c15c849500ce31d439887d110361c442108c08985b019c63a87310fa2206c38884210baa3022433c08b04f21e2a39fc86707f906be8e38d7a80e701cc2448c2c80e731d40398d71034206c40d781b30e7e35aa63ac0ed1161311e03b800707fd1d0620b901a8e7f35e46b690f305760c5c71f457b8af6100a211c5a70c9e181a0a0c4390281101607588b080e706c40394401988a35e20fbc5f5046901ce0398d6a828312247d34073836635e40da8d83035e35b403980db028208d411984010baa0c4c6c38f3b0e8a20443a04141836606bc0fb81f506c101ce44981a101b6341c0399127226208e46b78c9f1ae60c4c63a8d8701160ae46b58cd501da06bc879870280e701cc0d88d6a80e7108c6c285ef1b0e17d46be84951a0e05040398c2c8283108c6c280db046607b46b78d77028218c41a241419a0e35dc124839f1ae901ce6be85091b0e17540d0831302821d1c3e88ecd080a01cc00680110e060afc15c8c471af1108e68381a101b630ac0da824d049e360c6b78d771aea3734893832306420c7c18983251ad635e40d791231ada43cc1488f3b25961cfc3a2874b0f523e640ba91951afe14fc8c78d868803036c11a85ef218a35f421180db046605246b584010a1230b60da8d828803036c11981491ad6361418982350baa06840a087471d5a1f4438b8c2d1a0e109c03d80070801108e06d82350bde36148628d7d04660c4c2ea81a11b02108c0a48d6b0a0a05043a387d1090e100a64fcd6f049a092464f4ecd8a12100a71fc0890e0537c6988808b1ae536ce1898232843f087c40d80051b6537a615e84830cd106f6016832b037937960768fa69a0b180444e4cff81f635d20dec1bd0295311e6238d7284530c4c0388067090e03b468287110e2a3cd479c8de51bd235ac1148d71064244c46bc8cff1ae508a621382470bb608a26f4c0711a0a1c4479a8de5084e18441fa832302b235c422c824725b1341621080ed264201f498f8d75048e35bc6b881ed1e3a0c8c6828d6a9bcb121c68380ed0baa108442380070ec9356628281691b01341607682c3083e3f44036848706260c84192831f046a35e42ea81a91c5635ec6828d6f263e1c4479a873d108e004409d4d05835230ac633805d042a03f414886fd1ae533fe0d48c7e99db0b0c896823918ea35ba675c485074e1182206c415086610341d78d7a993f327c6ba4ce98baa0b246b982c31aea0b446c3806305563ecc89447698352018c18b87691eb23d8c3b3800f04591da6004800b0ed133961678ce3986635c216ec49105b9)) (q (ReplayFast.packedGroup 6 0x24a47b140c3818635c42a18d75080a0c4c48f8d6b035600b411b8ce90465030e0328d7d022a361c2ee891f1ad614240588d6d0176030c04580ad1ae61da41aa8d78818731d40614115923e35ac0d580651afa142405d80fd18ea3d2c087c0b11ada00bc045808d1ae635fc24e864f02fe11d2061c91f1ad602ec0d580651afa142407e8f4a816301946be891f1ad602ec04480b11aea10140618d8309264a2a061c0651afa121c01380b11aea030c0108073080a0454070891f1ad6068c0448063017603f4394874b02ea14fc7f140b1821e361c0588d71123e35ac0d1808900ca35f405d80fd18ea121c6bb928b0e06360c1898317199235e208ac10f1b0e247c6b581a3011201946be80630176120c24e84a30e6235fc6c187d10756142448583fc818710140878d87016235c448f8d6b034601946be80bb01fa01cc06f82d3059a35e46b9831706ea030c0ba84930a7e118a087c0b11ae201946be8303022a02c46b8891f1ad60b146bc831718ea043a08acc7500ca35f40588d71022a0c0e6198d74822b247c6b580b11ae2043c6bb83171af20454165c0731101043e032810f1af904560328d7d092a247c6b581a3011202ec07e831318ea1c0a058c02d01620454202891b1ae904560b780b1022a00b449380c2822b01946be891f0042009c0168073090612542498d871b060b4411d80e10606045c2698fe28167311411940b198ea02c46c285e90bde02cc0328d7d1b0e043e24a80c3923e35ac04481a301fa02ec38140b380ca35f46c38495123e35ac0d1808900c602ec07e802f005a01cc18985431aea101411993110e52037c3a581750a7e194c23a8d7f1f32118a058c0651afa121c48f806502de184405882d118ea17e46b581a3011235f403180bb01fa00bc00d8021004e00b40398c2b01863ab41bb88ed1b06128c2c084d3248208ca058d2e519ae1814356811680cb224c683810f0baa02cc48f8d6b017600bc0108027022a35c418b8d7900ca02c40d581a31b0635b424f83551da235cc6ba81e70486089c79c8711083d019648f8d6b016604546b88d77062e35e44498d0718ee043c2ea8313017601cc1658065110235d2032c8931a0e31dc08785d5017600bc202824300ca1284205841516c21c9a032c0bb080a31dc08785d51126341c1218c3b1ae6247c6b580b3062e35e46c38065011230e2165c2c5059635d46b98405048630ea08ac0b3062600b47b79311046635d46b982cf080a04546bc410f805e043c209444798ea12ba0d7c3551ae5043e48f8d6b017603f4241849f0932360c6bf81ab011a31d47a58c75123e35ac0318483093e360c0d580bb093235fc046881b0e2200bc280840f1b0210fc2238d7b238e341a059c0b3093e360c48f8d6b090606ac63a80fd017612646bf808d0e0502ce017840b082a043c75687171126341c0598d71035e35d420291c7264235ec122cf0d1b0906be0168245058615ba059c8931a0e043c75687170e8a3c9c20a80bb0bf606bc6ba80b3048906be20a80bb0a9e091c6c28441035d153e2a780788bf7090c40a854f800a0892087c415123e35ac2a78d790bf602c405f81ab048a360c6ba88931a0e043c6b88243017600bc03984130baa08ac66c876c821f0b3c08745fb923e35ac07e813a8a9f247c6b580fd035204ea16ec6010d09091648f8d6b00c602ec017824505860b141608d711af235cc0d4808b05ba31d47ac42458042009c0398fc6821f009c010807301c2247c6b5802d185606ac0d18d831ada153c089810f04690456045891f1ad602ec07e802d035204546ba82451ae20b0c2a187030adf122c6c386010469150e1618377805a36ca122c91f1ad606a4045806301760c5c1bb8483093e12840618d831b0e1e9c8ca4115923e35ac0d4808b00c602ec01785431afe04546b88317048a0b742428f58848b120c24f84a12252360c2fd8d86822b09146b681150226247c6b581a900c600b4615810f0ade037c241849f094208ec8948d831b0e0c4c2fdc7a9232915be61582451ada044c08a810f0cd5150e1228d6d022a044c0178c2b0932150c3018d708a8712641bbc91f1ad606a405d802f062e0b743d2837685bb1d9c7de8d3c848b247c6b581a906de095c03180fd005e19dc0ba853f0a8617ec6b881e705ba35fc75c864110d23f8412182450ea2341c6c284491a1d0b7607e891f1ad606a433b81750176022c29f85430bf635c418b856f1b06018c01784130baa0b744d88d868a87127c24c8d830a8635fa2fdc0bb123e35ac0d4806304ae23c48948811005e1d4c6c3866b0baa17ec87a8d7f0c8a1992617cf63124f0c4c11b48f1805e120c3a887538c02104a3a8c4831b0e12444938d7e8cef247c6b581a90116018c05d8f3d01860dd46b88483005e104c300848b1b0d0dd63a887a90efa1d343b381e7062e39a411282db06e919ae01784128c07043c209441f80fa105420544019afe175498643ff9126242c72f8d06865f126c6bf4111902219aa087c5fb0c061aca05dc2ab005a02ec11983ff1b0e0cbc6be810f0176030407e807318560c4c18184010baa17bc33b87771b0a04442698d6b0b02360c47687470fa2107c766440181760aac016823487ff02ec155802d04660afc1ff8d78865f02ec1978401017600bc15f8d051b0d0ffe62280ba865f02ec155802d0465) (q (ReplayFast.packedGroup 6 0x184241849f093212846c18d7f1b0e0ca40a981ab1ad50ca6322808b22a90af64498d07057a35dc11f8d6f1aea0e7c19442bd98ea35d4114806f01ae01cc6bb83771f920cbc241849f093212846b78d831afe361c04691ab057a3c9c1d943779aee31d46ba822900de035c0118d8500e635cc04582b51e921d9c793839906ee0384241849f1b060ece0a991931ad50dde6b9809511760ddc6bf43999ae6022c63a88931a0e018416382c51b0e35e46168c9e86ef179c2f686591b0e191445e432f9aea08a403780231b0a224c68380731f92347c24c8d7b1afe0b2e01e813c845335f406b88931a0e31d4210848704520b2c6bf424d862e3152114c22900e602547df8d711afa224c68380231b0a19f46c382bd049a08fc6b78c2b0dee0a6c10b85c909010ca616091c085971f1c7d5424d9126341c63a8c1a845335f4615824d04524ae2126c2770046035c2418d851126341c615867d1b0e1bdc149829b1ae635bc0f2857b04b6360c322832e84530e646bb41bd884201ea09ec42d0279035e0118d85189a19f46c380d71ae217746be85d5037a43346bf8491011a01bc15e88931a0e01840398c7504520b047e482f5093e0a446c18d6f047e00ec1268d811e8606ac0aa8d6a849b10dc2c291a6845331d40118d850cfa361c06b8d710bba35f42ea81bd219a35fc4498d071ae608a478c8d7a8453124411441bd81ae35c40118d850cfa361c15e84411af606f4039806f1f9235cc2ea930d091631d44498d071afe08a61d3864508c21f6438a91c6837b127c24c8d831afe02342208d7b088a36044498d07190a06f206bc5d50451008e4498d070046175406b84028453224c1648d0681af008c7e880730bb2176c6c38d7d058e3e72011c8931a0e008c0368d71048e22e401180d70d9a01bc0368611171601ac19b8d7d112608a468340d79aee008c12680d7059509364498d0700da35c4123806b18ea35e415d80bc80473f444498d07004e01cc6158023048e09346b88d6f1aee3efc78e81ed064a120c18f8c7518ce35ec1948e2b1af90ca624c847a80470ca46c38fd10c22224c683807306ee008c6b8860907663f240708d7318ea0b140458f491af21d9c79c871100fa224c6838433087635ec6c08de1091640bc6c1402386ee0ca46c38fd10c2201cc7df80231afa335c4498d07084e3f440138c2b18ea0ff46b78f1d03da1b346338d7b016600f499b40238906009c204840d006a3aa41178022881b224c683843918ea43fc03d43779126341c1bb8403859235c21ffcf1104690ff64498d07084e00ec241802700e6418403c8d7f0e22126c79a8d8308063b3462e8cb886ef0ca46c388931a0e01cc15e83b31f9235cc63a8f491e721c441fe8d7d092a0dda1fec8931a0e1034449887a87670af44498d07090631d41bb8d7d093e12646c18d7f087228e43d681a7035a079c6b681af1af10dde21386fa86533f444498d0700e60b1c0708c750872128424e8d7d1afe3eac3e8871b06520ecc830803b1ade44b41bb8d708767224c6838247049a35c48968d6e86533f444498d07093a35fc2508d7d1f561f4438d84a31b0610e463a83771ae217fc03b88931a0e009c6158003007a00ec6bd8d6f1e3a07b46338313065221421bbc8931a0e091c03e40b3890e105c7d140b19afa35c40588d6f06ee02ca058c2af00ce31d424180cd004e01cc6198d87093a128c6bf8d83011a0eac48580b120d63d9c40d8f590bb63c9c3888f571b0a0ff465c84ff062636042a7904b1a0d02c60d58d6b1126318c68380b1122d0dde16a8c49091d0dd616a8d870946360c0338c75090607b40fa8d6f1ae60ab465a8866849735d420284a10932361c6bf823503da07d46b78d7304961e32195c1ab035a33720a0c14103ed0b266b181159aee0c4c1918321064a0c7c6b583b31af1043e01380730a0a35ac195814a8187090c202871500f902f66b581a90ed502ee2d085d080cb0ebc3a7402780ca35f4243837518ea01946be88931216341c01380b18fa21c6c03e402780ca35f40588d711216009c01082c91b0e030c6c192f11aea0dd44498d071a7e175448f8d6b0176018c08a8c75021e400448b83fd1afe004c05e43758592361c0588d710186360c010802711264bc468382431ae90b261bb82c90186360c01083751aea045448f8d6b016235c463a80bb00ca35f42ee87691af2009c4499115072e242c683849b25723d5411f8d7f0f9e35bc4088291188619921bbc0651afa02c46b88c7501760ffa1bac0651afa02c467142c9822a02c46b880651afa247c6b580bb18ea0b246c385dd0ed235e41628ce51ae90b2608a80b11ae2247c6b580bb01fa0b4c1668d791ae606a418b8fda822b01946be891f1ad635646bb40b39866361a058c0b301620b0c6ba8405123e35ac1678d79035233a2058c0b3059235cc04580bb058635d4202891f1ad6018c1678d7903521cc43ed82d11b0e037c0618d83016235b40328d7d022a14146c0858b0afa3a646bf853f10b1045605982c31aea101448f8d6b059e35e40d482c91ae6022c05d80fd005a30ba059c8b1123e35ac63a80bb01fa00b408a872b035235e401680b28607128c7f5411580ca35f421080c31b0602c46b68073011a00046bf80770936154438d85790fca3d3a061cc7500ca35f407e891f1ad6030c0d585090176) (ReplayFast.packedGroup 6 0x341c0018d7d000a1c44658810f0a1236041818d82800b008c07d8d75000635f400082b11af20abc6b88c5b194d000e00082b11af20ab46b982b31b0e0abc6b88c451d01000663b8009000235c40018c450046224c6838f1f1ade092467f4003800602c43888775123e35ac0d18d6d001200046b880351aea0d546b98ca703ca32ea001c009000235c4013891f1ad6008c07188931a0e01847a1800300761c0c6b78313001d0006005802301c600d46ba807b070a0b94005802301c6224c683807501620004002407b806a35d40058009123e35ac4498d07004e00140d181ab1ada360c05887110e363ce43f2807b1afa30a46c38dc706263c940d7407b888e247c6b581ab1b06224c683842d086e01ec6bd40b18046247c6b581ab1b06038c4498d07238e01f46bd890b086e35f403dcde11b01001601a8d750016247c6b5802301c603344498d0700c2206c7ac8f4321521c443b3800500fa089c20a83f90baa10446be40278116022461c8d728017008c4498d07048633fa004c02319fe00244498d0700160924121807b1ade07b46b8400b8046038c4498d07123e35ac6bc81a9001638cc6b8400b8012224c683800b007635bc007c1ed0046032c119400b923e35ac6bc81a91126341c030802301c63d0c0048d79123e35ac01180cb011600040058d73001e35bc0f7807b004e1c4479c80b11b9a35c2058c317044901ee01180cb1126341c12182331ae1009e01180e3112601d4683400f8012247c6b58d791126341c124800f1ae20c5c454400f9be200266bc800f1ae201ec0598d7b004e022c6b981f5011a35fc01180c7204235bc0048313123e35ac0d480e31126341c05880c31ae9035e2c5857c818704ec796931a816701ec00480010626247c6b581a90046038c4498d07085a44bc03b407b923e35ac0d4802301c6032c4498d0700c2206c7ac87111eae02c40618d751af601ec82d82491b0a35bc8d091271afa175405940c3923e35ac0d488931a0e018401180e310361c4406680c7018a009c61580b11aea35dc18f8325017a35bc01d824918b63e9c6be8439048902f60f68c668163224c08a8d06801f0c4c48f8d6b1af206a401180e3019a224c68380611c66410412382431ade36146ba80b110363d6438187110ece000c00791c700ee08b46bd84210baa40fc6be40b18046247c6b580e31126341c04580091ae604ec68f8ead1af61c5c8e340738a32147c592403581f6008e0588d7d017a008c24f8c851b05008e0588d7d1126341c01180351ae2090c05e80d71ad606a46bc807300de43dc6b982af080a030c38887191e721e447a482e3107e175413b8d6f1e2e104a06bc0b11afa008c01a8d71055e224c6838243004e01cc0a5831301861c4479c8225045600142ea930d1fea35fc09e8d7a818702c46be88931a0e008c01a8d710486101403d807d1af6105480140bd817a02c46be8023006a35c415788931a0e090c20280c31af600f42168fa716c2023420040c3828235cc04980bd016235f40378023006a35c415788931a0e090c202806100e60ebc0618f59011a35fc24c80e1059a361c06b85d516c2050e20a8ea081af02c46be808d1afe126401a8d71207e25242ec8d84818702c46be80c30816030c0588d7d093235fc046840f0baa035a0a0c0bd016235f401180351ae20abc4498d0704861014030808b187644a47ac85d510221c5403d8d7b075e030c86691a31afe43e46c340c39126341c01180351ae21054061407b807a10b403d40d7817a008c01a8d71055e224c6838243080a018410f40bd8912360c01180351ae20abc20288931a0e090c48f80bd1af202c46be806f091612146c38d7f012a3a6a058c3f5004600d46b882af1126341c121840500e630a40588421090e361c06b8d7301260b34070806b1ad6050c43b8140828706a40a18d7881af00d46b888931a0e008c12182af090e101421086fb0baa30a46c383f50162079c06b8d792536030c320877904bd050e61581a31ada0d2437b414180c23cba06bc0351ae2022c24388931a0e108401182af048610140308f2f0352291201ac023006a0b447b2403580da008c16a88931a0e01cc01a8d851fa2093c21c80e101ae092c6be87931b0e0dd4251849d0476360c6bf8313065631742848143122e000c3e8871b0379035e6c2802305aa035c16e8d7c81af17544498d070872008c20287931b0e12746bf8fab0fa21c6c99040358046224c68380d71afa121c0a085d50bde361c1598229006a09246b787d50cd100d620288931a0e06f401a8007007a00ec4238d7b1ade1f3c2e481ed0f223f7410c4229890e224c6838421080a1c4438d8f350fca20ba0a0c0d71afa008c16a88931a0e01cc8938d6f007609240de87190f22317c11a83752311035e2fa81408047224c6838d750046361411480d71ae217d416440d79aea08a40378073065e035c24584851b0e35fc163809501c1035e6ba80231b0a312c6ba80d7057a35cc15a8c751126341c030825b01163d643b38d3d06260cbc114806f004e01cc1948d7f012a0384162824d1af10ca66ba80d7057a35cc15a8c751126341c030832904b70cbc15e8d7303ce35dc6ba822900de035c0118d8500e602fc61682c50726038433e82f5012a361c13b8d7f0c8a096a197c2bd1ae60ad44498d071aee31d46ba822901ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3b1c1ec83ed00690d7600b8b7b0dd22e043758b6b120e2d74238835d0d461ab4358865723be01d41398a9511261a4c0be86ef02811a4e3758b6b0dd22e042388bf916fa1a4c4dc83c122f20484105805300aa31425fcc3470ded0d763748b810dd62dac2388b5d16f6241c85293050c9605fc4dc8bf506ba3b1c5178217109e08240908c5097eb005c982817f214a11c41aa82bd0caa3a6c377c09f08f91a4e37786950dda4c2c8d7869313712e2e13590eb00e91a4e0908a950d26459a5bec3671b86192a5bcc51516cd2d8600b8ef109c2168437b8023004e0fbc139834b115100d600b930502fe00d2567c5fd0d6529162b387f88bfb005c2fe49e3802e023c60780331cf2253e1ec84f2928f1b34209483f8a1220fa4a1c0170152471417482f1033e23b47cb846b0936047a481c22f17e923061d283ca81b308041da405f847a304a00bc01700bd026625b875e80df159c4f1401783b6005a034c23f1b7d005e00b8acf24b5005e460801701320d0406c894f24b601bc03484550782240c3978855103e1da44a140d981b2251a481d2f724b5036692d806f00d218cc663805e8133026406c890288131464204474f85f21d3a387c5910449036600b806f00d20d1429d8e1480d7145438785651489005e02f806b24b614dc0e8801724b601bc03480d8959f14dc02f45dd8bba37ea52fc6c90dc517762ee8e00948b14547604a41849234c251cc27306bd27f602d923a93630d5c35949a1934226c45fc862316f926c630e861716f126865168a5b0c2a297a4acc3eb242924fe349830d0d2a1a6c861443d8b22188c21e45cf8c761b7c35385ce924f03dc0b38dc509f5247e31b85332191246e49e890ba1960652026c04d010523f63bf847a91e3191471d48ed81224422459ce4d07e51cfe45984b0801b46b4006873e917b0d941ac48bb8d7e49aa45cc485095a22ce7ba809c916314a427d48ab9cf213e2454c6b31127134c26880329103145428f8a4090f700fc81b44b3891612ca37ec1a90df921de0da858c8fa734dc42785d0887b208c3e9882d0b8210f411f85e290df01d424e908690d3015410d486786ca09ac15248598aca04846d840c7818e0d82428c17f09a6045a41fc66b20c64132417c0931bd5206e044886e902b140429747698b2208243b448138ad22d9a408c36306b11fe608f90948fb7148428f8a8c8fab128c34147d1a13e43423e7c3d324ed1f1e04582ad1eb11eb65088a190a3e283a3d4c6771f96245a1ebc68708fa03d43d241358c7204d496d83d68f4f09ac45147a588fa243c23c4793959e2b2432e8bfc8f2344dc315878d85361a1a3b6c47120b11dae126860e8ed3185c2e04767a6561ab485644bf8a2e12fc2b487f88ea714c486b4751a292453a3a7c6c124011d2e29086d68e8b26bc2af8b688e83147c8a7473181ee3e82397c6bd0c361b4a395ce7713d91c9e4d9861b12b104d639585ca804300bc00f8134802f005c01080690e4d1cae84b82130ba51ca64cb812115e51c9e09a816c8c07082430146fb91fa15942b089a0857748745a042b785760adc708430fa2920c3a372cba524a627b2069c3050a6201bc20580d30d3a102c06986b100de04f484f469d825204c4019435d86ca0d72012c5b1004906362b2818c8cf3090c88e4677891a39aa1f3c53107cd10ee350843a837b0d040de466b890e1d02334c0e5262919961778ff08cb300dc992460989fe24fa116c191045918160438d8a8c07196c8e5460189164ab22fdc4831cad17d632e925e8b7f196c93345b98cbe376a2bdc565111515e630f926e8adf027c8db454f90264ad22a1c0591ded14be0d18678895f154474f448f859a193c83c4463835a1cba223c447083a16e2223d1ef085210dc6a9443b8d4e1abc11542cf859e08e2219c5312165109e25a86ad242e139a211c52f0d5241ea20fc6230d8e0fe42c882230bc5103631b8d6888133b1490144058d9248448df8e4d05a23732201c53121a50f9e09883e709ed10066b389d71ef107fe11781fe87fb0f5427943bb9d4211e21d9c59124a90e6622e84788727164430a85de86ef18741118e2c817b0da405e4375965e04844d4432f87c242e2195c8b30d0d0ca613981fe864b27f486e431f8ac625c2181c6c11ed9010e02183cb2626026a171c7e70de6208c3cf82e285cb197c105881f0f2e0b8e9a085be85bb009c35693048593146490142bd8bfa195a15acddf1bee0c5c6dd42a78b221b0c34e40238b42009c05d917903de015414b802284b717bc95b424f87c2174a126c3bb0815092e2b2911e848f015c80b42458c72420a11ac7bb0d2216f2119c109030108b6084920e84570eec2074229945e18845bd42278cae11dc153422584120454188421f8a3e420210cc5ad004d07d675c8423259507b61358365054d079e31b90c700ba40d20dec53b0d961b920d7c66d115505063389018827b0fb427c413b8cda4a4a08ad15b0b81043e1048a4c818f48141ac40c3812a126c88940bd85de0e82036c06d017902ce39b812481631884520407b838215fa03ac26b0cad00d601985ad04e6009e2388656804702ac0658ec704e9003e05283ed08fd002e35786a70665002624481ad10350016169911680073d6c7448f728003000401180fb1aea0ac46bc82ad1ae60acc6c382af1ae2030448f8d6b1126) (ReplayFast.packedGroup 6 0x32c457f43f784520fdc34689630aca158c2af8a37149e32c4525468d84522164287868c90b3184466488810e4f25847ea8a3487ef08a4027861112aa15942b18781142214a444043d584520fdc39388590d820f5431089791116143c747887d02321d4c54e488b8452184466488811576222c54e43d587aa280a393c2290c22197432f872713d2296410283b50a1e33244408bed11162e821fbc3f710b21b04114861112ca41cc2878cc9110202c242cc04f14e618844fc43f7845218444b287bb1da626cc287888110b226d41fb82f91d4a258c0908a3690b31c9c42c878091030f7c0fe90d3110126ce02790730d8226cc50d4a0d9486293a42cc6e9009e28343108a2110b2263a506cb17142526ce0278a2122412596374924719591e0602792af15d51c9e0278b0d0c42285a2bccae30cba29aa114c579145208a22bccb5914621e04513857912ca26cc30d8a0d14621c9a4d9c965144e28c44d98579245d289e4b28a31144d2de62b2812109d925964b28b59950a08a24b2ca310f0228c402786250c32148450a86c10daa21543cb930912c91c9e7828726944f1e045aa87271116289c5ac44a78a4639ec42f87b70d820e241b8837324ae12a4253878a94631844114920b045244dc1008b791ab22d743128a3096f335a42908b789ad308a489b8201009e35a431292089ad3013c1da8a1a9ab3013c6a9c3b515e525862b2856112c134fe2b2922a9463146c51848998aca22625c4c51b0a422e22506c04f141934f63cb89b49a630fac2e94d2387b6172a68fc59f237e0ebc5f04d0f87c21202677c3eb0b95220675c84528f23036c83c42f58dd229920a4c88119dd013e0a486110536052430887910cfe3e34343804f05ea45ac8cf8d0d8b420cba027c6110292013c3c84ce997f21a74979480b894642323c8c1490c22202c14dc6b70cfe1a1c3c88b31093a3bec841829b0ded2cc6812847c8f231adc3c886f690170524542880b226e3c5c44f913700ba167c36686b71fa218445f08a93045e19fc34383d7115219b43398f5b20c908c636686750462181a593cb9d0a322e3a039c073166214545934c6181563d6c963404f865e1a9c35683e1206a093c8b586b725f219fc77d804f094231825b7c89d0cfd2d665b789b311162d62663cba9245e27c25b8c6af16e131461f590d5265530ee2e983db18752dc692485cc94571cc40b64a299fa218444acd2e307d625642e588338b4a1a72405d2c323fd17e606680dd03bd165691887a48af3143c664445b8a6e33220a4c149080f101c52e861b17f5101e309862114c10bae2bc8a2b0af220cc51441498292071c7e881490c221a1c7bb82ea87cf16545b843d58cb6281a0e0cd090ac647920a4c2291fa205241ea81c119d24a4a1eac229198e4a4c336811f03f905261148cc70a623f443089273080e05241f3880b08a64b741ea822f0bf23142203c229198e49cc33986750a623f4430880e101020f7c22d43e7880e051499886b107ce2a4a683c3df08a534167718be298a31ae45fc8c5099d319cc33a857f03b20382672d22f13d9331e66386110d0e0b54672925719d133fe336867e970f271c9178b86998f18440588f77198d33ee51f8621174902c60588cef0c42390a677ca310a3228d2058d27f0a2a147c0584cc79fa218440ec867f0392331a676c37f07020382199c333066e0dfc81e4ce9944618845a44ce58d7e2f243108a4899c708bc66eccd709ea13cc1ec869c99af13345fc869d07da13ea434c2a310d20a92123c479048e11f2114c2290c4a335a66cc1271e61335e30f8a5c99ab4ca427a4cc99fa218446254cc78cea038265dc2ff06f248cc47b400583b2001265cc56523c132d62b2855d13a932c629490d2948714645214cad8dd22ffa187c4b702420c3c2744ca78e8615944ee4b7d86ca49e25aacb7d16aa26aa5abc94b17352d565be856316a912ae2558b5691a32de45ae48398cb620e2307d31111a10cee307905883c70bfc0df81bb03c60cea64fc2f30d0532162b18f6c96ef212437b48338c362dda401c8030a91207640e883322fd31de5fc84f495bf26142b18ade822f045c09e803298eb032c74a4c67a51a08042334c63878223fc83e446788ce471262fc36d1ef51dae35686b10ed522ae35f8f6c802f005c455482f802e20ba476c01711d922a600b88a88a87005c2a1469d802e1a7209ac0170269317600b8cee8fa3005c3e8432b802e0caa15ec0170579030e00b80c298b7005c8474141802e050262ac0172041001600b800490f3005c43c4c51802e49022c3c0170b0d313600b90969737005c5cd4c4b802e33ea176c01705d9312600b92f0839b005c0e64c45802e407a4a5c01712952a4e00b8a929887005c84f4c3b802e428261cc0171f9130ce00b9114985f005c87b4c2d802e3b42615c0171f8930a600b8fa89837005c74d42eb802e0baa5fec0171d39038600b80e08067005c0194bf9802e39e2307cea10c1d2df62b28561135d0dae1b58eea93df08242c882f9043a44620cfc36d0152478c0cf845d13dd21262c6884901e6356c3d2801f1d3d2a2e9978a8a96c3015c6ad4a2b8c42184c515435d8dd61ba44838b6b17020d74449c6b711261aa45b04893802e11c42d0865704e64c145fa8ec7069e0fbc1ed858686bb1ba45c086eb16d6241c1ae86938996)) (q (ReplayFast.packedGroup 6 0x1b0405886d310aa1e5c0e0852d1cb62a9c296831509f6113c03741c1a4ba1b0405886d310ba206442a80cf03824d1c8f28d0902364bbc55485670ad21fe455a41c18dd21b0432d83c303820c0a382c40303fa0f7c75c86468df71b4c42f87b710aa1e5c633420fa0e2129a039ccdf09b2335c995406f924e0c52012c06f004a1ba436080b10da621543cb8dab00e61bec32e820f264626d44ab46fb92de4c2453f4073804a01cc0378dab0a5a1bec26588491e15083e42d882d10aa1e5c3608b25251a080489b824f041d1bee296932a8c8711e42c6849b1fd916f6986845480df01bc01280b10d821b4c42a87970c8616f43c28a368c87268c9848b288b7b105436086d310aa47a43608fd70da6215440f919d009220d485e85930cb6214c3d086e905f2080c1819307109628d426d810309823b2218ac52d09ea05b426781c902950b9e1b284de80df01cc012806e843b1ba42c985bd169a1c22037c0b1043a1b043698855100a14b4374874f023245cc27a84fb096a0f047eb8b3316422cec525851b220e41f4321806f0b19087636080b10da621543cb8aa70ea5083e58c8b2b1756287208dc6e905cd01ce0398025016239bc38287610df616c436086d110a61fd442d882d10aa1e5c3749159251a20f410080450cba44dc18a930902362c6459288e91656165c1fc820f04390c564cc899d13360c544d247618e0a02c43608e6f0da22e6c42a420f8bc61304111912503d21d84107470581621b0473786d110aa1c140588e6f138d22062548f3280e7009454b80250d8202c444080730da22154382c6fb0e0a283e37491d8910302c42988f13110212d431982f9244e2d2a382cb3f165215ec4d144df860a099c1af826f046500960e880248577006c0a54025950a283c38280b10d8201cc3688855106a207c59f82bb0b2624f48ce83c10402137c0124705941e01cc55d80b10d821b4442a87970dd21c14594821f251a2a0410089428e0b1b043688855106a1e5c374865b16ca087c3824abb82324692507ca0f24a239ba507ca0f025e03644914a0f8162271e55d8b488e731ec45074701a17e433c08c83c1121113264e3855f1761005636086d310aa1e5c8ac9347008a214c3d082f9260e20d4374865b0b2642f47eb82030e724c8c181884b072a157c1d48701002a13243e2851b07951ce602286d310aa20d43748593217a3f5c101884b02060ea439c8ffa99f71b4c42a88350cb6164c7eb86631d0d338610885d099932e846538a3a99630f6c93b4ca784124a32630ca13265e27e2508c6e911f2258c6308a11172e2552631c59312f6198c49e4c618b26196c104897a98bf3a7c08f4bab8b2e2eaa5ffc20112452eae11183f90bc52e6e3cb928d16ae4562127c639049d0f5612183d4972f158c47c4a378d821b4442a881f233a196c42986e905f2082488384db1439254e0588953107a258c9978a36972b15848094b8b8cb639ec42986e90d820be426d90728efb4a3c2a0470596524a3c53f4541809242f42c986e90d820be48ac820320fa4c1c1d481030e0a1c043be84c90a82065483782b904b12d9632d8b64970b2bac9978a6c862b12dc360831496cb0f0c2c988e10cc708041e084de862b165c91383f90bc60c5469942e78cba0b9a1fdc5970cc60fec2ef4b5995ee4cbc5374b578402046449143b9881e0ee427949a1860e48f20f1c38103c5250e1b6894285d70bac4d0487b81d221ea259c0ef0965240e2d4890296a70d945c54b278b46348a556c4cd15592c5e2b08baa961b15847844aff80c23d0a43cc6eb23a5087e2b0821e8fb7023c43c44058c5a10122c3cce10b0d14763ed851c95c743645cd44df98be137c8f14ac185f217d255dc6d710aa1e5c40f86e90b26318c49e47db95821f6c2918a9a8ed71aa43b54a779fa2312a26dc5931fae136c38448d191a2146c2908b8e94e72e942b08bf094b326ec2af8b8493ab156c2b189d48b3b16745f64a4b9346157c59d4a4395d615845814a3792da158c5384a35964a4c8c4ce48218f763db4410868b0d7e1b042de8af6833f0f040cf459d8ac627a22cdc59d0b3645f2518c119217528a67738aba944f261c28a898893bf289c2b0856513bd289e5cb85631381258e5818563131d0ff694b8aea84530be45bc40b1816208a4308853111010f5615788fa87a714c427a853107fa1a72058c22901620f548ee83e307a63e5c30892f9009e3f441b68c43023e12bc4b141cb8a3e072a4d3cb270a3e269a058c3d50c220a6c058472b82fa1cac2ab86b125891cae0be8558816308a422d80b10e5648bc67d4a01823e155a4b1d2c521a1127693f8e4287ab0f5424e82290c22093c5a98b65065d0f561ea8406893b0f5411486110d0e3bec33f8407093a258a428c30710a126ce02a8c6092c7093c1f08f5b08f50f564b181d107a92596584851f15e5258e06783d4913322645748563130d258632d8ad088c7125c231495392a629cc32d8a7692a7197432f8b0c911719745ff43ada15e0eb242cc36316ad1d0e29890ce8d1b4aa454e865d17410fde37489f487ab08a48b5822907aa0fdc3a1862112f215942b18a9d0d1a2aea3a1c9530aca158c4ff8a010d1b14a466443f784520fdc310868d0e86143c73d87819a7a21523a1c611110233243a18ca717291a36027898f0aca158c2af87811606) (ReplayFast.packedGroup 6 0x22ec67d43fd917602c409a852d1fae0f0427990cf099a4aac2c641378162005409b86e90786109c32d898f15d60ff443e44279eda0ea447c43c383a204d21d4c6bf0d1e289c2a68ae6826f02c409a852d0dd204dc32d831b802a2c3a09bd1ed0232150427d4135826e04d400a83c3084e143c1f5831b0752433c4c6855f15f90f0e09b8135002a0f0c213ca8511310f0e05880150dae0fac1e180cf079e0804213898d0a56157c08c90bb15f9109e2b1855b131628c429543cf99be248c8568129026231321e1ccdf07d621543cb84d907861a7408c85a3215a08041884137826a1bc400a80b1026e109c1e78a43170a2e541444427826e005437480b10dae21540678952826f04d4378801501621b3c09b83cf14860fee3c787ac879f143c18d83a912c626342af870115f90ea6291855b0ac60c6c4c5840315bd0c6e9288adc826f1bc450883cf026e1b5c42f87b70de204bc18d83a91d6e2f621e7c6d710aa20d440f86f11132318c521431b8d7e119c57b8201051104de36b8855106a207c3788ad715b2158c2c9897b127a198c4c14135879e129c00a86e90162259447c8137026a2ba457a8cb9150a263209bc65d002a0f3c5368a6f1972033c4b64135950a04d4573857b131104d654289650dae214c3fa8855100a1fac3678af31972427425b8ec102320f0444f83451322489c17b8309026a14f44c28dfd07f228ac09b8d32826b0d9476083c1111a093c213832f026a084c18d85a31342262c0bf87d0879f005425383cf0a1e2b7431c8c50879f00542538cdf07d61ba405888f90cba0f3c2ce8a70879f02c400a86d710ba206442987f510b620b442a87970dd2129c47c865d07d618045378a69118e2a1444f88ff0d7e0f3c4b68a751ee215e41ca92ef0b2e0fec3aa83f9056615b428684a90e0518060588cdf07d6167626c83c3023204a40988c4d25fe42b21e1c3c32425129e00a86e9016216742538b030cb63c1c7b644a78a32129c32d8af68b3b005437480b111f2196c587454187822082275ca2118c1129e37487bb10ae22ec36940d98da61afc5ac4015894e2a1400a82f901621b0406c92010232129c9a3820112461b4c42a879713ea048410744e592ce048451d44df936a259a253c6c101621b4c42a879701b2005417c93472402046425388ad09be27a49848ba10d7214b48b98b7689bf0be405886c12402046436988550f2e4cbc4be9309153e14b48b992f309f62adc93184b50782157c42585b31041129e00a80d909be0be405886c1240204649a386d310aa1e5c06784a713d22b1c2ce8bed26123dc45d0828106062f145ef8a450811129e36080b10da6214c3d082f9260e21543cb932f194e235c55f897d0af62a7c3a984a71521137e00a84df168d08d6369885510ae207c11a44df802a036454180b1265d03666d5801505f2036436080b10da6480442a879724ba137c0908cc889bf02c436086d310aa1e5c4f48ca712cd130e34b84ea81b31b0405886fb01b112ae49183eb09b20f0e109801681b3005459a81d1002a1b040588b410a321b4405480d9165a12dc58640d98a3204bc06c8942833f453c46f8119033d0ea63698855106a207c2c98fd70cc646721b8cba50a2a2f2218dc37d1ce205bc22e8eb5052e11ea037d0bd032a41bc15c91d4804b2f5c2af89dc802b009400a80b1268e08042878767049e2342012c0b1268e080417c8025002a01bc36086d310aa1e5c89b8dab198e489c107922f096e2742107caa3136a28fa012c1d10049040e6a28d4d0c8a34d2012c06f002a1b0401280b10da6214c3d088550f2e1d5c37486cf06e20f0c1e7853d05f24d1c8ac93070402011489b83450636040c1e08f191c9e0ea437486c120e6197410743cf865e093c2d28f471a1d0f0e1b8806f002a009405886e904ee1b0436988530f4221543cb87570d9e0be49a39159260e08040229137049e14f41a2810307823c64727831b041e0ea65aa89df07f2088c7ea8b868637388463a8238841f1b0436988550fd6083c9178ec11396088c4ae420f8d821b4c42987a105f24c1c9a3885d103221543ab87ab03d24bbc7b88493047a0abc1078e9683d326ec4e083f91355040e8ac86b70b62174418d8e4b0d5a163c353907d1e1e040c1d48e21079e07a43d587bd0df241c44484371950a005218dc5d11c96163c26e907c82730fac24084fb00e63d12037c0b1002a1b0436988550f2e456408c8bff268d0056058806f02721b0436988550f2e005424e81d1174a4c247b04315971212aa09cc06f004a04e405883c30d821b4c42a879722b24d1c02288530f420be498388350dd2196c2c988e1217a0c545608203171641cc83e83950abe150426090910dfe0dc43bc87d904b245fc272906e8273074418d806f004a02c409c83c399ca2e9209cd3470d821b4c42a879710a61e8417c930710b620d447090bd062a487c5608b8b141e158c2a08a9b24ae04e416a83650c0220e218dc0250d8202c4369885f0f6e21543cb8c67019d0c5636083c311c201243698855106a42f42c9865b10a61e843cb86e905f24564101907320fa2e2c983877d0982130c7fb41c1825e0d9496484df0d3904e61b98139063501be360802501621b4c42a87970d9e0d1492e81c1062a2a9c3a9806e862b1b0405886d310be1edc00a8a291ef228320e0c6cf068a))) (q (q (ReplayFast.packedGroup 6 0x116037801503da19b4939804483db011431086131fa21844037801503da096450a845b17e62f9443c8519179d0966238807507ad07b602286130c3e2dfa073caad099604f401a408f86ca09ac07381ed0b56023c0538c4315c61d843ed423583da26740538c42808b01bc00a804506ca09ac8498b1b0d4a0e0a101c26b0705011603783fb04b21b4c42a885d10be1e5c40c87b7078a4cbc5618981150e29ec46c88db1ee20e242b183950e9e4d1c17c82b106e608d408c80450b66080c376875310962a543e98ab125de13042b58880878b0f141fdc6c1129509660378015078a3f4434982590da64cbc42a885314f62b3455c879722b20be42c886eb0232267c38443c58da621543cb932f1546287c4c043038a6e163212cc66d0b4e4afc341421f9d4e2a8a106caa3245e2602037c06f026f02c4310861f0b6228bc09d840681830f7c6e9915f11620ef47a2847a80df01bc35c909313bd01be27281db026e01bc2c9865b0dd203043608fe90e4e0c0a060c65b0dd21b3c57483fb130d01be13b85930cb61ba410f86c105f21b4c7438fd710aa214c1068203078a20d442587a1217a12e425e93070dfe01bc3bc87d908be030424882590c91087e2c9865b0dd222644c4898d0a3e087c4bd413783b6139432d86e9026d04d6330813487f70fec5cb421f8412255209bc137265e087c36082f9190a153454d421f94e215ec53641378cb61ba409b86c105f217d44bb821f12e5139627286b91d62277a272c9df10b22c54360934723ea082427241398f6204e242ccf8705de09ac43385ab21ce029c42c866f0d05278e9978ad093bf252c94e934692974cbc53d419587be065203ac47100ea2d4c3568bf490df09ac83f886f21ce252a4bac9750ab6157c4bb49759566158c4ba49dd81e61e924eac3c712a506562948194939719841d94329860a0ca24e3c2ff1339267e25a92f2933b41fc78180e68b77048418885bb133d08d611a83c10e06046485d932f133a4cbc78d8f6c8d130dbc5be4235846a1a2c344913e93870be48ac831d0232339a449c1210e0747b43448695240116a627088928767185c1d943298b5a0ca20ffc5a903fd16ae2d58702929f13344a74117955a045a0e6d0850399200e2af8802897f014c4f144638dd612fa187c2bf08c50a0e378828285c31594187400385c2000a3edc0f50fb52706290898a937f308c6618249193126ee962857e9357456c80849a582c213ea0cad0cf0329155e04880950aad22e607488b893431adc359883309e90f9e5de83e6933b1bac55c499b85b63dc24c7c3391216349a180cda911ee44c418047d39d46263c5ba43319d0a1f4a180c1b7066107fe18081fe8fab1f542bf498f8a362f024c5c121229a436c3684989824247b24c2c12125464c224c1cdfd1a8e092471e473f81d21cfa113c36504d6089a4b8c1c903b205024b7c16d0362052a4b6c971261229aa4b2c44b0a79258e061847c92bf3b6c878495b896e25724abd2bd1f11254e29088de9287184484180b08a9f06ac2a7445982b6116249ecc2908f9249e86691a30ca9242e19c8d2f047a34ea478c46b01c1207640e919c91d318cc34248e185d21a0a43fc87f17450e6685a839891af48d45cc41398272157c2b28a32915b05245298a470a2228f21bbc3f906ed223e3089035016100964ea8024837309ac0dc488da5a62e0a444cb8d174e0fe45ad487da50e02aa424c1410ca520fe04a80c50f491fe63fc8b42857b00cc23982bc90532f4c28a8bac904316442f047ad9a7e223a18dc31b0aca1eb23fac7f50aca157c54c47f98d5a4baa2dec5bd08f11fd64b9855d12e906e61af81b904651f461ef84808f5b15744ed438386b20e0c0dcc35903720d7a3d5d0cd1f5a194211dc0df04751e16888867e8efb15742b289c48ec3037c93447558dd62e4a39ccf7d17c51c0e23786568df7126c32a469797ee2fa42b48bd48207040c8b8460f8586466a215c60f086a10aa322d0cd2346429a307c42b085210dc6ab459d805e0fca215c59d085610b46b246018cda4c9c30792ca8bb7119c322433b8cda0cea2ecc6011a59175e2eb85d90bb639522ebce1d0bae389a331c01f081d191672784211a8d18062108e1c8b3b398c21c8d548af315e48e68d29048637d22bcce171482378a2b6cd2908423812081c56d0486040a2b6ce3111e239022a0c431084a392218bc4db1c8e372c18b8e22849b17c4126450d9c6a372472c8d9f1c9e20fc72544eb8522470a26dcb6b10262dd2254c90b2339129e01c80370001109e877842687fb0ff48eb4467886e10746a144279a96108472943fd9c5e47c21e1ce551c4e176c72e43a990521b4a1ccc92319be0fac967848100aa005c26c80ab019a11d4765431b9386157c5c9419589f6374c32388771e2904e64af855d12b504d640f8835127a48fc0ca40d9996a2e442af89be802b036400a8b1481b30f0c09a801505fa02c400a86e9026a0f0c213865d01b225b45368cb914dd03666d580d8826b04d4296813901b10bf65798565132d036606c831a826f4cbc4b640d9802a02c409b80d910aa207c275919c826f04dc37886e9002a02c41fe846705fa1afc1d48ae7245e262217ec3fd026e0054058846704ee164c37886e90da63f5c743885510a60f0402488350e7215941e284db11120bf41cc806e88cf) (ReplayFast.packedGroup 6 0x384c0648c291b3203dc6968a350cd21c4c38f803700121aac35880e3018a328c65e8041013609dc0788ddf0306375c02e8fb9030a310c1ee80211b59117e06280cd019630cc70980c91852366407b8d2d00121aac3588a3501c6328c22f8dd71cfa32f40c2827704fe36b46ef810b00b2150c7dc83a30b623bf222fc0c9019603346148d99018a30cc70982cb81ee34b451a8cbd01e3002435786ab0d62328c13d89b11c2100263ee82cb1c3603140668009019630cc70980f71a5a03c47108a350cd232f4388871b04ee09fc13d87b90fca377c708886d20f2389c320864f19d6387a165c0c5019a00240658c331c2603dc69680f11c4228d43348cbd0e3609dc13f827b0fca377c708886d00ba347483c8e270b92193c22f84851c3d0936282814f1b8103c607b80f31b3203c470e8d2d090e28d407190ff0cd104de4fe871a81e3002451a80cd1946378470d824d1c4a123c6cc80f101ea34b45a28e1320b61c6416588311c3e4c342ea8627026e18a2247c0091bc2220a16bd12b1c3d0936222824d2029002606680c90196328c71184890012161471080f7185203ec6968d991c260b5c70e845f088a242c208876b1d55117e51a80e321fe19e216bce2305ae387c06480cb019a30a46cc80f71a5a03ec709848908be09dc13f827b1bbe384424790791c4e190415988631ff21f8a22fc0c9019603346148d9901ee34b42448a3501c647cc42242d781f6384c06480cb019a30a46cc80f71a5a122451a83ab05ae2114390871d1eae1ee448b856908bd0b5e51a80e3019609dc13f827b1bbe384483c864114a100267118489146a03cc6cc80f701f634b470980370966387c00488b905ae4152259c0f71a5a00dc07d8e130966122451a80e3095a41543ef8d390e3e211413b827b13ad28de0a68dc091ef28d447b44b39c4e12cc07d8e1291ef1c5433444b3946a12cc3f0871501ee23da33cc6790cb11f760798d98801334b401b80611c26021c2448a3501c622e4256827b0fba384440d80091bae0d5470c4a35819a105451a8e210852107470d90031c3928d651a80cd146e419c70d4a37885a03dc6964a3581ee1762519c8b71bad28c665e804104ee09ec6ef89d7891e384247bc6691a591eb624380ed095a1f847ab8715188d139664187ad09ca09dc51848d993ae359a3b9c7731acd1586027932e89cb23642b088d909ca23dc3d68a3306da28d410091c5024e1bda51ac6f1051128ce2b0804f0f5a2a140528a7294630e0c067493d8d96391247bc7ad150a29ca46cc6b50dee1eb41b684e48ccf45ac45844c38d6e2cc215ec17f0579125e3f884c285a317bc168912680d301a42bc4363811640b2179c53f0aed002e47b8da904e2002c32783630d060bcc4764379857e125c333919486c711ac005c1cf06c636a413982ff264e23641bc893d067a002a49ecda904e223dc328866f060205f449e430186f20cf41804a2b842e3274514d16114b60814564488b91162b2a513c2d10d05287650e84f4844f168411380ba943f167c31686c917c2373406f82d108164842437c2230ccb26d416d8f688b771fac3cb932305df15942dd41f386c609ac177866510d207cc182886e89ff13fc2848dce943b133c35684fb07da0e522b6c56d086e10746934a1181ee3a42109c213042200ca253c4a700ed283e6218360941b437c1b045f39ac617cc30749fd8fca0ce24f4c3d30029277e8c78fd28e731ce45e446018c5618024e2cea11e3211e23d3c3650b421e9c135918d0b562b8c62182d3040504d634386830c2204d24d6c52921ad25ee30b85910bc5201e24988071a25242e2f6911091a323449704493890a218219cc417135908f639e8f350a12124c8d4838c80d301a419c897b047a242c2828d1692f7349c2828d1486730ce412482431b6d01a64bd85051b7201a468c49a19ac6267e12d86828fb329743ec8a3e93134b5c8d7459d803616724bdc90b1be525de2078e4e92e73d7c18849558c9e19ea4a5c6330c1523c620891112301236e13381fe91b344c4950835891af4b6c0198213187516962d28ce087e31ab41f88bf8818314a46e980c110ee1f6c2c0483388e22a82260cfe309810b8610282e0886718e4981843325c620ca458c6cd113e18ac89b8d1f00ba43f244cc63b0379172e26590cf19aa0f7454989a0887710ec78c85ca910322044f6488d87b60fbc549488182422e9243cc1410cfd219e533861718092166529856312d121261bc830186021b3465d48358ed248e48f3480b841232023ecca4914c21f645324133826627f427c456197ee15845d747db819a11ac3d247d98c2a1c2a3bcc32b1ba51c9e32f87268dff144c37f470b896e144c385475f85fe41fa393c20b18f91bfe25b86c30ebd1a4e40586828c9346d4279461f9092050413888f10ca1184e85291df004e4c1491881bb105d16ce4468c048b27158c2ad85191389139656185611545130679b87a4892314dc2de419b8efe066c041445b8efe1202052c45b008a16c423d80a906da47140528f9488f7049c745445b93be0f4c2d880150c2233fc20343fb80a20fca052c0a52379099613283e887070d9c74183828397072c46b43d3839e01121e2cbf9159d05263c78148872b342c329827300650e0e238864a86e700c490d42598e0e16f20f6c53119ae0f4a037c20b12e9)) (q (ReplayFast.packedGroup 6 0x34b471284b100a21cb42c292991c45040e0698143001207d4078c0031b5a00fc08540d3809a38840018dad007e387420e80f0809b059c0018dad007e34b4026810a80b310fc750404d9a5a39f470d80e9194610542ec843902860ebc71285fb220a1c943f284b10b063c642f885e70c620ebc29e84ef01a61aca003d0b11f3e124a001ca3702b634b400181031c3a001c70d8ca3033a122c2fb8e268007001c70d80031c42002402684150862061a026c0071c36000c0c880091946013471181b502b634b402c819d1b32122c3ae8e27200a20bc0cb8649097d01360838dd70006388402685830a0220543a38ead10021c5c29284d7025e06443348c0f1b31041e0038e1b020e388c0ad8d2d09120672083c191037622dc1198e1f0a7e001c70d804d0b06056c4038d2c8207001c70d80031c42064402685830832040c26b84f3021a05346e0850526321fec79a873d047a245c2978e231466387a081c191020636640a781071b81053e0018e21000e386c20c83f50a0a191c5b341039106001e0038e1d0006388420e814f0fc21c540818e1f08ee3664334812e829f001c70e80031c421074243804d0b06056c69680ed0959040e0018e21083a3d5c1268916800f000c71083af000e34b4221814f1b82117c1ee8b66800f001c6cc80598006388421b86690e361f94389871f01ca01342c184ad091612147138e1f012a28c40108e12800f000c710819100121d7423b8e1f090a058c69680ed086e01643f087df0e2a1f5c98f807700fa377c0038f5b052e11845a280650205058e02d80090886020a02cc0031c4201342c180ed086e07c2001c00300b2069c0144059809a000c02c852909e20eea02cc04d0006016423c85371d4101660b1819100a6000c1d7843f109e3c6402c88b282c700240c8875d19464012001c009009a06440b18d2d0b0638740d385d9090e03b40ce8e1b0f5a12b42ea87e10e2a000c334931f1b32377c3ae85c905423bac31f41a78a6e01320cec04d0b0606da0c8c1911b3206740d341f5987a34b20f8c47703e906460ad81830322375c51b81f11a5a039481541f18e92440a085c66901ca21aa083c107181d01360a68dc102be38840f88e230216386c0268415042a3874282822d089e34b41e68fc10a7e3ab42978dd70aa21ea470f422d82be085422c804c842b07c4711849f0ef507d66048e1e83e312240af8e210b0a01340a68dc103ea04bc20a81f083eb14040d5873d101a20542b88dd70a7e08b20f8c0ed091216147e641b7a1621c6c3f288608217042c711848902be38842c2814d1b8214040db81ab1bae08b429f857102b6203c6968715216106de0858e2302be38840a68dc1102a3ab438b90b1025f056c696410b82b606da001ce2507ea34b47ab87150cd201dc03e8d99000e2d148c388470bae0b1c001404d82be042c70d8009025e01340dbc5770a7e34b485887110f72344c70f849b0ef504be0978e22830f0134696412f9c42042c70d815b029a34b46e084310a022d9a085c15f1c42042c70e841d06a5042e02d812f194621cc0c3884f1e32167c74286c91076499202cc10d02160ebc6518058830f04bc02d8a8510e504be08c84d703e238840fa83571c3a06dc6e083dd089a34b40768215075e123c09789af08be14943fd87ff0e7a1c5c2978669263e3b540c3445f8a02117a247c3571c3a08541d781f11c4207d42c2845fa01a388a10ac44d1a5a07c471081f506ae387470d90cf043642c438d87e509260852226c1f5001201321eec009085210dc70d8d2d00b6020a0dbc1f11c4206dc21b814f1a5906de0f88e2103ea0d5c70e83dd1c4616140978ea1036d0f7680790cf1d6506de70f8e23212a2da40db8ffc879b3f04756852f045a375a1abc1f11c4210740fa835396ce09362828a3683eb07c471081f507be386c86783571c3a1154126835286af112469690b10e361f9410d84931c3e4c342f68e27091621821a9c1f107be433c70d81f5082a388426b83531c3a112469690b10e2e1ffc10d852486a70f7c0f883f50c8d07d60f88d0703e20f7c86783531e261aa40fa847886a74c340fe435189120b2e2c2844c8437161475d8e2283e314c42788e1b03e2135c0b18d2d007a42c438987bf11820f2c70e83a7042b3a8470f41f1885a058c69641a799461bda0b8cc2d0d0903c6243809d81d247cc04d40599d56103a020c1551b81008624584891c4e312471140098042388c06680c9019630a407d8d991c2600246d680410e9a01640788dd7034e0614080817080b3010439080c9019603346148d9901ee34b401b80e30139010606480cb019a30a46cc80f711ee34b2004c0c9019603346148d9901ee34b401b80fb0082008471180090d561ac451a80c51946042c1168dd7034e016416581f10a860e8c1a88b45043608542d885c904ee386c826931307990d4600480c9019603346148d99010e03dc696803701f6384c0108e23091228d46f282b1055a38641a88e108597032406580cd1852366407b8d2d006e03ec7098a3501c634e46ef865904fe21c4389405981f6384c06480cb019a30a46cc80f71a5a28d402c805b1a72377c70d865904fe3e0c82640418042002435885550fba00241a98e1906ae38440108e23035a122407182cb1c2603e4696806111ee31fa010c45f1c36031406680cb1866) (q (ReplayFast.packedGroup 6 0x67a02cc6bd07521782026d2fd1a99012e5938a1e808f10fc2024043816222aa020c4411e3100fe97a82c8807325a417c8a5310b215348fb90a3053228f2008cff30785002606582c70e69000e0088d2d000e10540018dad007203b403b871b0fca004c16b40078026387c0048e1b002234b421690b1000e1c4438985830f72010468988131c4500260018dad002234b401c8009075e102c241849f1c4600fc1658e20807f00241d7840b16c63c640aa8009093e388c0088d2d01da389c24185d5000636b401c80610026387c0468dc10356010c01f8e1305660c3c57f8e19168a34e41aa85c900ba0d1c75f4043802234b40768e270026387c0468e1122e20ae40889192807f389c004849f1c46004469680ed0baa01840098e1f011a00fc1878e18807f0e5c4fd87608023002404e81671c4200240098e1f000636b470d8047074e10a427183cb20a61ef43e1853f0f721ffc67586410022112471280b10a4e160c10d4011802623f2004c009009638740098e1f000636b40a88d2d0bb200e4076803e801338740268e210096004405381511a5a10940018dad007200240d881df09fa140c0098e1f07561234033808d194a03b402c80770a32144438887131e6a1c7c98b80430296438c00d80fd1bae1be443d859905f63664384884b22961e543d1926113862bc48c584f4808738740268e210096004405381511a5a10940018dad007203b403b87110e261c7c3dc80431c3600240d881df1946051c0578d9900ae452c1c880bc815f012c0d88e1d0026387c0018dad10f6375c98e8676814f38740268e210096004c70f848d0b0610740538059800636b401c9038809b05540254011809605540c1804d00223662026c0031c3a38840268d2d084a36b401c81830026387c24681931bae040407680770e261c6c79487e5024a1444256404d82a2012e70e8dc10096013428281671c4101360258dc10026387c70e804d122e059c02c409b89464a6a02cc41d1c4101360018dad01fe004c70f83ab091a00243e487cd0fae3ab4230838d0a5e476c7118dd71c32024460d835522e1012e69685d9000636b401c80131c3e387424680ed0ec9010e0098e1f216203b40ea40418fae0bcc6894021826e42c2009c0431c36004c04a8009009634b403080ed21621c443a48041009a387424c83b70042038406188ed034206cc7118dd71c32122440d82bf056e389c32781750a7e11d2010c0950026012c0268e1d09324c34750844502aa37040218e1b1a5a42c438a80db1a5a03b4030800900b238640d492e7004230e463f8e1080b30b4c0b8404d8086386c0258d2d21621c6c3f280ed00860ce470d4041800636b407f80408097059c00940438026000c6d684771b32016470e801101d206146eb81671a5a1764253871102aa370411e80d71c45004e0268d990086004c7118e21000636b423b8e1b08521614271809b0a4a1404025409b800636b43fd873d1c52012a021c0130086388a025c1511b81004e009804d1b32000c6d680470095004e0268d99015e1d3438a87370026012e23b8e1a80270024061809b000636b40098dd7020201346cc8e211ff6060c02590b11a59012e04a804b0e0e098c2368c431d6902be0da80090186026c29f80031b5a004c6eb81011c4205d40b980bf034606940c18dc11c320dec0a881df048234b204dc04d1b3238840018dad001211dc70d80c301363ae470e88e50f7a1f1479a871b126642c46e080a782a234b204dc641000636b4710804d1b3211dc70d84e3008e004c6eb8101012a002415582711c22026c09287330eea40a4059825d1c3207840f282771836377c4518ef48137000c6d68013009a36640c182711c22388423b8e1b09c6025427d846f01361abc62192bd0096029c02a8e131bbe34e413c89fe8137036c85584c0802701346cc80950012026c711849b037603840098183116e00b400d802f022602ac257907f04c60d9460d82c522ee21a2009ce21009a366404d8e23093611dc70d8429000636b427180470376002404a80e1015e370407f8ffb0e661cec3ba8f350f8a24cc70e8bcd0796004c059c641055609c412f8e10815f01346cc809b1c46064c47a409b809a36640c9809b009a366471085850ace000c6d684771c3613ec271858d1379026e0268d990086012c7108585091202540018dad0012060c23b8e1b008e138c214809b095a1f847ab87c10ffa18241e583d10a4e38741d180450932251c5498332813738840268d990306117402184771c3610a40018dad008e1c1c2c2848902de02bc05680ef1c26054414a8f5b1b8238446ef850103ca153c2628802809b000c6d6804d1bae0614008404d809a010c71185511a5a38840598e1d084a126c0728011030623d474c809b1b8102ce02680431c4634b400180b31bae00440c188f502d902ce0018dad030a050c078404d809a220c04ec009187901367108e1d083a387471080031b5a004407481851bae05446e0809b0afa388c2c2804c8137141424380091946160c0268e2301860aac00681a90dee0d2470c404d890e08f47e640439c42000c6d68d2d00720d4201fcfd900ed004607480031b5a00fc0268e210136386c21484e31ea2010c39080110165026e0268e2101d2000c6d6803f0012034c1d781031c3e121404d809d0e4a105421b84350fca) (ReplayFast.packedGroup 6 0x19e1f2862f2069016e00583d280ab048449f404da576173201ccfbb0d05006e223816907f9004600d81d903a200446d5811f0f49006e0e4801b000e3eea00dc1db0d06072400385812572126c26140198d862f52009c5a30ba10046270801112e21a0a008c0110d6e0e7496040118d6e1bdc2d0829b052619f432940078032001c02d821720d21adc8a985a9152e00442ab811f1402154c23c834d0d5217240368d1f01810046003801900b6085c00884790b923f0c34340118ace0154003801900b6085c35b91850b523c5c04a8469095e0ef400d862b0c6e0044918857f0f220132008c0151aa200441a28c050072088c009401b803601ec50640558032001c02d82170b523c5c0338055095e047a02ac019000e016c10b8067152e1adc8c285a91e2e28042b9857508160ef402a90df00363bec50690e911d501562e4862b0902015443e406787ae172423c405b82f60d9c1c186f70d4a3af2026cced2131006e0f780a2800f006c2d4801b150a44dc00c8007009a047c060404da26e15440604039802a2b6c5898a79132a2c1c16d811b2219004600a8a1914c62824374865d0071001e00d86b7230a016c00a824f150a44dc50080b3068a30140268071000e1ab435385a300ce3c3c94c80030022034c2e383fd1459001e89b86b7230a005450080b3180a0d1412785cd215a17441e083db07de4a6405f80c301a6001c7398239059e034450740d3847e1772061c3c11432298c5168969147a1ba42cb82f90aca1bfc52340bf80e2096c33e80031bde28645168969147a119c114404d803644dc02d86b7230a005450080b3180a0d148a9824f00323f44658832b2532268405f85d107de28445b0804d1b8e283c23e84691fbd02fe35b918500ce171c22d804c81671adc8c291fb2512019e6e38d5e80b7006c54291370032030400d805b07de32c47e886b7230a44dc00c8469023e12bc033809b01e1019e5078fdf0d0603ec033405b803632c47e8913708f217442408469023e12bc35381e3250e33b40708d5f1f5e426200dc01b0186035c236811f095e0ef4049805b017e0bfc84c832d06fe02cc35987770bd219fa05fc093023e0ef405f91510d0e183c2ff867e817f17cc4cf409f944227e41058a1280b7006402d8069a53a29741028aca80b7006c06180d7023e006405f883f0656027c00c801b018602fc41f805b01ae047c23684af21320dfc240846919da024c8c280690fa215bc06940698036030c00c80d708da047c25783bd0126016c84c809f090201a417f863f0bd603c6821868280d30bfc31e86cb20ea18c42d7801d1c06405a02dc09f01e2006c06180d7023e11b42578093230a006405f883f090204046e38361141e0c1c1f1805b00a20cac00a861100d20d140828dd11b2206146d3406980ca19f4318919f0296040c2b68b6700d228ba082c9f313d6265448e896882031a0c00d80c301ae047c23684af0126461400c810103a64402080c09f090203c400d80c301ae047c23684af0126461400c80bf107e0d84507830707c60bdc33f84810d0641440a581008207162c0ef410182060d1408086310dba24942b68b7a82070ad46e88df71bce38046dd8d25020a03b424586fc820318441a286310dba24942b68102813f03c400d80c301ae047c23684af0126006404f8101020e1a0c07a82bb2331041e04991851b8e4ac41b0409f81ae006c061811f08da12bc0498469003202fc41f82ff213233b4943809f01ea07fc36688a90d0e179434141018032006c06180bf01ae03c408f846d095e024c8c2883f020203d48808bdb17fa19f41b0885105ee1844383847703be162c4b783451dd23a842238b7b02072a542fa8b808203006400d80c3017e1c1c06b847701e2047c23684af012646141de8469107e1a0c6e38a0f013e014c070813d0cea077c2c58491081e15b45b38069144a368a078c01b0186035c0da811e81d328a464640d788fa006c00c80bf13b9030e23887f905ba086432a82bd02fa1bbc0a040c188fa4a1c3d240bf82f63bc4049c6f50d4a0d7a00dc0c10dea006c238811f077a02fc00c846901260b0483b4093812609d40fd921918661a0a060cf0b003611c400c80c10dee1a94761826d023e4b143c4846906b630bc05f846d0186077406b40e58aca262a06bc6a51d860074069914b0901034e1f9863312bd030e35289ba8183154408f40bf803611c4049832b023d028e13a8f6b2235006e23e801900363bc43d2801b0dee0d3c2ac84cb09a61344354834b0126033407a809f0d0e1a0c019824704e6131a00dc47d0d46192c2ac817f00321ad404987a508f2032c06680f5013e1a1c00d932704e60304019401b8d0e1a0c35c82750062131c1f9401986ca02fc00d872b0dee049c00c82a90546028c41786828033006c1b286f722a602fc00c829708f9006609386a506ca006415288bd0146306c34140c18f9e18fa059c32d07fd006e05f83650aa211a400d86f706ca1a9409392c5235e0d7c61780a30165006e05f846d08d2154404a8365005a006c1838587258a0d7c6178c2b01460aa48a98d60817f155c03a811f06ca3a0c2a940b386ca0a94154848104ce3152057c52921a60302053c0b11fad01ce1cc83eb0a5a04c44a78073090202ac9388478813b1b2c7774077939e0fe44db4067a5723cc461c405d8972))))) (q (q (q (ReplayFast.packedGroup 6 0x254405a88c71c06232c8f588cc816b06c40c581a7015a234c83887591da625449469309194e0804465891f11a902b60c581b112a202b405c80b5016e004446a91690a72231c76e82f9114e252465382090c2e088c36285910f361e544118771105a1e8485b876904a6178c18e86ed08361f2c28389ee8317230c0d38089010e022c16d81b305161bc40c5875b0f6a3de20d9c7870f663de20d3c1a7114906c61b28eeb12a1069e7768950834b30a430241a38a6a18f4625419da50625420cac5610149064e2b0804482933e4c154413998b21bda028c4fb00a231da092c19313c901be1a1806e821b26ac94740db8c2e0c9205ec2090219027e4218f19085501be37386370272297c77c8125161e297405e86e70c6e085c31e812516f6076c09c8ef900de479404f820501b6145c554406f8dce18dc31e812516f6076c0ce813900de184477c8b0f05f2088c06d8b37086237e2092c6e30d5206740ed81950dce18dc31e813900de18443538a5f1df2068c8b181f3034a08240928d67104a209c3f8879f0fd22b9457d91e70291049653d81251529069650d863d145e0be42c88a4914aa118c3098a4c83471b8c354819d03b6065437386370c7a01bc3088a5f1df2068c0d284f30fb1069677c8a5f0dc61b9c308806f027218f40ed86a9033a06540d18125162a2bec385814989e62bca092c20905f2088c0928003166e05242a041a3945e2e04104919d104e1e7c3f48ae4833b1b9c508863d0c6e068c5bd8a5f0339068e09c8591078201bc3738611044a297c373863d142228bc0cecf190bb5065e1b483a1052220420a4c40f082200c411d41398dce18dc37186a903b604e40ca806f14be3be40a48277042e2c445fd806905f2197c6478ea4832b13cc272414994be298452f8ef91622076c52f8bf302921b9c308820900de1fa43cd8823233a1e743f881390dc61aac3548a5f032a36f45668c0317520da494084f7219e06e20caca5f179d052652f8bfa8273076c03786e70c22297c77c83c124c218f431b8149042e04e45628aab151e281410485171bf904e63738637078201bc3088a5f1df204e493086e70c6e085c77c8a5f0c2201bc0ed83c1029218f410285c516f637f428b8bc28273285409c8a5682932c145f58abd02730be4105927a814f2f3c5888ba913e22dfc25b85650a2629f2037ca5f00de029c0e780df93e204845d440a78dc60464053406f8dc6046435484f501be01bc37186ab14be3be451f8223000639cc167881081bf048409c81db01bd04e60e789d081bf048406f8511039e279206fc12100de036c0e7896a81b7297c3738ef90446000c73982cf1aa208e411b8d630196036c06f801d005a00c41d089831d2215fc209814b24c2356c2864125844608240018d511bf9028e05187ee814f1aa427a406f8dc604643548ef909ea2bcc090836b132d010e0538125008601bc28780b100222f4c5e4833f0782433c3214043824a01bc28781390d7e02c4021869513c2459490041398a36049405381390cb606540884139814e04940ca8840824b20a409281390a2a2dcc037865b0085049609283708273049403780b117a60dc45c7865b067e138c38141258022029e0538125093a1b3c41d850f07c245ac197863908a6168c5b74125814e072c32d8148814f1f4c053850f0e09029e287806f01620494053875307ce067419f83c109f5049629185190ea62d9a086c2051551029e28783eb09f501ce26784cd04261d9a037c06f03a20434039813900e60434037850f032e1afc09289f5014e067e1e08642824b157c5f3855f0162146c09280af1515049628786bf014e0f0427d80b10da6215440f84f3099a214c09282f70381065e039810d0a1e02c40cb819f0abe1c8c4a780a7078213cc27d86b1265e0704552419f80e61ec44ae4073821a01bc0cf81a3034a01cc4e441a58346157c0398bb283471df452c419f821a01bc28d819f00e606545bd419f802203620cbc9cd0abe2ed2086c10d108204340cb850f01621b3c38088d0832f0434037801116f6146c5e4410d8a1e434c086851500de1bc40088ba50f1e28fa086c50f21a627442b28b8e80df143c0cb806f0a4614642c9819f16cd01be0cb84e50a1e02c40d184c90d7e146c3a28f1307be435c08681190da621543cb8311040212043b384bf004a0b9c03741a389ca143c0589147217e433c08c83c1033e0f9c3a78add121206743b385cb04021aec4b9419fa1a613920ced24316f5065e3e9925109c9064e2b489da83231bcc73f879f2681061e38683eb206a00520c2c5910e4d060e364863482ff1a3c0bec04f0da505d62c88ca70412185c8ae41738c2e0b6c103877282e323641c3416d8242058e1048311044a125c3ce414f903e0824130414d8d921b6c21d8426809716846774047913e011c02541478ea245620a1c6bf1129006635e8018826f337c255412f99be2562092c65b0439047e2b289848227158c13f8281127504460088b7a82172e0c083cb75137215ec5ae4105860a21a2081c0d70ce22382080c4e513822e7205ec223017a0b3c00140f199da1d7a025c631009644da06bc3650405034e3188cfe81a32c9c46b40c38d9641ea060c6c91cc102fe3168edd113e101421f83af143e3932059c797194d028e1e3843c812b001c62f40718b424c0a036c3e5111d) (ReplayFast.packedGroup 6 0x253c4bb40a387f21b0c526808917261394051408d949a022c5f18be5016620ac04640a38146479a046c41f176d022e5f28a4d082a18dc442915116022edc21d8376811302245f4851b176d0226526850f01122c040458be3176e3b745f2841f016620aa045cbb70a2e00445ee4089a2d22f7428b8bb6810f293426b8087011213940e8831a810f082426b8be9010e1e3c310865f157202a40e88bdd0a3e48a434d8b16811329340448b6b078e022c580928517ca20d45db408b949a188c1048ca70b7e1e6c5f3882301a61da45f24089811218f44ed8bb7096e07440de8eef0a762f7458086c90a222f9430b8d0313dd02265db863d024202243f98bdc81132edc25b8b6d0a6a2c040cf811e810f2e4c4ed812106362fa4022804f0e461c0c36986ed0b762152042c53b16d501d603a827d04fe32ca03acc8904f6322a033c07f18b10166090805390ea0c4201acd2b0842382200bc1190ea5003e30b90b6800302b40008855006a230c0008855016a02b4397894911ce1b0473d86d30c4218944a289050022019c4d34001800202b401a80170402003c05a81b1070a023a00bc01700a6003c3cb80b503620e1405680850f4e01140d3401780a61e5c542801680a700043cb80ad1cea05f2007c001001e01d402980b9036606dc02c40758402003c00089190172016605a80ad128609143a5890480a700043cb80ad251a0c2c0bf88c6801f1d5c7ae800100a602b4007819500b201d44a486bd02fa1b4c308818680eb1d5c0008f5d00a602b40078195259a016649c90711135014e05a80ad0022014c02c894902762dec490851b2405016600880ad010a1af436986110c321de45bd4053815a011401ac17d0d7e24a200bc0ad014a069a007c8d320e2221a000c18d00ea000400783eb042d003e03a879703620004100831102320c2c34d818d0f06021c04590bb001e005c46791831169005e402878301120234043808b0a921bc42af828d110d003e5428216800301d405a818d0d721e5c00083ed017623fc00784711de220143c18089011a021c0458016801f1e5c1f688ff100a1e0c044808d010e022c007847f00a642ec00bc0350b72233c00b8886806b0224046892f1136005e2af8548800301d405a800108de0f6423c4001810a01d4056818d100a207c05a86410112023404381170d321a6c17c805904e62fe40558923002e05641e0804f006a042400083090b8236546c4892f0c9e0d542a58d9706f2364a084c085016a01641398017011202340bc84771b4a0c246ea40ab80b2021405a82730d39016617c8699016a021409e812b0156181408485fd006642b402c8158825702d40428089011a022c6ec8657021217f2055c0b5010a11ac23b80bb02b20164019812b021202ac79080cb034905660dc80ac827b0be434c80ad010a248c09e815908ee005c02c81b9814a238a0acc08d011637b41848dae827b021c0458d8f0612000202cc0ad009e02d4042802d065216b40ff8395044225243308058822f02b403a885b105a1e5c05a8085061a046449181170d5a133c5fc839504e60ca43308221027a013c0ff89490d7a20844a2413d815a02944a2411780ea1e5c18681191246021409e818d016a13d427c81b904e6056423b81c102f2045a0e0c089011a46446ee41598112021c0ac8d8d02f30d3c7854159810a02d41398797061a046427a813d02f2045e0ac811682f3021405a827300661d5c0bc81c1015a0214052889b19d241c449c41c1815a1e5c185804f128a4cbc6ce41b980ea1e5c186811909f206340dc8797061a046427a808b010e05a46cd41b98112023404584772322376209ec6b105ee0c3408c8aad027a310a0c6c1b110be1edc3cb80b5010a09ac2d58235016a06c4100830b05ee489483f40b7844e08041888119026d01d63ab80b503620e140568085016e063403a81b91226168454287a7065e2244008804f11e641c408041b9815a0634052804f016e217c3db890d100a1e5c0568089011a0704100830b05121a6c3788548831b02dc4028757016a0224046808720da06e40c6826b112e11ec1f441c1816a02b40d889c7014906e605a808500e902de05b80b8836f0234044880520da08043c181b1010e022c14382db000e22d20d9c7830362021c04588cb050e0b6c45740b98f0606c404389450172232c8ba88ae817325143c18087011616e40468089100a41b44678757016a021c0c68383110d02de3ab8089010e02e43c181b1010e022c05b91cf115d02de0468089100a41b43ab8011150a001c4969071112d02d605b80b5015902de4a680ad016206cc41b8857016d06ce05681b1070a00540db894903661a2c34c817d10aa1e5c4a2913704020c2a0d9c0ad03620e1400a81b712920234045864d0cc2251405681b1070a005436680850d6e167c89b862b113e08c402686071206348444688a9036613ac34241b7815a1af40be894510aa00443ab8941150a41c445241b3815a02c4046808b1d7207dc71b41b1836202b40db80b5816206cc05a894c836f23bc056805b036106ce0d981b1836225120d9c209118506c60088007015a022449a894106fa24a20d3d28d11c506761df80948317001c18040b9919606345428886816f010c36b40b5a33a432c85e40ad833a23bc0d8818b114e069c0d8818b015a234c83887590fda)) (q (ReplayFast.packedGroup 6 0x88449e410780024a0c7bc855f000e2c7205bcf7915a9016e0378b7a80032e0c000805b016e04441ae89e9013221540c3883c816f2e0c05b810716f502de008805b816e2dec5428b83000202c405b8b7b0216139402d839919be136408c804307e214ac097932a80b7000405b8b7b021613945c18137013221543cb80cf00b60e6408c817d062104de00080b716f6042c5c180b115ca1b0436988550f2e2a142728aa70731042e5c18001021602dc1ae818d0132215409b883c831b2e0c0008b7b01622a1457286c10da621543cb818d136a28ba0c6c96d251a45645ab8a88826f2e0432e8a94825f080409b410b816e2dec0ac8a85025e042a05bc00117060d744f4809910ae02dc3dd81878cb62e0205bc1071705000605b8b7b1706000405241499fda1632083c7b1145d016e18f8a8c800302dc5c18107152a05244dc809900b62c8c483885f0f6e217440c804f000205fe0d7897103ad00065b386bf12022dd43e9838925de3dc40d6856b0562000202dcb83016e016c5bd4149970602dc0838a95025b0db40548e8b02fe049c35091c50292422c0e6812d20b905fe1748264820f026442a804f05ca2dea05bc17f016e2a14008800713722e0c04c8a2f10be1edc88581070132217440c8b6709b6146497741079ef22c7a05bca9502fe2e0c04c88550f2e2a1400880b7020d05fe0bf8dab152905fe0bf8b8315ca1b043088a2f0f021b4a0bfcb8302fe2b942d085cd0402004441d83b482ff2b942d090ad040233bc308934682fb081451740558aca01520a6c57b02422c0c527924d17d504961828a388213148408440d98fea4cbc06c411793de1bb40ba40c78dd6415a05fc6c10d7a2bb44c88ae10a420392037c06f0022001c2bb406f818e01bc0aa80c70c6e05f476b83430dc2001c20680bf22a2049408b806f0022410c0a640c78c6e2214092817d257218dc05f8efb0c6e04940be81e71e62346c8418b7120d23e3c41980c6829b053418b8ae482fb05f40ac86a70dc205a436f417d82b217343c68eea82b3454c0ac85c9054212020bccc29090105660088e8d150a0d9409e81790ba21abc0ac417986ca04f48a18a851d1a00441ed83ef188605661b28c750bf223b40ef898907020d6a09ec2f1267104de1e7853c82570b349068954824b18dc3434123936a43847bc40a781be029a043c20b010d047629c8edc822f3a4c77985d2818b25f40728a9e81171eec37489e3195901ce35b859f0d9a0bfc35980730cce2eec08b83f080e745ac45880730d6e167c36682ff22d61b3c8c68bbb022e22a4008853d150a041c04580c4822f084446d40c593a248bc5c7408b8aee139454280c50d6e0bfc35984b501322154402804f0116045c72c8db50a8e05bc19e91b106ea0dbc84841178ad204040924073a2d61b3c08b916b0086138428786b70b3e1b3417f86b300e622c208bc0111075043e04c8855107a1bac03541098a462e7204cc04f0dae143c0be86bd0d7e1aec367804312562f3c09d88d119c6026206acbf1032a2b0a062c6b70661000600092228187000480340b98002035205ac00111b902ce0008f4a815b000478040ab80021e2a033c067199d01ee251807a814703146e240998b4e0cea044c45702ce114a043c65f05c5021618886f10f36208c007406d90be1cba023c01717d2011c5b58423002e2fa4036806f167a2e4c0438be300222e4c0358b0117ba13945db851118f604740918085000212dc0358b010d8e005c5f4804716d601b40378b3d010e2f8c31d82f912621e543ce87f11d820f0481a89e117ce166c384408580d62c04363801717d2011c5b5806d00de2cf40438be30c760be494682010b9e420c2e683c113c2163c04c406d802e2fa4023808480d7005c5f4804716d601ac9488b3c80d7005c5f4804716d601b40358be280db005c5f4804711322daa035c08701862e4a00bc017157201ac036819317c501b603589db008e2dac49b806d0112028c2198b928113011c5b583e1111d01b600b9237157101ae0358a8517c501ae00b8ab91dc64cba00bc01700d62a14682406b802e013c0238b6b13b601145f1888f00da0f045c9806b176d005e00b8be301122e4c54289db01ca14545db40a382420c443918f5e8113005c5f1804716d624dc1f285a507e2496200bc10f0112005c59e408987a6022442a87230da5022640f919d00162f9a00bc04716d6021c9a38b9316021c8c0be8855002e1832023c089149a011c5f486250dae215440f808b17c60234580820905ca467455c8be700b61d7c59e836f221d02360458be3149a011c5f4862501121b5c0598854811729340238be90c4a022436b88550f2e022c046820125190236526804717d21894044808c811729340238be90c4a0224045808d950a276c07283cf1725022e526804717d20224100808b17ca1af458080a3167a49b4046811905b62ae454289db245e04dc5c940a3867a073c424408d808e2fa404486bd24ad022e580862b0b3e1b34526804717d2189404486d710b61dc420a89370b9a08040458b3d24520bdc874808d1726133c2668be1042608848b68ab8811b29340238be90c4a02240728a8513b5022e19e81cf1975011e045808d0a662e4c94292a7008e0d0c5f180871679023676e808b811210545f2808b17c60234580916906822edc1fc80a30a66) (ReplayFast.packedGroup 6 0x3c0148c1f0002008420b8c1c8043003c01086b70d6a0bac31f8c2680431adc35c800f0042402c00486b70dea304415480688043175435b86b90012305c006805708ee1a1c34183f31842128c33a85ef00da12141b98c13182202d40d08c28801f00a40748cf10d721ad429e858b001b003c00680090d0e00fc02e80ed00c631c4222844b18da0084635406382aa00340a98cce80bb003c006805c807f003c00680090d061a1c485803f00bb30340aa8c22807f00040e28155084231b2007c00d00121a0c33086870c221adc35a800f040244ec10b8d6106e60b4413b805f007e018c524805d00d619b431f841500ea1ad435b8bc70d722e3410080091a6e273c090824b1816315c62983c907a901d600486830cde19b435092d50dea1ad43518c5b0d2e05dc2a9814102560282035c6b50d6e2f1c00486a50dea1a8c5e884a9103a117412b809304de154c15280a90301017635b8bc90cc21ae43d880a501322e3c07289d100121bd4351885510b61fac402883917a6429402e806a80c70024031403f80121a1c34186b7001e0dcc02f821704ee0b4401f8063984a33146798caf055e108424382431d2d00fe03181ab0a1200fa02fc4a1201100fe0048cbf183e32a40368489055e090c055400f801a002434186870d6e1bd4007803f00b617bc8988145054601a464d8509192900fe01f86b514cd00fe35c8a3f00121a1c35b803f0d6a18fc02f830300121a1c30886b91dbe1b4442a87eb0d061bd4272819514163b0415183c1025611e202fc6b714b900fe00486830d0e184435b866d0ce618cc33a800114ba1ad435c803f147a22fc531870b09ca159462d8968807f1ae451f814314c9003e00486830d0e003c2f7805b1491003e52480090d0e1ad435b863f00c6003434186f500b644c40a282a3001e112c01f8c111936322c6448c95192603b40d584890f8e3d5c335403f8d6e02f2007c009137d003600486830d0e1ad435c850f0b1a017c41d84150c6622b401f800f191a326c645805b035614046ae9131064205140e1848901de003464a400f8a1e017c35c858d0d6a0024343883b115a18cc35b800f0c221a0c1b9889d08aa4ccc1e08bcf00fe1c3a036c00900d9017e004805f00db03b40778c1680bf017c639815319a1017e287858d00121a1c308858500be1f8438a8075086e000431984370d722e7427286b70d6a01f498f90b1240e0c440b1879f17de01b49874075981a054c60c405f8b0a1224258405b80b6017c6088243190d017e124805e80b7002460b8c8b047e3282024c00900ea30dc6188279186900f601e8c1d00923042004c009024e037435b82170172002402d80299d420224014405b80b6002400086b70d6a1ae407a8439086e33d4678853d024e19f42c1821719ee325405b848b00761cfa07ac00901d31084000405b8d6e09dc10b805a807b00f401d8c9280b7002402d80dd81f2066a02dc27700b602dc35b80b980d2304205bc009000202dc2108029187d02de07a800900021ad435c8421086e02dc8fe8cf1121e074429e40b780123a84044ccfd08f1016e35b82770112016c16091228113002404b8883005202240008ef30842305413e8c108113325413e8cb680133f44004400f893a21fa004c009001e0b1416180b700b31a7c3528fb480130e7c004806700b23062033c151089211440ad8c69199a333c282806680b30e5c1cf86b70d4a01646468197042d01660ed8397073e002420a869f0d4a1bd435a86b9007e333c4b2844502be05546658ccd027231a419a83a5090e03b407f80b91c56000c2ea8d62807f1adc35a86b9115a0e6c104849d178d003e0938eda801303ec01f80090d6e1a8434f86b5011201640078127042e28a406e8c9501d245ec3058106801f00fc00741078d6a30148a8813e80b300fc02c8089807e002435a8cd9001e049c95c90311f7e3e2c3b18c04801f049c007403f81f600fc027810b19a602240b481068113336443c403f8012317401f83c1011100fe35c86b7014a2e9435c86b7014a127445d86d510aa1fac08884e5007e2f22088c6b909ca1adc5ce8ec1177103a619e80e9038e0bb2085c33d19a5002600480dd19fe4c347fa84788013002402180b119a605a46804009801201660ed810b02221adc09386b514521ad435c8bd5175e01645fb41118d6a27da085c12703b6033a004c0fb189e3364350869f01c2002477d40dd81ba033443c4107808602c468040e98d6e1ad410b80e8816f049c35a83450d6e085c02dc0691919003e35b86b5145500060078b7f00020474000805b0682003c5bf92a70001016e5728b7500b6000435a835d05f201bc0698b7b1702196c09b89b90ac645bc849929c80b72dfc007c00100b6041c5c080b706ba196c00787e6820f042c1ae810716f60444591812f06ca0bfc09b89b902e226743d785bb1e162d720b8c13702160d94097826b21ca465c08881071ac2001c1c541379dda0002097ca2f15ca1b140838b7b0216329c3cd8795105a1e841d98ee50cc21a22088c1110215003e411800f145d04469308000821728bc000806f016e0d745bd8617030a2a52083c06f000102de05b89d3000102de0838a95062602da083cae5145e1bc4000817500b502de517800100de2dec6b388270f3e39b417b87b725063bac1b380b7020e26640b8817306de))) (q (q (ReplayFast.packedGroup 6 0x4bbc34c83f906f2177a04dcd0d0115024e6d5808a8123013c03f408d811225ac2bd8a3e8117011452e4089808a29740088a5480ff005c02c4045803a011203ec36505fe001c1358eff215501ee35692f280f3103c750932680d73f440bf405b977606bc13580f100b616ac493846b0cde129202fc553008d01162d8806b00720114027809910aa017c003875501b2087a02fc03900be009c0128007032a011404c885d103201d68448ac30fa64bbc4c040279fa214b466e82730b5a009c015405f80ea00e400380790a5a017a03cc0470dd6011404c8855032a25d44b0883c80eb00e4022809910ae013c03585b10d1a022c00380d880d700e403a8045013221543f58797009e01ec0358045013221543f585b100f20eb203dc2ef0aca224a035c06b0a7e157408740798fb6001c02389d5000214dc0a44075808a135c2d8806b013221543f5819501aa260455181210e8101c60368285127501b63788283031e1d643ad8ed30f6a0c44089838e80d7001c023402b8a5a00aa033c96b023e12dc5244065888e11540004005800a08aa031c005064d017e0028b7680bb00143594025884600e420183df004a14a44d680af22be120417384cf097d009620180470dd60f7c976802513b21a5c54b85310ea607b427982e7096a11e422e8545101221341ef879304e61f449658258804b0014201805d014a461400a80710012009439c8b0308122bda02ec00507be14c46d08753025213cc09886a90d5a1ac402e8b43078a1f4423c805f0c9e09a43838bdb11d216f202fc05d0ea60f7c29892cb00bd017629883df0ea6017402fc15b0b79017600283df0a621d0c9768cdd09e61ac435686a9045e277c0fe405b97761d7c13580f118361bea02cc03f0002004402c8a8500b636ac05881090dae21543cb84e500be017405883f711f2018c4c984df0189018e32e898080bf02c408089e480bb48bc42a805d15de261c08d8a6c80bb21543cb820e80b700fc6d5803f00b618ac02f80bb00b22a1410080010022042430880bf0da221543cb806300ba4a342bd899680c74a34080898c80bf000401f801100b2042402d862b150a184405f86d110aa1fac3cb83c1000e011c46f91351546081402ed28d15e5016e01f8601007e01640008011021243ec8418201206a0f0400386d5008e21543f588df1aa5016601f805d00b618ac02c85a1215a3c5c32285c90002116c00d405d807e0164542805d07321d74968405d802a00fc02d862b233e327a02dc005007e4b8c02c8a851a624514834804b00b61ab435385430731016e677803e80b336ac01fc0a5007e2c3c01c800880af00245874049800a1bda01fc3d30e1a073c0ed86e4807b0014758403b87fa000201cc0051de100de32f924a805700ac66e402f878e0002015c00521262ddc006c971001900a66d5819d1d9500860029184803b001484940178c72093c197916b07c216844d9848080130c4c0228009169100362d6802d003a0e52004c0090baa1b0400b88550019005e1898017002a1e5c9468201011d005e189804513da00242ea8acb000e005c010885510be1e5c06387b7251a0a041c740218d82003620386d280130c4c00a80090c2233fc189804517f50026189804517f60c4c00a901d0e9e046436080450da6217440c88550f2e27b444093090ea600040738bc9011a146c86092fb0cda2872002c02b001205940024009800a059c0048687199e00840068ccc8043001403284491996003e2148000801b00140048687083a019c00040058d4600840028559005d001601080090d06003c00286a10d3e00a44a5812b005e117433086870c22003435b86f50d4600dc982858b08aa0f0423b83e3054a3e5402d80491406246c5034037801a002434184a30ef500be00680090d06128c7f64021801a00842a881bb001200e2010c02f007a00a4017800f000a1a8434f894b001a002434184a31fbe0024007803f0052016c0028415006e32fc6548c95055e00ec47d8277004100de0048641001a06ec0178683105e0b34251803f01da30a4014805b001e10540068057006e0eac02c4037806e00ec6184059891a01e438887b91fc614fc23240578052016c0078415001233046558c9718820abc01d827f11f500fe017800d03760244002800f082a1a8460f8c21091a0eac01f86410ca205040718a50807f00a4002800f0d421a7c4a5800d00121a0c2518fde807b3e4423e402f801a003c00286a10d3e00a44a586a50dea195c015809b06b100ae004868280530014007841500121bd434386830c660b446ae9131054600846088c8b192a03b46448c8d00c2121c15683230642319464881a90159008635b8068800b003c00486b70dea001401486330d060084168913118220a8c034402180121a0c010800d093e06d401582d302f100ae02c800d036a0014004929503b61f52014c0090d0d0086007800908821a1a002c00f00121a1c22084450c6603b43418021001a127c20a86b70d6a1ae402f8145261a00ac1b9803d00b601e438d87e5005222b400480ed001e105401e805b00f21c6c3f286830b0630246378cab1a9e001466d4029801e10548958cf88043003424f8009037e1a1c341805f028a00ac017814b004201ec02c4021800a0162007c00f000210dc007800100121a1c341841d0852307c0328c1c801f) (ReplayFast.packedGroup 6 0xd605f898e8067008403e8d6100b500ae0178162805300bc2764027a54e001a00bc017000d008e2da89148037001c3188410803302047c691d08027381c05f8e0a80233b74003400d8c7a001a005c0070dbe1b2404b400980de001e004800700160fac07680288013001c005802500224b3402182f3018a00fc4e2808b015a39440b4809a800f007401c80070046006c0274007803a00e4005800d002603143758007004a002400c804b003700e4005800d002603143758007004a00cc004865f0f763b4c75387f70416021c0c8830b0166142a00cc02700b2197c04380b92145004e00c800b24ba003401c80750156165400940198072002c92e8015001a001c0128009008600fc025808d015a23242e18073102e1624009400d801a002c29681d90b1a006400d80488033002c296887703b20094006806b1fa200cc349868301c219d40488019013d006e174829f12c500367e8804b001614b401c8009001a006c047858d03b21e9408c83bd25e50036005800d005500ce01c803300160094375807301ce022a019c033003a001c0048087009500ce004800b004a0352009c0ab002a017a005c021008a00e40058007003a00f4009803f009603740198db100e2081402b40338d2a010c02680350a220b82009c01d00220234004800701ba002c6d8869100fe2194025400b8016002432f80128017002c00d865d00270074025400b8022343429e883b150a36ac00980790066026c00588b10c01002e41d8091011202bc03b80470242002c0a3805c80671684055865704e61384024834f01da0fbc019409b818a0bcc73240478de21bb402c802700462ce4090807080670284023809b006503be055804681db02ac23c407f8dd601cc03f80e781564c9a06ec0dd007902a60588d4280273c5c00940a1814202a402340e586ce455c0528015008e049409980a91889038e3d2801f07620a7206ec1210069035605a804c802f035406c801714c103660378a5c81ab01bc05b80b517f5034600a84f4818f031c00b80b71425031e50a80b51615031601f85690085000620b8000817f107400040bd884a000205dc42d000102e621a8000816f187400040b58c460002059c42f000102c621b8000815f0fe400040ad8a2e0002023c559008d02ae2388046815311cc02340a582f6011a050c4d1008d026e269804681331b1477240639686187a015c52d19b9001e00380470abe018c04d802b0131027e00d8001012200440eb80091df6198433e8393026a20aa04dc03d0aca00d204cc03f0ac600d2033ca3f00ce286a04bc09f0001023e105865b245a49f41e0879b0902208c3c38097233a0a3c3088c7880b70d9409e805b011d024e1b28104801300246004077801201da048c009180902360048a28811700242d940898012222203fc00910cd01d6004879280e7002491040638012228202ec00915f101660048bbe80af00244b4404f801225fa026c00914cd012e0048ad2808b00245a8404380122f5201fc00917ed00f60048bae806b00244fb402780122aba011c009139d006e0048c06802f1854000401387b6004a00ac4cb008d002601c801500361684197801b0012056400d80110036002474680730002189400a801b0096010c5e588550fd6042427290350782168400b8b9d00e6000431280150036012c0218bcb10be1edc42e881910aa1fac08484e509c2002406880fd0b4240d43d583c10d9e005c76f853d165e399c72d81e9068a018c7b8838925de373c16f82d9035a122427f80b28037006c01e80088037011400d804f004627b45d2837101c9008e92e80088037011402b401792a6139c02384b50c2500260218073008a005c00d8023009e186c58589e7173e00240ed814c8047005c013803f042e01cc01182050d9e010c31f8dff067a000400d8045062a38340b588f10069009e00a80270fb614dc43b858d000e1602013c01b002e0222011c01b002e010c0398045158a25e454e861b01ca1454554401b802e006c0228aca8037005c10b80250d9e010c31f82eb008a00540398205000e009c39c85771c1d005e011807f2216010c00b8001009a0fac22d92e9003501360398205013221543cb830b0d1e0c44027804d0242266c597404d80e6026442f87b71ef226a2011c011012200542d08043065e2f2c42e8819009a0fac0118074809b1b3c28e820c80870134021803e809b0bfc00a813b002a1b3402685a700ba010c02c85a70cda1db46858683001613544ab859d0901016600a86cd0b4e2d0c026805d099e19b4341870d072a255c927404d835e0052021c0150b4e44dc31592cb009a06bc7c74015811600540218e8d00b201fc767832e8117010c542818b002b02340458043012636ac00a809910aa1fac00b80070002011c290914f0242260432e89f48127010c6d580150132217c3db807300522cbc7bc8aa2811b2a14021408b802a022c003810e8117010c045802909c9022e0088043808a00e44f6803f013221540218007008e011444580c6808700e4058804513da49745d2804301c9022602286e480e7024c044858300e6033c05882f514ca282c4b5865d0236321442a86c10132286a039c09b01120004291808b0b421904542805912d60234189804f0132442c856885b10ba217c511820100e6292441688190f6e48a41c48a611dbe)) (q (ReplayFast.packedGroup 6 0x143c0088bfa802b005400080030052029a00ac01100de0004019800109ca0044287808d005e005400b801912ce048401180548033000401784e50022143c374865b00aa256c89940178002139419f896716f20be40148a16802b000401784e5016a05b440589f480070074005800300122b2c0018015001200a400b8b0f00020b6c0048033122227b200bc001002e003400a802900060024019805900ba012409084b718f6047c02d83c100322d3a00bc029000602dc004804f10de2c3a00ac0290016000c0048acb009e01a4587928d044619943ca8611016e3b843d0807f03a202645e486ab17e20dbc01d40038006004e01c8012800700a40018121002a00e44cb40038016005410480db002e0824376865f0cb6000c188879d0f3e1fc400d802915f5006e00684b7054e13a417b850f00f2019c3538b1514f63f3c04440178412021200ac00b0b22185c1048031022e12dc25d84bd0446082430b86c505f216441e484dd0fd22cdc306879500c21dbc3d1882b04a2026418c831d01860ecc4bd80eb1e9a06a40f5849506c5004e0008032801f00045e780df18f5000e05a802a8003000c000805f001d00060098017002a000427a4017804a000c004801b003a005a00dc0030f09005e00a801700d2085c01b401380061aa4007c01500d9000e00f800f0006000401680a309f5003e013807d0036003c7ae801f0012007410b8011007a03441798069002600fc00f80110052021c11c8081006a2922007c01f003a003c00d807a805b0054000805109f600b46e2403b808a4c2a018c115251900060b08000805301d4000402780d6000200fc0570001006e0ae8000800b00040b480108007000400a844f13490006013801b00060004039801f002a019c17f8005066e0cd401d808f2541007e000801500e6000c03381570efe0bfc19b8335254200c4240800907f5006e0aa8000800700e400080150012006c27280270086000c005801f0066000428782f9008e31ec0148040808f2f3c05b802b1791007e063801e8007010c01380470016000c3948223014d011e00d80870471010e039800080832c0c5af8bb8803f00cc0058b0f05fa00aa00dc06f0001003e0e8858d036a076403187a501c60252000c043000201dc008801b001e02fc02080f91de6020c3318e488037006c02f80528037002403b8611003e01340058bfb00a61aac0338b11123a300c00d82db01162b3200dc04300ee014c353801f17f6002c308806716222474601908b0036329c3cd8771041238f40238254803f002c00f8a2700ca08e4033805280cb002c00fc0030446007c0058009008601dc029806715f62c3c05782090d06242c3988dfa803f002c5a2804300810006008804300ee007c341890b1c9e01040008a111c95007e03b8043008203e477980831c96007c00089768083024403280410152393a048c091001e02c46a040919c9602ec6a34065817e03a46a3402d8062033420580f700ca00b4047c0091a9100b6004801101e603ec06680cb005a3c2c23e86830cf6193c055808f09ea1aa40298075012100fe2b4803e8123004401680f31e1611f406580cd01f61a0c33d864f0156023c27a8239236a007410b408f8192032c0ae819900a64c7435580671a220d8201ac0350af1008602f807c8033008400c40078306001a046c0d3000d022e01081028113008406b4087804231d2040c0211db501fe730800680fb3bbc00340799db2001a03bc6e7000d01d61a0800680e714ec00340718a6a001a037c539000d01b636f800680d71b6400340678d96001a02fc6c9000d017601089a280b7008459f405980422b6202bc6dd000d014e3718006809f00845a4404d80422d2a025c0c1000d008e2db80228093008459c4047817a38e2021d09b000d00de7068d2b017a382200ac533000d002e0058043147e0074023896b002a1bac0244015800e011c4b58043147e00dc00a9280809303940674037800e011c4b58043147e4a043548007008628fc83d8007008628fc2998a49001629542b482f30ab6007450580ad1cb20d0450d82f9006e0362023c007003a010c51f8a490016295429980470232034427a82f30ad21aa4358806f1dba3bbc0348217000a004a023c021008628fc511800b14aa0074505856300da01c40fc86eb05ea062400a816f01dd01160b78f7f0149010e00380430242002c52a806f1492014c00e8068808700e44b5400b800e010c29c800b09023b7423c877f219a0192021c007118a068a005c00722d20f0400581d100cd002e00383c122d2286c01281d907d6371452e800b021a0074505400b8c22002a01fc00700de2fc401f80b514a900fe003806f17e200fc02183c10a66380c76e84f314aa2c245f984b5022d010e003803f178201bc5f885331c063b7452a8b0917e6053c95280af044620ac4bd403f800e01bc5f884e5173a00bc52a816d0072279201ecf19077100ce0038021165e00cc57982f9007a28fc0918aa300de2e946538209016a1e5c3cc891d0f5e0dbc5d6838f20fe09ac16a8092807b001c0198af30a7628fc0108007165e00f43d7882b071e0b54037863d1dba2e945d489cb0d0100f60038797194e01bc5d24033947e001c01f803d250a22143088021000e01bc5978ba51752202c2008bad00662a8a01fc09d000d00f6003916909c9) (q (ReplayFast.packedGroup 2 0xc002800117e601c40068a76800b00040018005005201cc0038b10800b0004006804b0006004c01c800e80030024002800300020044001802917f62c44005802f05f202d4301810d180604b4566400180022ea2008c01513da00a40008015006604842b2800300222c3c984879d0fe213a425b8bc88023) (ReplayFast.packedGroup 0 0x10042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32394 : (runProg 6 (evenMask 217) (s32394,get4 s32394 0) p32394).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H4_R1.H3 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z624 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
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
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4717 := (m.poolC true [52, 62] [2] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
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
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 36] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h26 h28 h30 h40 h63 h64 h76 h80 h84 h90 h93 h102 h104 h107 h110 h120 h127 h128
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u16 := (R u80 Z758 80)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s32394 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3732,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z864,(R Z5066 u84 84),Z864,Z864⟩,⟨Z1789,(R (R Z5862 u63 63) u127 127),Z1789,Z1789⟩,⟨Z2658,(R Z7530 u28 28),Z2658,Z2658⟩⟩,⟨⟨(R u76 Z185 76),(R Z4050 u84 84),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨Z1089,Z5241,Z1089,Z1089⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),Z6262,(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128)⟩,⟨⟨(R u1 Z392 1),(R (R Z4509 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1276 121),(R (R Z5487 u63 63) u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2196,Z6694,Z2196,Z2196⟩,Z3323⟩,⟨⟨Z647,(R (R Z4936 u63 63) u127 127),Z647,Z647⟩,⟨(R u93 Z1591 93),(R (R Z5704 u63 63) u127 127),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6897,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3527⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3778,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z917,(R Z5123 u84 84),Z917,Z917⟩,⟨(R u40 Z1825 40),Z6006,(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨Z2681,(R Z7593 u28 28),Z2681,Z2681⟩⟩,⟨⟨Z287,Z4116,Z287,Z287⟩,⟨Z1119,Z5275,Z1119,Z1119⟩,⟨(R u71 Z2022 71),Z6406,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u26 Z459 26),(R Z4599 u107 107),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨Z1372,Z5592,Z1372,Z1372⟩,⟨Z2256,Z6772,Z2256,Z2256⟩,Z3375⟩,⟨⟨Z705,Z4984,Z705,Z705⟩,⟨(R Z1654 u128 128),Z5775,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 Z2538 121),Z7018,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z974,(R (R Z5158 u84 84) u107 107),Z974,Z974⟩,⟨Z1847,Z6078,Z1847,Z1847⟩,⟨Z2719,(R Z7696 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4186 u63 63) u84 84) u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u71 Z1158 71),Z5296,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2097 57),Z6510,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u57 Z3022 57)⟩,⟨⟨(R Z518 u12 12),(R (R Z4671 u63 63) u127 127),(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u76 Z1430 76),Z5634,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2300,(R Z6840 u28 28),Z2300,Z2300⟩,Z3425⟩,⟨⟨(R u71 Z751 71),Z5016,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1712,(R (R (R Z5801 u63 63) u107 107) u127 127),Z1712,Z1712⟩,⟨(R Z2584 u58 58),(R Z7217 u28 28),(R Z2584 u58 58),(R Z2584 u58 58)⟩,Z3635⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3866,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1050,(R (R (R Z5186 u63 63) u84 84) u127 127),Z1050,Z1050⟩,⟨(R Z1894 u38 38),Z6158,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2825,Z7799,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z333 71),Z4342,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1203,Z5449,Z1203,Z1203⟩,⟨Z2149,Z6594,Z2149,Z2149⟩,(R Z3119 u128 128)⟩,⟨⟨(R u76 Z586 76),(R Z4914 u84 84),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R (R u93 Z1499 93) u125 125),(R Z5674 u107 107),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u62 Z2360 62),Z6870,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3488⟩,⟨⟨Z811,Z5038,Z811,Z811⟩,⟨(R u102 Z1750 102),Z5826,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨Z2635,Z7494,Z2635,Z2635⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3739,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u26 Z879 26),(R Z5071 u84 84),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨Z1803,Z5954,Z1803,Z1803⟩,⟨Z2662,Z7550,Z2662,Z2662⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4061,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1098 u30 30),Z5248,(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R u40 (R u7 Z1986 7) 40),Z6354,(R u40 (R u7 Z1986 7) 40),(R u40 (R u7 Z1986 7) 40)⟩,(R u57 Z2938 57)⟩,⟨⟨(R u65 Z418 65),(R Z4554 u107 107),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u26 Z1296 26),(R (R Z5493 u63 63) u127 127),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2207,(R Z6721 u28 28),Z2207,Z2207⟩,Z3327⟩,⟨⟨(R (R Z675 u16 16) u30 30),(R Z4957 u107 107),(R (R Z675 u16 16) u30 30),(R (R Z675 u16 16) u30 30)⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R Z5755 u107 107),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2477 u16 16) u64 64),Z6918,(R (R Z2477 u16 16) u64 64),(R (R Z2477 u16 16) u64 64)⟩,Z3534⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3784,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z941,(R Z5132 u84 84),Z941,Z941⟩,⟨(R u40 Z1829 40),Z6026,(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R Z2691 u56 56),Z7614,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4131 u84 84),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R Z1128 u118 118),(R Z5279 u107 107),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u40 Z2048 40),Z6422,(R u40 Z2048 40),(R u40 Z2048 40)⟩,(R u121 Z2956 121)⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4619 u63 63) u107 107) u127 127),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨Z1381,Z5611,Z1381,Z1381⟩,⟨Z2279,Z6802,Z2279,Z2279⟩,Z3384⟩,⟨⟨(R u7 Z722 7),(R (R Z4990 u63 63) u127 127),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u1 Z1668 1),(R (R Z5782 u63 63) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u121 Z2548 121),Z7088,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3833,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z982,(R (R (R (R Z5164 u63 63) u84 84) u107 107) u127 127),Z982,Z982⟩,⟨Z1854,Z6098,Z1854,Z1854⟩,⟨Z2741,(R Z7741 u28 28),Z2741,Z2741⟩⟩,⟨⟨(R u71 Z320 71),Z4214,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2105,(R Z6534 u28 28),Z2105,Z2105⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z525 76),(R (R Z4707 u63 63) u127 127),(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u93 Z1476 93),(R (R Z5642 u63 63) u127 127),(R u93 Z1476 93),(R u93 Z1476 93)⟩,⟨Z2320,(R Z6845 u28 28),Z2320,Z2320⟩,Z3441⟩,⟨⟨(R u80 (R u76 Z791 76) 80),(R Z5023 u107 107),(R u80 (R u76 Z791 76) 80),(R u80 (R u76 Z791 76) 80)⟩,⟨Z1732,(R (R (R Z5806 u63 63) u107 107) u127 127),Z1732,Z1732⟩,⟨Z2602,(R Z7253 u28 28),Z2602,Z2602⟩,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3875,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1056,Z5209,Z1056,Z1056⟩,⟨(R u102 Z1899 102),(R Z6194 u28 28),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R (R Z2850 u56 56) u63 63),Z7830,(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z4431,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,⟨(R u120 Z1212 120),Z5466,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2159 u58 58),Z6614,(R Z2159 u58 58),(R Z2159 u58 58)⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u80 (R u76 Z591 76) 80),(R Z4919 u84 84),(R u80 (R u76 Z591 76) 80),(R u80 (R u76 Z591 76) 80)⟩,⟨(R u126 Z1541 126),Z5680,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,Z6881,Z2402,Z2402⟩,Z3503⟩,⟨⟨(R u1 Z825 1),Z5043,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1754,(R (R Z5837 u63 63) u127 127),Z1754,Z1754⟩,⟨Z2643,Z7503,Z2643,Z2643⟩,Z3707⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z897,(R Z5095 u84 84),Z897,Z897⟩,⟨(R Z1816 u107 107),Z5974,(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨Z2666,(R Z7568 u28 28),Z2666,Z2666⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4083,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1103,Z5254,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6366,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2942 57)⟩,⟨⟨(R u65 Z428 65),Z4566,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R Z5502 u63 63) u127 127),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2243,Z6741,Z2243,Z2243⟩,Z3351⟩,⟨⟨(R u80 Z679 80),Z4961,(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u80 Z1635 80),Z5762,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u57 Z2509 57),(R Z6949 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3799,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z961,(R (R Z5148 u84 84) u107 107),Z961,Z961⟩,⟨Z1833,Z6046,Z1833,Z1833⟩,⟨(R u120 Z2697 120),(R Z7633 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u7 Z304 7),(R (R Z4154 u84 84) u107 107),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u7 Z1137 7),(R (R (R Z5284 u63 63) u107 107) u127 127),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u56 56),Z6446,(R (R u40 (R Z2054 u38 38) 40) u56 56),(R (R u40 (R Z2054 u38 38) 40) u56 56)⟩,(R u121 Z2963 121)⟩,⟨⟨(R u76 Z481 76),(R (R Z4645 u63 63) u127 127),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1388,(R Z5618 u107 107),Z1388,Z1388⟩,⟨(R u76 Z2283 76),Z6814,(R u76 Z2283 76),(R u76 Z2283 76)⟩,Z3390⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z4996,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u65 Z1692 65),(R Z5789 u107 107),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2560,(R Z7130 u28 28),Z2560,Z2560⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3854,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z992 u28 28),(R Z5173 u84 84),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1864,Z6115,Z1864,Z1864⟩,⟨(R (R Z2766 u118 118) u125 125),(R Z7751 u28 28),(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z4225,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u71 Z1174 71),(R (R Z5309 u63 63) u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2126 121),(R Z6558 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R (R Z3092 u58 58) u64 64)⟩,⟨⟨(R u80 (R u76 Z577 76) 80),(R (R Z4731 u63 63) u127 127),(R u80 (R u76 Z577 76) 80),(R u80 (R u76 Z577 76) 80)⟩,⟨(R u93 Z1484 93),(R (R Z5652 u63 63) u127 127),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2336,Z6852,Z2336,Z2336⟩,Z3447⟩,⟨⟨(R u80 (R u76 Z797 76) 80),(R (R (R Z5028 u63 63) u107 107) u127 127),(R u80 (R u76 Z797 76) 80),(R u80 (R u76 Z797 76) 80)⟩,⟨(R Z1738 u38 38),(R Z5812 u107 107),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨(R Z2611 u118 118),(R Z7310 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3651⟩⟩,⟨⟨⟨Z141,Z3879,Z141,Z141⟩,⟨(R u93 Z1064 93),Z5215,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u102 Z1905 102),Z6218,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u120 Z2855 120)⟩,⟨⟨(R u71 Z361 71),Z4474,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u120 Z1224 120),Z5471,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2177,Z6638,Z2177,Z2177⟩,(R u62 Z3191 62)⟩,⟨⟨(R Z620 u29 29),Z4925,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1558,Z5689,Z1558,Z1558⟩,⟨Z2423,Z6888,Z2423,Z2423⟩,Z3512⟩,⟨⟨(R u65 Z845 65),(R (R Z5050 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1758,(R (R Z5842 u63 63) u127 127),Z1758,Z1758⟩,⟨Z2647,Z7513,Z2647,Z2647⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3762,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z913 u84 84),(R Z5100 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1820,(R Z5990 u28 28),Z1820,Z1820⟩,⟨Z2674,(R Z7588 u28 28),Z2674,Z2674⟩⟩,⟨⟨Z268,Z4098,Z268,Z268⟩,⟨Z1110,Z5269,Z1110,Z1110⟩,⟨(R u71 Z2016 71),Z6386,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u57 Z2946 57)⟩,⟨⟨Z440,(R (R Z4587 u63 63) u127 127),Z440,Z440⟩,⟨(R Z1363 u28 28),Z5588,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,Z6753,Z2248,Z2248⟩,Z3357⟩,⟨⟨(R u80 Z690 80),Z4979,(R u80 Z690 80),(R u80 Z690 80)⟩,⟨Z1643,Z5770,Z1643,Z1643⟩,⟨(R u57 Z2522 57),(R Z6961 u28 28),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3806,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z968 u84 84),(R Z5152 u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u40 Z1837 40),(R Z6062 u28 28),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u120 Z2704 120),(R Z7690 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4170 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u7 Z1145 7),(R (R Z5291 u63 63) u127 127),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2089 57),Z6478,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z512,Z4651,Z512,Z512⟩,⟨Z1392,(R (R (R Z5624 u63 63) u107 107) u127 127),Z1392,Z1392⟩,⟨(R u76 Z2287 76),(R Z6829 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3417⟩,⟨⟨(R u71 Z745 71),(R (R Z5001 u63 63) u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1700 65),(R Z5796 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2576,Z7204,Z2576,Z2576⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3861,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1044 u29 29),(R Z5179 u84 84),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1869 u104 104),(R Z6130 u28 28),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2771 u125 125),(R Z7763 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4249 u63 63) u127 127),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1187,Z5437,Z1187,Z1187⟩,⟨Z2140,Z6574,Z2140,Z2140⟩,Z3106⟩,⟨⟨(R u76 Z582 76),(R Z4909 u84 84),(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R u93 Z1495 93) u125 125),Z5667,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6863,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3454⟩,⟨⟨(R u80 (R u76 Z802 76) 80),Z5034,(R u80 (R u76 Z802 76) 80),(R u80 (R u76 Z802 76) 80)⟩,⟨(R u102 Z1743 102),Z5819,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2620,Z7337,Z2620,Z2620⟩,Z3665⟩⟩,⟨⟨⟨Z164,Z3915,Z164,Z164⟩,⟨Z1077,Z5220,Z1077,Z1077⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),Z6238,(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,Z2864⟩,⟨⟨(R u71 Z366 71),Z4490,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),(R Z5479 u107 107),(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R Z2187 u110 110),Z6658,(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3317⟩,⟨⟨(R u93 Z631 93),Z4931,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u93 Z1580 93),Z5696,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2449 u107 107),Z6892,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3521⟩,⟨⟨(R u65 Z853 65),(R Z5058 u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1773,Z5855,Z1773,Z1773⟩,⟨Z2652,(R Z7523 u28 28),Z2652,Z2652⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3733,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u26 Z873 26),(R Z5067 u84 84),(R u26 Z873 26),(R u26 Z873 26)⟩,⟨Z1790,(R (R Z5865 u63 63) u127 127),Z1790,Z1790⟩,⟨Z2659,Z7532,Z2659,Z2659⟩⟩,⟨⟨(R Z190 u84 84),Z4053,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1092,Z5243,Z1092,Z1092⟩,⟨Z1977,Z6266,Z1977,Z1977⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u1 Z396 1),(R (R Z4510 u63 63) u127 127),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1277 121),Z5488,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2197,Z6695,Z2197,Z2197⟩,Z3324⟩,⟨⟨Z652,Z4953,Z652,Z652⟩,⟨(R Z1604 u127 127),(R (R Z5707 u63 63) u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨Z2454,Z6898,Z2454,Z2454⟩,Z3528⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3780,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z926,(R (R (R Z5126 u63 63) u84 84) u127 127),Z926,Z926⟩,⟨Z1826,Z6014,Z1826,Z1826⟩,⟨Z2682,(R Z7594 u28 28),Z2682,Z2682⟩⟩,⟨⟨(R u102 Z289 102),(R (R Z4118 u63 63) u127 127),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1124 u118 118),(R (R Z5276 u63 63) u127 127),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u71 Z2023 71),(R Z6410 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u26 Z460 26),(R Z4600 u107 107),(R u26 Z460 26),(R u26 Z460 26)⟩,⟨Z1375,(R (R Z5597 u63 63) u127 127),Z1375,Z1375⟩,⟨Z2259,Z6775,Z2259,Z2259⟩,Z3378⟩,⟨⟨(R u7 Z716 7),Z4985,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1659,Z5777,Z1659,Z1659⟩,⟨(R u121 Z2541 121),Z7039,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3824,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z976,(R (R Z5159 u84 84) u107 107),Z976,Z976⟩,⟨Z1848,Z6086,Z1848,Z1848⟩,⟨Z2725,Z7714,Z2725,Z2725⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4187 u63 63) u84 84) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u71 Z1161 71),(R (R Z5297 u63 63) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2099 57),Z6518,(R u57 Z2099 57),(R u57 Z2099 57)⟩,(R u57 Z3032 57)⟩,⟨⟨Z519,(R (R Z4690 u63 63) u127 127),Z519,Z519⟩,⟨(R u76 Z1439 76),Z5636,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2310,(R Z6841 u28 28),Z2310,Z2310⟩,Z3427⟩,⟨⟨(R u80 (R u76 Z785 76) 80),(R (R Z5020 u63 63) u127 127),(R u80 (R u76 Z785 76) 80),(R u80 (R u76 Z785 76) 80)⟩,⟨Z1715,(R Z5802 u107 107),Z1715,Z1715⟩,⟨(R Z2585 u58 58),Z7223,(R Z2585 u58 58),(R Z2585 u58 58)⟩,Z3637⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3868,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u93 Z1051 93),(R Z5188 u84 84),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R Z1895 u38 38),Z6162,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2837,Z7813,Z2837,Z2837⟩⟩,⟨⟨Z334,Z4347,Z334,Z334⟩,⟨(R Z1205 u56 56),Z5450,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2151,Z6598,Z2151,Z2151⟩,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z587 76),(R Z4915 u84 84),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u126 (R u93 Z1530 93) 126),(R Z5676 u107 107),(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u62 Z2364 62),Z6878,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3489⟩,⟨⟨(R u1 Z814 1),Z5040,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1751 102),(R (R Z5827 u63 63) u127 127),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨Z2637,Z7497,Z2637,Z2637⟩,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3741,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u26 Z882 26),(R (R (R Z5072 u63 63) u84 84) u127 127),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨(R Z1813 u107 107),Z5958,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2663,Z7561,Z2663,Z2663⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4062,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1100 u30 30),Z5250,(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨(R u40 (R u7 Z1987 7) 40),Z6358,(R u40 (R u7 Z1987 7) 40),(R u40 (R u7 Z1987 7) 40)⟩,(R u57 Z2939 57)⟩,⟨⟨(R u65 Z421 65),(R Z4556 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z5494,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2210,Z6724,Z2210,Z2210⟩,Z3331⟩,⟨⟨(R (R Z676 u16 16) u30 30),Z4958,(R (R Z676 u16 16) u30 30),(R (R Z676 u16 16) u30 30)⟩,⟨(R (R (R Z1630 u16 16) u30 30) u64 64),(R Z5757 u107 107),(R (R (R Z1630 u16 16) u30 30) u64 64),(R (R (R Z1630 u16 16) u30 30) u64 64)⟩,⟨(R u80 Z2487 80),Z6920,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3786,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z942,(R Z5133 u84 84),Z942,Z942⟩,⟨(R u40 Z1830 40),Z6030,(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u120 Z2693 120),Z7615,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨Z294,(R Z4142 u84 84),Z294,Z294⟩,⟨Z1129,(R Z5280 u107 107),Z1129,Z1129⟩,⟨(R (R u40 (R Z2051 u38 38) 40) u56 56),Z6426,(R (R u40 (R Z2051 u38 38) 40) u56 56),(R (R u40 (R Z2051 u38 38) 40) u56 56)⟩,(R u121 Z2957 121)⟩,⟨⟨Z473,(R (R (R Z4620 u63 63) u107 107) u127 127),Z473,Z473⟩,⟨Z1384,Z5612,Z1384,Z1384⟩,⟨Z2280,Z6804,Z2280,Z2280⟩,Z3385⟩,⟨⟨(R u7 Z723 7),Z4992,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u1 Z1672 1),Z5784,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2550 121),Z7091,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3612⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3835,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z983,(R Z5166 u84 84),Z983,Z983⟩,⟨Z1858,Z6102,Z1858,Z1858⟩,⟨Z2744,(R Z7744 u28 28),Z2744,Z2744⟩⟩,⟨⟨(R u71 Z321 71),Z4215,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u71 Z1169 71),(R (R Z5302 u63 63) u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2115 121),(R Z6538 u28 28),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R Z545 u107 107),(R (R Z4717 u63 63) u127 127),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u93 Z1478 93),(R (R Z5646 u63 63) u127 127),(R u93 Z1478 93),(R u93 Z1478 93)⟩,⟨Z2321,(R Z6846 u28 28),Z2321,Z2321⟩,Z3443⟩,⟨⟨(R u80 Z794 80),(R Z5024 u107 107),(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R Z1734 u38 38),(R Z5807 u107 107),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R Z2607 u118 118),(R Z7254 u28 28),(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3876,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u93 Z1058 93),Z5210,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u102 Z1900 102),Z6202,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2851 u63 63),Z7849,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u7 Z340 7),Z4442,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u120 Z1217 120),Z5467,(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R Z2161 u58 58),Z6622,(R Z2161 u58 58),(R Z2161 u58 58)⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u76 Z592 76),(R (R (R Z4920 u63 63) u84 84) u127 127),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u126 Z1542 126),(R (R Z5686 u63 63) u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2406,Z6884,Z2406,Z2406⟩,Z3505⟩,⟨⟨Z833,Z5045,Z833,Z833⟩,⟨(R u102 Z1755 102),Z5838,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2644,Z7505,Z2644,Z2644⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3757,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z909,(R Z5096 u84 84),Z909,Z909⟩,⟨(R Z1817 u107 107),Z5978,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2668,(R Z7578 u28 28),Z2668,Z2668⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4086 u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1104,Z5256,Z1104,Z1104⟩,⟨(R u7 Z1995 7),Z6370,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2943 57)⟩,⟨⟨(R u65 Z430 65),Z4567,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1341,Z5504,Z1341,Z1341⟩,⟨Z2244,Z6744,Z2244,Z2244⟩,Z3352⟩,⟨⟨(R u80 Z680 80),Z4962,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1637,(R (R Z5767 u63 63) u127 127),Z1637,Z1637⟩,⟨(R u57 Z2512 57),Z6950,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3551⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3801,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z964 u84 84),(R Z5149 u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1834,Z6050,Z1834,Z1834⟩,⟨(R u120 Z2698 120),(R Z7645 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4156 u84 84) u107 107),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u7 Z1139 7),Z5285,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R u40 Z2055 40) u56 56),Z6450,(R (R u40 Z2055 40) u56 56),(R (R u40 Z2055 40) u56 56)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z484,(R (R Z4646 u63 63) u127 127),Z484,Z484⟩,⟨Z1389,(R Z5619 u107 107),Z1389,Z1389⟩,⟨(R u76 Z2284 76),Z6818,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3412⟩,⟨⟨(R u80 (R u71 Z739 71) 80),Z4997,(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u65 Z1694 65),(R Z5790 u107 107),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2567,Z7154,Z2567,Z2567⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3858,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z994 u28 28),(R Z5176 u84 84),(R Z994 u28 28),(R Z994 u28 28)⟩,⟨(R Z1865 u104 104),Z6118,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7752 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z4227,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u71 Z1175 71),(R (R Z5312 u63 63) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z6562 u28 28),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,⟨⟨(R u80 (R u76 Z578 76) 80),(R Z4904 u84 84),(R u80 (R u76 Z578 76) 80),(R u80 (R u76 Z578 76) 80)⟩,⟨(R u93 Z1485 93),(R Z5663 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2342 u110 110) u125 125),Z6856,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3449⟩,⟨⟨(R u80 Z799 80),Z5029,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨(R u102 Z1739 102),(R (R (R Z5813 u63 63) u107 107) u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨(R Z2612 u118 118),Z7313,(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3656⟩⟩,⟨⟨⟨Z160,Z3881,Z160,Z160⟩,⟨(R u93 Z1067 93),Z5216,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1914,Z6222,Z1914,Z1914⟩,(R u120 Z2857 120)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4475,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R u120 Z1228 120),(R (R Z5472 u63 63) u127 127),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R Z2183 u110 110),Z6642,(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R Z624 u29 29),Z4927,(R Z624 u29 29),(R Z624 u29 29)⟩,⟨Z1559,Z5691,Z1559,Z1559⟩,⟨Z2429,Z6889,Z2429,Z2429⟩,Z3515⟩,⟨⟨(R u65 Z847 65),Z5052,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1762,(R (R Z5846 u63 63) u127 127),Z1762,Z1762⟩,⟨Z2648,Z7515,Z2648,Z2648⟩,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z5101 u63 63) u84 84) u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1822,Z5994,Z1822,Z1822⟩,⟨Z2675,(R Z7589 u28 28),Z2675,Z2675⟩⟩,⟨⟨(R Z269 u38 38),Z4099,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1113,Z5270,Z1113,Z1113⟩,⟨(R u71 Z2018 71),Z6390,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u26 Z446 26),(R Z4594 u107 107),(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R Z1364 u28 28),(R Z5589 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,(R Z6754 u28 28),Z2250,Z2250⟩,Z3359⟩,⟨⟨(R u80 Z692 80),Z4981,(R u80 Z692 80),(R u80 Z692 80)⟩,⟨(R u80 Z1644 80),Z5772,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u57 Z2524 57),(R Z6972 u28 28),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3809,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z969,(R Z5153 u84 84),Z969,Z969⟩,⟨Z1838,Z6066,Z1838,Z1838⟩,⟨Z2706,(R Z7691 u28 28),Z2706,Z2706⟩⟩,⟨⟨(R u7 Z312 7),(R Z4172 u84 84),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u7 Z1146 7),Z5292,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2091 57),Z6490,(R u57 Z2091 57),(R u57 Z2091 57)⟩,Z3018⟩,⟨⟨(R Z514 u12 12),Z4659,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1393,Z5626,Z1393,Z1393⟩,⟨(R u76 Z2288 76),Z6832,(R u76 Z2288 76),(R u76 Z2288 76)⟩,Z3420⟩,⟨⟨(R u71 Z746 71),(R Z5012 u107 107),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1701 65),(R Z5797 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2579,(R Z7205 u28 28),Z2579,Z2579⟩,Z3627⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3862,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1046,(R Z5181 u84 84),Z1046,Z1046⟩,⟨(R Z1870 u104 104),Z6134,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R u62 Z2777 62),(R Z7764 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4251 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1193,Z5441,Z1193,Z1193⟩,⟨Z2141,Z6578,Z2141,Z2141⟩,Z3107⟩,⟨⟨(R u80 (R u76 Z583 76) 80),(R Z4911 u84 84),(R u80 (R u76 Z583 76) 80),(R u80 (R u76 Z583 76) 80)⟩,⟨(R (R u93 Z1496 93) u125 125),Z5670,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u62 Z2351 62),Z6865,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3456⟩,⟨⟨(R u80 (R u76 Z803 76) 80),(R (R Z5035 u63 63) u127 127),(R u80 (R u76 Z803 76) 80),(R u80 (R u76 Z803 76) 80)⟩,⟨(R u102 Z1744 102),Z5821,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2623,(R Z7355 u28 28),Z2623,Z2623⟩,Z3670⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z3939 u107 107),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1079,(R (R Z5221 u63 63) u127 127),Z1079,Z1079⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z6242,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R Z2877 u127 127)⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z4494,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨(R u57 (R u26 Z1244 26) 57),(R (R (R Z5480 u63 63) u107 107) u127 127),(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R Z2188 u110 110),Z6666,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3318⟩,⟨⟨(R u93 Z635 93),Z4932,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1581 93),(R (R Z5697 u63 63) u127 127),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R (R Z2450 u107 107) u127 127),Z6893,(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3522⟩,⟨⟨(R u65 Z854 65),(R Z5060 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1782,(R (R Z5856 u63 63) u127 127),Z1782,Z1782⟩,⟨Z2655,(R Z7524 u28 28),Z2655,Z2655⟩,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3735,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u26 Z875 26),(R Z5068 u84 84),(R u26 Z875 26),(R u26 Z875 26)⟩,⟨Z1791,(R (R Z5868 u63 63) u127 127),Z1791,Z1791⟩,⟨Z2660,Z7548,Z2660,Z2660⟩⟩,⟨⟨Z194,Z4054,Z194,Z194⟩,⟨Z1095,Z5245,Z1095,Z1095⟩,⟨(R u40 (R u7 Z1981 7) 40),Z6278,(R u40 (R u7 Z1981 7) 40),(R u40 (R u7 Z1981 7) 40)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128)⟩,⟨⟨(R u1 Z398 1),(R (R Z4511 u63 63) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5489,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2198,Z6702,Z2198,Z2198⟩,Z3325⟩,⟨⟨Z657,Z4954,Z657,Z657⟩,⟨Z1606,(R Z5753 u107 107),Z1606,Z1606⟩,⟨(R u40 Z2459 40),Z6899,(R u40 Z2459 40),(R u40 Z2459 40)⟩,Z3530⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3782,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z938,(R Z5128 u84 84),Z938,Z938⟩,⟨Z1827,Z6018,Z1827,Z1827⟩,⟨Z2686,(R Z7595 u28 28),Z2686,Z2686⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4119 u63 63) u127 127),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R Z1126 u118 118),(R Z5277 u107 107),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R Z2024 u104 104),(R Z6411 u28 28),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u121 Z2953 121)⟩,⟨⟨(R Z462 u12 12),(R Z4614 u107 107),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1376,(R Z5608 u107 107),Z1376,Z1376⟩,⟨(R Z2264 u12 12),(R Z6796 u28 28),(R Z2264 u12 12),(R Z2264 u12 12)⟩,Z3380⟩,⟨⟨(R u7 Z719 7),Z4986,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1663 1),(R (R Z5778 u63 63) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2542 121),Z7062,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3825,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z977,(R (R Z5160 u84 84) u107 107),Z977,Z977⟩,⟨Z1852,Z6090,Z1852,Z1852⟩,⟨Z2735,(R Z7734 u28 28),Z2735,Z2735⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4188 u63 63) u84 84) u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u71 Z1163 71),Z5298,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2100 57),Z6522,(R u57 Z2100 57),(R u57 Z2100 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z520 76),(R (R Z4691 u63 63) u127 127),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5637 u63 63) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2316,(R Z6842 u28 28),Z2316,Z2316⟩,Z3428⟩,⟨⟨(R u80 Z788 80),(R Z5021 u107 107),(R u80 Z788 80),(R u80 Z788 80)⟩,⟨Z1720,(R Z5803 u107 107),Z1720,Z1720⟩,⟨(R Z2586 u58 58),Z7224,(R Z2586 u58 58),(R Z2586 u58 58)⟩,Z3641⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3873,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1053,(R (R (R Z5189 u63 63) u84 84) u127 127),Z1053,Z1053⟩,⟨Z1897,Z6178,Z1897,Z1897⟩,⟨(R Z2848 u56 56),Z7827,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4366 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1207 u56 56),(R (R Z5453 u63 63) u127 127),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z2154,Z6602,Z2154,Z2154⟩,Z3121⟩,⟨⟨(R u80 (R u76 Z589 76) 80),(R Z4916 u84 84),(R u80 (R u76 Z589 76) 80),(R u80 (R u76 Z589 76) 80)⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5678 u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u62 Z2367 62),Z6879,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3498⟩,⟨⟨(R u1 Z817 1),(R (R Z5041 u63 63) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1752,(R (R Z5831 u63 63) u127 127),Z1752,Z1752⟩,⟨Z2640,Z7501,Z2640,Z2640⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3750,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u26 Z884 26),(R Z5090 u84 84),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1814,Z5962,Z1814,Z1814⟩,⟨Z2664,Z7562,Z2664,Z2664⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4064,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1101 u30 30),Z5251,(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u7 Z1990 7),(R Z6362 u28 28),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2940 57)⟩,⟨⟨(R u65 Z422 65),Z4559,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z5495,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2213,Z6727,Z2213,Z2213⟩,Z3333⟩,⟨⟨(R Z677 u30 30),Z4959,(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R (R (R Z1631 u16 16) u28 28) u64 64),(R Z5759 u107 107),(R (R (R Z1631 u16 16) u28 28) u64 64),(R (R (R Z1631 u16 16) u28 28) u64 64)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6922 u28 28),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3789,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z943,(R Z5136 u84 84),Z943,Z943⟩,⟨(R u40 Z1831 40),Z6034,(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨Z2694,Z7616,Z2694,Z2694⟩⟩,⟨⟨(R u7 Z302 7),(R Z4150 u84 84),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u7 Z1132 7),(R Z5281 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u40 (R Z2052 u38 38) 40),Z6434,(R u40 (R Z2052 u38 38) 40),(R u40 (R Z2052 u38 38) 40)⟩,(R u121 Z2961 121)⟩,⟨⟨(R u76 Z477 76),Z4623,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨Z1385,Z5613,Z1385,Z1385⟩,⟨(R u76 Z2281 76),(R Z6808 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3386⟩,⟨⟨(R u7 Z725 7),(R Z4993 u107 107),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1680,(R (R Z5785 u63 63) u127 127),Z1680,Z1680⟩,⟨(R u121 Z2551 121),(R Z7097 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3840,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z986,(R (R (R Z5171 u63 63) u84 84) u127 127),Z986,Z986⟩,⟨Z1859,Z6106,Z1859,Z1859⟩,⟨Z2745,(R Z7748 u28 28),Z2745,Z2745⟩⟩,⟨⟨(R u71 Z322 71),(R Z4219 u107 107),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u71 Z1171 71),(R (R Z5306 u63 63) u127 127),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2117 121),(R Z6542 u28 28),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u80 (R u76 Z573 76) 80),(R (R Z4719 u63 63) u127 127),(R u80 (R u76 Z573 76) 80),(R u80 (R u76 Z573 76) 80)⟩,⟨(R u93 Z1479 93),Z5648,(R u93 Z1479 93),(R u93 Z1479 93)⟩,⟨Z2332,(R Z6847 u28 28),Z2332,Z2332⟩,Z3445⟩,⟨⟨(R u80 (R u76 Z795 76) 80),(R Z5025 u107 107),(R u80 (R u76 Z795 76) 80),(R u80 (R u76 Z795 76) 80)⟩,⟨(R Z1735 u38 38),(R Z5809 u107 107),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2608 u118 118),Z7274,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3877,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u93 Z1060 93),Z5212,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u102 Z1902 102),Z6206,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u120 Z2852 120)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),(R (R Z4466 u63 63) u127 127),(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,⟨Z1222,Z5468,Z1222,Z1222⟩,⟨(R Z2162 u58 58),Z6626,(R Z2162 u58 58),(R Z2162 u58 58)⟩,(R u62 Z3181 62)⟩,⟨⟨(R u76 Z596 76),Z4922,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u126 Z1546 126),Z5687,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2408,Z6885,Z2408,Z2408⟩,Z3506⟩,⟨⟨(R u65 Z840 65),(R (R Z5046 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1756 102),Z5839,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨Z2645,Z7506,Z2645,Z2645⟩,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3759,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z5097 u84 84),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1818,Z5982,Z1818,Z1818⟩,⟨Z2669,Z7581,Z2669,Z2669⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4088 u107 107),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1105,(R (R Z5257 u63 63) u127 127),Z1105,Z1105⟩,⟨(R u7 Z1996 7),Z6374,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2944 57)⟩,⟨⟨(R u65 Z431 65),Z4574,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1355,(R (R Z5505 u63 63) u127 127),Z1355,Z1355⟩,⟨Z2245,Z6750,Z2245,Z2245⟩,Z3353⟩,⟨⟨Z683,Z4964,Z683,Z683⟩,⟨(R u80 Z1638 80),Z5768,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u57 Z2515 57),Z6953,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3563⟩⟩,⟨⟨⟨Z35,Z3803,Z35,Z35⟩,⟨(R Z966 u84 84),(R Z5150 u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1835 40),Z6054,(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨Z2700,(R Z7648 u28 28),Z2700,Z2700⟩⟩,⟨⟨(R u7 Z308 7),(R Z4159 u84 84),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u7 Z1141 7),Z5286,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z6454 u28 28),Z2083,Z2083⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z491 u90 90),(R (R Z4647 u63 63) u127 127),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1390,(R Z5621 u107 107),Z1390,Z1390⟩,⟨Z2285,(R Z6819 u28 28),Z2285,Z2285⟩,Z3413⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z4998,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u65 Z1695 65),(R Z5792 u107 107),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2572,Z7167,Z2572,Z2572⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3859,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z996 u28 28),(R (R (R Z5177 u63 63) u84 84) u127 127),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R Z1866 u104 104),Z6122,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7753 u28 28),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),Z4231,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1182,Z5431,Z1182,Z1182⟩,⟨(R Z2131 u107 107),(R Z6566 u28 28),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u80 (R u76 Z579 76) 80),(R Z4906 u84 84),(R u80 (R u76 Z579 76) 80),(R u80 (R u76 Z579 76) 80)⟩,⟨(R u93 Z1487 93),Z5665,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6859,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3451⟩,⟨⟨(R u80 Z800 80),Z5030,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1740,(R (R (R Z5816 u63 63) u107 107) u127 127),Z1740,Z1740⟩,⟨Z2613,Z7314,Z2613,Z2613⟩,Z3661⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3899,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1072,Z5217,Z1072,Z1072⟩,⟨Z1923,Z6226,Z1923,Z1923⟩,(R u120 Z2858 120)⟩,⟨⟨(R u71 Z363 71),(R Z4478 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1229 u84 84),(R Z5474 u107 107),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2185 u110 110),Z6646,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u126 Z3206 126)⟩,⟨⟨(R Z625 u29 29),Z4929,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R Z1574 u29 29),(R (R Z5692 u63 63) u127 127),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2431,Z6890,Z2431,Z2431⟩,Z3517⟩,⟨⟨(R u65 Z849 65),(R (R Z5053 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1765,(R (R Z5849 u63 63) u127 127),Z1765,Z1765⟩,⟨Z2649,Z7518,Z2649,Z2649⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3775,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z915 u90 90),(R Z5117 u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨(R u40 Z1823 40),Z5998,(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨Z2676,(R Z7590 u28 28),Z2676,Z2676⟩⟩,⟨⟨(R Z270 u38 38),Z4106,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1114,Z5271,Z1114,Z1114⟩,⟨(R u71 Z2019 71),Z6394,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R (R u57 Z2948 57) u58 58)⟩,⟨⟨(R u26 Z450 26),(R Z4596 u107 107),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R Z1365 u28 28),Z5590,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2253,Z6757,Z2253,Z2253⟩,Z3372⟩,⟨⟨Z695,(R Z4982 u107 107),Z695,Z695⟩,⟨(R u80 Z1646 80),(R (R Z5773 u63 63) u127 127),(R u80 Z1646 80),(R u80 Z1646 80)⟩,⟨(R u57 Z2525 57),(R Z6994 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3569⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3818,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z971,(R Z5155 u84 84),Z971,Z971⟩,⟨Z1842,Z6070,Z1842,Z1842⟩,⟨(R u120 Z2709 120),(R Z7693 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u7 Z314 7),(R Z4176 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R u7 Z1148 7),Z5293,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z6494 u28 28),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u57 Z3020 57)⟩,⟨⟨(R Z515 u12 12),Z4666,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R u76 Z1426 76),(R (R Z5631 u63 63) u127 127),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2289 u107 107),Z6835,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3422⟩,⟨⟨(R u71 Z748 71),Z5014,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1703 65),(R Z5798 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2581 u58 58),Z7208,(R Z2581 u58 58),(R Z2581 u58 58)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3863,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1047 u29 29),(R (R (R Z5182 u63 63) u84 84) u127 127),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1871,Z6142,Z1871,Z1871⟩,⟨(R u62 Z2781 62),(R Z7768 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u71 Z331 71),Z4322,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1194,(R Z5445 u107 107),Z1194,Z1194⟩,⟨Z2145,Z6586,Z2145,Z2145⟩,Z3117⟩,⟨⟨(R u80 (R u76 Z584 76) 80),(R (R Z4912 u84 84) u107 107),(R u80 (R u76 Z584 76) 80),(R u80 (R u76 Z584 76) 80)⟩,⟨(R (R u93 Z1497 93) u125 125),(R (R Z5671 u63 63) u127 127),(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u62 Z2354 62),Z6866,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3458⟩,⟨⟨(R u80 Z804 80),Z5036,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1746,(R (R Z5822 u63 63) u127 127),Z1746,Z1746⟩,⟨Z2632,(R Z7356 u28 28),Z2632,Z2632⟩,Z3689⟩⟩,⟨⟨⟨(R Z166 u12 12),Z3951,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1082,Z5235,Z1082,Z1082⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),Z6250,(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R u120 Z2911 120)⟩,⟨⟨Z387,Z4498,Z387,Z387⟩,⟨(R u57 (R u26 Z1245 26) 57),Z5481,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨Z2191,Z6670,Z2191,Z2191⟩,Z3319⟩,⟨⟨(R u93 Z641 93),Z4933,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1582 93),Z5700,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R Z2451 u127 127),Z6894,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3524⟩,⟨⟨(R u65 Z856 65),(R Z5061 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1787,Z5858,Z1787,Z1787⟩,⟨Z2656,(R Z7527 u28 28),Z2656,Z2656⟩,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3737,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z877,(R Z5069 u84 84),Z877,Z877⟩,⟨Z1794,(R (R Z5871 u63 63) u127 127),Z1794,Z1794⟩,⟨Z2661,Z7549,Z2661,Z2661⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4055,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1097 u30 30),(R (R Z5246 u63 63) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u40 (R u7 Z1984 7) 40),Z6350,(R u40 (R u7 Z1984 7) 40),(R u40 (R u7 Z1984 7) 40)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u65 Z415 65),(R (R Z4512 u63 63) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5492,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨Z2204,Z6713,Z2204,Z2204⟩,Z3326⟩,⟨⟨(R (R Z673 u16 16) u30 30),Z4956,(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5754 u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u40 Z2465 40),Z6900,(R u40 Z2465 40),(R u40 Z2465 40)⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3783,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z940,(R Z5131 u84 84),Z940,Z940⟩,⟨Z1828,Z6022,Z1828,Z1828⟩,⟨(R Z2689 u56 56),(R Z7596 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u102 Z292 102),(R Z4123 u84 84),(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R Z1127 u118 118),(R Z5278 u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u40 Z2035 40),Z6418,(R u40 Z2035 40),(R u40 Z2035 40)⟩,(R u121 Z2955 121)⟩,⟨⟨(R u76 Z467 76),(R (R (R Z4618 u63 63) u107 107) u127 127),(R u76 Z467 76),(R u76 Z467 76)⟩,⟨Z1377,Z5610,Z1377,Z1377⟩,⟨(R Z2268 u12 12),Z6799,(R Z2268 u12 12),(R Z2268 u12 12)⟩,Z3382⟩,⟨⟨(R u7 Z720 7),Z4987,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1666 1),Z5781,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2544 121),(R Z7085 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3830,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z980,(R (R Z5163 u84 84) u107 107),Z980,Z980⟩,⟨Z1853,Z6094,Z1853,Z1853⟩,⟨Z2740,(R Z7738 u28 28),Z2740,Z2740⟩⟩,⟨⟨(R u71 Z319 71),Z4195,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u71 Z1165 71),Z5299,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2102 57),Z6526,(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z522 76),(R (R Z4706 u63 63) u127 127),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u93 Z1475 93),Z5639,(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨Z2318,(R Z6844 u28 28),Z2318,Z2318⟩,Z3430⟩,⟨⟨(R u80 (R u76 Z790 76) 80),(R Z5022 u107 107),(R u80 (R u76 Z790 76) 80),(R u80 (R u76 Z790 76) 80)⟩,⟨Z1726,(R Z5805 u107 107),Z1726,Z1726⟩,⟨Z2589,(R Z7250 u28 28),Z2589,Z2589⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3874,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u93 Z1054 93),(R (R (R Z5192 u63 63) u84 84) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u102 Z1898 102),Z6182,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7828,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4367 u63 63) u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1210,(R Z5464 u107 107),Z1210,Z1210⟩,⟨(R Z2157 u58 58),Z6606,(R Z2157 u58 58),(R Z2157 u58 58)⟩,(R Z3123 u128 128)⟩,⟨⟨(R u80 (R u76 Z590 76) 80),(R Z4917 u84 84),(R u80 (R u76 Z590 76) 80),(R u80 (R u76 Z590 76) 80)⟩,⟨(R u126 (R u93 Z1536 93) 126),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨Z2401,Z6880,Z2401,Z2401⟩,Z3501⟩,⟨⟨(R u1 Z823 1),Z5042,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1753,(R (R Z5834 u63 63) u127 127),Z1753,Z1753⟩,⟨Z2642,(R Z7502 u28 28),Z2642,Z2642⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3753,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z887,(R Z5092 u84 84),Z887,Z887⟩,⟨(R Z1815 u107 107),Z5966,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨Z2665,Z7564,Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4074,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1102 u30 30),Z5253,(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u7 Z1992 7),(R Z6363 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2941 57)⟩,⟨⟨(R u65 Z424 65),Z4562,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R Z5498 u63 63) u127 127),(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2242,(R Z6738 u28 28),Z2242,Z2242⟩,Z3337⟩,⟨⟨(R (R Z678 u16 16) u30 30),Z4960,(R (R Z678 u16 16) u30 30),(R (R Z678 u16 16) u30 30)⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R Z5760 u63 63) u107 107) u127 127),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2507,Z6947,Z2507,Z2507⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3795,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z958,(R (R (R Z5137 u63 63) u84 84) u127 127),Z958,Z958⟩,⟨Z1832,Z6038,Z1832,Z1832⟩,⟨Z2695,Z7627,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z303 7),(R Z4151 u84 84),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨(R u7 Z1135 7),(R Z5283 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R u40 (R Z2053 u38 38) 40) u56 56),Z6438,(R (R u40 (R Z2053 u38 38) 40) u56 56),(R (R u40 (R Z2053 u38 38) 40) u56 56)⟩,(R u121 Z2962 121)⟩,⟨⟨(R u76 Z479 76),Z4627,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1387,(R (R Z5616 u63 63) u127 127),Z1387,Z1387⟩,⟨Z2282,Z6811,Z2282,Z2282⟩,Z3388⟩,⟨⟨(R u80 (R u71 Z733 71) 80),Z4995,(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u65 Z1689 65),(R (R Z5788 u63 63) u127 127),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2556,Z7112,Z2556,Z2556⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3841,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z989,(R Z5172 u84 84),Z989,Z989⟩,⟨Z1860,Z6114,Z1860,Z1860⟩,⟨Z2761,(R Z7750 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u71 Z324 71),Z4223,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u71 Z1172 71),Z5308,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2119 121),(R Z6554 u28 28),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3071⟩,⟨⟨(R u76 Z574 76),(R (R Z4730 u63 63) u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u93 Z1481 93),(R (R Z5649 u63 63) u127 127),(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨Z2334,Z6849,Z2334,Z2334⟩,Z3446⟩,⟨⟨(R u80 (R u76 Z796 76) 80),(R Z5027 u107 107),(R u80 (R u76 Z796 76) 80),(R u80 (R u76 Z796 76) 80)⟩,⟨(R Z1737 u38 38),(R (R (R Z5810 u63 63) u107 107) u127 127),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2610,Z7288,Z2610,Z2610⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3878,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1062,(R Z5213 u107 107),Z1062,Z1062⟩,⟨(R u102 Z1903 102),Z6210,(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R u120 Z2854 120)⟩,⟨⟨(R u40 (R u7 Z344 7) 40),(R (R Z4467 u63 63) u127 127),(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,⟨(R u120 Z1223 120),Z5469,(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2164,Z6630,Z2164,Z2164⟩,(R u62 Z3182 62)⟩,⟨⟨Z599,Z4924,Z599,Z599⟩,⟨Z1553,Z5688,Z1553,Z1553⟩,⟨Z2412,Z6887,Z2412,Z2412⟩,Z3509⟩,⟨⟨(R u65 Z843 65),Z5047,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1757 102),Z5841,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨Z2646,(R Z7512 u28 28),Z2646,Z2646⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3760,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5098 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u40 Z1819 40),Z5986,(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨Z2670,Z7584,Z2670,Z2670⟩⟩,⟨⟨Z247,Z4091,Z247,Z247⟩,⟨Z1108,(R Z5268 u107 107),Z1108,Z1108⟩,⟨(R u7 Z1997 7),Z6378,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57)⟩,⟨⟨Z436,(R (R Z4586 u63 63) u127 127),Z436,Z436⟩,⟨Z1358,(R (R Z5508 u63 63) u127 127),Z1358,Z1358⟩,⟨Z2247,Z6751,Z2247,Z2247⟩,Z3355⟩,⟨⟨(R u80 Z689 80),(R (R Z4965 u63 63) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u80 Z1640 80),Z5769,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u57 Z2518 57),Z6958,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3805,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z967 u84 84),(R Z5151 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u40 Z1836 40),Z6058,(R u40 Z1836 40),(R u40 Z1836 40)⟩,⟨(R u120 Z2703 120),Z7676,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4162 u84 84),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u7 Z1143 7),Z5288,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2086 57),Z6466,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z493,(R (R Z4648 u63 63) u127 127),Z493,Z493⟩,⟨Z1391,(R Z5623 u107 107),Z1391,Z1391⟩,⟨(R u76 Z2286 76),Z6822,(R u76 Z2286 76),(R u76 Z2286 76)⟩,Z3415⟩,⟨⟨(R u71 Z742 71),Z5000,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1698 65),(R (R (R Z5795 u63 63) u107 107) u127 127),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2573,Z7202,Z2573,Z2573⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3860,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1023,(R Z5178 u84 84),Z1023,Z1023⟩,⟨(R Z1867 u104 104),Z6126,(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z7758 u28 28),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z328 71),Z4239,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1183,Z5436,Z1183,Z1183⟩,⟨Z2136,Z6570,Z2136,Z2136⟩,(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,⟨⟨(R u76 Z581 76),(R Z4908 u84 84),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R u93 Z1490 93),Z5666,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6861,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3452⟩,⟨⟨(R u80 (R u76 Z801 76) 80),Z5032,(R u80 (R u76 Z801 76) 80),(R u80 (R u76 Z801 76) 80)⟩,⟨Z1741,Z5817,Z1741,Z1741⟩,⟨Z2619,(R Z7322 u28 28),Z2619,Z2619⟩,Z3663⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z3903 u84 84),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1076,Z5218,Z1076,Z1076⟩,⟨(R u102 Z1957 102),Z6230,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2863⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4486,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1235,(R Z5475 u107 107),Z1235,Z1235⟩,⟨Z2186,Z6650,Z2186,Z2186⟩,(R (R u126 (R (R (R Z3210 u110 110) u118 118) u125 125) 126) u128 128)⟩,⟨⟨Z629,Z4930,Z629,Z629⟩,⟨(R (R Z1579 u29 29) u63 63),Z5693,(R (R Z1579 u29 29) u63 63),(R (R Z1579 u29 29) u63 63)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6891 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3519⟩,⟨⟨(R u65 Z851 65),(R (R Z5056 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1767,(R (R Z5852 u63 63) u127 127),Z1767,Z1767⟩,⟨Z2651,(R Z7522 u28 28),Z2651,Z2651⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3776,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5121 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u40 Z1824 40),Z6002,(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨Z2680,(R Z7591 u28 28),Z2680,Z2680⟩⟩,⟨⟨(R u102 Z286 102),Z4107,(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1116,Z5273,Z1116,Z1116⟩,⟨(R u71 Z2021 71),Z6398,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u26 Z457 26),(R Z4598 u107 107),(R u26 Z457 26),(R u26 Z457 26)⟩,⟨Z1369,Z5591,Z1369,Z1369⟩,⟨Z2254,Z6760,Z2254,Z2254⟩,Z3373⟩,⟨⟨(R Z703 u110 110),Z4983,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u80 Z1649 80),Z5774,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2535 121),(R Z6997 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3570⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3821,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z973,(R (R (R Z5156 u63 63) u84 84) u127 127),Z973,Z973⟩,⟨Z1846,Z6074,Z1846,Z1846⟩,⟨(R Z2716 u84 84),(R Z7695 u28 28),(R Z2716 u84 84),(R Z2716 u84 84)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4184 u84 84),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u7 Z1149 7),Z5294,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z6506,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z3021 57)⟩,⟨⟨(R Z517 u12 12),(R (R Z4670 u63 63) u127 127),(R Z517 u12 12),(R Z517 u12 12)⟩,⟨Z1427,Z5632,Z1427,Z1427⟩,⟨Z2295,(R Z6839 u28 28),Z2295,Z2295⟩,Z3424⟩,⟨⟨(R u71 Z749 71),Z5015,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1704 65),(R Z5800 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2582 u58 58),Z7216,(R Z2582 u58 58),(R Z2582 u58 58)⟩,Z3633⟩⟩,⟨⟨⟨Z88,Z3864,Z88,Z88⟩,⟨(R Z1049 u29 29),(R Z5185 u84 84),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1893 u38 38),Z6154,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u62 Z2790 62),Z7778,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4334 u107 107),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1199,Z5447,Z1199,Z1199⟩,⟨Z2147,Z6590,Z2147,Z2147⟩,(R Z3118 u128 128)⟩,⟨⟨(R u80 (R u76 Z585 76) 80),(R Z4913 u84 84),(R u80 (R u76 Z585 76) 80),(R u80 (R u76 Z585 76) 80)⟩,⟨(R (R u93 Z1498 93) u125 125),(R Z5673 u107 107),(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u62 Z2358 62),Z6867,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3477⟩,⟨⟨(R u80 Z808 80),Z5037,(R u80 Z808 80),(R u80 Z808 80)⟩,⟨(R u102 Z1749 102),Z5824,(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2634,(R Z7491 u28 28),Z2634,Z2634⟩,Z3690⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3959,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1088,Z5237,Z1088,Z1088⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),(R Z6254 u28 28),(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128)⟩,⟨⟨(R u1 Z389 1),Z4506,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5482,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2194,Z6690,Z2194,Z2194⟩,Z3321⟩,⟨⟨(R u93 Z644 93),Z4935,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1590 93),(R (R Z5701 u63 63) u127 127),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R (R Z2452 u107 107) u127 127),Z6895,(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3525⟩,⟨⟨Z859,(R Z5063 u84 84),Z859,Z859⟩,⟨Z1788,(R (R Z5859 u63 63) u127 127),Z1788,Z1788⟩,⟨Z2657,(R Z7529 u28 28),Z2657,Z2657⟩,Z3729⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32394 ok32394)
