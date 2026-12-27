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
private def s28760 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 94568469331996) (lf 155653) (lf 155653)) (node (lf 103915728511147) (lf 936836688792256520) (lf 103915728511147) (lf 103915728511147)) (lf 14027399313) (lf 2007253)) (node (node (lf 5436219409) (lf 128655075131446) (lf 5436219409) (lf 5436219409)) (node (lf 34638307680295) (lf 6125057699778824273932) (lf 34638307680295) (lf 34638307680295)) (lf 51133398212635) (lf 3383707)) (node (node (lf 10478164982626875817996) (lf 136355146301546) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 17114325175) (lf 8191093047033168429088) (lf 17114325175) (lf 17114325175)) (lf 53332287299617) (lf 3326271)) (node (node (lf 2885984291) (lf 1103500666968145956) (lf 2885984291) (lf 2885984291)) (node (lf 48933166948361) (lf 7969930279830390702118) (lf 48933166948361) (lf 48933166948361)) (lf 1071986469458690218) (lf 3473785))) (node (node (node (lf 2483101701) (lf 8634031075386093895708) (lf 2483101701) (lf 2483101701)) (node (lf 8707709976289488437388) (lf 972874282441244680) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 51133264076821) (lf 17114783927)) (node (node (lf 12013707411) (lf 126456722931776) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 6051252713483388846100) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 999920078253867210) (lf 3326223)) (node (node (lf 8117288054694580748428) (lf 134703328296968) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 106115691323553) (lf 7969741127546529169444) (lf 106115691323553) (lf 106115691323553)) (lf 1013431976446263456) (lf 3342667)) (node (node (lf 94569074278532) (lf 1103500667370799146) (lf 94569074278532) (lf 94569074278532)) (node (lf 7181295691) (lf 891820490707484740) (lf 7181295691) (lf 7181295691)) (lf 13503584176538181550126) (lf 3506559))) (node (node (node (lf 86321394720901) (lf 100067101294636) (lf 86321394720901) (lf 86321394720901)) (node (lf 11745452199) (lf 999913472794427400) (lf 11745452199) (lf 11745452199)) (lf 9002984002601856041108) (lf 893021)) (node (node (lf 954848892909928580) (lf 8265123246295321624660) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12819259547) (lf 882806691967041556) (lf 12819259547) (lf 12819259547)) (lf 15101305051) (lf 3490077)) (node (node (lf 10805829787) (lf 738671711003901972) (lf 10805829787) (lf 10805829787)) (node (lf 15235326147) (lf 7969849213937586257956) (lf 15235326147) (lf 15235326147)) (lf 15504007367) (lf 3359067)) (node (node (lf 1035927981531652258) (lf 1103500668712976446) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7315529741) (lf 7674737355146901635140) (lf 7315529741) (lf 7315529741)) (lf 1958125) (lf 126456051843126))) (node (node (node (lf 1433745) (lf 139649520484396) (lf 1433745) (lf 1433745)) (node (lf 12953460909) (lf 8191020978444014092300) (lf 12953460909) (lf 12953460909)) (lf 53332287332425) (lf 140204310388927)) (node (node (lf 1270064574955216914) (lf 126458467762266) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 35738356211743) (lf 6051252716781923729434) (lf 35738356211743) (lf 35738356211743)) (lf 140202833862875) (lf 3391789)) (node (node (lf 10625756967207516225552) (lf 1103496267982045206) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 6912811079) (lf 7305703377987562766374) (lf 6912811079) (lf 6912811079)) (lf 16711999689) (lf 3244399)) (node (node (lf 15772000427) (lf 720657306387382280) (lf 15772000427) (lf 15772000427)) (lf 14027448519) (lf 811091) (lf 136353669906516)))) (node (node (node (node (lf 548899) (lf 8633895967397272535068) (lf 548899) (lf 548899)) (node (lf 103915460059277) (lf 891802890870751240) (lf 103915460059277) (lf 103915460059277)) (lf 696403) (lf 991351)) (node (node (lf 11879587985) (lf 9150639002936354357302) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 882806691430170636) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 104576584825608357357961242) (lf 3260681)) (node (node (lf 88521223397517) (lf 134704670924888) (lf 88521223397517) (lf 88521223397517)) (node (lf 140200551833759) (lf 7674593220167616217120) (lf 140200551833759) (lf 140200551833759)) (lf 123710025212121) (lf 3473729)) (node (node (lf 12013838499) (lf 101166210834470) (lf 12013838499) (lf 12013838499)) (node (lf 119310502125765) (lf 891813893100847152) (lf 119310502125765) (lf 119310502125765)) (lf 1941613) (lf 3219847))) (node (node (node (lf 4630683653) (lf 8634058096983858167836) (lf 4630683653) (lf 4630683653)) (node (lf 4228259887) (lf 111063023042568) (lf 4228259887) (lf 4228259887)) (lf 12544200348022960848916) (lf 25233924214)) (node (node (lf 14161207443) (lf 9150639008433912496192) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 7305631310497920057364) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 999919527894007962) (lf 3162391)) (node (node (lf 8117414157133615890572) (lf 134704670638088) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 106115288670369) (lf 7305703376888051138596) (lf 106115288670369) (lf 106115288670369)) (lf 7181459523) (lf 3244369)) (node (node (lf 94569074278532) (lf 1103496269726875696) (lf 94569074278532) (lf 94569074278532)) (node (lf 129207314768067) (lf 999906881764573252) (lf 129207314768067) (lf 129207314768067)) (lf 16040943823) (lf 123155772080156))) (node (node (node (lf 774704907479523460) (lf 105564659515436) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 16040452263) (lf 5903624713299868942348) (lf 16040452263) (lf 16040452263)) (lf 6376071191) (lf 2007229)) (node (node (lf 116558702747780) (lf 123159530176596) (lf 116558702747780) (lf 116558702747780)) (node (lf 104466222563482) (lf 999900282278887444) (lf 104466222563482) (lf 104466222563482)) (lf 15101304989) (lf 3244321)) (node (node (lf 10671579287) (lf 1103489670777962516) (lf 10671579287) (lf 10671579287)) (node (lf 14161633475) (lf 7674737337554715590692) (lf 14161633475) (lf 14161633475)) (lf 16040911015) (lf 3244383)) (node (node (lf 3288637449) (lf 1103512763743715396) (lf 3288637449) (lf 3288637449)) (node (lf 1695823) (lf 8781587035567761784900) (lf 1695823) (lf 1695823)) (lf 16040730801) (lf 1572928))) (node (node (node (lf 1695919) (lf 105565330604086) (lf 1695919) (lf 1695919)) (node (lf 1466419) (lf 828747003226963980) (lf 1466419) (lf 1466419)) (lf 123709622493385) (lf 140204243271870)) (node (node (lf 10537361555) (lf 9150639022727563657306) (lf 10537361555) (lf 10537361555)) (node (lf 96114251527134608588390430) (lf 7305631313796454940698) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (lf 140202699612367) (lf 3375413)) (node (node (lf 106113677893777) (lf 134702523695130) (lf 106113677893777) (lf 106113677893777)) (node (lf 126457260597442) (lf 891813892429758502) (lf 126457260597442) (lf 126457260597442)) (lf 61030076801099) (lf 3342703)) (node (node (lf 1417261) (lf 738672804676943880) (lf 1417261) (lf 1417261)) (lf 14966972619) (lf 2023669) (lf 139652607492186)))) (node (node (node (node (lf 1597573) (lf 8486367050803601473564) (lf 1597573) (lf 1597573)) (node (lf 130304007577741) (lf 101166210138120) (lf 130304007577741) (lf 130304007577741)) (lf 14698586323) (lf 8523800631)) (node (node (lf 1204243) (lf 8486457142587358347328) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 828744804740546580) (lf 101717107859607) (lf 101717107859607)) (lf 122610379350219) (lf 3244301)) (node (node (lf 103914386186389) (lf 134700509380616) (lf 103914386186389) (lf 103914386186389)) (node (lf 175926223028272) (lf 7674737335355692335136) (lf 175926223028272) (lf 175926223028272)) (lf 123710025179297) (lf 3211591)) (node (node (lf 15235080355) (lf 1103496269055787046) (lf 15235080355) (lf 15235080355)) (node (lf 14564270279) (lf 1071957878195994672) (lf 14564270279) (lf 14564270279)) (lf 1941739) (lf 3441021))) (node (node (node (lf 11074183301) (lf 9371954881531346681884) (lf 11074183301) (lf 11074183301)) (node (lf 7449468971) (lf 130854232637448) (lf 7449468971) (lf 7449468971)) (lf 121510330785989) (lf 16712130745)) (node (node (lf 1220629) (lf 8634031099575349706824) (lf 1220629) (lf 1220629)) (node (lf 136352328261814) (lf 6493992585651732906004) (lf 136352328261814) (lf 136352328261814)) (lf 761947) (lf 3162395)) (node (node (lf 4228128799) (lf 1103472078054785036) (lf 4228128799) (lf 4228128799)) (node (lf 869298094524989600) (lf 855785095276511268) (lf 869298094524989600) (lf 869298094524989600)) (lf 15504007331) (lf 3375445)) (node (node (lf 10847144912193109418018) (lf 134703329247300) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 128657491845314) (lf 972886383511928902) (lf 128657491845314) (lf 128657491845314)) (lf 17114718383) (lf 136349911810076))) (node (node (node (lf 94568470126724) (lf 116559775957036) (lf 94568470126724) (lf 94568470126724)) (node (lf 3288719405) (lf 6493920523659648335884) (lf 3288719405) (lf 3288719405)) (lf 12618104422856315781142) (lf 134156258083004)) (node (node (lf 10604437650) (lf 126458065109076) (lf 10604437650) (lf 10604437650)) (node (lf 1581245) (lf 6125057705276382412822) (lf 1581245) (lf 1581245)) (lf 6510338139) (lf 3227943)) (node (node (lf 14966579351) (lf 1103512760522489876) (lf 14966579351) (lf 14966579351)) (node (lf 117111478853765) (lf 7969930278730879074340) (lf 117111478853765) (lf 117111478853765)) (lf 131407143526599) (lf 3440993)) (node (node (lf 1342097980676988962) (lf 1103500669920936016) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 7449747535) (lf 8781650087062056714310) (lf 7449747535) (lf 7449747535)) (lf 1712305) (lf 123158724870216))) (node (node (node (lf 2214731789) (lf 116560447045686) (lf 2214731789) (lf 2214731789)) (node (lf 12282388627) (lf 7969687071156861091852) (lf 12282388627) (lf 12282388627)) (lf 1117015867454554312) (lf 3195139)) (node (node (lf 14698111123) (lf 136354475212896) (lf 14698111123) (lf 14698111123)) (node (lf 12953575583) (lf 828753601236353050) (lf 12953575583) (lf 12953575583)) (lf 1144037465621479582) (lf 3506485)) (node (node (lf 864779649745649808) (lf 1103473179177041956) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 44535120453701) (lf 999900283486847014) (lf 44535120453701) (lf 44535120453701)) (lf 109412288176133265261412394) (lf 3424627)) (node (node (lf 26941055082509) (lf 972859988789870600) (lf 26941055082509) (lf 26941055082509)) (lf 16040845519) (lf 2023651) (lf 136354475212896)))) (node (node (node (node (lf 106663500726404) (lf 109961632350236) (lf 106663500726404) (lf 106663500726404)) (node (lf 8707709976289488486564) (lf 972868784883023880) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14698569875) (lf 17114800375)) (node (node (lf 5570207763) (lf 119859653066816) (lf 5570207763) (lf 5570207763)) (node (lf 105015642742935) (lf 7231817312605183361044) (lf 105015642742935) (lf 105015642742935)) (lf 122610245066955) (lf 3211535)) (node (node (lf 121506840682637) (lf 134701583253512) (lf 121506840682637) (lf 121506840682637)) (node (lf 106115691421881) (lf 7969930276531855818784) (lf 106115691421881) (lf 106115691421881)) (lf 123709622460577) (lf 3408201)) (node (node (lf 1351717) (lf 1103478677137915946) (lf 1351717) (lf 1351717)) (node (lf 14564335817) (lf 7969930285327948841008) (lf 14564335817) (lf 14564335817)) (lf 69826438324327) (lf 3359103))) (node (node (node (lf 1188989885118226436) (lf 139648446742556) (lf 1188989885118226436) (lf 1188989885118226436)) (node (lf 11879702699) (lf 936857579513495560) (lf 11879702699) (lf 11879702699)) (lf 119311307415701) (lf 1007723)) (node (node (lf 10182981046450943836164) (lf 126457259802696) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12819341483) (lf 8781388850795878055956) (lf 12819341483) (lf 12819341483)) (lf 6510321693) (lf 3293467)) (node (node (lf 6375596059) (lf 1103489670241091596) (lf 6375596059) (lf 6375596059)) (node (lf 5033746499) (lf 972878685588357156) (lf 5033746499) (lf 5033746499)) (lf 1892455) (lf 3490133)) (node (node (lf 100067236438178) (lf 114361558327376) (lf 100067236438178) (lf 100067236438178)) (node (lf 5436432397) (lf 999910180299456586) (lf 5436432397) (lf 5436432397)) (lf 140203773485231) (lf 136350985551916))) (node (node (node (lf 647199) (lf 8634085127377715462188) (lf 647199) (lf 647199)) (node (lf 11215908654132681342992) (lf 7305577262904345001996) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 8120901717) (lf 14093884496544902529086)) (node (node (lf 1269787) (lf 9150639019429028773972) (lf 1269787) (lf 1269787)) (node (lf 12953559197) (lf 828753600967917590) (lf 12953559197) (lf 12953559197)) (lf 6510338079) (lf 3195179)) (node (node (lf 53330676293661) (lf 134702523662358) (lf 53330676293661) (lf 53330676293661)) (node (lf 954873085387358340) (lf 8781623046772594769956) (lf 954873085387358340) (lf 954873085387358340)) (lf 135805189808295) (lf 3391851)) (node (node (lf 11745468587) (lf 693631310173929480) (lf 11745468587) (lf 11745468587)) (lf 6375989319) (lf 974931) (lf 123159530176596))) (node (node (node (lf 3288473609) (lf 8486484158687564480566) (lf 3288473609) (lf 3288473609)) (node (lf 20669939732) (lf 7231844329804901122060) (lf 20669939732) (lf 20669939732)) (lf 136354476007624) (lf 3350935)) (node (node (lf 18143888236557) (lf 9372063005305799114848) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200686117039) (lf 6125057710773940551712) (lf 140200686117039) (lf 140200686117039)) (lf 1843297) (lf 3522871)) (node (node (lf 1008911880453079184) (lf 1103486373316771876) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 44535120453641) (lf 7969876236634862157862) (lf 44535120453641) (lf 44535120453641)) (lf 131407411962027) (lf 3375481)) (node (node (lf 11068532859376786292748) (lf 747685501624123400) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 12396644407632502259728) (lf 1859763) (lf 2031736))))) (node (node (node (node (node (lf 548869) (lf 7084369465202851627036) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 972865486348091400) (lf 97318390292621) (lf 97318390292621)) (lf 15101206673) (lf 2023543)) (node (node (lf 10805715085) (lf 136351656640566) (lf 10805715085) (lf 10805715085)) (node (lf 34638307581975) (lf 7010501415318493364236) (lf 34638307581975) (lf 34638307581975)) (lf 52232909840411) (lf 3178761)) (node (node (lf 10478164980977407000588) (lf 139653681234026) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 17114325167) (lf 8781388857392947822624) (lf 17114325167) (lf 17114325167)) (lf 12986944728738600517712) (lf 3350935)) (node (node (lf 2886000675) (lf 1103503965503078436) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852041) (lf 8191291208715307974694) (lf 48933703852041) (lf 48933703852041)) (lf 1071986469458493610) (lf 3506553))) (node (node (node (lf 4630585349) (lf 9150539909450900865052) (lf 4630585349) (lf 4630585349)) (node (lf 1433647) (lf 104465953177608) (lf 1433647) (lf 1433647)) (lf 48933972254741) (lf 16577781943)) (node (node (lf 14161191059) (lf 128655746220096) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 6125039689778361270292) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 999920078253867162) (lf 3178773)) (node (node (lf 8117414157133615939732) (lf 134703462531080) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115557171377) (lf 8191102056431446442020) (lf 106115557171377) (lf 106115557171377)) (lf 1013430876934635680) (lf 3457357)) (node (node (lf 11544076450) (lf 134702523875376) (lf 11544076450) (lf 11544076450)) (node (lf 7181393995) (lf 909834889216999492) (lf 7181393995) (lf 7181393995)) (lf 110621361574202983892762670) (lf 3539327))) (node (node (node (lf 95117487743109) (lf 9150404810258172526636) (lf 95117487743109) (lf 95117487743109)) (node (lf 12819226795) (lf 999917870841004040) (lf 12819226795) (lf 12819226795)) (lf 9003002017000365523092) (lf 208915397443676)) (node (node (lf 116558702747794) (lf 119860995244116) (lf 116558702747794) (lf 116558702747794)) (node (lf 12819194011) (lf 891813891221798932) (lf 12819194011) (lf 12819194011)) (lf 14832853205) (lf 3522845)) (node (node (lf 10805829783) (lf 1103478675661520916) (lf 10805829783) (lf 10805829783)) (node (lf 13624729795) (lf 8191210142822503530532) (lf 13624729795) (lf 13624729795)) (lf 15504007335) (lf 3391835)) (node (node (lf 3288653861) (lf 1103490773510832196) (lf 3288653861) (lf 3288653861)) (node (lf 12249124504285802479684) (lf 7969885260326791331908) (lf 12249124504285802479684) (lf 12249124504285802479684)) (lf 16040960177) (lf 139650191573046))) (node (node (node (lf 1695889) (lf 9150638997438796218412) (lf 1695889) (lf 1695889)) (node (lf 11879686289) (lf 8781316788803793485836) (lf 11879686289) (lf 11879686289)) (lf 66526963769429) (lf 140204310257855)) (node (node (lf 87421711769747) (lf 128657491050586) (lf 87421711769747) (lf 87421711769747)) (node (lf 69823350956087) (lf 6125039693076896153626) (lf 69823350956087) (lf 69823350956087)) (lf 123710025195679) (lf 3457325)) (node (node (lf 106113677910173) (lf 1103500666028621846) (lf 106113677910173) (lf 106113677910173)) (node (lf 12027736546106405347394) (lf 7969786164642314584102) (lf 12027736546106405347394) (lf 12027736546106405347394)) (lf 2040009) (lf 3260783)) (node (node (lf 15772016811) (lf 738671705165299720) (lf 15772016811) (lf 15772016811)) (lf 14966989007) (lf 811059) (lf 139652204838996)))) (node (node (node (node (lf 1161964990027153412) (lf 8043645193033766928412) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 103915728511141) (lf 936838887815544840) (lf 103915728511141) (lf 103915728511141)) (lf 6107603027) (lf 8121147447)) (node (node (lf 14027071633) (lf 8043735284817523802176) (lf 14027071633) (lf 14027071633)) (node (lf 101717107957927) (lf 909828289194442764) (lf 101717107957927) (lf 101717107957927)) (lf 104576584825608357357895706) (lf 3326217)) (node (node (lf 103914654638235) (lf 134699569741832) (lf 103914654638235) (lf 103914654638235)) (node (lf 9371810785588483047582) (lf 882806692772347936) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 123710025212113) (lf 3522881)) (node (node (lf 15235063971) (lf 1103489671985922086) (lf 15235063971) (lf 15235063971)) (node (lf 13490512069) (lf 936849889374634032) (lf 13490512069) (lf 13490512069)) (lf 893035) (lf 3375485))) (node (node (node (lf 10000375941) (lf 123155772080156) (lf 10000375941) (lf 10000375941)) (node (lf 7449485359) (lf 114361557975048) (lf 7449485359) (lf 7449485359)) (lf 12544200349672429617172) (lf 206716307161176)) (node (node (lf 12013756563) (lf 8043735289215570313288) (lf 12013756563) (lf 12013756563)) (node (lf 136902151184567) (lf 7674566191972782178324) (lf 136902151184567) (lf 136902151184567)) (lf 1810525) (lf 3227927)) (node (node (lf 1302559) (lf 134705073340424) (lf 1302559) (lf 1302559)) (node (lf 869299194305118384) (lf 7674638258362913259556) (lf 869299194305118384) (lf 869299194305118384)) (lf 7181459491) (lf 3260753)) (node (node (lf 11544076420) (lf 1103500667773452336) (lf 11544076420) (lf 11544076420)) (node (lf 119860593516738) (lf 1071964475802632260) (lf 119860593516738) (lf 119860593516738)) (lf 16040943791) (lf 1277980))) (node (node (node (lf 85771571798148) (lf 8633941012189639344172) (lf 85771571798148) (lf 85771571798148)) (node (lf 16040583343) (lf 6051198665889813790732) (lf 16040583343) (lf 16040583343)) (lf 5973270551) (lf 1941725)) (node (node (lf 2080563219) (lf 8634085149367948017748) (lf 2080563219) (lf 2080563219)) (node (lf 104466222497946) (lf 7453367392674450538516) (lf 104466222497946) (lf 104466222497946)) (lf 14832803997) (lf 3277089)) (node (node (lf 12819095707) (lf 1103490770289606676) (lf 12819095707) (lf 12819095707)) (node (lf 15235375299) (lf 7969885242734605287460) (lf 15235375299) (lf 15235375299)) (lf 16577781959) (lf 3277151)) (node (node (lf 162730942447652) (lf 1103496271203270726) (lf 162730942447652) (lf 162730942447652)) (node (lf 5436465227) (lf 7969930297422576746566) (lf 5436465227) (lf 5436465227)) (lf 1941713) (lf 126456722931776))) (node (node (node (lf 113261375897744) (lf 109963377180726) (lf 113261375897744) (lf 113261375897744)) (node (lf 450611) (lf 7231817308207136849932) (lf 450611) (lf 450611)) (lf 136904298930389) (lf 140204243140798)) (node (node (lf 120407060603027) (lf 9372063002007264231514) (lf 120407060603027) (lf 120407060603027)) (node (lf 11732696719070564040734) (lf 7674566195271317061658) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 140202699612319) (lf 3391797)) (node (node (lf 123705863938193) (lf 1103472079396962336) (lf 123705863938193) (lf 123705863938193)) (node (lf 126457663258823) (lf 909828290939273254) (lf 126457663258823) (lf 126457663258823)) (lf 61030076604459) (lf 3482023)) (node (node (lf 26941055131685) (lf 747680004065902600) (lf 26941055131685) (lf 26941055131685)) (lf 16040714443) (lf 2007267) (lf 1835104)))) (node (node (node (node (lf 1335443) (lf 8633941003393546321948) (lf 1335443) (lf 1335443)) (node (lf 103915460010125) (lf 882796790993436680) (lf 103915460010125) (lf 103915460010125)) (lf 14295916739) (lf 974951)) (node (node (lf 1543675923) (lf 8634031095177303195712) (lf 1543675923) (lf 1543675923)) (node (lf 135802102669479) (lf 6051225691885624573972) (lf 135802102669479) (lf 135802102669479)) (lf 122610379350171) (lf 3260685)) (node (node (lf 103914386186381) (lf 134700912082952) (lf 103914386186381) (lf 103914386186381)) (node (lf 175926223028256) (lf 7969885240535582031904) (lf 175926223028256) (lf 175926223028256)) (lf 123710025113761) (lf 3227975)) (node (node (lf 12013887651) (lf 1103500667102363686) (lf 12013887651) (lf 12013887651)) (node (lf 119311039013061) (lf 7305793455477668479024) (lf 119311039013061) (lf 119311039013061)) (lf 15906726061) (lf 3473789))) (node (node (node (lf 13221666949) (lf 126454307012636) (lf 13221666949) (lf 13221666949)) (node (lf 4228243495) (lf 891820483057057800) (lf 4228243495) (lf 4228243495)) (lf 121510330785941) (lf 16711884985)) (node (node (lf 5704425491) (lf 119860189937736) (lf 5704425491) (lf 5704425491)) (node (lf 16644513974) (lf 7305649324896429572116) (lf 16644513974) (lf 16644513974)) (lf 6241869853) (lf 3195163)) (node (node (lf 6375612447) (lf 1103475376589717516) (lf 6375612447) (lf 6375612447)) (node (lf 1597507) (lf 882806693040783396) (lf 1597507) (lf 1597507)) (lf 15772442819) (lf 3391829)) (node (node (lf 100617059360931) (lf 134703463465030) (lf 100617059360931) (lf 100617059360931)) (node (lf 1053962173398212802) (lf 999907981276201030) (lf 1053962173398212802) (lf 1053962173398212802)) (lf 131407411994831) (lf 139648446742556))) (node (node (node (lf 253969) (lf 119858310889516) (lf 253969) (lf 253969)) (node (lf 4362477615) (lf 828743704692031500) (lf 4362477615) (lf 4362477615)) (lf 1777753) (lf 2089087)) (node (node (lf 12215050386) (lf 128657088397396) (lf 12215050386) (lf 12215050386)) (node (lf 1548461) (lf 6493992586751244533782) (lf 1548461) (lf 1548461)) (lf 69825498701915) (lf 3309863)) (node (node (lf 14966841503) (lf 1103472078725873686) (lf 14966841503) (lf 14966841503)) (node (lf 116561655931074) (lf 8191291207615796346916) (lf 116561655931074) (lf 116561655931074)) (lf 127008828350631) (lf 3490145)) (node (node (lf 10994736874783114616866) (lf 1103503968992739416) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 5302214727) (lf 7969930299621600002122) (lf 5302214727) (lf 5302214727)) (lf 130857723101360) (lf 1638472))) (node (node (node (lf 3288473613) (lf 8486457137089800208438) (lf 3288473613) (lf 3288473613)) (node (lf 1466531) (lf 6051252709085342334988) (lf 1466531) (lf 1466531)) (lf 123159866671304) (lf 3227907)) (node (node (lf 981871590655615122) (lf 139653010145376) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 17114341567) (lf 882806692369694746) (lf 17114341567) (lf 17114341567)) (lf 9371954918371161129118) (lf 3522869)) (node (node (lf 1008894837821505680) (lf 1103475378200330276) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 48933166964805) (lf 1071957877524906022) (lf 48933166964805) (lf 48933166964805)) (lf 109412288167125515646877738) (lf 3506547)) (node (node (lf 59926672416805) (lf 720660604922314760) (lf 59926672416805) (lf 59926672416805)) (lf 8781650092566125297862) (lf 2023635) (lf 139653010145376)))) (node (node (node (node (lf 1089541) (lf 8265096193911231774748) (lf 1089541) (lf 1089541)) (node (lf 8707655931444491223180) (lf 101166881308680) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 981901281160872082) (lf 16712130791)) (node (node (lf 1812127763) (lf 123158187999296) (lf 1812127763) (lf 1812127763)) (node (lf 135802505322647) (lf 7305604288900155785236) (lf 135802505322647) (lf 135802505322647)) (lf 122610245066907) (lf 3244303)) (node (node (lf 103914386137229) (lf 134701985955848) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115691421857) (lf 828753601907441700) (lf 106115691421857) (lf 106115691421857)) (lf 1013431976714764496) (lf 3162443)) (node (node (lf 3020202019) (lf 134702523826218) (lf 3020202019) (lf 3020202019)) (node (lf 972891882211819716) (lf 882809992917844030) (lf 972891882211819716) (lf 972891882211819716)) (lf 61030076833839) (lf 3383707))) (node (node (node (lf 1155085) (lf 9150638988642703196188) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 972886377069330440) (lf 11879702695) (lf 11879702695)) (lf 121510330671253) (lf 1007707)) (node (node (lf 117108525670547) (lf 128656283091016) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819341467) (lf 828753600833699860) (lf 12819341467) (lf 12819341467)) (lf 761941) (lf 3326235)) (node (node (lf 4228112407) (lf 1103496267310956556) (lf 4228112407) (lf 4228112407)) (node (lf 13356277955) (lf 999900283352629284) (lf 13356277955) (lf 13356277955)) (lf 61029808365639) (lf 3539285)) (node (node (lf 126455515504802) (lf 134704671424600) (lf 126455515504802) (lf 126455515504802)) (node (lf 5033730061) (lf 972891881070067792) (lf 5033730061) (lf 5033730061)) (lf 140203773452495) (lf 116560447045686))) (node (node (node (lf 647215) (lf 126455380754476) (lf 647215) (lf 647215)) (node (lf 11879702701) (lf 7453151215494289850380) (lf 11879702701) (lf 11879702701)) (lf 6510288969) (lf 14093884496544902398014)) (node (node (lf 1270031589472165906) (lf 9371999948313946046548) (lf 1270031589472165906) (lf 1270031589472165906)) (node (lf 12684992669) (lf 891813891356016662) (lf 12684992669) (lf 12684992669)) (lf 8523604059) (lf 3244331)) (node (node (lf 10625612834976808796176) (lf 1103486372377247766) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 116561454579844) (lf 8781650068370359042084) (lf 116561454579844) (lf 116561454579844)) (lf 9076870067985174806694) (lf 3441003)) (node (node (lf 129204361732267) (lf 720652908340805640) (lf 129204361732267) (lf 129204361732267)) (lf 7449731143) (lf 974899) (lf 1736788))) (node (node (node (lf 5435957257) (lf 123157516910646) (lf 5435957257) (lf 5435957257)) (node (lf 169328146415636) (lf 7305631306099873546252) (lf 169328146415636) (lf 169328146415636)) (lf 1117015867454554312) (lf 3449251)) (node (node (lf 15944730714125) (lf 128658296356966) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200686117023) (lf 6493992592248802672672) (lf 140200686117023) (lf 140200686117023)) (lf 53332690018385) (lf 3162431)) (node (node (lf 1008911880453062800) (lf 1103489671851704356) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 48933166964745) (lf 7674737338654227218470) (lf 48933166964745) (lf 48933166964745)) (lf 131407411765419) (lf 3408249)) (node (node (lf 11068532857727317475340) (lf 792721498568917000) (lf 11068532857727317475340) (lf 11068532857727317475340)) (lf 14027448521) (lf 1728691) (lf 2080894))))) (node (node (node (node (node (lf 286739) (lf 8264961085922410414108) (lf 286739) (lf 286739)) (node (lf 103915460059301) (lf 101166075904008) (lf 103915460059301) (lf 103915460059301)) (lf 1008921229322158224) (lf 8523817079)) (node (node (lf 11879456909) (lf 139650191573046) (lf 11879456909) (lf 11879456909)) (node (lf 65425170161703) (lf 828753600296828940) (lf 65425170161703) (lf 65425170161703)) (lf 50033349713947) (lf 3211529)) (node (node (lf 10478164982626875768844) (lf 139654620758136) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 17114325151) (lf 6494001599448057430048) (lf 17114325151) (lf 17114325151)) (lf 12986944728738600517664) (lf 3408193)) (node (node (lf 11208532131) (lf 1103478676869480486) (lf 11208532131) (lf 11208532131)) (node (lf 12101460473106039095364) (lf 8191327237512327004198) (lf 12101460473106039095364) (lf 12101460473106039095364)) (lf 1062978719843958954) (lf 3539321))) (node (node (node (lf 1409392645) (lf 9371900838335818137628) (lf 1409392645) (lf 1409392645)) (node (lf 3288719403) (lf 107764488110088) (lf 3288719403) (lf 3288719403)) (lf 12544200349672429731908) (lf 2039929)) (node (node (lf 10403111059) (lf 136352327729216) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 828750302298767380) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 999920078253801626) (lf 3195157)) (node (node (lf 8117414157133615939724) (lf 134703730999304) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 828759099465662500) (lf 106115557171361) (lf 106115557171361)) (lf 1859683) (lf 3490125)) (node (node (lf 94569074278532) (lf 1103489672657010736) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328519692063694914) (lf 936856486981271620) (lf 12175328519692063694914) (lf 12175328519692063694914)) (lf 16040943847) (lf 100066027552796))) (node (node (node (lf 95118293082253) (lf 7379562415175108132908) (lf 95118293082253) (lf 95118293082253)) (node (lf 16040452267) (lf 5534689831825006821388) (lf 16040452267) (lf 16040452267)) (lf 9003002018649834291348) (lf 2007277)) (node (node (lf 116558232961156) (lf 8486484175180238897236) (lf 116558232961156) (lf 116558232961156)) (node (lf 12013887643) (lf 936849887495585812) (lf 12013887643) (lf 12013887643)) (lf 14832853149) (lf 3178785)) (node (node (lf 12819112095) (lf 134702523645972) (lf 12819112095) (lf 12819112095)) (node (lf 14161600707) (lf 7305793448880598712356) (lf 14161600707) (lf 14161600707)) (lf 16577847527) (lf 3440987)) (node (node (lf 2617548809) (lf 1103496271069052996) (lf 2617548809) (lf 2617548809)) (node (lf 12249124504285802479628) (lf 8191246189211708604484) (lf 12249124504285802479628) (lf 12249124504285802479628)) (lf 1958097) (lf 116561118134336))) (node (node (node (lf 1433759) (lf 7822284278442500816950) (lf 1433759) (lf 1433759)) (node (lf 12953460881) (lf 6051225687487578062860) (lf 12953460881) (lf 12953460881)) (lf 66526426865737) (lf 140203773386943)) (node (node (lf 10671595675) (lf 136354072559706) (lf 10671595675) (lf 10671595675)) (node (lf 69823350956079) (lf 828750302701420570) (lf 69823350956079) (lf 69823350956079)) (lf 140202833862863) (lf 3522861)) (node (node (lf 123705863954589) (lf 1103503964563554326) (lf 123705863954589) (lf 123705863954589)) (node (lf 113263121064130) (lf 855785095410728998) (lf 113263121064130) (lf 113263121064130)) (lf 16644882632) (lf 3285391)) (node (node (lf 15771984035) (lf 101165002031112) (lf 15771984035) (lf 15771984035)) (lf 16040730831) (lf 679987) (lf 123159932829786)))) (node (node (node (node (lf 1204357) (lf 8265006121918684200988) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 972867685371379720) (lf 97318390243469) (lf 97318390243469)) (lf 745555) (lf 8523800679)) (node (node (lf 14027202705) (lf 8265096213702441074752) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091751) (lf 936849886958714892) (lf 105015777091751) (lf 105015777091751)) (lf 104576584816600607743361050) (lf 3178765)) (node (node (lf 121506840682651) (lf 134700106678280) (lf 121506840682651) (lf 121506840682651)) (node (lf 1581121) (lf 891813892027105312) (lf 1581121) (lf 1581121)) (lf 123710025212065) (lf 3547567)) (node (node (lf 11476983971) (lf 1103490771497566246) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013063) (lf 972878686393663536) (lf 119311039013063) (lf 119311039013063)) (lf 7315742765) (lf 3391869))) (node (node (node (lf 11074117765) (lf 8634085118581622439964) (lf 11074117765) (lf 11074117765)) (node (lf 3154468903) (lf 118759604551688) (lf 3154468903) (lf 3154468903)) (lf 119311307530437) (lf 25233924184)) (node (node (lf 14161240211) (lf 8265096218100487585864) (lf 14161240211) (lf 14161240211)) (node (lf 12886417590) (lf 7969714097152671875092) (lf 12886417590) (lf 12886417590)) (lf 6510321755) (lf 3277079)) (node (node (lf 2214846491) (lf 1103463281961631756) (lf 2214846491) (lf 2214846491)) (node (lf 869299194305118368) (lf 7969786163542802956324) (lf 869299194305118368) (lf 869299194305118368)) (lf 15772475619) (lf 3293521)) (node (node (lf 1368103) (lf 1103503966308384816) (lf 1368103) (lf 1368103)) (node (lf 128656686538946) (lf 909835988728627270) (lf 128656686538946) (lf 128656686538946)) (lf 17114718439) (lf 126454307012636))) (node (node (node (lf 94567664820356) (lf 7822320301741961707564) (lf 94567664820356) (lf 94567664820356)) (node (lf 8781505959783715651750) (lf 6124985642184786214924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 6375923735) (lf 1941693)) (node (node (lf 1252030385236402194) (lf 9150593983432754987092) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 103366039781530) (lf 7674728321559367811092) (lf 103366039781530) (lf 103366039781530)) (lf 1008927827197329564) (lf 3326241)) (node (node (lf 14966579355) (lf 1103500665894404116) (lf 14966579355) (lf 14966579355)) (node (lf 1613893) (lf 8191246171619522560036) (lf 1613893) (lf 1613893)) (lf 16577781927) (lf 3318163)) (node (node (lf 162730942447624) (lf 1103500669249847366) (lf 162730942447624) (lf 162730942447624)) (node (lf 5436465223) (lf 8191291226307494019142) (lf 5436465223) (lf 5436465223)) (lf 1941681) (lf 128655746220096))) (node (node (node (lf 1187857) (lf 8043735279319965663286) (lf 1187857) (lf 1187857)) (node (lf 1499315) (lf 7305604284502109274124) (lf 1499315) (lf 1499315)) (lf 136903762026697) (lf 140203706269886)) (node (node (lf 14698127515) (lf 126458870415456) (lf 14698127515) (lf 14698127515)) (node (lf 12953575607) (lf 7969714100451206758426) (lf 12953575607) (lf 12953575607)) (lf 1144037465621479630) (lf 3424565)) (node (node (lf 123708011454621) (lf 134702523744288) (lf 123708011454621) (lf 123708011454621)) (node (lf 126457663250626) (lf 936849888703545382) (lf 126457663250626) (lf 126457663250626)) (lf 109412288176133265261609034) (lf 3359091)) (node (node (lf 26941055131661) (lf 792716001010696200) (lf 26941055131661) (lf 26941055131661)) (lf 14966972615) (lf 2007251) (lf 126458870415456)))) (node (node (node (node (lf 1597587) (lf 9150449837458353291292) (lf 1597587) (lf 1597587)) (node (lf 130303739076749) (lf 891803990382395400) (lf 130303739076749) (lf 130303739076749)) (lf 14295916691) (lf 7986798647)) (node (node (lf 1812111379) (lf 9150539929242110165056) (lf 1812111379) (lf 1812111379)) (node (lf 105015642841239) (lf 6125012668180596998164) (lf 105015642841239) (lf 105015642841239)) (lf 121510733439179) (lf 3326221)) (node (node (lf 121506572230797) (lf 134701180551176) (lf 121506572230797) (lf 121506572230797)) (node (lf 1441187619047604256) (lf 7969903254934091546656) (lf 1441187619047604256) (lf 1441187619047604256)) (lf 123709890961617) (lf 3293511)) (node (node (lf 15235113123) (lf 1103503965637296166) (lf 15235113123) (lf 15235113123)) (node (lf 14027399365) (lf 7969876242132420296752) (lf 14027399365) (lf 14027399365)) (lf 1941677) (lf 3506557))) (node (node (node (lf 13221798021) (lf 128653330300956) (lf 13221798021) (lf 13221798021)) (node (lf 7449468967) (lf 936856480001851400) (lf 7449468967) (lf 7449468967)) (lf 117112149942421) (lf 1121531563521802424)) (node (node (lf 5704491029) (lf 123158724870216) (lf 5704491029) (lf 5704491029)) (node (lf 136352328261814) (lf 7969732111551181389844) (lf 136352328261814) (lf 136352328261814)) (lf 6510321749) (lf 3244315)) (node (node (lf 2080595991) (lf 1103478675124649996) (lf 2080595991) (lf 2080595991)) (node (lf 4765294659) (lf 891813892295540772) (lf 4765294659) (lf 4765294659)) (lf 15772442787) (lf 3424597)) (node (node (lf 127005338427555) (lf 134703731900490) (lf 127005338427555) (lf 127005338427555)) (node (lf 5436432453) (lf 1071965575314260038) (lf 5436432453) (lf 5436432453)) (lf 131407411994799) (lf 1409068))) (node (node (node (lf 647185) (lf 8486484153190006341676) (lf 647185) (lf 647185)) (node (lf 4362477613) (lf 7010429357724455305228) (lf 4362477613) (lf 4362477613)) (lf 6510288981) (lf 69826438225983)) (node (node (lf 12215107735) (lf 136353669906516) (lf 12215107735) (lf 12215107735)) (node (lf 1548445) (lf 8191093041535610290198) (lf 1548445) (lf 1548445)) (lf 6510338127) (lf 3457321)) (node (node (lf 1318945) (lf 1103473178237517846) (lf 1318945) (lf 1318945)) (node (lf 954873085387358340) (lf 8781587017975575740452) (lf 954873085387358340) (lf 954873085387358340)) (lf 135805726941383) (lf 3514795)) (node (node (lf 1342130966160048171) (lf 1103512765085892696) (lf 1342130966160048171) (lf 1342130966160048171)) (node (lf 6375989323) (lf 8191327257303536304202) (lf 6375989323) (lf 6375989323)) (lf 1007735) (lf 136352864600136))) (node (node (node (lf 5435957261) (lf 9371900852629469298742) (lf 5435957261) (lf 5435957261)) (node (lf 1466515) (lf 6125039685380314759180) (lf 1466515) (lf 1466515)) (lf 136354476007636) (lf 3260675)) (node (node (lf 1286173) (lf 9150639026026098540640) (lf 1286173) (lf 1286173)) (node (lf 106115691372703) (lf 891813891624452122) (lf 106115691372703) (lf 106115691372703)) (lf 1144037465621381278) (lf 3359031)) (node (node (lf 1008911880453079196) (lf 1103478676735262756) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 40136939708425) (lf 7305793449980110340134) (lf 40136939708425) (lf 40136939708425)) (lf 109412288176132714901618730) (lf 3539315)) (node (node (lf 59926403915789) (lf 101165404733448) (lf 59926403915789) (lf 59926403915789)) (lf 1712209) (lf 2023603) (lf 1884262)))) (node (node (node (node (lf 872488965) (lf 116558702215196) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488486540) (lf 891809487940616200) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1744981) (lf 16712130743)) (node (node (lf 10134659219) (lf 8486511185782886891584) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 7674539170375017906196) (lf 135801968320663) (lf 135801968320663)) (lf 122610245001371) (lf 3260687)) (node (node (lf 121506572181645) (lf 16443179016) (lf 121506572181645) (lf 121506572181645)) (node (lf 106115691389105) (lf 7305658340891777351716) (lf 106115691389105) (lf 106115691389105)) (lf 1013431976714764448) (lf 3195211)) (node (node (lf 368677) (lf 1103489672254357546) (lf 368677) (lf 368677)) (node (lf 1663051) (lf 891817192172601406) (lf 1663051) (lf 1663051)) (lf 13503516619794991923246) (lf 3408255))) (node (node (node (lf 3020136461) (lf 8043600165833586163756) (lf 3020136461) (lf 3020136461)) (node (lf 12819243183) (lf 999907975236206600) (lf 12819243183) (lf 12819243183)) (lf 9003002018649834406084) (lf 1007725)) (node (node (lf 117108525670533) (lf 136352864600136) (lf 117108525670533) (lf 117108525670533)) (node (lf 12684976283) (lf 828759098391920660) (lf 12684976283) (lf 12684976283)) (lf 6241820701) (lf 3391773)) (node (node (lf 6375596055) (lf 1103469879568367636) (lf 6375596055) (lf 6375596055)) (node (lf 13624713411) (lf 1071957877390688292) (lf 13624713411) (lf 13624713411)) (lf 61029808136231) (lf 3359063)) (node (node (lf 126456052375714) (lf 134705074077790) (lf 126456052375714) (lf 126456052375714)) (node (lf 5436383245) (lf 999913478834339920) (lf 5436383245) (lf 5436383245)) (lf 140203773452463) (lf 123157516910646))) (node (node (node (lf 1216014783430770704) (lf 128654404042796) (lf 1216014783430770704) (lf 1216014783430770704)) (node (lf 12953460911) (lf 7674512144379207122956) (lf 12953460911) (lf 12953460911)) (lf 8120967257) (lf 14093884496544365527102)) (node (node (lf 10404368998033204142098) (lf 123159932829786) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564735) (lf 936849887629803542) (lf 1564735) (lf 1564735)) (lf 105785658228184424664121374) (lf 3309867)) (node (node (lf 10625756950164884652048) (lf 1103489670912180246) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 116561655931012) (lf 828755801064947750) (lf 116561655931012) (lf 116561655931012)) (lf 2040039) (lf 3457387)) (node (node (lf 11611234467) (lf 972854491231649800) (lf 11611234467) (lf 11611234467)) (lf 7449862223) (lf 1007699) (lf 126458065109076))) (node (node (node (lf 3288604689) (lf 8486511180285328752694) (lf 3288604689) (lf 3288604689)) (node (lf 20669825044) (lf 7674566187574735667212) (lf 20669825044) (lf 20669825044)) (lf 1794139) (lf 3514795)) (node (node (lf 18143888187405) (lf 136354877866086) (lf 18143888187405) (lf 18143888187405)) (node (lf 12819292335) (lf 7010501426313609642016) (lf 12819292335) (lf 12819292335)) (lf 53332690018337) (lf 3277119)) (node (node (lf 1335331) (lf 1103490771363348516) (lf 1335331) (lf 1335331)) (node (lf 48933703852101) (lf 7969885243834116915238) (lf 48933703852101) (lf 48933703852101)) (lf 129207851638955) (lf 3424633)) (node (node (lf 11068532859376786243596) (lf 101165807435784) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 15101206735) (lf 1108019663920054450) (lf 139653412798566))))) (node (node (node (node (node (lf 548883) (lf 100066027552796) (lf 548883) (lf 548883)) (node (lf 95119232770189) (lf 882795691481792520) (lf 95119232770189) (lf 95119232770189)) (lf 1728595) (lf 8121147495)) (node (node (lf 14026940557) (lf 9371981917422762115126) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503578662) (lf 7010555458514021908492) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 104576584825608357357961290) (lf 3227913)) (node (node (lf 88521223397525) (lf 9372063010803357253738) (lf 88521223397525) (lf 88521223397525)) (node (lf 140200551833775) (lf 828753601639006240) (lf 140200551833775) (lf 140200551833775)) (lf 12986944727638820388896) (lf 3440961)) (node (node (lf 11476967587) (lf 134702523793446) (lf 11476967587) (lf 11476967587)) (node (lf 114912455614661) (lf 855785096081817648) (lf 114912455614661) (lf 114912455614661)) (lf 1071985919098699946) (lf 3187075))) (node (node (node (lf 4630618117) (lf 119857237147676) (lf 4630618117) (lf 4630618117)) (node (lf 3288719399) (lf 108863999754248) (lf 3288719399) (lf 3288719399)) (lf 12544200349672429731860) (lf 206716307161176)) (node (node (lf 12013723795) (lf 139650862661696) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 7231844334202947633172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 990912328639266970) (lf 3227925)) (node (node (lf 8117414155484147122316) (lf 134704133701640) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557105825) (lf 7010555471708161441828) (lf 106115557105825) (lf 106115557105825)) (lf 7181492323) (lf 3178833)) (node (node (lf 11074289796) (lf 1103490772168654896) (lf 11074289796) (lf 11074289796)) (node (lf 129207314800843) (lf 972885284000301124) (lf 129207314800843) (lf 129207314800843)) (lf 17114718443) (lf 105563585773596))) (node (node (node (lf 95118293049477) (lf 7822284272944942678060) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819226791) (lf 5682263784414951669772) (lf 12819226791) (lf 12819226791)) (lf 6376071239) (lf 2007261)) (node (node (lf 954848892909928580) (lf 9371927890719907987540) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 104466222563498) (lf 972878684514615316) (lf 104466222563498) (lf 104466222563498)) (lf 15101305045) (lf 3211553)) (node (node (lf 14966595743) (lf 1103486372243030036) (lf 14966595743) (lf 14966595743)) (node (lf 15235342531) (lf 8191237164420267802660) (lf 15235342531) (lf 15235342531)) (lf 16040911047) (lf 3490139)) (node (node (lf 3288653833) (lf 1103500669115629636) (lf 3288653833) (lf 3288653833)) (node (lf 12249124504285399777292) (lf 7969930296323065118788) (lf 12249124504285399777292) (lf 12249124504285399777292)) (lf 1958065) (lf 123158187999296))) (node (node (node (lf 1695903) (lf 8265006136212335362102) (lf 1695903) (lf 1695903)) (node (lf 864788446912544912) (lf 6125012663782550487052) (lf 864788446912544912) (lf 864788446912544912)) (lf 66526963769417) (lf 140204243271902)) (node (node (lf 120407194837147) (lf 139652607492186) (lf 120407194837147) (lf 120407194837147)) (node (lf 11732417495893667069982) (lf 7231844337501482516506) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 140202833862815) (lf 3309873)) (node (node (lf 123708011454623) (lf 1103512760656707606) (lf 123708011454623) (lf 123708011454623)) (node (lf 1035941177416278210) (lf 882806693175001126) (lf 1035941177416278210) (lf 1035941177416278210)) (lf 1925227) (lf 3309935)) (node (node (lf 1053937981860438178) (lf 972858889278226440) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13893198023) (lf 13651140118577370775602) (lf 1785946)))) (node (node (node (node (lf 1335429) (lf 105563585773596) (lf 1335429) (lf 1335429)) (node (lf 103915728511117) (lf 999889283538255880) (lf 103915728511117) (lf 103915728511117)) (lf 679955) (lf 1040503)) (node (node (lf 936845490254913676) (lf 116561118134336) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 105015777091735) (lf 999900281742016524) (lf 105015777091735) (lf 105015777091735)) (lf 122610379350227) (lf 3195149)) (node (node (lf 86322065875085) (lf 134700240912392) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356162593) (lf 936849888300892192) (lf 35738356162593) (lf 35738356162593)) (lf 123710025179345) (lf 3162439)) (node (node (lf 12013854883) (lf 1103492970520854566) (lf 12013854883) (lf 12013854883)) (node (lf 14027399367) (lf 999900284157935664) (lf 14027399367) (lf 14027399367)) (lf 892973) (lf 3416479))) (node (node (node (lf 13221601413) (lf 9150593952646429409308) (lf 13221601413) (lf 13221601413)) (node (lf 4228243499) (lf 122058139484168) (lf 4228243499) (lf 4228243499)) (lf 119311307530389) (lf 16712130777)) (node (node (lf 7748434236364146507923) (lf 116561655005256) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136352328261814) (lf 6125057704176870785044) (lf 136352328261814) (lf 136352328261814)) (lf 6241869909) (lf 3326231)) (node (node (lf 2214846487) (lf 666609718919331852) (lf 2214846487) (lf 2214846487)) (node (lf 869299194305052832) (lf 8191147092427720228900) (lf 869299194305052832) (lf 869299194305052832)) (lf 15504007363) (lf 3342673)) (node (node (lf 6912663591) (lf 134702926594110) (lf 6912663591) (lf 6912663591)) (node (lf 128657491869899) (lf 936857586492899398) (lf 128657491869899) (lf 128657491869899)) (lf 17114718415) (lf 128653330300956))) (node (node (node (lf 94568470151309) (lf 109962706092076) (lf 94568470151309) (lf 94568470151309)) (node (lf 1450033) (lf 6272559594774731063308) (lf 1450033) (lf 1450033)) (lf 12618104422856315781190) (lf 1810621)) (node (node (lf 100066162565266) (lf 9371954912317672259668) (lf 100066162565266) (lf 100066162565266)) (node (lf 104465551409306) (lf 7674755343157132083220) (lf 104465551409306) (lf 104465551409306)) (lf 1826911) (lf 3211559)) (node (node (lf 12819095703) (lf 1103503964429336596) (lf 12819095703) (lf 12819095703)) (node (lf 5704851525) (lf 8191264186018032074788) (lf 5704851525) (lf 5704851525)) (lf 15503777959) (lf 3408225)) (node (node (lf 1400875) (lf 1103512763877933126) (lf 1400875) (lf 1400875)) (node (lf 6376005711) (lf 8191327255104513048646) (lf 6376005711) (lf 6376005711)) (lf 15906513073) (lf 116561655005256))) (node (node (node (lf 1140957193) (lf 8265096208204882935862) (lf 1140957193) (lf 1140957193)) (node (lf 12282388643) (lf 7674539165976971395084) (lf 12282388643) (lf 12282388643)) (lf 136904298930377) (lf 3162371)) (node (node (lf 14698143899) (lf 128657893703776) (lf 14698143899) (lf 14698143899)) (node (lf 12953575599) (lf 7969732114849716273178) (lf 12953575599) (lf 12953575599)) (lf 1008928926708908190) (lf 3473717)) (node (node (lf 123708011454609) (lf 101165808181280) (lf 123708011454609) (lf 123708011454609)) (node (lf 1646665) (lf 972878685722574886) (lf 1646665) (lf 1646665)) (lf 109412288176133265261609002) (lf 3391859)) (node (node (lf 24741897609229) (lf 101165136265224) (lf 24741897609229) (lf 24741897609229)) (lf 16040714439) (lf 2007219) (lf 128657893703776)))) (node (node (node (node (lf 1597603) (lf 7822320292945868685340) (lf 1597603) (lf 1597603)) (node (lf 6936768500368374268044) (lf 936839987327189000) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14698569923) (lf 974903)) (node (node (lf 3422724115) (lf 8265123235300205346880) (lf 3422724115) (lf 3422724115)) (node (lf 100617327796375) (lf 828747003763834900) (lf 100617327796375) (lf 100617327796375)) (lf 121510733373595) (lf 3162383)) (node (node (lf 88521223348365) (lf 134701314785288) (lf 88521223348365) (lf 88521223348365)) (node (lf 175926222913568) (lf 8191264183819008819232) (lf 175926222913568) (lf 175926222913568)) (lf 123709890896033) (lf 3342663)) (node (node (lf 8338730055520019054755) (lf 1103512761730449446) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14564270277) (lf 7969885249331675054128) (lf 14564270277) (lf 14564270277)) (lf 1957999) (lf 3539325))) (node (node (node (lf 882795696851353733) (lf 136349911810076) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 7449600047) (lf 972885277557686280) (lf 7449600047) (lf 7449600047)) (lf 121510599237829) (lf 1040507)) (node (node (lf 5704425477) (lf 9150593976835685220424) (lf 5704425477) (lf 5704425477)) (node (lf 16644571321) (lf 8191093040436098662420) (lf 16644571321) (lf 16644571321)) (lf 794717) (lf 3277083)) (node (node (lf 4228112411) (lf 134702523580428) (lf 4228112411) (lf 4228112411)) (node (lf 5033730115) (lf 936849888569327652) (lf 5033730115) (lf 5033730115)) (lf 1053968771877191842) (lf 3473749)) (node (node (lf 127005875298467) (lf 134704134553680) (lf 127005875298467) (lf 127005875298467)) (node (lf 7315529803) (lf 936859785516154954) (lf 7315529803) (lf 7315529803)) (lf 140203773485263) (lf 128654404042796))) (node (node (node (lf 385055) (lf 123156845821996) (lf 385055) (lf 385055)) (node (lf 35737416605713) (lf 7231790286609372577804) (lf 35737416605713) (lf 35737416605713)) (lf 5973385289) (lf 14093884496544902529118)) (node (node (lf 100066162565266) (lf 139652204838996) (lf 100066162565266) (lf 100066162565266)) (node (lf 12953559213) (lf 6494001593950499291158) (lf 12953559213) (lf 12953559213)) (lf 8523620447) (lf 3162411)) (node (node (lf 53328528777233) (lf 1103478675795738646) (lf 53328528777233) (lf 53328528777233)) (node (lf 109964384813188) (lf 8191327236412815376420) (lf 109964384813188) (lf 109964384813188)) (lf 131407143297191) (lf 3359083)) (node (node (lf 1342130966160039970) (lf 666609712007053320) (lf 1342130966160039970) (lf 1342130966160039970)) (node (lf 7449731147) (lf 8191327260602071187536) (lf 7449731147) (lf 7449731147)) (lf 974947) (lf 139651399532616))) (node (node (node (lf 2214731785) (lf 119858981978166) (lf 2214731785) (lf 2214731785)) (node (lf 20669939748) (lf 828750301761896460) (lf 20669939748) (lf 20669939748)) (lf 136354006204616) (lf 3318163)) (node (node (lf 18143888236565) (lf 9371999954911015813216) (lf 18143888236565) (lf 18143888236565)) (node (lf 140200686117047) (lf 936849887898239002) (lf 140200686117047) (lf 140200686117047)) (lf 1144036915530023070) (lf 3424567)) (node (node (lf 8265006124671624773776) (lf 134702523777060) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 48933703852103) (lf 7674728331454972461094) (lf 48933703852103) (lf 48933703852103)) (lf 131407411962059) (lf 3252619)) (node (node (lf 11068532859376786292772) (lf 738678302235164680) (lf 11068532859376786292772) (lf 11068532859376786292772)) (lf 6510223433) (lf 1859795) (lf 1917034)))) (node (node (node (node (lf 1409359877) (lf 8486457122796149047324) (lf 1409359877) (lf 1409359877)) (node (lf 8707709974640019669132) (lf 936845484885409800) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 48933972369429) (lf 17114783975)) (node (node (lf 10403094675) (lf 9150593972437638709312) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 7969687075554907602964) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 120410684874907) (lf 3293455)) (node (node (lf 6936696433977169445004) (lf 134702925594632) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115691389089) (lf 7674593222366639472676) (lf 106115691389089) (lf 106115691389089)) (lf 1013431976714698912) (lf 3260747)) (node (node (lf 3020201989) (lf 1103490771766001706) (lf 3020201989) (lf 3020201989)) (node (lf 6107553867) (lf 936853188446388286) (lf 6107553867) (lf 6107553867)) (lf 13503584176538449985582) (lf 3441023))) (node (node (node (lf 9887652997286160605188) (lf 8264961094718503436332) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040468655) (lf 972891874627551240) (lf 16040468655) (lf 16040468655)) (lf 9003002018649834406036) (lf 1007709)) (node (node (lf 85771907383428) (lf 139651399532616) (lf 85771907383428) (lf 85771907383428)) (node (lf 12819259563) (lf 855785094202769428) (lf 12819259563) (lf 12819259563)) (lf 761885) (lf 3440925)) (node (node (lf 6375858207) (lf 1103472078591655956) (lf 6375858207) (lf 6375858207)) (node (lf 14161584323) (lf 7674701308757696561188) (lf 14161584323) (lf 14161584323)) (lf 16040911075) (lf 3490135)) (node (node (lf 126456052433063) (lf 134706147819630) (lf 126456052433063) (lf 126456052433063)) (node (lf 6241787917) (lf 8781541996272953114686) (lf 6241787917) (lf 6241787917)) (lf 9372022478413690945710) (lf 1490998))) (node (node (node (lf 1302673) (lf 136350985551916) (lf 1302673) (lf 1302673)) (node (lf 106114751766673) (lf 7969660049559096819724) (lf 106114751766673) (lf 106114751766673)) (lf 8120901705) (lf 140204310388959)) (node (node (lf 1270064574955225115) (lf 9150593986731289870426) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 35738356211759) (lf 972878684648833046) (lf 35738356211759) (lf 35738356211759)) (lf 123710025195727) (lf 3326251)) (node (node (lf 87046201075363972919820304) (lf 1103490770423824406) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1630279) (lf 828759099599880230) (lf 1630279) (lf 1630279)) (lf 1892553) (lf 3162479)) (node (node (lf 129204227498147) (lf 693635708220506120) (lf 129204227498147) (lf 129204227498147)) (lf 14027448523) (lf 1007667) (lf 128657088397396))) (node (node (node (lf 5436088337) (lf 126456051843126) (lf 5436088337) (lf 5436088337)) (node (lf 1499191) (lf 7969714092754625363980) (lf 1499191) (lf 1499191)) (lf 52233044189267) (lf 3547567)) (node (node (lf 10478164982626875818004) (lf 139653412798566) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 12819292319) (lf 7453223284083444187168) (lf 12819292319) (lf 12819292319)) (lf 53332689952801) (lf 3309887)) (node (node (lf 2617548835) (lf 1103496268921569316) (lf 2617548835) (lf 2617548835)) (node (lf 44535120437257) (lf 8191246172719034187814) (lf 44535120437257) (lf 44535120437257)) (lf 1071986469458690250) (lf 3449251)) (node (node (lf 97318390292645) (lf 891800691847462920) (lf 97318390292645) (lf 97318390292645)) (lf 15101206729) (lf 2040053) (lf 139653681234026))))))
set_option maxRecDepth 524288 in
private def p28760 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x19d23abc79b0ead1c0e38187688e5f1c0c397474d8e9a1d9a3a5c7650e951b2e3b286ca8ce31e2433846438f2e190a3c8c7950c851e363c686428eeb1e4c32147738f22190a2f3c7750bcd1db63b985e68ceb1db42f3400b8cea002a339c673001519c6338800a8cdf19bc0054d3f826e08bc1734c8f8136323a69ec12d1a7933d61f08cf4999f18ec667465b8c6e196a21fc601087d1116300844488831804220443d8c0210f2221c601088518d62ff863498170d0c6054d3d812a03dc06d4d3b8a660062371c76b0dc534e616b82188243050c06a40cf8286033a08fc1210c9e047a602c513180934de0a3851102e534d628881749a67051c27b4d318a22051c27a4d2f8b4e19b237fc74d0dfd1c8638187208d631e1c3584d2d81260332695c01506b534a60a68d189a4f0614692c2491a25348e0a1806a9a43005c1ad46d980be018c27b41d78db2075a242c2450b7d1206242848117e11a761f185d280bb1a7402e4d1f811a34761f0806a9a3710345fa4d19811a345e1f1806a9a2b0c3c0ad4d138a9206ea688c70f0d0519e633c8cfa99eb0e3c67a4cef867233ba38ec7890e39343e11c806a9a1b098c0354d0b806a0d5a684c23b00d5341e64f81609a0b0f8c27b4d0387e213da680c56917e133fe1ef83ae8d3f017434f8cfd8e9a1d9c2d04cfb87960ce467cc37906c533de1f583ae99eb153c1b54cf3871a1012350c6a100b933c632a82ea99df15ac1d24bff89fe2ffa34bc69700b91dbe3c7876f0bcd33b627c83f899d70cec21c835499d309841974ce789fe0fe2174c65505d11bf63b286fc990f0174643816099cb07a413346dd8e9a1b72671c09d19c3054406846b9826e1ae266fc09d19b533760c3821c99b7050c06847178e061c5a35cc2e701b61bfc3a686b899b300b466bc2070343061c0d046998d320172646c05d191a036a5ffc05d07f22ffc34b4cd599820c5a669c08504cd324e0c28c9299a3053c067469180de00fc01c86870d21333e256840d09a21222666c4d111e5332e0e586d50f01332612a8316998f114c28e4cc587c2330e19d836480930214106804899831df43834cbf8ef632ba3efc7df016a1eba65ec23b037132ee3148cb98c861dec3c7878c996f1bbc36ac76b0da932d604e80d29967165c2ad4cb1847631e2617cc2f0a0932be3028628995b1e743a1c78f0e8532ae30586288efb1dfc3be4ca98d3e0172653c3ff0a451cce3c787328cb7183c26b865a8f331e6c3cc8c6a8d4b1a943c48684994b0f940354c8b87e213ca36cc05d19161b6236bc7870dad328e0c1853d03611b463bb86d09943053c14780d4993f1b24343c7770d0d327613b8c6998d218a2347c7890d1d2fc62f3864317e21db2340c6810cb5326e3408c6a809300b40244c998f121b6264bc16d066119e638b805d0cf21a8234dc69b00b9325619a805d06c61a6c389c7770e251b9e1ef806a8cef19dc02e46ab8eee1aaa33bc69d0d5a033212cc05d0d3e096433b86e68d531e1c3544c7b80ba31ec3414c93848e0a340dc46b78eca1ada648c38706ad323e09a80cc8d671e24359470f8f0e1c3a646c6b319171e2434c4c898d8a0572643cc7b0d89321602f8266990702740674c818d8e31fe3c486a48da719dc3694c7d8f3a1d663c7875883571b4c02e86770d3d068e0d1800f035531ee3c3869698f306140dc4be997d2189a63bc33b06d131d60088017034131ce32c86818f321a043c5c78b0c852fae3028bea98e3114c31546f98b5a19a233fc67f0df131be0c781910bf931b6213867d8e7218ac33e8782989f12dc6274c6b8c0a3142634c77b0dd71e3c375467b8cf61df43134c678efa19ec383831098cb093c1884c638aba216a630c61306c2113a62fc06909e9317630e85ff055618d262dcc0d00313166308865a8deb1e6c37a4c578b22194262ac5030e661e3c3a74c5382b20c4a628c6370cb51bb637683130cf61c1a374c7990f361ba2607c2790c86303c3764c4f87ee140a3b8c7710bcd313635f87358efe1cd2625c6190cd1312618e831f0ba6192c3198522988f1cc43a0c79b0e8131160448266988705b4291473d8f361cf2620c2c9059609cc0f34c39987217f261fc77f0dd930f6132825d00d530ee2e086509873004c00a8536986f065412281e6986b09040f34c338c4e30c62818c2f8efa1dfc3a84c2d88ae10242124c2b801a00541aa4c298312061c1664c2785920b340c38c258486079a611c2f305912ff61a18bfc98430f9c1a183b2983f027405f4c1d817e004c0d34c1b85a60b3260cc05f00c613ba60bc3ed02a213ba37dc7870df5305616b86509827018c03381728d5b1d943564c1186ce15062a0854b0bf9303e3bf8790981b06240c585fc98170f9c1b24c0987d20eca603c3f100d530161f18c03828e13ba0bdc09d018105d60bd805f02e930062ff86190c692ffe3c3872697fb0f9c1d545178a2e19425fdc50b0ca12fe60a381730a1a1942278c33d17f113b6278806709d92fe61ef83aa97ef190c188878d0f1e1c125fac4b10c760e8c2c5848717e7190c3a08bf18f361e2a5f7c63b0962163c0fb86430dc61dac3c94bed8c7612c41d1848c97d718a432c8be98ef22f9e3cd879897cb02b40794be38c1618aa5f0c413082a00625efc62b17bb176c13b4bdb831a09040e04bd9895a18ec268840d090d) (q (ReplayFast.packedGroup 6 0x39542824eaf9c4a38ea756c56308e53aae3048dec9d5312c465d4ea7818a049a752cbe30ef6163c3aa4aa58b2e196254bcaa5152e03e45294ea384f23a8637987850c553a7e13582789d3b1d346544e2f954203e45254b279c5e190a543c1ef03d62a1a541ca8303da2c9a74dc3a3090d3a6620584269d2f109c74ac2791d271bcc39d453f8a7e17f2748c1a7043d3a3e20584d317e93a36269848894df03f407b8a6e9d17102c744ce010ee53a1e71284249d0b169c2e94a7f81f629fa741c241031a06ea740c23b1cf106560c981950bf939fe2fe8195059939f65ec845d09a21d0c3a785049cf708946544e79830a06ea73bc79505b6012a73ac0890652099a5eac3d50d2d2cae03c807b16552c5e0158e72962b2c5c5ea84ff16292c5e27d8501162d39ce0428203009939c630686589cdf0224736c14500d539ae0448e69828e01aa733cac506fe2b02732c3ef06d5398e11c81e70b2215fa3ccc7990ef139861dc8e5f876a295a65cccb917c532b665684888b0f0eac2c34e5d855a18d272dc08b0106297272cc0310189395e09a809b01b539563a987909a9300a46a44e53848601aa352c38108461a9401c4e518126026c52346a58d4a02e2727c59500993936286811902ed392e01a81a69c9300d400c452f8a5e188c2fe4e47844a06040f581d29c8b052405280d69c630f9c7184e438bae195a108c211010a0132720cc3f0e0d38fe176826d058d38f61988d790a4538ee2048455084d38e62048e388f431d4c3d04e3988aa196c21387350f3d38de26386508193131c21e40c3819200340614e35882210f2719c46b1c4138c61a183669c5f1b0c081435d85a60d72716c5ff06b938ae2ff8e2985b60d762ca865086a70d4c008835c9c4f00d41ae4e258e721e42711c4d3095a1412710c4c3082210fa70fc411088538760cc82768ae31e2c3ab85709c37118c3154e198eea1d742b94e17899e31aa70ac7451c271df43144e118bca09e2707c1e1183531b622c8c6c9c1b17bc3284e0b82da0cb2704c2dd0591381e2628df69c0b09a413c4e0389a6122a700c735084d37fe302862a9bfb10442504dfb8be61282686c25b1a19331e0aa8cc69bf30b4c3284dcf895e373a6fbc0ed094537d62d885af00d605946f9c4030a3d37c62d8806a9bdf3304189416582d605940354c7198e2146a6f6c4591bb937ae16e83129bd307842c04de78c8617543154de583c20b1a6f1c2610ba5378616e8ddf8b4e19a26eeccb90c55376e33182c89bb305640804dd7999e375633d87449ba70f8c6e8c40300d5373e205848c9b9b020c0354dcb86760e241b24d7382b635cc01f4dc9805e012a6e3c031034d37161f681411b76126c0b584ee9a2f051c0458d168ed300940388dc30ed21aa43464dc381fa00fa6e0c229061e0b9a6dfc52d0afd3446114830f19521bfc1734b97899204a25cac02306ea0d8c688803897272e545cb838117252e561ba837b172936f626080f3001a012a6ddc49b17c936e601f8d7302b936de1ab835b072e130c21f4db5805e01322e1c5c30ca134ee29a8d3a9b6711f4277455587c613d22a8c5510aaa17f26d8c65309ed36be29b85fc9b5302246d44dad899619426d5c347068a17f2646c22f1919075e11781d69b5300ac6734327864e19426d3c3e106cd36962d786669b4708f4044832104cd368661481a69b3f13440ae4d9d879e1a5a6cdc013017d366619186509b2f09fc06a4d95870600e46c9c68b0e5e0fe26c8c15101ad363e015804c9b1b16442d385829af70c2c16a8d7a9b1701940b84d898b9e19426c3c2310d35361603484049b0700ac0254d77810a00b46bb4d81826e036a6bfc14502e135f61858d7b84da0b32178c2f100d535e611e81531a3135de106804c980f054c6034d758b5201aa6b9c68f0d8d35c614d82950bf935be1f6836c980f092c6034d6d87da0daa6b5c5910b0935a60a782a69acf0cec6b2c3ed06c9358e5f98bd89ac31ac406e4ceb806633aa6afc38f06c935761f083649ab714040ae4d5987160d926abc54706d9355604181709aa70f842024d518b96194210ac11b0ca1084e10a82130ca1353e043811d0095353600b83569a9717fc3284c898d2e32226a4c4230171351e07a80c69a8b0cec1b64d438a720db26a0c02d009534b660681a899f30cd41b14ce7822e012a10dc70b0c85085e10d864d042d326e332824b06153166041804c983b004c0d4473f8e7e1db25f5c02d0f37021c025479786760d5a3cac08700991e4e19d83588f1f164c10e433f86820cfc2fe478d82721a5a3c4c4b10ea91e1e0458404854f0274068429f853e17d415346818c6e1a0233cc3d30cf11dfe1e78ce68eef18dc64d47718c6e2faa3b5c03118391da60978d2c8ecf0f3467c47658c6e31622bac6390ae915c631c85708ae718e42b9456f8c7215ba2b6c6390ad9122e31d848a890f18ec24346578c6e195a246c63b0919122631d84888cb318dc32c465d8c6e19723afc77f0ee11bde3bf86f68eab1e3c3c646e18f1e1b8235ec78f0d7919ce3bb86728d4f1ddc35346978f0e1a5a337c7870cdd1c6e3c3875e8e1b1e1c38d470b8e1a1c2a379c70d0de51b9638686e48d871c3436147538eaa1d4a3a3c7550e8d1cfe3aa873e8e731d5439c47258eaa1c92360c7550d811d763b5875c8e471dac39146758f36) (ReplayFast.packedGroup 6 0x25da7ebc08b02493f5668685d29f4f3e9c3cf4fd385463f460a480a501e53e3e2318ddc98db18ac3bd86eb0e663e3a623c2dd18da18aa444cbd9188e38ea376c2dd060222243768e9e9f9f18dc65f4e019c321dcc2f08e0091d3241c47486371f8d384e3028e130eb5386e31c87551c3220dc3bd85d71c353f1e5f98fc69f9b18cc4fe4bd189b62f427e5c5ff0bfa3bdc30e830a97a30d845e84e679cce27923d9c0b50f653f262938e1894db29b43bd4fc788163af270ac40b1d7a181470a4fc589b63c2a7e1c6191b493ece7d98da48f4f02d43d34fc189a63c827dfc0b510d22ba44524fbd913239f44524fbb862e33043144fab88123eaa7dcc1591cf93ede00881a69f6b19ac7d9c5e90ca13ec61f585d29f5f1024383425f84be088210dc21b06293c5603281788f331e6431545758a4e16642ba47a18cb61e8478a4f3b88aa02d40ac8f3b1c753eb6237851a9f5702d43834c6d9982314a449c4a30bda37e2383c60918d919ee465882111262364629860908ba19ec3834f9d816a3e7271cce39106d2ba65748be29f5337bc5f14fa78efa32ba7d2c6431c321bcc2f182789f4730fc13c4951929e251c32a89509f4305040b84f9f828201aa7cec773187e3a7a65fc755197d3e6e31c87731c3223244158c3f0bc602d413c4e198c7238627ccc0b508563a4c13e4c4d816a3e5c626842a9f2f056407f48af88b622ba7cac6190cd53e4e0a081769f230764077806a9f1f38442134b27816a2c9a7c6c6370c0a37727c5c6091bb904060ac81008ae318e42b84f4f88ba37726dbc0351b6d36e60388db8991b04dc64641d7826e075a77dc07b1e9d2a1e3228efa95072a1c5414f8980ee0572175c22f05d519e603d86789e8b164c7a24ee182723b82727c0871c9d39360a38e4c9cdf08f47374dbd899236f26e1c0251b85380e2568e0283a308bc0e8477f80fe1dfa677c3d319dd328e1188ca28d2300743484f6189863d827aac18f1ea93d3601a8f4c89e705342794f87829a3cda77ac0a51de93e1617187649937054c64d4e3b896a38ea73bc0871ced308e1688c229e87150c7a14dbb829a36ea6a7c02b1a9d30de2bc8c369f0716542c88f811f06018c027804d1eea00441d84f838b2a16447c083af075a3dd400880509f033dbc7bd804c9eff0ebc1d684111efb0cf42214df7875e0eb41a48df69ef7003c0088f7983ce01a41d64f778c96199c33685f30586128a7bac64d0c963dce0768f71894617ec1664f658c963d927b7c06100c6079c00b83ac9edb0fc4122806a9ed70fb46e541018c861b0c0804f698bea0b1a7b3c0b104f93d96234851a9ec705b47624f6181da3d2a7afc26d05413d7623586349bab37545ec4f5b85ee3b8a7acc23b037d3d5e009800d034d3d5614581bc9ea706140de4ed9865238a2576c087009d29fe0c18ed894e329c453f8aec9ea3131c21f4c27859a07fc6134819915e02d440c4e39816a38e27a7c3830a020fe27a6c1ff03413d2e20884a297d318145f44f4986160b441664f338a8e3bb261ac18d18692c7658e81c71e6513ce1f4849d09e53d1e0ce88009c5302240b8817904ce227e2648e28853b0a7414b8c6f0bfa0d2c00c488d9e8e223422c889e9e8f115422e88949e8b078410c4f438be217ac2fb8c6f1e8308ec0dd4bf184d62fc279fc36f08ed3cf6257840b08493cee399874f0a0d2fa65f486569e73319c3164e559caa141a6d9c50f1b653cde24e80f29e6b18042ff84709ae703f40388d729e63168418e8f3094e303f407b8a709e6707145944f318ca60c2a797c6a70d693cb6084804a9e5718243154f2986f22eea793c383175d3c964e58f2386fe270a790c799195d3c7e6348e9e9e3b03b413682c89e37176c13c4ae98ef61bac74f4a7b893a3b9238ec71d0d9d29b6375827c93e70dd45d249e193c22ba407d8a7a93c303f407b8a6c93bf181432b442d885a11c24edc77b0dd609da4ecc9d913c2275c07c89de93b327644ed80fb13e5276607e80f713b13c667888a269e2f1d3c78ac4b50a093c2616a8f089e270b5c13083309e230de41bf8ba09e1f0de45d94b95863a171c6254ad188962b425b0c33517292c7658e81c916c128860e181c514413c360bc82d902e53c2e17187650f470c4438587a29e13131407681228ea309e461f87509e0f07fc1334f0585e60b441974f03898a1942592c1c7038a2c92780c1c516693bfe0e38b8898c3184c39f8c609dfb125c1d54efb8c923a426e0c1311b81065e2fb85fb032d3be60f3826d1def0b4c1644ef582920342779c45d10553bc6265843c9ddf004400b8be108813bb61f783669dd7153c73c4ee980ce018c0bc4ee780c6018433285be9dcb0cf41d54ee38c4219a2039c22b00e61a6a770c48301c133c609f823719e13b7e09e8ca89dbb0d2c2fe4edb893a2ff276cc22d03613b5e05480d68dbf074c36f87030b393a7674e859c9dab37bc3164ed38bfa3b461f5857706960eb2767c0d1055138fe1688e3e9d9b1eac05a87da9d9717046254ec985a21942763c5ad0c3e199a74bc5d90bb63a5a762c4c90a3d3b0e31082f70cd53b060a28e529c7312d471c4ebf8c9a192c0928d8f9b1e048a75ec4ad09a6121a695c00d1a553aee01780509d7328445b3837516d13ade5ae8b6b0ad62dca75ac3b516cd3ace30a852717e11be630f86f89d63))) (q (q (ReplayFast.packedGroup 6 0x162c7d586430d861574082803d10b5223631c858b10be190c01e86c3020920961ce9009094617cc2fb83491e763c5c1d683eb0ab5206e07a80b508b2313240bc58b1f35205600980151ef1204e3c88725078d200e23186ed816a31b233dc4bb097e12dc40d42599ffa096418ac4bb097e207212cc2d31ffa096418a8d4b092e0b2c166827304da19ec3768fc3075a004468681a704311bb68008fcb061519ee02f8067075a00440258e90862b1bb41698ffd04b240044018ec71ed2384476982dd060a3ed418a867a9023114c7d443158c7220444118895119a162c18a8642902318e44098811103e206c2c586071e9d204e31c88910b16181c4468ddc902318e4169858b0c862fdc3798315049e21bc10c880984d63872401c6ed11a63ff4376863910062094411858b0c0a3774229845f08ba205c757881a90071bb416982591f962354447863905a60e7440184c1129617bc16382dd0b16190c3c88bf70e161c941278313043a055401d851f07ea0f12401c6391006162c32187550ef60c54655886e862b1bcc38582d302b20c5418b8269049e3ec413b48038c7209b42c586430eaa0c543bd8caf119d1bb61698ffd04b240044a18f691c223b4c16e83051f6a200c37680b51076204c404845917c609ac3bd87850dd61c2c13b83110332093c10c46ed9f5e1bb447a480385a609647fe900112863da41828fb51da6384476386391d12401440a880d1022200c23185270c0e09ac315877b08121dba802c2d304b23ff480089431ed20c147da8e8905ba384431c858b0c861d5438586f30ef620dc188824f0432066413b8bdf04d6118c4024fb589823ecc0358d0d080608746e6851e9d1309647da4e1b88c631b24a1cffd1286386a6f6c0b51f5e24024a1c94305a63ff412c8fcb1d12203c31c82d31bda13044a585ef058e162c16e88370c861c2c7c58cc7062537b631c882f106218142c58dec9d1318e416982591d1213047b880d901de02d42c58643164e1b0c01d80ff043a05548024c6d9d2e31b2802c51f07be3432744c2d304b23f2c744494385a63ff412c8fcb12854006030806904b60eb410e8fe18022012a7e5c2610de2086410e83ad005a005c0d343158d861c2c0ac82d318360b1c06c82dd1bb20c5401d824f04393a2674488ef11e23f262c586391d553ed62c5863905a6190c05a86f304fa09e40cc8269043e306c01d80d9164d3a2612c8ffd12870b4c7448901106a228c23189429d1309647fe8e89106e22942c5863905a6056432180b50e161b0c7cb810501b200ec165821d05ba3ed2744c63908c63a224a1c943049e3ec44a84fb5849e0c527d8c19904313e760ee81d904da3be417f8fca9f23181c3144ea19d423a7a66ac6071e3d250e05a84631d2e250a4a8c0b51d2e3fc2283c1591bba18ac3bd87830d7a1d4c6ec83c10a0d253e3028f8e929713046fc494388c6056466a46f187be3ec224ac41901e2128a12cc2d3092a3b4c13090091ffa250c4698903106a02d412c88810c22252c4808d4b098223bc74f86f10e7238ea4a5c0b51e3d250e169849503ba073c7ce4259861a07740ec81e905da3be424b8df901863b344a7894b128e250c4a883d9027e08a412c83eb00da3e427cec58b0c7209841ce87910ae21c942cb8de307ea0f7c1e283ad00763f82769c2f31f6a19ac24b8c238bea308a2f1c3df075912560e78ffd05a60e742f18e11092a3b1c7698e1b11a53b4e7698fab11a13b4e31c8fab0b1620cc7ce887e892b17fc30c8f951a96199c15f84951da538461808e018c4219aa465c0b51c2210a2449c6391c01178e0e78ffd073a224c2f148b188a6117c22e88b11d5e232a2f1c8d711a63eac31b860f0b1623443218e190de6178c2ae88d51bba09e4229845f08ba20644648eaf87fe130428d489383ba07640e78ffd05a60e744498d4b0982125c757855d1e2f3c5c7d5845511dd3eae2c58fc89e2f11544764eaf9d5e228c48188ef106a10240ac84d7200a3c5a757c6391f56203c44d858b016a3aba7d5c1cf1e7620ac800883909ae1e743078c511f0a0b7477c88069e7718e405a8e018b163802626ce970c561dec3758e112009224e0ee81d91ffa0e7462684c1112638e4229851d0a36022c1ef8f909c73386c31c8e39016a20dc744c58b1f1538e631c858b08123a22626ce1b189a389622c845511e1386e4808fab106931360e786391c3602d4626889b1c76162c7124c4d839e386c05a8c4d01b23cec71c890505ba0b8c77c88829e7718e480548939126401a626c639201a23c42c58f3b189a0ef45934e1b9056162c70d500d8c7202d4805ce970b163772297c26d0a5d3ac626b8eb0a0130d0c1f383aca00f128c2fd8ef691270b0c4494e3991aa241471c88f0a00b1ccc21380b5200720d4800c6391fff162c3aa4ffd898a03b44494d7d81e635f27b4cf690cd53fee43682e3118d3fe613682ff058d276e13589da9fef17143334ff582e2147a7f9c1590fd53fc6536862a9fdf178c2b940bb97c210f421f833d017600627f6c6011bf12f462cc8bd09f73183c26d868091533ee441a46ed907622a40ac86ec9efb006405f8f7c9fd71fac7f4c4670fa53f9e033830a9cfb39f44734fb99f72228a7f2c011067a110c7f1c09f017d3f867db82209fbf18247a74fdd802a3f6e00880c499ab33543154fd9856e) (ReplayFast.packedGroup 6 0x3d402883af076201a403383df07d6005c00a80f30ada079c2c58773187e1df439a882105a2174c62082cd064209a42f7827b1d9213342908453084e1764313819d11b115b602883b1002a0ebc1f583df00ce01a405a84bd01ea0e741698de303f2073c2b686f1049e15c42ae85631f56224c22b88b8902b3eac47f45718c72162c48288a511ca15c42058bf50caa2fda2b6c39d097a03d41d783df07d6378c1d8801500ce01a416981f9039e02d431c88b118da3eac23288ff0abe22fa0fdc0d904d20b320fcc0f31afa0b2a028c0510c8a192c0fc81fb1c220f142b688d3103a2fc446a41fb83f2234c0288595102a07e40fd881c964f296420fc44d14c107ee0fd805103f216241ce841f11a9253e7668e9e883f235c31c84bf0f161d5c40d8dec83f707e4028858911ae181425f894e83f30144325864503f60f142b681f9106a32ac48041f980a207ec2b6864b0c8a0f140fc88371f06107a2b6c64b1eea37dc1f58f76883f3844763864d0c96162420f80ed024e2c9c05884590ad92c9e3258ea71eea37d47bb442b8b2a19343368f6907d616c47b7806a878b18647ca8fc30cce0eb4768834909460b042fe41f9897a03d431c805103f63e0c2ca864d0c9616243b98c3f03f202d47088cc683f701442ca839d102a07ec41a85950c96162425e890310ba00f431b80b50eea1e4439186c10e720f1408283f502aa38ec74842bd9d2a10aa0fdc0510b2a20540fd84bb0b120af2297cf4704ed07ee29780510b2a20547c1864d0c9616240fcc03d016a12ec31c84950eea2c9c37180d91ee2073c61a8f7b03f207ec0638edd83862932297c0510b2a205429788011956157442f452f873a14ba769c26d1c7e0bb430e82ab186a0a82297c6390b2a1624430885b0976252a0cac623111a38fc24f8f7b032a14bc00c4eaf89ae195a40ac64b102a3dd24a1c64b12853a9e0778305094617cc3354deb82aa37aa748c51f11dd319637587591fde09e2574c2dd18c9276e136862305491e8626b87a0857b3d1c0d18ecd057925064ed8be28adb31b425a8ae910f50af613e86f30c86030c4a0425982aa0c5a028c2bd04b201442b6881c9d131864333456d857a01444698e1117e2162c31c8ec7073a234446a84bf0ad92fc6763858b0c72234443884bf0c2b185465d4051857a09640288835073a384412c87779d8e1ddc2c58ec70c7220cc41b84bb0ad91dde2c5841f8c7220cc40384bb0a4e1854135877317e2377461f841f04f1096626282d51f6637da028c2bd0eee384412c8e89016a12f440b80f510ba220401e8e9f10421bcc1d68643002a004402880c7125d3a2612c82bd1c220e746558e1d8b1618e425e86430f221bcc39280b5097a331c01e83c7069e3a7c441856310d5331e74f8840995702d425e8fae8eef0b44769456d8a4e1dd430c875d0cce165c2b642bd857a32ac663877709762072663c4bf0eef1ddc4698777198d38161fa85970ba5331e66388d7073a162c31c87750eba206c46a8ded8aba2342663c8cf11ad253e31c8cba8eef0af46558777106a0af465587771f9218e42c587750eba0e7441c88371036253a659c26b04ed32ae26282d51ee51dde12c8777189a205c1ce885d007a240c48086370f221c941e3834f0ac622ea631c3491db931363128dec92971dd43ae881a8eef0af412c877692870ffc7d648db85a2352a3bbc58b016a18e432186f30eee236c32784971c0a0b3246dc8d90c72162c01e8b2701b23dc425182d1069220841d648d98c72162c3ba875d073a218442f881b18c51dde31c858b0f221c9432186f30d8602d41ce8e9f11b2193c260849705960b3416e826d1082221443d8777007a0f1427f810491b3162c46c80b50c721e4439c803d164e0364251840708b2109a46cc861119f18e4458c58b197d208603480631049206e29385990ad90af612c82bd0956206c25f881d102b20547bd8f81119d206e25d82bc8dcb0b5407684a30bda194215ec259057a1b9440d88db1042205c31b84c505aa352c46c86091162377240dc81b1296207240dc6391f0220742c5888f098a37dc16a80ed024a190c03481550e160c4c16e8c408dcb0af412c88d3039e18e4428858b007a190c372819d03f50af60e7839d057a206c4a58943106a252c41b8fab129f15744194943857a252c40d8259186a40244a18834929713140768ec90bda128a4a1c1cf073a250c26084c50b1618e441c894f1055250e76485ed0bd217ac25180ed0b163eac2b88cb31065206e15e8259102a3dec7c080f5018e250c05a881a9287073c1ce8639016a162c7d2481b873a206a446c2d104da0bb4164481b902e21744818637007a190c3c88a61125a1b0c3928ec9020a0f1426084ff11dd205e2c7885c857b096461a81cf20120e7415e8817111a24042c58e190ae220dc29285270b2e1314076881b11f9233e16a80ed1d4d223640b82591f0222347e48834911b131416a80ed024e11640588c6c9037156c2f984a2902f096415e881b114a096440d82bd102e240215ecf6f111a0eb400b834903ce08e412285d30ac610142608d4b057a128a446c069104b099c378481781ea073c1ce88cf104a130440b4825816a03d47b78c35039e0e744468d4b057a128c4128349075a019c47ac3df1fe92236478888d198e224a467c39d039e18e405a8159111a)) (q (ReplayFast.packedGroup 6 0x15740088015002e018c082839d1022013441081a90b1619d44a1876d0f1212c444588c51ff622ac2cc8361177d1db643885cd0eda214454188d705c6223a33ac675102b12c446147898962231a33ac58b0cea18e43c487730eda30fc65981eb10a120462c5867f0aba3f0c03380690bfe0e742ca82d31bf21bc4255824f0f1213240fc81cf0ed91e262c586390cea223c5fb82e311ad1db670c852711a119fe2ff826d0c3a17f22b8c571020a01441d783b100d20f7c1f580170c2a079c46a8e3f10e2182c2c586390c521dec3c488c28ceb21d4439886d10de134c08a46158b2a378a2b8c1050ae2185444a81051c2221941358ec71122149c31c80510c16222c1ce83af07d612c433682dd081a1db42f386750e8e19fc3bc84870512112431346158ae204140288e111d8e0ebc1f58da50cda180c16e861511aa0f7c3bb864b0a3e146c43881551021185631c88d50eee16244388ea91182231425b86148eef1bc4127876f98ce18a239ac58b022915c602881050c72235c46a858b118612c465f421b84da0b3a0fdc45d1ba9045640d8c7d1d2104163fb81050ae204540288734822b014408a8cff020a0ebc1d88069002e005410d81e71b4a180c2fa839d0ede192c326851b059a114c06c84bb0b1618e40fd476f9b4a180c2fa80670ede162c31c8e1109761ddc0798e1d059a1d54327877b18e11dbe16a84c91f65086e0828051075e0fac33682dd1c223b1c1d88da50bd217d408a801500ce33fc1ce85951bf21bc425584c9049e03cc60d81cf043622cc45284591f7d086e31c8e390b16114c40a821a8e6b3f0c1d7457180a20bcc67b866c8adb0b44179866d1ed20fac2d88ded076504560828051073a0ebc1d880691b4a3f0c00b85f50c0604542c4864d0b2a079c16680d9097618e471281fb8f221d543a3877b1b9e18ac472411580a204141d783eb0cda0ec400b8011073a1bc46d282f30bd217d47e1806300d2099c127863905a637e426681a7022a162c0fd411585a6045410182cc83f712ec16e81fb02aa087c161811f01622fdc44d8889113107ee10d8fbd113504160288c210ada0ec419e85710e6a250c2ae81050ff6238c47d88bb069e136c1b08bc4820b01442b685710e6a18e41d88011002a0ebc1ef855d0c96147c0aa859500d2005c0f380671f0619342c4839d0ede07ec45c8f6309761e443608e8b1d9a041245cc0c503f2049c06c84bb0c721e443c587470eae373c40d88e083f70e74028856d0b12192c32685951f060ebc03483df0762005c2b887350aba1dbc0f3885303f6216a39ac56d00a20ebc1ef864b0ae2162439a851b08a61ffc4718901095e3e3239ac4bb00a215b42c4864b0c9a16547c18571075e0f7c45c86390a36114c03483b1002e079c008801500ce0e743c8874711b23d8c7668f8d0e6923660fc80c5024e03646e78d7d11c922e61d783df073a1dbe31c851b08a6239c257840b0f221ce43a384271b9e02c405a80d9024e20e22b8c56d00a216241ce84bb0ae2240c31b88e31f8e23ba2b8c0510ada0ec41d783eb0ae215742ca8069002e079c19e83df0c9a16241ce88d90c7212ec2b1876f081607ec47688b9069e1184743457180a215b425d8589073a331c48188e30ae223ba474c1b90ab515b62b687f68eb31bcc5ee45719c2a23a22b6c5710ada01441ce8759179233fc62682d11ec60ebc1d8858b00d2005c2ae81e71d1720e441381fb10652f261ce83af076201a41ef83eb1042005c008833d0aba3b4c0d481e70376158c168858b17921dbc0fd885b117223b40ce83f709a62d4a0fdc40b0c72149c2cc860d103607ec3ad879d0ebe3a2c32c4bc991e622fc47f8885069e0fdc0d78b768eb315c42ff856d00a20e741698df909560ebc1d8806900ce0f7c1f580151bc615743ac84c903f2073c459cfab10651d662ff8df909560b4c1ce83af076201a403383df07d6005419e8de30aba158c3ac86390b161dbc747894b11d91dbe46e88b3179223823acc76f11cd15c60288cc719fe15b42b883af076201a403386f1002e00540f384bb049e1d6474a8ea71ec620da753c58b0c7220dc16a84c91d8a19440aa85ef058e0b7410d88a49d2b162c74a8f6305a203cc16583210a42114c7c64e959f1a114c28d864f099207e23acc4bb10723b140b68e948ae30144753839d075e0ec4034806707be0fac3788015049e12ec6f182d3119e23942c586390f221d642b84ea78976331c02883af07be0fac3788de3049e3a56482858b0c721d54382877b114e18b418b8453102b0554290476f8b1618e440a87910eb3073c3a381f91b9e03646bd82ca8aeb16343c841fb8a4e102c31c87430eb21dbc6e781fb0ae93a462cc860d0cad2f262cc834f07ee2f226fbcd7b1881331e0288df7198d3a2e16e8269058d37de6fb88f11d1e23926fbc4bb119d35f62c58f8c998f014446cc8f311ce102c2688bf48adb23642b680511afa331a6f6c01703cd35f605a84bd120618dc1d783b1102e01a400b877303ce30fc71f8e9f1101331e02888d9189b20841d748d980a203d416983b1002a0ebc034806707be0fac6f181f90ada03cc1a5834912062364378824f12023e745f8c8e311463f1444048d98ada12f462641fb839e07ea082c03d020922c606c82ca9127118c43d47358c72217c472858d1d1515b605a8639097a) (ReplayFast.packedGroup 6 0x23bc22e883511de228c25c80d90ffe18dc3028506820712e413c8735020600f442542798d7e1b0c61f86430bbe09e20cac8f7105a216431b81948e6b12e47cb410180a2040439a84c708d6146c1ef8cff075a104419e80c88e6b040440d8c21075e0ec41a4834b0aba19fc1f585631f860e74410883f09ae1cd44444821917e23cc22d88209113346c470483f916a23b45e888dc904318e447388ff117e221447984d1081a149c1358c6090370404028860109860f1402884c31ec2040420884a31fca18041d688210aba16240288f610822130c251839d098610447f283ad0c0220842ca84110986036431c88110eea190c391875d0d8620fc40d88ab106520fe41c887510c120867648df9104107e6171865a82030144300810103f21dde2638cff0a3e0ebc1d8806900ce005c00a801106920cf43bb8f7d08860b5408386510b2a079c2b68c411af617d46d241f982020ebc4448e111b4a0fac33682f30bea3b1c0fc882500a218041ce883f09960b5432885890c721e2c3a088e517b223c241fc3b1075e209400a8067073a03cc41f8c1b039e162c44b483f873a20fa44bce190a4e23f2444c10103f2239448288f109a6346a41fc639106e217c47888a511fa220c2c681590a4e1d543b98e190e0a30fc18b81eb196520f629885fc904b239425688f08eb715b42fa855b11d230d412382ca8adb0b3461282c883f3040402881f9075e0ec41ef83eb002e005400883490c2a1ddc2b6875a8eef131c7b18f7c8eb70ec400b83af00d20f7c1f5861503ce38fc19e834900221ddc26580bb0886114c058858b0eb618e4437480d8bea11fa3adc75b0c0a3a84405c87b095a21da3bbc8110b1618e43b7c7730efa14be304862883f702c460741f98202014429783af076201a41ef801700220d2419e81f91b4a17d40fd84c70a3e2224221810705aa0b347d9859503cd07ee7088da507d619b416e8603073a07ec26582d501763ecc22985890b2a18e43b788971bb91dbe22180b10c721dbc3158ff1118e1dec3c286eb0e1609e4188826b03d620fc256883c83f70e743bb880d03f6202a3bbc6390eee16244088cba83f304041d8833d0692005c1d783df00ce01a4028860103f2131c28f88890886041c16a86510b2a079c6fb41f98202014441281f8912f12dc2588896904b0ec419e8349099618e43b6858b0edd1db625b85d7896223720fcc3b1067a0d2400a83af00ce01a431c8051073a209416981f9039e1db42c58e190bae32ea3b6c4ab0eda1814463c641087a110c22980b10c5631943bd489585ba0b2a3b7c773187e10f4221845301623c6c6ee452f81ea0404028839d075e0ec403383eb002a03cc44a8595097e22242978ec71b4a19b437885f50c060b741278c1b039e1dbc7d588a09113019c26388888a5f12fc1ce88cf0a5d23160ac8fba8a5f14bc45348958762005407a83af00ce03cc1a48011002e01a402881e7104a36942fa82cd0c9e3df2412c3b1002e0ebc03481e7002a019c03181f90c9a20923c4c5f9058d14be47981591cf9065625f83c682031fe4080852f00a218042618ec90b2a162424a8f61112a231430284c3082218e4300839d0ee61dd461f875d103620cc0ca8789100d231620884c3094603bc3008ec908563d8441c4895820214bc02888950c02130c76485950b12104425180d9092a18e41ce87750c861c8c36188c5118e065443a8840918f18e43008ec90b121dd43ae881b0c861b0c3918595115523163b98c3f0c0a1e2674f87891bb922ae43a885a912b104426184a301de1804764842b0b2a162406c8639073a0f1c430452f80a2104426184a301de1804764842b0b2a12547b084bf112a22444558195107218144608453100e09ac315877b0dd614ba460c4c3082210f471088b9867a22ce0198356915716247b0839d107220cc709881a912b01447b0881091230ffc7b2442b85e610aa437cddd0ee6176c7d1410180a2104426184a301de12547b088910202222c417410180a23d8443784110986125425180ef112218e442f858d114a20dc06c888b11e200f4080489180a2104426184a301de12547b088910822130c4458810912301447b084110986128c0778495111622442c586391de63e346ee88390c0e3b1c419489190de0e7402886390822130c25180d91ec2162c24a80ef1116224442483c78f2200f43608725078d22462c580510c721dcc3c88755187e1df436087250e0a104426184a301b20e74448887510ad224620884c30946036462981591bb23e5c16e8317016210fc7bf845307d63e345ef866d03e22182445c889075a005c0088f7c9113018c47a4875807a0f1e1e38103069a02c4221487384da0bf4163483188a620c2437c59500a2130c7f6482f897e12dc417486588a620c474f4811896e2042418c0b11c41204625f882a8f1302c4229843e8edb12dc25f88308eb712dc4794675898610442b8c0350062110a23fc4d30e8a1e7c701810598d603647044051820a0144469411584aa2fda028c571020a014433a83af07620fac2ae8069002e0f7c30a81e705a2162c7e18639073a235c3c488110a4e183440d81150eda1d6c16e82c704d211fa408c4b1118911fe3af847f11851e2631c88d7129623423b6c599103631f4738467580a20ebc03485711f86019c1d88349069619fc18583eb1842)))) (q (q (q (ReplayFast.packedGroup 6 0x235448084b50c721634059881b01b203b4472825797e6333a059c10310be24042c6863911e212d416a87910e8e02cc472825705bf2f441e3425790be240425a80b311ca102c05b86390b1a220c1358eb30df223f208ac2d50fdd02de452858d0c720452059c639096a16343aa87050f221d4c39c8773114a0b5407684c5078e220c22a84091c76185c05880b7016614a429581230ce605541898505062e0b7c17084d504ae1a6a08ac2dd0229225616a83c701da1c8a214ce9308511d7e2d88c3d0e6a01aa3aec81b10d5040e08187ea8adb183c20684db195a3142081c7f70ada040c3fd858b0fce0b543ba461784d6185c3af456d82060b5407684c510d617ec20888f50ad91d5e06c81228cbb12b43c587410eaa1e74307865b199e120416e80d904d20b222b7c4d30eaa15bc3ce8e428adf134c25687550f161e743a087570cba22542b782dd0eb91ba67c286e91965230616a8123105a01940a28c40917739fc2b6486b898a03b416a8e07094e178442c46818c1a1a02427c4b5095a230a410c63b0c72238a3a8c24518951d3e62583f11f290f0e1f484ee82070b544108563178a040c1e1874f10ba220445d88d3096e0fdc13584cb109618ec47180ed08223d8425384cf09d2116c7bf850301621d423a7c3c30ac612dc0818639109e2f141fb886b17ba132c3f380ed08221d3c253845311812f765e288c3115e1d3a435c6390f221d1c1d18bd8909f2f14427886b096e212a5e8c0d9199d0f0e2b183c290971dcc61f81948787107442587e7096a2f143e983c30fed2f2630c8e5c90970b5407684c5109623d470384a70ada13a42758275075a3f6c4164bc58b16205a5dfcdab06d923d6007801311e92a0e0918125128700ac062490788ae1f422bac6390ae923fe3048dd691f7019c20248f78152034a47ac0c5116911861a783f708c2238662a8f3c909703b426282d51095236661a88cf851a0b1a466c859094d231e00980170835208640d80ed1041212e2fd84190ada003c42541038602040a45fc06309e9206e179881a8e9f1d543a780ed098a0b5472a850302aa133c0928f711f02129245cc6370c72241a456c3e9075909663158ea30f0a02c43858259024522ae1a78c2c820303b426282d5020220a4058870b116a048c00781550ada0c4c2fd82dd094e3dec165473785aa22b2391c2d51155002e31d8bf50ebe2fb409c8529012a002a1e1c40b074611841a783f7084a0f0c3918736916f182c65d467d88ca0d3c33e8f3c8017036c35b800a915b0f1c07280e9115922d60918c59024d22c6007801706a922b671f8c350c421b02455c3c701ca0c047088ee3115316bc27745d99bba17647434897874638522edc8290de6176c13b489588163a32448c26b0c160a1a425c0c51095222e12a8310911320ec1634887910e11547f487e0910f222422c88869113233422f88ac910f115c45b48758c0a182c303888690df034414f48218c320bcc3d18c4b07e220842774863875e0fa41f58e8890b30fa427a484b85aa20b41648145024520fe164883b84e609d400c4831896e303a40dc2c90bea206a417cc230f4520b60918127010605e2414c7851bcd176e2ef85db1bb920860a685e090370bcc3f7cc410596091433447cd80d213ba3dbc2c7186e17f23d7c0b9190205723d1c2f30cd51dde19e83ac8eeb0e8c283475d839e22c239ac169065d1c9606c82c88d871e8c32c46c185da09b476746bf833a09da2f0c06502a63102283c4ad0a0d15ce3058f4e8a0f18e43c587410eea1d742698e031d7a03642f085d90ae61a040e78894892b135c22e8be8891b066464e447f81b21232081c61d04da0b54081442b8162055409143c784da0c0416443b184da0c041634195833a32ca081c2c9058e03940748c351d9d040643785d50bbe3a8a07fc0510c0203fc3bb80ff07620d2c1a483af07d60f7c08081950b2a185408189011f8619fc378824f17e2240a081c0ff075e0fac1ef81950c2a0b4c2ca810100a20e7447783c71f66132c08143c7820203fc4718101120603fc1d783eb07be04041ce861505a6228c2698caf1e421df4171847f04da22021e2c63b1975065607f8101073a205c47784b711c618ec6b14103820622a44714103897212b441440ff80a2104426180ff020611ac719851b01920ffc45c410380a2180426180ff0822128c0778f610202040c764842b112220d446084530c02130c76485891206240431b8605097e3772081c051098603fc20884a301de12547b0888a81ff01442618411094603647b081010c020e7407f83c506ba040c1688d4b0b1220d43f784b90986104448186370f221b0439288750f6d040e0288601098603fc1ae83c51ec204041ce84c30822128c06c8817032a1ebc25c89030c6e1e4436087cd0e6a20c425c863702b23ac207fc0510202040c2618411094603bc3008ec9085616542c480d91ec20e740ca80ff120e20ec431882f0c6e0f1a07fcf6101fe20d213ccf671c4103fe2618411094603bc3008ec90856162406c839d097209e42298e21087a02c41a689030c6e1e44360872501fe14041e142798c02130c76485891f1a240a081c0511ec20404261860104f20d7448088ef106a205c26184110946036408180b11c423dfc22983eb1b4a19b43018c47114509e608080511202130c20884a31ec2) (ReplayFast.packedGroup 6 0x130c7a547198e661c626eac4c51a95370e2ca8c149afb12d470d44518bea17cc0768e0705aa376a207c093081e11426b1c0ed1a230b541644d018af60eb267bc5c7065d333e05a8e9e889f10242274cc780ee056c64f8038997f284429e8a2699730e5c2214cad85a63792642cc8103c21e22640c5931bd131f62ab875c85d704dc1754b8f8b222e3a294c4c50a5131ce1698f4498e3020c7264c6b80e2370a633c4c31c69120631d848098cb04c46884c6186fe008c01c4c5997a2002a5fbc4c117ed03060198c2b0181315630c866704963e52628c477137516f630f85bd0cd122ae25d88aa86ab00cc1aa4c4d89ce147a623cdef0c5131062d78df0986f13946d24c25847e39aa611c2fb05f201aa607c16f065d2fde270851e8a0b056425c850484bf011412f4bf38be617d40574b598d661a125a0c2d902da2e5a47acb4111ea2d625f8c4b71fbd2fb60308f1497bf04a4092809f1cb12f7600c80e9107d2f4616a85d6971f16942c04b258b1e1dca50dc2670ba523fe25b8e5491f7054c16448f58caa2d5a471c2b70e45099e034826691bf017c47d48c180ca3212133c06304cd22ee2658ec891730184034875a915f171c2c048a5867a006244ac59f0e061c02435c261044121761598f12909f1714291484d8ad6074a425c349075520c626d84d711bd20965168b8d038e2dba32ec22f0cb9205e12381ba8fdf092c2df40e381c6048c0a180ae8fcb131420c80eb0fca22b425347e5898a128c07580188fab188c13785fc8f43007c01c479f8b1e07f2391c723140a2c9458d41cb833a072a3ccc2a50f2302a42fe426f84de1e423a0c02f0f291c8e3a087228f2309c400c477587c610123aec24903751d6e20285d28e8f2dc45c781c7145d1d060e481c314211ce626b84db0fc91cde22a88ae8e4b13443f4472396be2c9450d47078066031237bc6f70f3d1c1605080a30bf91b8613882a08d73060c0eb4617856e21ba2f0c59305b6175e264865085e33e9c4ef42ef85de0bc22bac417075915be2b787e08ae7116422f884c8adf115c3ea456989621dca294c0ed094d10ae030805f06150b861808ee284ef0b8c188425987fa148a0cfc2d501ca17820cdc60f18e5040e18185b10cd102ee272866c816713246fa8666801702cc00584ab0206114c0cd84b111ba104407682e11c42129c13980bd0175040e059800b096223740cf85fb001612ac08180b311e209b443d860b04d23a8c05880ed0c2e23020cfc0b30016066c17085d6833702cc00580b789762322005c0b708a602cc477863910ae163408188f1001617ec1348c0f016211644648115899610fa005c0b311de18e442b858d05aa096417088dd001623cc26d856e801702cc12c82e111ba23bc42b810311e2002c391887a801718e42c686430de61e2c3a08773099603d4305826b022a303c13b84070336067c0054259816e02cc08188f104af116446440b7816623bc31c88570b1a040c7c588f08167040c05b890108ba02cc25684b511c6095c46940b3820602dc48086090166095c41088171bb9095e08180b7120215cc17040b3820602dc48080b31206181446982d50812135c12b826d04b214a4471425984ae09b405b88d3081202cc481810312020b5407684c505920b743d0842b0e0d095e08180b71202217444081fb833a250205bc58b016d045613581fb197102de25b80b70c723f7a05bc10310be163416a80b7120a04542fd886b0eea239208ac103016e241442f858d04b218e416a82e111ca2094269856e816f040c42f858d0c720b5405b881b01b203b4472882504ad02de2b4810310be163431c8575104a17d43c5874111ca333c05b80d9022915a6081863910be16342ba882511ca0b5431c858d0f161d0405b85688aeb0964265841101da0b8470384a704d215d22b9c4cb04d217ec0768e07094e0fa42b980b10c123a8a32ec0950d71195e61e833083f7114c0fd843e8c2f0b54076875c8aeb13a42b980b1106115ce2658f7e8adf10343c88fb90e8e0b743928488820b136c08245698e4a333a295c72f0d9914a631581058ef61de43a18be7020a1222283c6050f31135626b8f2085c303b416a82c90c0210447b0886b0cc622ea16fc5891d910966059810305aa22e448288f110be235448084b50b1a09642fd82690bf209cc13688830c221d543ce82df11ca102c2838d010add0b7e441861112020b5407684c51c0e129c2678e910cae23f42cb90090eb5096608180b31172241447888d51202217c2c684b505aa1d543ce825911ca141c2b785690cb9096616a80ed05920b7432d41f3986a039436041018dc21c12059c0b30202232442b88ef0b1a18e425d8eaa820302cc16a810110360364076882103e60b7c5e2825885bf1cdc080425988c6096447f887684b3213c65c41f385aa040440d80ed109e208406c88d310a2230c2c68256820302cc16f84b50202217431c8bc51d55040605982df08c612d41708101104207cc12c88951101096623184b5178a32e20f9c4b50b1a118c0ce85da82030b5407684c5078e1354440860917c609ac3bd82590dd632cc0f9810089ab18e42c68f8a85c312d445186390b1a3aaa16fc4b710a2234c2c6863905aa15d43a382e11186135416f887089ab234c31c88510b1a212a170c2d501da0f1c2b988708167040c16a88f110be)) (q (ReplayFast.packedGroup 6 0x17442b2820d038a26442a788af93960d661ba8fc6841b17fc1b7860104c20e0c15b8c50816702cc130895d115e02cc10681ff150e09841ac83bd0bfe259a457c0b3041a07fc5438601066e02cc13088af12bb17fc15b8936915f02cc10681ff150e17fc13088af12ba257c1dd8967856e26c24afc5ff056e26d24aec5ff0bc60adc4db48af83fe17ac2ca88ae80a322b402846958056031a1acc601066f00d41ad420d84c202ba059c261041a02be2ff8fd880af17fc13082b700ae3f7c0068263015e01dc037896d19ce24da057c0af1a1a015c04f8fdf1eae25dc01086470bde1924300826304c207a405980c3024a080c60d40b3802a00341e48601018636a40bc80f5126e13e41fe803f136e1a5439783f906de0dfc1ac89b0815f019c02b809d12b2027c4b48f5712ee3f7c00986470bda096c05781531cde26f4251896d00ee0cdc4d8895d01661a0c0bf86a9130e323c13f8cbc866f180469540b39fbe096c0098057013a3d5c4bb809f12d202bc737896d00ee25640108091002a257434186890cde02cc226833701f226cc4da893706da30841018aa292bb31842e889b6816704d435b86cb1b3e0372057c5e90bde0a8c0dc81c5130d015e00986470bd217bc32485ff0bda098c12d8261056e3fa405980af12b2015c03580e302960a8c4d781b91f3a0a0c4c3405781663f7c13085ff056e3d5c4bb8fe5137617444db807b0122005400680130c02096c4af835900ad02ce1308fe9014a25540a180b292ab18045538ecc816734341e482610bfe0adc4b48fdf1fca26ec2e889b700f6024432385e90c92098c12d817902e2144407a80b3024e080c4cd8d7b191a26ba02bc3c90bfe093c2e3856512aa015c3418ecf038a31841bc898b0a9e270a02bc5ff0aca0f24354871b038a257402b83e70a9e263c1da898a80af14e42f585e911d209fc0668057027a04ec2d0850712ce0de479149678bfe22f24aec5391392265c5b0854f139d255629c895d0a9e07144aa495f9fbe0f2400a800d0026180412d824f07220d6c2e3855f03763fb44b3895f12aa14f44ae4fed838a26344c5844d076a26541f4898e9fd317fc15b89449fcb3f7c13182610ba2114c0488015001a191c7bb85230a36051c7f24d9580f636527f2c5ff0c020adc0b889b7128a03d403d86a506b626c27efc2611f893dde2ff8fdf1eee11644784fdf8bfe180422a845d11a93f6e1f7836c9f9717fc157891c9f933a0c740821e9f8f0d4c4e24fc58bfe0adc48e4a87802e00445434fbf8e7211dc4e3493986a624e239cc02f0e713ef630083529f7701ec7678c6112f53ee660d814b058d3ed604387749c5f06ec154449189223a8a54dc09d018929c65388a9a994f11a46534aa1845e19da549ce2f152529ce5398ae101f62a8254ac40d091129d607d8a7493c3278454a4fb38b2a0b4c10e4fb189ea3ebe26084a69f5b03e40ae4a6d94da32ba7d5c6390b1612fc3aa483d8c3e20f27d4c2d3040608f4166814b00d53e9e0f082d318e63e9610f8fa3810a012a7cec6011f371eec7cbc0b50f493e162ff860108ed3e061bc89cc92bb3e044af895d00f62d827c1c49d180526a603d807913513e064b085d112ad3df63058c6919653dee0ce88569ef3067430088509eef18044644f7581da2232690c0351a42069a7b9c16d0a393dc60f08e3e9ecf0e041c189c48f2701ec63047398c021e4a392c7390e4a1fca7b2c5930a5a160265bc1e103ca06920e5ccb703953d860a38141105d1ede1628dbb0f6d3d3e02282209e97180416d8dac86930d2424c83b28f330a84152814f0f3203427a2c2f306553cf6505837b169135360078d4c984b0fc46124f3b87e20fa46df48fb829a23ea0afc4ff02bd3c6e03c822500b93c5e00b800f05aa222278ac60109861942779ce891af2312a4efc4d313bd1ebe049812f0f5d3b4e26084c901e53896325864f04392e3e2658e2495cb00cc21e4aa38a5a2e3a534caa315ca29a2573c09f0146128a556c4cb08852aa62d28dbe954f19243238122954703f45344a6781fa03dc5334a9f87c20daa53cc51b01161472535ca6b01f603dc53c4a6b94d603f45734a95952a296253bca7714992a6e52f8a9f01f22ab254cca9901f22a9a54acaa901f22a6a53bca9501f22a8a534ca7701ee29a2572c0fb15c93b460ce88409d9f008401c4ebd837e06ec1498c6e9d67007401f47058e0a02fa6e3cc0d1b8d3ac604d80dc9d530b640924a7b87d229ea753c47d1d470fa47724ea188fa03ca643c229190d3a561ab8015017d33161c38cc49d230ce41e983629d1f007401c477787be1dda746c015001a0d5a745c15101a9356e03f8d5a9d0f063412081b89cff38240df80a900ca035a73ec1bf00ca0352416c82d0286048a738c3e706860db272ac33d115939361ee85a29a73165469c4e43898213842514e3b849206fa71cc0b5097a31b20d4c035035138d62fb84a3094e0d2c4564e3387d20eaa712cbe10879387637885a90afd386e2cb861499d30b5c6744e19806a229270ac14101161b9a709c10f01e5382663781bc9bef153c6a24df1803e025407b807716b303745ac8038977f3d541b68bbf002e0a4c0de4def870e359a6f6c095025a03726f4c4fd02663e226f3c0a51f0d1a9600f86a49bcb143c3ba4de3810e0f7c02580110755376e2d385809baf) (ReplayFast.packedGroup 6 0x3b665348a509b3f008c19a83db06e614e41b187170d16367c52880790071367e1b980231af62924095892d04763b626bdc07700713256095844d148a034406a8d7b1eae292a426c371192906de118884c829f318452b412b9ffa2974095814f1b3d04ae4eb812b14c606dc52681c71fbd04ae7fe8a5d2026053c52c81b7149a04ac03382350d361a1c6308a571ab30cec6ac4c8d991a2942809c07b13ad40467308a5aa01b31ec630414f9ffa29740db8a4d02564034522814f02a2050c52a8a61149208cc03f89d706f22ffa806cffd14ba0f340db8a4d02564034524807f089a29840a9814d14aa3944119900f850619da806c147083d40161ec900514b13ff67fe89d6a017071c528500587ba0f54531900514b5401e2268a44a00b0d0c7995001838e29327fec1b7149a071c2984ffb80f214c27f8c38d153d3fbe03c89d69f632a1c52a4bbf8a9e06ea298c5d114a106de095806513ae3fbc73c8e83037e292c5df8a4f04fe07246bd8a63046229445228a53051a17440db8a5d14923ec403d81410a613fbe4eb812b0a7215242a78a6314b20f6c7f78a45029e05440a18a5514c2292411b865500ee1a7a7f7c54f1fde29840a98147036e29227f7c44d14b12efe52581c91fbd20f61c68c0a836f275c03b8a55025601940db827f18f23a1c0df8a4b149e153c2a481c914b2298c52883db1c921a1c76783790ce3174452e41b793ae01dc52a8067125a06dc52581c914a2294c2e38a630ce229642a78bbe8ce304ac11b83db089a29840a685319ca219da0dbc9d700ee01940c28eeb1cf2296429c854914c60f6c5b08e4b14ad063613f81b8819706145258a451fde091c2268a6102a605f429c892d1fe219c40c68a5b0196297404681c914a1063603181b7031a063c12381530a62005c1a4883d0db212747a443498932161c1a44671949629142268a6102fa01ac1f183e914ba296c4eb80cb8672008467d86790e22032c3384ff18a92063452781851496005c7ed8a59089a112c5308a5f07e2301c332815319da34c4714808e9fdf063452781851496005c1188a631fde301c530844d14b2155c7ed4fef8462298c1128a510a9233b27f6c229046e2944531808d07ca34227f4c05714913f960448d229fbf171c5284fd980d20194329865514c213d427c851314920c3c0b04fc78482293c11d8a510492298c111806900ca02041e886a10d321c0c359859d0b4215ac329865514b6298427b847d093a291c72880e09f7332a437f827f1b810a660978131148a0a6452a4791814e1e42676c08d14ba3ec44eb81c5149a01846768a591f7206ea676c0891492275c097808d14ba01b4031805f06f211347678a610d061a2c34386970e5e39241188a5514c6199467684f49f73005c031836c9f630f2c1e68fa194b639c452c4f9d863a326a5ffc3cf17fd3e061c78a5c9e7f054c332857b1f6213da791c37906f629742878a5e9dbb04c473dc2290d2d3926117869a9c530f94332850f09e936a672d83cd1b3f0f2c1e88a5914b6298c2a38e709af7071452982911499339e19f8e48991f02940684c8d8b8e298a63eca4518a33bd45234c218392275a5f1c0d714892f1e1e88a62959f05147144acd81020fe2553c37913ad1d8612283eb0af60eb41d78017092e0d740f344d994d229340c280810e361c9c3b087130e9a0f6c1bc83f909b214e47418e79149e091c73d8a55027629140de88138522294a26cc3790ece33ec4098a5b09b2272453046df84621b7a54bc3e906912a1e1468a5294d3071c4eb49d18ace16724e4c3cd13a21d84389836306660cd44e48a5693a304ac1158081079a16742d085670ca627441b187130e520fe427c88ad09e600545238137026a2954522829901ad274619988ac93933a8c24e8499148e36dc09b8135149629545228edd05321512409c33914b60cd452b8333045602041e686a119521cbc38186dd07f2204c2ce859f0a7214f452689c914c23a8c24c8db71496391c4e7ce83149d272632a8a55048e26fe4eb89bd9cf224be0e48a4a902712dc19c8335125e162c40945458256035229fc5450a7d26d61c58f328d3b01ac620869d1b4926ce4d98a3706f22f1a4d9c37106ea28fa4d8c4670fb126be28084fb1601266e2c787b4932f226c231888e931f29a454b498b97c622124b6c97f12f60ef449847e385a63ee23d9c7b30fc525a67308acc92cf257c56783bb14b9257e1de8943876a296a028c26100a23f12106c3bd136102ce1f78c7d0aae005c1b64057879a14041bb83f880a317fc13082b7041a080c05980570bfe180412d80511336336c4ac89431eee257623a89ba928725742e88647136e01ec4a18e6b0a35257627c802107920ff44db807b1b2a250c4dd49559f0227424a1c511137a0f3c4a1868312b9250e4de813d0d2e11341178231136626bc4df83ef1cdd01464af820d00ae191c300825b04c2250c7f4895500a2148c694851c80a3180402b820d0bfe25b4059895f09f2080c32382630b2a174428f8ce112b204bc79f80771d9e1a24365815d01ea01424afcf77137617fc300847492bb18047678c6106de0d4c4d840518bd618046e4804b136200442e885c7136e160402883b513690836130895d041a098c13081e90d2203d42ff8601056e030c7f480fd01f625b47d08968841b02cc2ff860106de))) (q (q (ReplayFast.packedGroup 6 0x4bc5308a4907da39bc80540cd82ae291402a8481149a294c1418a5513ae0a14066853904fe1aec095852514d2294468f831d14ba0c2c80986530a8e1a7c5314525847a402a240c54f01990a16066828514ba0f442a38a62850b00541e48d5e829f055c522812b029d033600a80cd06d9053e6bc808d14aa34241418a4c819b0f8452e901302ae29141e483ed14c204f435d86970d060054224836914be0e2452b8c6113ad015602a83ed14c2055c52283c9027a0f8452e90130157024435d867680ab00541b280ab0d5a1a244eb8055149a0334528838f14ba3fbc6308df714ad0336009812b050a08ec240405593ae02ac3568689038e03345288055050903361c7838b029e2972055c52514aa033402c828514a2275c8008247015503360ab8a4501220332292c157148a024409d80cc850b055c52286bb002a149411d823d0472293452a8a4f02760a1434d90131abe2972292c157148a1aec048812b00d601b40448a49025e19da055c12b00d6055c5228013125a04f4097813514c229245238dc50156154c0dd44818d56298c2ab81ba831b08ec009818c850b1b446a18a7e850309fc0de415782ae0a0452880a5047a08e405382ce850329a45268a5305223ff20e8c5391ce1055e09581d100d601b40ab8a550ab229340528a470152029c35d8015125a0a0452c8c1106de0e2c1c78a5714ba275c01181c714a62944147831d1cde10ac524812d1af63d0c3418a610d2e19945e3428182560744035806d02ae29542ac8a4d014a291c35d8091002a0a04531853d14d20f6c5288e6f011a275c5248a5d025a294c02e8ca90cf20a3c18e86b70e9a296c21580e10ca611f42d1856707650a062ac8a4d0b8e3b620f3c3e914b507460e881d7a02629747fd89d683a3055c52a81d114a60a3c2a241d18792156452680a5148e1aec02e8ca90d6e1d340e88a6303ae0f9c1f48a590a7a274407f41d7814a291c35d83c90ab2293402e86b703a2298c34d87130122296c7708a6107da0f8c52c8a5d0a7a33ec4eb41d18122075a0abc0a5148e02440ab85510d6e07440ebc3f107d63cfc53041d182ae02a4053892d0a7e04ac03585510d6e055c0bf80a5148e04dc2ac8a4d0122005438f881303a2296c3a58c0908fa03820e8c01502ae204c7ed8a5902fe029452386bb026e156452680a7015204ac035871f0d421c8465486dd0aa21bf435b82dd0122004c49683390af2079c2df8a4f0ca6197c0c182eb03a217f40eb80e1050a0a04292858d090115e6095892d0ace0e9423e8cb70bfa15e435c4cb78cbe13da409c15702fe02945238559149a0054095806b0e3e154435b809114c23cfc52383ad0e97159c2bd86b98d72293a38fc71f14c20f647ed8a588e3f04ac7ed8a59079a297438f83d314b51c7e20188ad0b4e13d22a8c15702fe029452381370152029c35d892d00ba1c7c1e683cb14b2296c2a88e708e3f005405380a902ae029452381370d761564526817f00ba04ac38f8a6114ba346476c471f925a0f3c1ec8a590aa23e04776417f825601b4809806b07ca29720abc0a5148e04dc16e8559149a029c35d8091002604ac531817f00da404c0358a5d07c20f8c1ef8a5914c2296c29e86550906055c3b1871f1c9a33bc2b381e7149d055e8098a5d07c629841ef8a5b0906015435b874b01ba137407a84f902ae304c524417f94c6204c0528a470d7604dc2ac8a4d1a2632a43a686d3002a05fc5308cb70a7a29647388369139e296c1c58e5f14b932de32a82dd0ab2293405380a50d76004c0958e4d0ace079c5278d9714fd05fe68980151ade29647458559149a14f40528a470d7604dc65486d305ba0034009827f14fe06c4527817f1df232dc5254d1387b60f5c7d048138256204c31180d49027029416e80a9014e004c49685fd0a5a0b3c0f3cef703cd15664098d128aa7154c2ac85fc9ffb04ac06a4fb1802606ea689c01303711aee35d82230026344c0dc4f3f9dc2296a689c6bb1a26298c11b8fb09a271aec11180131a25309e77b8c35059d1aee111801302562934113822d14a2293c61386bb1a1a079a35dca4d045a293c1198a550586309c11a8a6302561aec53086651e7e106427b46bb949a08b4527823514c615ec52d8567046629541618a47044e294461389d71cde292402d8091002a120c77086b50d761a1c39083a500060ce452c8f3306de35ea613ca4d046a298c1f58a5b07de296419c83f114c208b4527822714a208cc52a805b01220054006883b05860ae452384831dc21ad435d8721074a159c6138a4b02fe19cc01089d69fbf04fc2a2828f14a931f609e813918f93d0e1e79013201933b600b8e7106d233b452d4e8182662ffa676c38b1cc1273e1c78d5c937b0c2c32985a08d570f441ed8a5d1a3e2962354ca51049215244de40078276404c35586af0d061a1c38786a9019a001c6288a63016629641e687671c9214e44e746afa02624b46308a57067e00e41b7837914b2153c1b446ab8276404c00180010042033452586af0d563a0438b85390ece29642ab8a6318a30f4411b869a8693295409d8a45026e314214ec12b01a100de1f485c714c6296452b812b125a275c7ef85390a7a2934740823b1a123d0c52580371d063d640dd8a4f0026005c6768349053a29127efc3cd20262d82652c23f1949367e6cf8a4d0ba2) (ReplayFast.packedGroup 6 0x296c52c8a5d000e04ac0c18d091499060e1d989d719f61c4464c8183045a19e42e38a63069206dc11e8ce489030a0c5f14201879a404c529831d14aa0d241418e490da229fa0f3c007025634245268a5913ae29740e28a4b0b9a24b40f386510416068a0f3c9d7192a29841e69013076612445b08a5682ef08e4783400794b20ecc4eb83c90402192c32780070902171c2e88a6314ba079c5268fc90abe05dc52d83e9192a29820bbc9d706f2404c0958cfb0e261ca41fc83b509f2295c1a984370996297c0bb8fe883cf07a41e489d7038a292c0ff8a4f192a060c0f3448184c2001e1d985c714c6275c2e88a5d06f2404c13383c9090229340d18a4b14a60ca418e8a4914aa001c0988e87149e3b3c3438e488903275c1bc83c9046a294c194831d14922954098867914b60fa4530877f0caa33f4396420194b224b410082670b9a1202100c5cd03d20ecc1e489d7125a171c53186510402082c5278a4b030232540f3c6df14c215ac0f344819b32294a1d9c6710b8e298c1d98a4d0a7a296429c84811c62296c1da8c7714ad12061c7838b14ae14e4738895f14b9107e1c58a5713ae31f47a143b38a7204ac11d806b0b9a0ecc13382d31f910ece7ac8e831c7d0d1e63781ba85d708ac34d429d879a0dc467c429999da2efa140c3ed05020db2142d013048e092452a8a6302763142140c33b0686404200dca530036294411d829900ee09fc0958291000e291452e8281154239446948d1f164d0a06046812b0792342200dc22f053201dc13f80090392292c7dc818507920a1400d80390502295c01a829c80370f24004801b0046295c14ec8a51bee296c1e98a58850b1a0c37d8dc085030dbc1ba900514b229842a78d6c83573d640468a5d031b294c003c27f05220a34149828b148a001c52a415781b6053e52f8f530522112c52240eb871e38c46d383470b9615fa070c33b136902b6004829c815704cc5ea4055811a329201bc12b006e08fc68c403793ae29440e386a91499002600a805514b200dc523800907920f641e98a6101c2296a004c0ad149a0634530805514b2055c522812b0896297c00490131fde02ac52e8a5100d2143c0a7823f047213bc5318a4f0a7a29fc38e82ea8013015452c8157148a112c52f80ad149a06345308037148e0024097813b1492295428889d701d6071c5288e6b06423ba2075c51100c201a46988c0305f203ac7c94009815a29340d58a55001208f476c4009815a29340048a5304fe06ac52a818d14c21aec09586a10e0606bc5348a511f3a0c744de8a62801306ac52a805514b2055c522844b14be0634530812b0012298c7148281180e171c04741ab82ae29140568a4d0d7602448074009835602b4526818d14c200dc523805514b21aec29e869b0e261b4453481b114a200246948363154e29720d5c1ab14a202b406d41ab815a293402a8a590d7608fc11c8a63149e14f40d58a7e815b063453080ad0482293c1248a630d7608ec5288fef02ae29141238a5502761a8439082eb0d2e1b14034812b050a2924187813b09de13e40b042eb806e291c02a8a5908fa12746778a5a850b02b41208a4f0d7608ec5288fef02ae29141238a5502761a84390824914c601a40c68a61006e291c02a8a590896297c28881d71806296c23e8cee815b00dc52380ad002a0034009892d037206ec2a187d485030fc43328d3083af0fa47c1417f87d2038624e83aa815704ac036901300d60f8c52e403781c202ac5318037149a055c522813500aa296435d8091025608fc0bf81d700d6023452e83cd14a6113433b8a6104fe0a0c7ce8a5483af02ac5318157148a015452c83f1083d063602a8a5902ae401a070ca51006e036e5348a4c815700dc5268157148a036c0708a511fde02ac4eb82830a4a2952070c0db00d2015452c8037149a055c5228135012204ac11c823d149e2954141844d0896328c0558a6114be1b3c80986b314ba36cc07040db80aa29640ab8a450256036c01b8a4d1db2055c5228037149a02ac529828314aa015452c83db026a1aec654874d031a14f40958f308157015452c83db02ae291409a80aa831b015452c83db02ae291409a86bb012209fc33b805514b2055c522812b01b701b4809806b14ba0f8c20f4037802600dc06d8fef1e82294206dc03701b6004c0c68241048e08ec5278a5514a20a04142418d806e3ec206dc05514b204ac1ed83d9079a298c5308a5d0492346435489d6806f004c01b8247150e06e2066c6650db100de0eb853914aa150c2a480cd00aa296453183db02ae03645f98a45026a1aec00a800d002604ac4968ca90d421a5c37f87170d8a11342258a6114be063406d8a511a3232f452e82710faa0a8c4eb8be10c6633ec23b8a5b072e00da06dc53914aa15245318543019a015452c83db00aa29640ab8a45026a024435d844b14be11345308ca90dfe1a643598c6505ce036c524830d01ea34d2142c05514b2055c522813501221aec2258a5f089a298465486ff0d321acc6c08d3f01ea31941868d351491063609a824104763f1c5278a5114ba3f6417540cd80aa296453183db02ae291409a86bb01220054009812b04fe06345288fef03723a1c34c8ca900d2293c359874d01c211f42c383b314b615ac77085a31b62298202ac9d700aa055c5228481149a0a0c52a80cd027a)) (q (ReplayFast.packedGroup 6 0x3d42368ced7190610fa367c4c905b238f40eb46bb8992310a244c40b1d32122405887568d7313247b9403787ca00da357c66d0b920cba356c74d0b391aae3008e368d530c1c77141b5836a2f2a33ac6751a591a962708e88836f0b5c0db46a188ea0ffc23b467988be11643e746778e6e241c3ec42a58a321e1a062c033087230ac06242a385460a9412383468ce3091c0e0465385e615362a687a28b770b447a245a3896a3e3a2c6c2d50251161e61e80048af3068c0d3859519b915ae69d8d6a8ab31704764455781da13da2a9c12f02b9154630f84e50b76199a2a6c32d0656309433445459b560d922a1c0611b1514c63d680b50fb91496041804e89b312f47cc44818b4e3d6a23cc3811bd2327c6bd442d812a1a9220fc1250056048a093c031005a049a1e1c4850fde0b1a1d9c58b1205063616b818c86bf00ac3cd43499b560da2175c7ff0986131c3928d1b0fd10a862c78852853b20c447c429981da3c2458b8ea885270a4c14c89fb038a2c1214cc1c9038627e2149cafb13ee071c57c42898b2a3afa142c4ed02a61be210fc59303c20b4c10f4283911a38fc17680a51d060aa2140c5ab1ae9095e00a8011017d09061f48e68846b1934195422d83ce089e3f884550fc108060a683c283cf117412b41d785b2382a0dbc261065506d64d9837f147506c630e8ef505450416206810482ef0b540bb41ab851211243b241779c0e05dc294418d8b2a3c520bbc8fb10b1053e0a984f48257164c0f0858481970b543008dac815b17e42f882a080b70f3c09f8696806f092c7364009813e384a003c07d05d5001616c832e800701fc6ce40018002000c5268227046a3232001c00100b6275c095800314aa08a47f68a5114ba06340d54001800e00046d48001006e001c047800514b600240a7400587ae0f5400240378002002452c800700c60184095808d0d56297453183cb14b60d0c6ab4009879a0f6c1ec8a5d000b298c01b8a60800300140008a4d00072a1c056800700c2275c0dc81bf0a9e032c52c4001815a2914003806d00c6275c0e38a51011a022452e8a49025e1a5c34d86830e2631840048a570006000433b81af0ece356452c4009800e01b403189d718c200e452b838306f2297c6e58a58800b02b4522800700da018c4eb8a55027605dc528808d14ba00245268283000900260bb8a51001229540d5c9d71962292c0108007035602b4522808d14ba04ec0368cbd1d0e063c527854d1c921a1c35741778012275c0e481c702ee292c0c28a4c82ef001c03089d7038e06e4526400994aa05dc0048a4c830714440eb400984fe02b4522813b000e01b403089d70d361c4c0d881830012294452b81c914963bac73c8a590a720a720d8c00700da297472d808d149231945284009801224b40c18a5114a60a2c14981b11842292a0d8c18519cd060e0c689d682ef09fc0568a4514aa04ec003806d00c6275c0e38a51011a2974002c6970d3619dc34186d10002001463080390362295c1bc85391a8a29620abc36f1815053e52c80db871e302a00dc5471cc9001e00380db000e3fbc4eb817704460924120824714c6293c52a815714ba0f440c18a5906f20724525818509b2006c29c85a10b3a19542b58a6114b6392c4e4884d14ad006e4eb8007030629640e48a4b0036294c0a786330ac9060e00d815714ba05dc0348df70a9e295c71889428037001c0bb822302ae29740c18a59036a006a0c1c54f083e0a04530401b94ae275c0038a5302ee09241208a4f048e29540e48a4b02ae2974034835f066a0e6c0c18f5300360a441498a49148a113453086691a61060e4eb8009025614e43b380d10e260a14522415782ee0924531800713ae060c0e48a4b14a60e3c1cc839514b2297c52b8d9f02ad060e0c18cf514b106d64eb81c914960614725418393ae060c00381b51ea624ba0dac9d7030605dc1208a4f048e2954003801b149207245258a5302ae18cc28c8478830705dc1248a630482091c52a8223000e06d40db8a5b03ce295c19a818283cf2a8c3bb41b794c60ce40c1c53907b63fbc4eb8009025607245258e4b14ae0dd41b1871301a21a6c09d8a4482ef001c7f789d7025624b40bb8a5d0dce296c0c18a5907a60ce40e485c51496294c5318e79192631e4148828b052608ac29c854314aa29142fe813b0d361c4c1b1844d06de0dec1ba8a6114be295c79186330859060e0bb8a5d025634720bbc00713ae04ac0c18a59079a05dc29c854914c608ac0e48a4b14a613646498c790522168452a8a450caa04ec530867914b60fa40354177937e001e52880070a6229740bb8a4d0476060e2a7829882ef14c452e8a510256060c0bb83d114c608fc035417794a20ecc0bb8a4f045a14c452e9013036e1a6c3688a7f04fe060c004812b00d608f42408a54836f060c528812b069208f4035418382ee293c1168a530a6229748098a51000e0ecc1e483ed07ce0fbc5308a5b14c6060c7ef813d1489060e2b58e9c82ef275c52981c5149614c452e901314a2001c0958d0f02ee3d341f683ef06520c7452b8a6114c6292452a837f046a04c45ff40078ba2001c4eb812b14ba079c52d8183149e34245268e611e9a0714525418394b20ecc4eb8a5d03ce296c67d87150da6060c0db8a4d045a29fc100867904fe151452241b7800e04ac684418383ce) (ReplayFast.packedGroup 6 0x303e3328c0e8817102c74d40b7896e02da40fc4bf103d34d6159832a900b12fc4024d1982ce346234fc3dd0d3d201625b88049a5f12fc4034d099a120862696c083043917662588826884b10942ec486d8d761d045a045dd896221b2212c5dd08491f3603287cc9a3f00b401881289a3b0c1c2d88ee29a37131c03383f11fe93466271851e9a271eb40ac87ec9a13350410e4c5b84763af24a5c6210612316a1d1c58b0746252a660ccc115f13406260865082c73a0c73c821881cf058c16c84c501ce363c7544cfd8bee1282360cc350d8122fe02f88be8d83223407786c099f70c241838cec99f318042fe4cef8c0210442fe4ced87f610040354ce7860e01aa17ec2fd05fe01aa672c4f5029a129a66ec06b1da637ca522c219148a0872619c05111812b96572843e895b181425684d3186519d6208867499a3054c0354cc19bd63c2265bcec307e23d6a37dc4ad0df532c613682ed1fa62232653c26d0602384415484e71dea034416780131df1329622c87da994709b416a83c70602325e77a82a8992b0c0457c44d585ba135233ac6010ce9016e114805a992718dc31c890284f7102405a827b084d32460ac84d7095d32161698c84891b09ac2464c8d85ae315a63ec2b30d9d31be0b680048d9f05b436786b88b6b16cc2da806a981330246df43198c02131c2358c010b820c64192884f909e312a2e0cc011a9635442e08c491d9531961368151029a309c1544c619fa20aa25e1c5a70b22377c69785f50be22f0c1644a8b99d2169c6978c050c2922ee30088ba8e331bfc30084cb15150a1676382850e312cbe26784ae8df7117437d49f98aee13844fc4a8b85aa2cba01bc0370ccd1cde5738736842304a401782109513318454583b9076a2a22545cba3077a2a2a630ca8d176e0eec5d24c5b89ce19aa629c619006e3a22628c02f06ad20b677a882c981f139c6178c0f1881067e17982d10ebe058c674819e988713a43364c2f84ca30ba05dc26504ba059c62080bb00d50a0e3b08621111a3b0c14184e701e530be61e8c41017522a617988a90f451d862708760985b169c0f08c2c9837169c64081e10bf217c46c68c1b0402199a454c8a90cd130b64178666984b13847084c219a76320237dc4d10df515d62708e430aea1292604cc0b0ab52ffe6fd8bc68aef169c2708bc70aee34bc2f988590586390a5f9c39d107d29a661b8dd31fa923a60428124905f3634417885890531644296883f1e762ff41d5801711d11e261698a688c7f07843c4812a8c7b18fc31e8c530e1620a25f1c2d51e052f762d3866d0cce17cc2f484a30576315a2bbc4c109c217dc2f884a10aee2f1a5eac5931bf11416629850517970b742678d2e978f13843334bc3840215fa417c5331c651d863d185e90be60bcc33682d11ed220bc260876109412f06270851c977f164c3284acf86422b3a3c8c79101a12e1616c8c9696c32d5c52181c51709245e0e18916967b17346cc4a0b942e282c0e18a1e965f315c0054b278b26160258bc89f00992c162608c5695f7130c70f4ad7838a2b5a57cc2d51e392aae23e83aa955311f406e45698c7615a2257c45d0df512262578488954f04cc0ae470788721c1a549ca9316692a8630d8634952714f459e4a87898e146a53fcb2f141e071c5914a7d83922862539c4c7194d293e2fd8a4f03ca0b32534c5931c1a383a532c41117c9298e16285fc8ca70b443294a618996111252fc3011bbd296e52d8a9294bb297407d80f91555297600080f714f9296e53980fd01ee299252cc4c1098e106a52bc03d0001295624c83e91095294e16982c694a3131c2224a4f8832105c00c4a4d8cd213da525c3d107f1292629181470a3500de335851d006e146a523c12b07d63202522c02d034d28e620185d2946b164c29a81df0b011e3e16981e10f1d28ce1f58d0093f70b4416349f981fe21324fbc669184a19aa4ebc2250d3527462c7885e9393138476347199e7613ba1c2c457185a1c641c249bf80c6019c0b849bd8b4e199a4dac66b0ea6133c28244b9807612e24d9c3eb07550c4e1898cc1195d031e00a8011018d257e28e81430fc329e40b8851c85471f8405a87b0846717e4151422f846608bc5ae427b9d2609ea475c0a719a120c641888ea8e9704b43a54037811600da174c13f05d10a0e138828292a304b46f84479804611e202bc07f00ad250e3078eae8e6b0b6439a492f8b22387225ac0130969097e16c825e897312e46ec47158bd61c52496c50b1f69241e0c581a891f301bc74748a584c234e2435c0f71bd921662c88dda8cf3165433c484d898637f241fc5911551206e0438dc8902713246fa480385aa2f723f2c4bd12a112d600687e488c312d4230467985ae21aa2b7c6790add1ffe168881a8fe312f440146e5898a1b92221c33b068a110a3f4c2d1107d1f560d181a7030e38923e7c0831b911e6e1c38d528eef020c7964201893a08023abc03118b51d2e0388fac8e6f02fc061803318cd1cb60f68eb28e4300bc19e835685d308dc174471f8296394a34fc13f0caa1a7a0dac1b513660dec1bb8373146906d60da871f07020df451c471f97820e0c51941b5836a2f0a38ecf19175d1c5e263846b0a351c562f885f90691091e12381be8e230cec64846ff8b2a3d2a37dcc2f1e551b7e2748da48da711ac068809d0152))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1dec375858f1f9e06546d442df90a22004667884081cf039c43a8ac681cf0b7c0738875195e1dec3758601076e0a6416c8c690f6a06546c08fce98d3315c5e24ac7910a31a443043b78956132c26183b6912720443aa43b79f9e0a842c78fcf195e1e0c3a9877b0e86200442b88411e3e11742568e23076e03dc70142df8ff6039c26386010c4a224c14cc2df0531224e63e85648533350c7e740e7853221d444980e68ab30b6469a448981da1b9474984cf0bde3c8416e8d1081cf0a64244862513362b1c0058e5101ce1562728c0b71f16302631d88e68ab30b641598558958f0a6433dc0b713363f3a295c52b0efd039e2c880e68ab30cac123872281cf09940738e93187a0a042f58e50891321d4449867b1d0a3e3446b86ed10710a6643a862505320acc2ac81d705ba1b3c22984c902da0b6431286270ef6159424484cf07fe3d8a244c7430e663c8446b848911cd156618a855894970cb40b38c3c8ab3266c1f9cfcf0ff50a6631284c105660fcc16c816d01ce075c5c2823d05323c240768fdd1e92107c41d43f3994a18942b283ff14962b1c1f9851109be0acc168865687e7130431282b30aca0ffc5258ac70a3e05bc1c88c091d3212841f985ed0ab13a661d380fe98130b4461e82ef06552b1e061862505662b1a449c8930c521dec37581951812215a749c2d91e052b1e7668ac69d0b37042c788570fe22002736c2d5076139a660c8f6c94bf188452f4e6185ba093c79c4c9784da325c1644e5f963a285450442338bee08ca14fce3f111a3a0c7e8829e9cb73ebc72a84a28dc31b84670829e9ca30e9c2bf4dfd872e37f2357c3fd0d5d10a605a8429199d31a66348194971b06740ca88050bb52ce659c8a2d03922e326f8c1671be139360b782809c7b193c1104e379b3200bc10f4daf829a01aa6d2c19d1ef931866308ef6919f3a0c4674ced8b1e2102673c0451fad310e2e281b4985b28e40354c0988c62142184c30919cd193632685d307fe159250ec3e507c619b22e1cc3d0b86310a50acb1d142a070c50e41f78a5a3022080c1f70202222a331c5950cc619945344a9983c238dc61647e38fc603ca2dccc0d1b5d16de2dc85b700d500167ac80048b4716542d1475b8b5a157c3ad4a8b8b223a122dec2f90b7929ae54585a710b30be417d8ced0c2906460de8e870322216245ecdf5117919c61f58666800329ac54c8000838307043388da49c6f17c442c4e319fee147a714c5810b0614cc1d54e259b3200ac10f4b7796ee0b2270fc2810b0138762c7886086170b1c1858e13858e052c1664e0d80d20702705c84d0e491b460a186d09bfb0e542914dfb80d23f9a6fbcfa5043137d61a788d49b83163c4284d8985022882466c45b0f791f2e68987ca90632334251429d853a13444184b79869e232250bca1716f1308e6c48522818310e4060479f807a1e7a533ca6713b12b2e1c089d892d306bc3d6496792ce25a45654c1589960d4a357cc230d5d299e52d81c514cd2dde77a829e964337045904a7d94fa28425b1cc130f0d2cb62638c14942728541b98a12942f2cb450b838116ed2cb61c1837d14252c865d88f29145929f65b4837916d9288669d8580941b29f45108a0d038e2cb253ecb6314fa2c826f9ca0d16a20de45a54df182de31026f6c35303692de65bc8a189bd72cd41bc8b3696f32de41bf8b809bb70be434e4b7b96f6285c1bb8a1496f70dec1c18b7a9ba7374c50c4dd994322df41bc8b808a97152c2a24b939726071c6e9cb7906ea2df26e2c06100ca05ca6d9c01f003a00024f9c07702c1241647284db12091c7638e8db313e628aa6e0cdc114560ddc5134dc186f63c9a6dfcd6d1cca3a222bac4c10ae936ce7888371144936c67878bbc9b5b2cdc51581c516d90e161a783849aab3f3450144b3896e12ca524ca491aa936a625d88708bbb12ec2ee4da5849219a2449c89310e12f062608bc09b1712dc65d45a39a1a3d3c03544b391ba12cc41544218b16168a15ac7f70f7e0ad46528421056a182c314877b0dd61df42298bc51d3e15a405887c59c421f9a210c4210c1618a43bd8fab0f55108615a87c50c1618a43bd86eb1d3e18e43ed84210b1622da3e2cda51ae90ad63fb82b50f7d1e9e3d387c493fb3d6471d85d2929f3d640df8e3b11710c5e0e38b86856b182c31282b50c4e1dec37587c91b16253c30586270ef61bac18b81950f690c5e3008317098e0d7218bc60b0c4e1dec3758cb30f0a1c2c0ba8d19062e07244fe4d8b9b52182c31c858b1b1637726d4c60b0c4e1dec375826b0dfe1afc3da4da585b6363a212c58f09760d3c2124d9f8a863732071c0d301aa029c0714d198f563fcc3e44c65868a10f2525c4c11a3123ae17f8c648f6f0204525472d80de1cb20afc07f02bd18fe169863e896b005425a460f852a23aa0d5c60f03550aae16187b683630aac0d8475f85b21d7a14cc4c50531367603e8edc800704cc0014d998b263e9a0afc13302bd365e0a08dcc9b1f16543554d8d82ca048a6c5c4bb0fb5360625b887a86070c14181806a98fb11a463e4d7588ba1faa6b5c4bf1071039e02f80e69abf034c65a84151ea1176625f85d8903f12ec40f4d43897e1eaa69fc7fb0f7e0b8c3e44d3986a200c42224ae38c16181c43f4a778b1623ba53ac0ff0949299e53b8a6714ea2b8a40ac4bb1029) (ReplayFast.packedGroup 6 0x1b02413ccb9087d0f665b483d916e116fe2bd85be8d9f114c367822c902f2a7c1b58e651435203652e8aeb14ba29bc54e4803902e1d7462547ff800229c41b989e08fc7373411047b99d06205c16347b184ae3bba3cccd2d1a111e2e30e8f5c8ee71ee406182a3009e295c3d8475f8c6e302239bc1bb118e0d1a14fc29f0c4632c2221c257088506c613682ed03622232376c0bd06a22ab2360c5f70bf61e6235fc35708811af61368cac8c7b188431e44f587fa13d42e946af84da0c04656469f935e2d4a338c5911c3d16ce7b285850b66212a320c06500ce16fa31ec3011ebd17961b28d5d07da3d8a26fc2410ce113561f683ef0cd912e604e8a82833f067c4e6448d802e3eda20fc0ed098a381c20f8a4e87670ecc40143f384262f7a1e2c1a301cd0ece0f288888627059c726425f8c16123409541ab8062307405f412b825606ac4088609197618e43fb825f14be06ac095881107e5097e0d5881101ce0ad425c825f062618dc31d88dd104e239c0ac845d0c7a2f2c25743138c1220440958cba84bf039c30481ab102204ac312825f056205d468c896e84bf1dcc7558bf11bba30fc464886510f506ae6a181ab0256182465d863b07e630943f341ab8356039c12f84bf02560c4c07382b5116e18ec3fd85770fcd0c4e30482b5110a15dc1e2887684bf06ac25f812b1f9d06ae25c8d43100e09ac07382b5025606ac41c88b70c7615dc41341ab8c6e3e3417181ab0f15087e2638c56825704ac2c7858b0c82039c10f825f062613541d9883514ee0c040ac8b2f1c01135613686af054231cc65681e71cc10c4e45188491836229a12fc0e704da097c2c48caf0f0a1c2c26a869f106a0c4c53b44d58c821794648885684bf228c424889b09aa32b210fc58b043e16245e2883519560b4c35588d2843f04ac12f899a83572f9c37a81aa83f31174282412b8256039c15a82a1133504ae07384b90c120ad426f812b03ce18ac3bc87830f0a2f9c3a9870b0d7a38e410f88c903f2141446b46bd9056201c0fc8c1b107104ae07384df056a0b4c09544df8bca32ac6e044b981ce1f22189c26d0625087e43887f110f504ae639812b00a22c12095c21f1b3217e4008812a862705641698605195e0c4c462877b05ba093c35e8ef70442036425c425f84da087e10f8d991c1e32b4639825f001a052c0798ed3148e137c1d38cfc8d5f297c70e45c38c42252c2d385c28d3f32b45748c728b8734742e186668cf711f45fe46798b1e215a32bcdc9073519363ed834f0fa517962c788008b9f10fc5728e950879170e2ca8a68874718e41d145c18bfe17022d2c5a5105116ee2648d8c89eb018c68d44898982148a23fc2370d3d0b7e03f8e808557188465142858b220a1213dc4bd04f50a0e11e8ace84bf02147d441d989861cdc710419f86ea271a073c0e703b2097c65b8f5b0902067c761425f81ce076431282830b2a098412f855905f60be4620869d10b2187c2b2428383b20a0c005828301ce076417982d917850a0e07381d905060bdc7ad8cb712961d7a141c0e703b2189414182d9181e0aaa141c28305f605b416c82ab09ca0acc32b42ab82da0b647b184030d5d0a0e37c8282846b119437641d981ce08d4452867905e607646748f611b9a16bc50e8614850719b427284e7187a193469a423581ce0a0c11a8ec31eb6188431282d11c7e2234155860103ce030c7668475129908d614180e705e60b44408862517861be45e287ff15c611fc11a82de88ff2b8c4108cba846b180417982d101de130c78a85c3056608d216fc1e70c4e1dec3758b8d05bd0a0e31280e705a20bcc37c828308fe30bc03382b3149511fe15985ba81cf039c3fd42f58c0212da0b7c815197503c649489ab03922602073c16f01ce1654078826109121c6463987eb0fce1fdc44b87da854307846cc8e371c4a00340088afb025617e43f18e0e825704ac52383aa82df05bc0738625114a19e417a82b303b20a8217acf13036e304c0418ec085430bb44468ce91826365a0b7c0e7114a19e413085950c4a076415082b305da22346748777028205bc6e6800d1b7a1bc4079835d09be17b425042a19e2606dc0b38dcd05ba0ff470d877083e718040f9427991f613d2121c9df1c0a12b2078c8a504c20b5c0788c6f05ba090c17a8f210b46133c1fe8f6284d3165c64241f38b262cb2078c16d0c4a2172073c7fb01ce09e431187b501e207cc40640f18f6a188c657877b0e861bac30286370cf60a8465d85d90d7e09a46778e3f111a03c429686c08543188c3208bc50a5a20fc1ce86bf0bca09a4677888d08fe0a820f9c60105b2132c62b8e3f111a03a40f9427981ce1ed442982790532173c38c427981ce1ed44298caf0ef61bac30286370532163c4498cbb08d217640ce827890a719ec406c58f1f9e3dd440a467b8c0a18dc18a858f1975173e0b68a72853318942b241d788ce135c62740e78b9e075c14c80e6896f132c62b4299853232bc3bd86eb0c0a18dc25b858f1b163dec659887a896f215c25b884110ae32bc3be8637116e0b443008bc518d214b441f85a51546130c1ce8bfd1d0e214c406855a8b9f0a640eb867a876f173445d41d783ae0a664428da510c1075e1db862505320acc36781d7170a114c2e74299898e180414c45cf85ba141c26788bb0b9e3d8a1dbc7b5195e)) (q (ReplayFast.packedGroup 6 0x2db41e7865500da364c32a88f88ec701cc5b6876316be02143b9c3b915091d8e0398b6d04562dcc0708eb48e0301cc5b68b71079e1c04542808501062d7c3b18b0700e62db4001c0030e4d1d8e32a8073159a2db2380c07316da2dc4031870115b20ef45b384491b962dba380c07316da2dc41e7806d00c601843808b071fca2d7c3b187658f1a3bd457847638caa01cc5b687270f6e0ef45b980e116cd1c060398b6d16e2000c380473587722daa380c65500da1a0c7478a108cab01cc5b6806306de19545b7837d06ee2d9c6618b688cab195403187011b962d9a380c07316da0dfc50846ab877a2a1232bc3b516d519560398a7c8a7f15ec15f8a970a7e3b9a2c3c36f00350f6e1c0837b16ce03845b4408d81ea03e4578809f1e6d01ce03985c516e501ce5088087150a007403685870cae3ae401c865716d20f6c0398b71011a2d7c115808b160e01b434186550d2e04b457846578cae2dbc2c38b67010e2a141c6870080e7022c5838133010e2a141ee808d16be195c5b7858716ce01cc34383990d561c0e75c870198161bf61dd8b6a8d5723e450846578b0e2d9c0468b5f045628440438a85003a022c583806d070235ec341865716e20f7409986968caf01b40468087150a022c583858716ce284400e83811af61a2436586850d1e1a1c5af8063130e195457880f9025a0eec396815b00e62dac5ae830f07b629545b28b69057e0d0c1c78c108cab1a1434786830b0e2d9c0468b5f045628440438a8501162c1c03686551b3a1a5c5b2812f15b20eec5b58de701ea1cb41618b5c8cab0f6c1eb8b691db62daa2c3c08d16be08ac5088087150a00740458b0700da33145b483db0caa2dbc1bd8d7b0d06161c34b4655998a2da41ed808d16be08ac0438a8501162c1c03683930caa1a643478723006a0d5c63a81e918d6031455d465581162c1c2c3c12d025e15f65788ef515b1073e3938efa82030b5413680ed15f20b3416e81cf0201149607687888903394c7b68a4c87e70b6c62b42ab8602188473682ab1bbe30d21d3c22505bd0c6e03b8c8886270fcc0d142ed9bda1f4a174cb811732071c51f416782ce1f4c0b3801b150e37b20b3c521150e146c26482e905da0c6c327864b0626171c11087990ac6157c1228e831b9a059c47143138a3613042908a8709920ba4176839b17fa1494061812b0ac60c4a18dc0c30256018c1f783eb0ac6195c189c2a312cd0bb628d852109921f3c54380c305d204ac327864b0b8e08842b180e105461d645598ab5088e2ada174ca87091a157c19b8fdb07350b9e00f8d94853f11bc629429d87c633420f2c00f1b3505a65bd8dd8821b11f427640ef8c9e0c6c28f40ad9ee2068c07381691c7e078c44682d105da1644056857b05ce09b461e80ef09020ba40868f71034607940d8830d0eb20c4c14f8b5b074e1aac14e43a781860a8c55c431392f2194424b890516850b9e2e98e15065d0a7e2b3827f05ce0a7a174c2d111f613cc61e8c2c85cf08dc1ee8cf10caa225214fc2370ace09fc4c18651092e3f4456a813b05ce1c04381829f07b62ff45a6429f846e09b42ce81d1062505a60868e3f015a15ec2be8f71034612042c881e505da0b4413681b10ace0c3413f8063079224bc1f383e9074e039c14f875906521dcc14e8b5b05d22d0a086ce3f015a15ec2be8f71034616440f181e504da223417682d10362159c186827f01ca05a41e4892f07ce0fa41ef80e71ec61d6408686fd05d22d6c5aa858716051bf657e8b43167e161e27f88f085d308dc18987630dfa0b9c174813116010c4e11b859f0b3a195429c8b4d0f7214f4591410d9cea04344bb8ec882d3161c0b4806a815b223417680ad01ca0c4c2d48281187a1cd2189c2d11c7e0794136883f0f720bb43b285910afe17c44ef40ad85a238fc0f2826d107e1ee417683130be2277c056431385a238fc0f2826d107e1ee47b881a30b2222340d8857f0b520c4c0778f15187a030c073875905462abc4f181c715610c4e1688e3f03ca09b441f87b91ee2120417681b106260bb416885a91c7e078c4468f9f19ed1dce0d186ab01ce1dca189c1a304ca1b64197831301ce0a743ac8a7e90a7214c506476585da0b441368b768eb3067442f46f783ba002a321c1cf17dd1846321875919750a1e30882870dee1d924f4c1af0397065412a81ca93bf0b442b5c26d119e325a0c5c59105a2078413088a50f1e29147ab848d005a062c614856b148e3bf24b7c37912dd26be6f98f3d07060ddc504499b8806023a4b7cdb3007125a641d82ce849309242a48ebc91cf0f4c34d48d3833a2122463c19d10a1231637f81a29177180425bc2d5096d06865148a2f090627d2093c12703410e8e25883a29147353472541ff83fe068a44bc02300721e4c03b8b089127231c606485390a6224c44b81c3142a112c4f548979412112c4f44893963a07240e38ad08fe705140a38f948f8f1fcc3de82e30f8d214e429844b15a62b5c4f646bf801a005435f410184aa04022a2c545036922262e48ef290ef318c2f1487598321dd23d2c9690f4921960308d8490bb06d43188348847b08f4625485986ee287a429ca151651212e1238e3b189520d630e8634906327d457b837915e920ae6b68e650ccd1b866d88a2e84e309c461c42f78c420bdc3708ec29053131441846c18be6) (ReplayFast.packedGroup 6 0x23604e870680e7336c56c406d876a2db201fc09d0e0e2d9c1b78702801300fc542808516be02345b880cd160e01cc5b68655074e2d7401f8a85010a2d7c0468b71019a2c1c099807316da13fc1e7800900da0afc5b2830f190d00fe0398b6d077a2d9c01f807316da018c1dc809a819b017c03080631b9a2a1401f807316da0ef41dc8b6701373b945b5403f80e62db423e803f01362bc40668a8501f62aec06f80330db9037e004847d007e026c57880cd150a03ec55d80a1011a375c6a340cd811a002423e809b1bae2bc401f80f501062c1c07b8abb01421a5204dc07316da02345b883cf00120b045b282c5027e2d7404d8a85010a020c5088b5f160e3c6c27f830f0d9627ca04dc00905822d941628b5d011a2dc409f807316da0f3c0368a110e26392201fc07316da02345b883cf001201b404d8a8501be2c1c0448a1116be007407c80a715b2057c7588af1019a04f401f8b6500b61a320afc01d0d6e1a4c02e8251007d04f61608008814f029c66d40f9811a2dc40048139027a04fc5788ad916ca0a5472240df811a2dc4099807316da13fc036815d011a2dc40398b6d0caa14aa04dc07316da02345b883cf001201b4042808316be2c1c04d860f16ca0c3c114815f0eca1b1204dc07316da02345b88083160e13fc0428b5f14221954036806315b2154c36486cd0d0e1134397889716d21edc5b38d450a8e2dca046c0090caa01cc5b6806d01f22c1c0c980df16ce284444b80230d061a2435886cb039e2bc404683bd198e057454284f9010a30645af847d061e03745b2809b031102360468a8501f22c1c0e78af101ee2aec01580090142082405f408d81be2d9c03980f9160e2db402f808d0cad08260e78af101ea037c5b3800901f22c1c0c9865500e62db40368a11112e008c1de86830d12331c54286b10d9602140ae8b5f09f20c3c60c8b6508fa183c06e809b15b1073e06f8b67001203e458381930bf217d42fd865500e62db403689871422225c1de8687150a02141998b5f14c63b6c5ae8b6b0796275a0cdc3b9067a2daa0c9c131025e2d940c4c60f15b1023607e808c81bf03e458380df010a00bc00487230312069a07cc0f916ce018c0308e6b16be017c6e68a85142200242fa85fb0caa01cc5b6898711f21a0c36b83b916d60cf40bf88ad15e2159c0cd869101f62aec050803300321d5c0c98b1b1c8e2d720cdc00903e22c6c01a883a81f3018c030805f1b9a1a62066c0090bf217d42fd898703da298c5ae40218a02341c6bd4009844a2d9c1048b6f142203e45428083160e01cc5b68501010a2d7c0cd865500da017c4c383bf16d20f340668b7304561edc2258d950e4e2b6400f80211b3a1a5c06a8abb16362d94096809d05362bc419f875709360022066c07316da0efc5b483cd01f22a141048b6f1422020c583808516be066c03181cf16ca19940668489029d073e6ce81ce877f08945b380631ab108961048b6f142203e45428083160e01cc5b68501010a2d7c0cd86550666225c345872f0f6e0ed45b98b6b0686151c6b740f980c6066c03080f9160e39ac5af8a11099e19540398b6d00da0ee41df83c1077a2dac5b3833d1caa05fc2b38af1044a2dcc1e8822b11f21a0c38d86970b3e167409b8680844b066c0398b6d07722dac1de8b671caa159c031806101f22c1c7358b5f1422195426e8b5d044a07b40ea857d0db503e6508801d04122dbc0cd865500e62db42808d7b0d121b2c3a58af10a962d9c1dc80f8811b023455d46dd877a2d9a34cca850a9701cc1de8b6c8413066c1048a8500e62db41dc8b6b077a2d9c72a806300c2037c5838e6b0a7f2a2c69840df950a28440398b6d0e261ad436483bd16ce037c20cc74b07722bc407cca7b16d5037e0398b6d09f2306423e83b916d6127457880f9025a037a104c19b04120ccc5b38655072e1f4a199ca1116d21954036802300721a0c34586870e5e01cc5b68083160e02145af83cd0caa01b44c383b507f22dac27c820115e204b46ce800713ae2d945b9853f16b908260cd8063130e0e442a58d6c8337066c02f806100c601cc5b68b7109fe2c1c6e68a85011213ec5b7820916d60ef45b3833d0e460e5c685420980e62db427f8b0700be01840318dcd0ee5066e0398b6d16e21c045b48209150a066c5838735066602245af807316da0f3c036806300be0ef426e8b6716ba0cf47728225075a159c20c8c990dba1a6476f813915b2323c578441983da089419e81d31c8e05f458d8e19083211346db82df99be2b620cdc07316da195416f819b142113761de8a33067a2d9a0cdc1330666165c0398b6d079e018c4c487130e920ee41df83c1077a2dac5b3833d1dca28cc23e822f03361372389c6550af90cce5b9833316be28440448b070caa01cc5b6877f0e5215f634388f8878711f4772433380e62db41e7865500da08ac3db87270d2e1e3409e857c84131c045b48b7104122dac0398b6d16e20ed45b38083160e02145af807316da195419983a716b90cce017808519ae1c8a104c07316da0f3c32a806d07f2020c583807316da1ca43898003010a2d7c508807316da018c4c38229045608945b28b7316ba15ec1d68f6f0666318c10487670cc214e41e147018e021d8c5b583430f122a1404287b88f132dc43c48a108f732d7c115822516e628cc5ae478980e6))) (q (q (ReplayFast.packedGroup 6 0x1a2c1dc86b10e5e2dac1608b69079a0fe427c817316e208047518af108fa21ac1128b0682e701d41e683f90efe11345838ad919b602940b942c18712302a152cb6d14fa055c39a4295842a0a945834225803a2aec07d80950d061a14358868f044a0372144c01d15762bc407d8a1100de2d9c1de842d16da2dbc137c3df07320a92112c01d157603ec0048139026e2dc45b283e91d8239bc1124173803a2aec57880fb09f20fdc508869103d2050c00e800902420344786817302f2003445a82f7098a057a10aca11042a2da41ef801d1576002403b826f0d121b2c14480f501fa2a140258de315da004424e83ad16e2113456c81491c8a1b9c0f082d310e50a261ef800905120e64202428989f2143c0ae813316e109be03b801d1576007c01c8eb9067a13c424f8db70279085600e8abb15e2025407b812d1422007c03b82150d921b1c34386b3007203740638eb8842b284403b801d1576007c578812d01ee0f7c004815d09f210141b780390d0e066a087c01d157603dc5b7810f1421066e00e8abb0d6a34f208ecbfd16d1046e11f824b16be01f45b2410f803a2aec0968d5b16da01dc6f4842d16e22d9c6f784f116d211f41bd8950818f11f4278407d80fa3452060c01d157605440a3814d15b22c1c57880f70aa502761c88c0a804f195c5b6401d804e00745b3811b01822da41f0811d06ca03045b4801d013a009c08783450192031a08ec3ff021d046e08d8b6c8223008c6bd40c1803a2d9c01380091b062a1437e8009004e360c542809d16de030404e8b6f003a2d9c0138a11088e2dc46f38214803b02745b7801d052903062258ad8803b284400e8cc516d900760608a85003a0cec04e8b6f021e13e41dc8b6b07ce2ff48048d9500120f3c1e88b7116e6138c2da836c813b027408e811119d62d9a088c0c1150a044437e413f8ba22d7a088c09d023a302a060c009004e360a04ec11d013a2db40888b67087204445b38027001237241aa819b1509027608e8027013a03045b3409d821e1464583850f16e204cc508807707b204745b484f906ea008c01c86890d0e11343658ad913e6027465a80d11ad2252c5b2869b05ca1f5a08ec10f004e11a406141118236009e4c3810f004e2a14004802b162d009e08780f509f2009c5b38a1102222c1c09f8b6d023a05ee03788f902f61a245b886cb154d04fe09f8af102222c1c508802716ce043c1378b6f08720e4c1a9426f80de03d427c8009198a2da41bd88f90d0a1a2434786cb02ba37a40988b7116ca0f8c38f8d79044b2d743968b5e827f04445838a11004e2d9c019810f09f21d2c364868711f20dbc08e80c516de0dec3888b68823b13242918ec51ed629f2088c0f5021e041c57882df0222144c28c811d16e104460668b6d14221a0c1dc88f916d60dbc6058a7c819b1ac472b403f96e608ac5af4027804e01bc5084027821e04445b7803f15b2009c07a84f9077a2db428c8b07025e36e42e880cd16bd00fe0888b6f021e03d427c809d19c22dc450883bd16da1464583813302ba1b24343803f11f1044609f8ad90222284410acaf1021e13e41c088f90d121b2c3a58cdf160d044609f8ad901ea00240a4810702222c1c1de83bb16da2dac3738a1108f22dc424e8cff03c621cc641413f88962da408783bd07762db45b5811787fe302a087c28901ea043c09f836f022e2a142e88a1116be033434841178512045c087413d8ba21c8a08bc02b1c9e353c4c38214821f04f408b8b6700662a6c56c810f16de08942258b68844b045c5b3838b027d05ee47c86890d96106208ec44916dd012650880038efe04cc03f87290e56000c34386cb11f23b3c4f98a8504a62c6c0248b5e822f043c5b78b6d022e2dc40bd8b071422047423c417b822e2dc40878b6f16da05ec2248ad882f700240a1817a822f002408b8b07028e2db40bdc2c102e5045e1a6810f16de2db409f89870a0205ec56c815114220e6c3c98c170d12320c36583b5022e2dac57883431ce212643a58541150a00ac137417b94222db40878b6f0a0201fc3c986890d96154c08ec0f50235045e1008656800f0024003822916e6301c5b2410f96da045c0878288823700241de8d831509043e0bd8b67027a00241de8a850236043c08e822508e905ee1cb813e822f2db409f836f027a00241628b6700660e245b481171a6e05ec5b8844d15b1045e5b68a1116d203d408b8107150a2bc447c86830d620ee45b58707011a024456c8135089a03747538b70858b04f406182c1822e1aaa144c13d018508961448d4a839f354c75c413f827e04f433b8b6e827f11cc09ec13d16da073c5b782c1058a1f441128b69027e0cec09e8b6d039e2dbc16084fb1aca2dc2162c383142108960e7822516dd0b060e78b6f027a2db41608b6718ce0a541da8bfd16d50b060e78b6f07160a561128b6884a30f3c27d8d94844b111c2258b7119c62b620e7c439027f2d9c09e8b6d00120ef4542802b1b061bfc026413d827a04fc5b58b67039e08261dd8a84839f00240158d830dfe1e5209fc00907be101409f818987322dba0afc4ed0e4a2dc209fc3df027a114c63383ab17fa00545b4844b088e2b646708b70827b0e54004879b16d210e45b78775088e2dc207cc5c916bd037e6628b68819b07a40f881a31635028e06180bf014610f204dc6c10a81) (ReplayFast.packedGroup 6 0x2d9411b8131000e2dbc048ca11070201dc63d811080a7001c5b78b710012054c02983e31ca62d740488b6714220e0403b81110d0e301c5b98d87025a04bc5788ad9014a0bf46c840919422014c0038b6f01220dec06f4091803a2aec00f8b7102a6002402983e31ca62d746bd86850d1e024454280fd0e5a04fa048c6830dae054c00483e31ca62d740018741180e0a740f48eb704460752029c00716de007455d8b6d0a020b9c508403b96de0dbc1be837716ce009e6b38b68800f2dc401d800714fa2dc402980091bc9001e5b880530012379400e8abb16e2284400f807700721a0c3588687004e00ec5b48057150a00bc0488ad9025e001c0a680dc81232dc40138057150a00bc01d8b6900062dac1e98339003a2aec508801f00ee00e4341870f06c6184c34384530012261c4c48151000e04b40c9813115e22d940528e45180e0a6c5b9833f0a7600640be866f012e026439f840e800f000c5b583d300121a5c111800700d62d7c1f88b731b0e39cc5ae4057803a2aec07e805680df01dc50840278012009c1f18053080a2d9c0018b6b0a1e01b2029c3970732009e5b38003004d00ee0018b6b00123dac5b3803b00d9012667284ec80770fb42878cf28007007455d803b00de2c1c0018a8501fa015c41e8003150a01bc583801d157603f402b82150075000e0378b0700a62d9c0488b6d00fe000c1f383e916d22dc40678371026613fc0ae80f50091000e001809116da01bc583801d1576027406d8b6917fa3b6c23e8af101f7254450840db942202445b6805316ce000c0378b07003a2aec3c986830d62036c27c820101bb34f457840db81222db40298b670f261a2436583cd000601bc583807f003a2aec00480c100d6088c06d8af1093a05fc27b83af00220d2c2db8c810099036e09680f70635000e0378b0701222db403f805316ce2dc409984ff019e057407a8a1106fe000a067c05316ce1b243438793142102760298b6706de0dc46058b68812301bc583803b107a0852037c03b04de00ec5b6806f00a62d9c50887930d0e01ec04e8a85007600240488ad919b601d40a180d5001a2bc40678139026e2dc45b283e904820c1c69840cf879a002434d822300d60fac5b98d8704562d747398b5e81230f3401d805316ce28443c9868700f600242268b710a2208041208af1044604d434d4073803a2aec048809300e502760298289007601d456c818316e21134037c09d16d1014e01d801d1576014c54282c116d201bc02b80fd01f62c1c578807515b211340c18b7080eb029466d406f80760b041ef83930529014e01d83970e4100ee01d8b7116de0e740878b6d01b601d201dc3e9003a2aec0378af1012a00ec5428b6f0012045c5b380cf009e013407a80111422352421683ab0d46014c23e8d60819f007455d811716ce00a41f4806f15e2025401d8a8516de00240f480cf002200b41d588ad14222c6c23e85670702254458382410446076c5ae818103a61b6c34386730f260cd40bd8b6c819f045c5b38a5507d2007455d806f15e2025401d8a8516de00244c3804b01ea352435186b102ae2c1c08c811d075e12d471a847d01ba04d409b8ad916ca35c40674157803a2aec5b7806f15e202546a486a70335047616d8987177d045e01d8a850012261c6da84911caa0fcc6e4406f96de01bc5b8849d022e2b64225811c822f01bc5b8814d07d200240528d9105fa21ba037c39d00de2db4087ca1100f6045a037c03b150a0e74004898707be01bc5b8810f092e055c07a804b15da284408b801100f201dc1d68b5f160e164c193820f0a2e3e4a0abc10f092e0074710800900762a145b78abb02ae2bb440d8d4116ce04ac211882305a638b20abc987001200ec542806f16e20e740848b07142201dc08b410f930e002401d8a8500de2dc45b78bfd00eb111c5b4406f893a05340bf8cff1bc600442998113009a164c6408bfb0b6e322a01dcb6f003a2aec004803b004a01bc583807101fa094402b8b7100ea2bc424e814d09e21b9c5b38423021e2b643d784f90401043e24e83df1bce0ebc16a81e3172e20bc279407580de2c1c00e8abb01fa015c5b78095025a066c3538d49021e2d9c36384f10d662aa2037cb6f003a2aec508806f00ea2da41bd88f902ae2bc407d842d044a015c0638b6682af0e740e88b71093a30141ce81d116e201d45b4805701ea379c1528ad880eb0e740e88b7114220d0c0ab8074854b11345b8849d1f0e00547194251873a0746508806f022f2dbc5b5801d1576284400f811704a22db208bcb6f003a2aec508801f00120f7c08b840506de00e4341871b08922b641ca83df16de007455d8b670846111c5b4900917fa38840e88b0709fa1f620e8c5670012348c11185ab16e60f740e8859c82f7036c5b4411796de111c08b8b6882e71014263835280af2db436e8b6d0e6a05cc5b78b6d003a2aec012805716e213ec1e782a480af015c0ab817316de2db41628b070a0205ec50842c580ae055c19d8a1100eb23e45fe817f08fa0894578405782e62dbc5b68075003a2aec012803b16d20ee45b5833d00ae2c1c162817f1d462bc423e8a11044a25ba162cb6d16d20f345b78b7109f60a966ca8a1080af0ee45b580750a02015c39586cb02ba1d2c0998af102fe2dc20b9cb6d00ea007455d8a11077a2d9c15288f90d06)) (q (ReplayFast.packedGroup 6 0x2627084c101fe043c0b581071c8612942f9800709be0022087c0ff13f2030a07fcc2509c213042bb80ff0bfe3f0c3528f950aea0aec61d40ff81fe04540a287610aee0ad427085af0496204c73782b113f206fc00182a3021d03fe2bb84e1098203fc5e341158aee1384260866b01ff17cc07f84a0822304246cf410f957a071c4f240fb89d20fac42640f994c221b400540e38b8e19b206fc81906c214c206ec34f09b1036e1368c60819f340c68285d2819b0adc54440c18c1a1b0a055c1bf1d06086a054c4bf1649029e2e2805c814b0c5c511409d838a2a4a04dc19d10c102663ac8976812f19242f782cc8123165407684c506ba0f1c22885ef00a21b7c3728d630606326c67385d280ff32d447b80e280fb056476a862d05ba26d43c1407b835e000a03ac2671182343a039c4db113101c62e68d4a80df011c10e406d9462071c5c8405d997e28c202cc301192d015e262852480a70a9c06880a9088100fe1c58c76804b06743da401d899204aa004c165000f13845e3824b0cd5000e0038b07007e2d9c0128009070e2db40018b6b07722a143e7833b005e28441b7801d1576007c03d80390d0a31fc07a877715e2025405c841d06b500fe004802500062dac1da838f16d9002602b8b6d004a014c1b28011007e2d9c0018b6b0012261c1dd80591509015e0018b6b007e3ad2029c03f16ce00940018b6b07c201b201fc02506760d947998c77000e2c1c4c3803f014e026c090403f804a0fb45b88a11198a2db403d8b73079214e456c8053007e11fc5b28723058600d415c8da080a7284403d8b7300062d7475b82310d5a3b7a01fcb73004a0fb45b88a1100f614e40038b07007e11fc5b2403f86423b1c4ed8dfa804b00fc0128007160e050c004817101aa3bd4446403f800e2c1c012814300062dac00e8abb01ea284400f803f19b601cc03a80a901aa2bc402985110a322dc45b68a7d0272120c03d8b5880a7001c583800900ae05e201fc02516d22dbc2238b71007e0034670403f96de001c5838025028600744c3803f01aa1b0441a81150add00fe5b48b6f088e2dc40038b07004a050c4c3803f00a6035477a86c100af0bdc414815e80a72da45b7844716e200fc0038b07004a050c0048178807f001c5838025028600744c384c90a260354068839b0d820054413835a80770fc433287ee804b2b645b48007160e00240128b6d089a2dc4013844b0311009e2898774804b000c5b58007160e0ee41da8a8516ce00bc3e7877701ea2bc4012807b142100961fa801d1576284453e801f0072033434140078012001c099802516da015c03f84ff150a00ec5b38dc901ea0574364803f004a015c542803b16ce00bc0138796807f009453e8687004a2db403f801d15761e845084027804a2db40018b6b1d6a0dbc0128057150a001c5b684ff0266007455d800914220264013403b80062dac0368025800e04cc0018b6b003a2aec0128b67005200ec029803f06de0e345088b6900ee00e434388e6807f00fc01d800316d600945b3801d157600a4003813307762a1402e8b6900de239c343834f0072284202ec009130e357400880599c9e354c0258e770bad00fe00e8abb004a2d9c014800700062dac02c8af1012a03dc241803f01710166037805900ba2b64029851509f200ec00e8abb004a2d9c014800316d6001c1ea8133099e284418d869b01ea1a1c7e8803909423ae420b8d5c80bb016427c801d157600945b3802900062dac00380090f5e0eec07a8a85089a2da47f08d5c80b3237c029803b003a2aec0128b670052000c5b5800707aa04cc02c805d00de284434d868700723ae41f0836b0aba11c202ecb6700062dac00e800915f603cc006804b0411016607a8025001228440e7807080a72dbc0018b6b004a2d9c00383d5026600ec048403f9e5e21aa01dc5d10b8a00fa012c00700a600ec508805915e201dc012800316d6001c1ea8133198a2da41b0805d063632a426b874d0b8a16845b9405d82920024111806b07ca2dcc115813e80b3284403b801d157600940018b6b000e0f54099848310d61adc358805d0d8a056c129813e8077009401d8af100b20524508807180062dac00383d50266007455d8009003e01dc01c86830d121c3c38680ab0d96088c0ae806b07ca0f845b98b6906723a44268859b07490166003805395b2113406f403b800e000c5b5801d1576120c07d4027803e35ec64f8f88804b007455d80f501fa206c542400780062dac5b8800707a60f2c5b48b6d004a37bc5b3402596e2000c5b5800707a62da41e58b6d07ae2dcc2c3801d1576284400f8d7b0d121b2c34186d700b20f2400483bb07420e7c542895115e205347b6806b00aa2d7408d8b5f01ea391c6a08b1a800f00945b9800716de009c1ed8a10804f00945b9805316ca04c40038b6f16e2007455d80091422007c03b8d7b014a1a24114822f0d962d7c7b6802701820534542850115e2080c5b680f7085a1d045b340278262007455d80fd00ae01f407c402580a62d94098801d157608dc01d8a85004a01c401380a51421009e04b8b67000e2dbc5b8836f14220dec013403b812e2d9c0038b710012261c067836f00762db41f18741013a206a067c05316ca08dc098801d1576284400f8077014b31ec6bd409d85b616545fd8404813303d46e4409780a6) (ReplayFast.packedGroup 6 0x77c014404b8ae2069a014c58113661612013c09d00b900864a28650800b1574002821500963174010807f0ac6219454f81bf013e02f40d1822304c2068c0f480051eae396462e804b10ca06fc54f88df0cee1f4c0ed8b93004e0f8c277892d1406131401440bd98ba012c010807f0ac62a7c43281bf0ba2214a04fc04b000a19dc11487d280ff03542b188de8043158c01081a3091a08ac152402183c618c402580050cee17fc08d87d310ba06d42fc8f551ada0da400d8e7106d620ac5068017002a00447ee806300ce0c742e68e6302ba31640128294800b078c010807f1de2298420980bd000a0c7c08387e8800b157401082d9099617fc62b809f004201fc7788a61017a2e3c62e8005032e012c37b407f98ba078c03f80bf0ac2082205fcc5d00fe3534128407f8aba027c0108c5d05b2132c03f803f076e214a04fc8c50043008404f80a1806a12342b18356813f158c0f187b10042012c2ff87d30ed6110431885fb013e304c3c38544813f078c3e980210bfe1dac22085fb013e157442e409f80421dac3e9804b17d6237c6ae822f0ffe1eaa010c0f903b2012c62e830d0302027c39280bf196a02840108725037210343f3402195aa2d5c5a38b01141e112c03b812f00460e045a687d3004208f205fc1d90e4a110420388f7017e06e601287e717ea0a843fb40bf941e2b545ab8b4708960e045a687d317fa0e3c5a783b516a502860f181e504ae317465a804b06523714609826f037215841b68852813f078c10d8323063a08d41a8821d017e028404f82c8843b31740f1821b043a0ca411a83511f4603e40ec818100961eac53380d90e4a12cc1208745152a1f9a120cc3f0f7e065413087b4846b157462e821b043a060407c81d918ee012c62e82890e4a1f4c120845b0fda0d840d78b7e843b3d6465e85611a99086e10d855d18ba08240f1421b8096317410d812118263564429421b941a03e40258c5d05261fac22d84fd0a021f4c2b083950fea1efc0d78b8283ab13f434f418181f218643d140f98bfe078c07c864b0096130c60c823509da3c1402580f90986078c5ca84ec81f3078c2ff8b3d0096060420887cd09da104c62e81d518f206e407c81e5088907560c0841303aa088c0d141d583123174745885283130a1c6b240f998ba3a2c07c8853109615842de8d4d037103e61c58d6480d336ec5728fe3087d012e0f1804b098e17fc034851b0a3a0c946a840698096131c62e856303c60754194818901f2357c2ff85cf082610446b28dc3053a068c27b885300d215740df41d58096131c291818901f2012c26385630632173c2088d04831303e40f1804b098e158c62e8d5f0bfe0194033814702a60754674855d0312068c0df885281f30b642ff804b098e354435d404b8ac631742ff804b05b213240b686b90d760a6c12c80f91682048c043814d00d6157412e80051ada0c4c42940f98ac61f4c02584c91fba179407c404b8aba030c2b18c5d043a302c1b5821b18ee0da454f80630022012c15887d3142e06bc7cd8966843b158c62e821d0563207c29887d30f821f74135834f08ae0af210ec56305620d4c0f1856307ea31743e9831506c20ae40d7820904390ae61c287ba8563158c1a98563054b06d43e9429d83c60c942e0429b82423a2c28e4295956a23d43d942898e4a2d82143c5611add09be0f18c5d0652371460981b906ca214a128c55d0379090646687d2847b0e3c5a942378faa088211ac32517f108ce0008acb14e108c61b48c771ddd08265ed8f55041108be71080f317ca1afa002c247000908ae7998da70c2908a60da85d1091a283207cc2d90bfe315c715822906a622cc07c42299aa206d2112cf571cb1088e16b8e2c843b374c509838106f62dd210dc36906d6005c70642158ac60d4a107cb3b038a28ba0f1c1e315421fd20f1c1e30c6a17d45508c5d00f62f6c104c24713f5080e1238f590655078e62e87be823731742ae8261023628320edcf5306d209845c989f11486113451d41d588860d920e9ce6f13ed04fe3fb8639027e162c3b741d18c420b4c1e38301076238440a68e690cd104fe6528d7503a6114c0e88411027d074e25887e683a317646ba800708a60c5471080b11ad604ac0cc8a6c839f151c6b28e88833708fc11e4029943228dc4f389f113ba00a409787691ae606bc689419384d61ba41718f0b03860a1a088c595034504260888109137d028e05184448317062c64641898646308a0c1cd1d1cb906062b185ce827f319c076813e82ff068c59a417d8ac61f4a0bdc4b1081504460a0811080df0b6c03741498be20522013c08b004d05e6232842482bf139c331415d8b2236220abc621194d05262f58232827f130472d413785b6168a09ac4bd085104ce14588ce825b171443a8666823b02dc11a88c882373d4c5ed88a48233091c0014117886e0d4a08acdeb1409043e157807a81ff236464b4009833204aa003c9c9000e00242e28bf6800f13042708bc70be61284744800917ee03fc0038bc1073211dc2bb8f7e81ff138426083df07ca2ffa003c4c109c22f7407f84c109c22b9c0048bf7021e2f1c1f280070ae9043e5fb84e1098217cc25082570bc5001e00484e10cd6001c08740ff88a200245fb8bc707ca001c270866b09822b9c07f810f8296337207fc00917ee2f1c1f285770ae9)))) (q (q (q (ReplayFast.packedGroup 6 0x26da01cc5ff0c020ca40874021804200e407a836f049e17a42f785ff01ee0adc159830d063a038c4b5891512f204c406d8cc7035a007c154811d127d038e01085ff01c600e42ff80f701ce0ada07bc97700a2009201cc6470c9218046bb8bde8043008401c8601018617a42f785ff0046247413f82b7061a0c741548ef5121a244c48f891101ee197448c81ff122a01447a340398c02030c2ff80390546243201cc1ad049e14bc3c086d50399008e2ff82b30169008630080c306de191c32485ff0c8a049427c8dfd026e24f4010894900ee008c01c82b70d120c3418e86cb02c204c44a341378c023b32092c6010bfe030c23a822d1d9a253208ec6470c92180477a84b8821f05b4367895c81c701443ac40db8ff2332c29740998bfe068c04c40b58c8e1924300864501863b340104047882205da022c045008e1af413682fd1c1e291c0748d3a812307645be407d9d5a0012004c0090a5e1dec04880db016e400c03e8009027e38e203ec0590012036c08788c9111e04fc03e40098012024406d8059021e02d4464888f103a23440ac86071bc2311a05ac05901b61894048800914be0abc05a88071066203c0d781cb00f6200412381bd031e32b205ac7f1016a21ec66a88ec8013024406d80b70abe1f4c004852f0ef6400c02c80db032a043c08e87f100fa223a004c52f0f0a1c2c3c187530abe1f4c004805901b6065404888c9111e141440e400981b60024048855f0fa6065405b8c6d016a038c357880081c714bc3bd873302f1002604880db001221c443d8f971af9002604880db0abe1f4c0ca800912810246087809103c6169c3338ddf02a6040c16a8137098a03b436f806b01c62a2c68b80870249038e26280e311d104de04881e303ce043c081805901b6078c08785a70cce133c6ef82dd016e169457181370c521e0c3be8753044e118c28183f51516093c79c8849113218ec59242278cf215a446e41e780ae2a62048ca5f0121065623289b08123065406d805905b602440e8419581b6002a09bc629032a1dea06dc0db021e089c297877b03ce34744a5810f186e132416d8137113e01440b2806b1a3e01142bc4227986e132400381e30b4e377c2c886671c52139c161848102d628e416a88e883cf079c0038a5f178a12ec410875483cf001c0cacdc1102a1d5431d88c281b704ac0d18595032a34740878c371296001c686806b147216b40958e790602036a0cac007021e078c6ef8c370b4e199c273815f105e018472941919956201a087c227032a11640f38191044e043c0038621048a09044a08cec848b079c2c88227021e17a40cc8bd1025509062ed89410bb9089e30c87f883cf186431087f903c7016415a41958c3223543108059056a043c00385e9102a21c4461863b1efa22dc0cc8dc1003a0fcc095410f83c6043c02c81950c0618ac3bd86eb0c4221c465981990e86232415a85f10256169c2c8857f073a2f6422888c2832b078c0878621032a180c71c862b0ef61bac3f384510256202440341958c42016415a86030c561dec3be8743032a16442f885a70afe0e745ec419588fa016415a8569153219e20c8c5f10bea32b43308c80821f18640f188d50c321024310888304d6187c47e86030322306c48086390a4e179c3798ccf021d064630c8621110609ac3ac885f13a209ec0ca8837187e11442b488e4821f186441b840911e2188430f85e90b2a0b4c78188e509a2239444188fd08c22fd43e98901032229ac08741e383ce186411341dd83c601643fc40ff986218b205dc66b07e219a202cc2f305a2189405d82410cd20acc0568e3f04da016407f81dd1a49090605d854c843b162c10e423f8036174a11ec2450de216fa11ac1951c823322117c2d5076508ae68e862100d61a7465b826684530dec3e941018a5e1e14385877b0e661bac1e281a302560b5464a80ed15f2131416e81010ae608a46608ed50162055413e809b0a0e133c20f8a748203068c09587d30a5e1dec39981790b1e231c080888e8453211c45588448447068c095421d8c2217542ef8c9c80e701cc453421b89ca120210ac2dd0ab1078e30c81e30ca508263f982fb19d1052e0a5814d1f2907ee319871c83e3252c15641ed8b8a3a220f1c6330009077e23981db800a397202ac0551de507663198002837311ac00241b7800a2f220cbc58b0c2103ee07d81ef03e2266207dc97303da25d205dc6210c320acc30f86210406000c30c80bb036e068c07381af11f9038e2748e6a817702ec2fa8d630176187c310820300060cac19686191106001c04481550c42187c0cb8807100a12bc22e8e39099e21c43368dd701f608fc7cf40bb86560cb405d80e2832f06e447640e3832e0cac26780e2832f187c31086190406000c0ec832d02aa06dc0cb81af108606740d18b3b1806197c26a8a9283b30cb40aa861f0c42080c0db8197000606bc0ec880b095d076619681550c3e188410181b7032e000c0dcc1af10f5065e30c86210c3e23f40cb887d0df621e20cbc61f0c3223f447686fb08ba07ec42a418187c636ba0b4c0c30c021c120aec6e30e12332208dc2dd04d1041e1e384931c2103e60f085931c1e32b424b82dd154a160a06ac61d0ad502fe003886280ff01fc0d340bd96421f4a04fc9af02d2070c0e28a0d10b2397a04ec2af151101fe00b85930a6a) (ReplayFast.packedGroup 6 0x19142f685d30052129c011866502a6340a011c023004217fc324832f00923f1415b809a8047191c2f6803b0052129c02d80210c8a174c1f88079009202042ff8601028e300c69985110b6219941cd81651be2008a014c021009217fc30080290112001c11684751252264c0e389aa8113008432285d300f200ec2af823d012d008e0118d2b0c2d00a602d80210c8a174c1f88079007617ac2f480490abe17bc324860101121b642768d03047a01940a88641180e0aa401480231fba16ea044c05b004219142e9803b0bde192433282c88077016c01d849d07d2053403c80210c8a080406783ff15160eba01dc0af00f20224059805b029a17a401d83e308020ffc2e2871f0cd2155201dccd9010201e402d80210c8a174c1cd83f11eda023c29f805b1eae01e467080210c8a174c1f88cd90bd201242af85ef0bfe00ec24282a903ba0272059c6011a4202be02480da811319242f780790bd6157c02d86450b0a022401d82c68113016c0a68079009200842ff86450ba610040c0824d01121aa417c8fcb055e026e4d181c70005022603c80210c8a174c1ff855500b50126300807901120ffc200805b07c600842f486490bfe1914024809b00121d6c0e08bdb001e061410c8795019a217a04dc08900a301e41ff805b07c617bc3248278809301e404483ff0802016c01085eb0bd21924322809b0abe3a0c2c08051043202bc03281530cd20122057c22b0aa9012603c808907fe016c1f186470bda06ec00b85e30091026e2e28089810201e41b7805b099e008432486010c8a174c2af8d270b2e1d744fe8e830432003c00b8089122a25fc4ba897d165625cc4bb83cd05220a344a989790276275c343835b1f7502262ff86010eb20024044408180f20e3c040408985e2026a040c0210c8a174c07d80b3091a036a03cc08100f21f4c0448381015d020603c87d30112020401086450ba603847b34089811201e43e9805b0bd217fc30086451f7a24841b989230b8a35b467a81f7027e37d2044c0790fa6008432285d3124e0ddc1be892301c2248203cc0891252016c30085ff01ce248c3e98fbd12420dc403c89268113016c04480e301ce359c4e340e780b600843228f350a1e08fa071c08900b600842ff860101ce038c03c89aa81c7022407180e78042191411f40e38c0217fc3e98df50012016c04480e707da191c2f68c0b0a1e0122044c7d300b6133c2ff860106a60224057837f06ea37d44e5850f016e03fc5bc40af8fa618041a9808900b617fc07b80798a1e11c202dc601015e01e43e980e300b60d4c044c19f07020dec4e1405b8112038c057805b0102039e67a81c71325022607180790fa6008430089ab06a6022203cc05b0bfe1804350805b07fe17fc300822d00b617144e9810f139a03c44e08021135602bc03c89d50abe11fc29e89931d06014407340f180b60fec20080f10bfe0bf417782ae821f0e3c02d40f180b6020402d85ff0c021a844dd40e380b617fc30086a0815f016c2ff860101021a8449440818bfe180411683ff0add016e07880e30c8e17a42f6805b1376146c4e9896319423bd433584a30e49016e0108081135202bc1b780f10c8e17fc300847509f2147c087895912ae25844b282b7079e0c7c1fc895b00b61c9a087c0210abe19142e98cdb00263d5c3ae80da81030084057836f01e2038c2ff86011236249c495890f125202041e784751dea247427c891119420fe409c891f1cf61c9a057c0e3004219142e985ff0c02006c05787d30bfe180423b895481ef270c4e28379124103c601086450ba603c424680fb1a4e03dc49589ad038e265207bc44d01ed03ee1f78d5681ef00844d38923038e2632078c0e3004219142e985970c9217fc30080db0a923a0c059821901e21d64004809b17d211344d381c9124503c64c1844d12f9039e01080f0810300844d480811235038e32384530a363dda06dc0db01c624540e3897081c7072448b40db8042246c4ba81c51309014601086490c8a061402840cd804203ec49a893103d624ca05ac08b1d810226010891b07022692028ca45034500e624683648043022401c80210bfe180402881a3122a1d642b980af88ee24a2044c5d1004202bc60585ff0c0201440d1808906a625b43ac80e7019902be01087d30c02174405783531e4902be2e880210fa618041bc8358807307a40d181e90072174405780210bfe171c2b285eb0bd2242c48a8759016a156c11d83c519a502d6493802118161ce449283b5124102be01087d30c02022449d837f1271022601085ff0aca02244bf80af0a9e07144c840af80421f4c30088ae811300843e985ff0c020de41bf8383011211dc4e64089804217fc3008fbe8073174404481e9007208e401086470bfe18040578e750a4602dc4438909130207d47c58758815f026401087d312ee26ec2328f78811300847c24039804218041a98039004217ac2ff86010c8a22f4057812b0112302c2c280210bfe180445e813f03d22f1400485ed19263e2c2948814815f00843e983730bfe180405781ef08ee2602057c0210bfe180423b89a0811325f40f7899e807325ec0f7899c8043008401c8089065202d2044c089186605c201cc021007217fc15b8fc501b624dc6bb80af038a000c11d80511889036e2ff82b70c02036c4dd8ca50ff1036e1cc8397041a)) (q (ReplayFast.packedGroup 6 0x23cc657877b0e8623bc005859501de037437f84c511921f9c392817a81df29dc4798caf0ef6324c15a826d0eaa011e05b80470ed900a600480290dfe002c00480290dfe14bc3be80070fce2f142b4402980b200a2067cafb0fcd02fe25087e681471f9c31d816e8143051473787e2813f02dc43489971d4a2122048c36f0c320d8422d882b0121021658a8bd2810711bc0024055899204c201cc4c901fd00de78487e680372ea45d1848315e5005e01c846f0fa6020c04f81fb0072006c2378d650022005c6b68055006e18cc2a781a50e4501560cd801b09ce13940358085013e00e4288808308de1f4c23581fb1aca00547ee8055023e00e4235801b08de027c04187d303f635947ee86331d9a399a00dc03908de11ac1a980391d12020c23787d30c66006c38e409f807211bc23583528107020c01cc1b7014200e401f833b0716073a01cc0a1129600e43698d2b01a100e604f830118963e5460080a10c3200e414585490eba065c0578e83001e36ec4b440398602312c2e3803910a5027e1808c4b1f2a252c01c84c9017e144c2e3816b0146027c0be40a398961d3c2a480a2817f0c0442740a3900606cc03540a18ac630040028619055a252c68e855d186e36fc6e880ba80ab001c0a58ed30b1a03ca01cc1a3006f00dc01c80051802028402a81c7019d01560778e891896054c01b8039091a001c0508c050a16186407d85631eae12343e980a30062294420d805501e602fa051c1a7032a04dc05140fb872a342a077c5c5014102fe064815e8143028401b848d031203ec74440a1806e00e405080bb836a0e6c3e940398072020e28781ec80ab0b6c5ef4039806e11bc02a8dbf0aa200e202ac46b08de060c3e94037806e098c01b861900aa001460081f1186e343202ac0370c320154284866b186e066c182806a80ab02fc30c806709ca02ec02a80830a3e03bc16d89be817f066c30c806b03a6222462640838b2a025a01bc6190106085c0e080bf02ce0a7c01b8e890fa611ac0c083e507de060e1a981fa8303020c30c8217017e059c33583050395059e00384e7043502fe20180bf010606b205fc46f0fa6020c10b80070fce18640b385190a2219ac74482c3017e18cc00d86e11062120c5db8a2906f22eb20b3c083133502fe2bd80be82bf030c11987aa8107060460080050306192c3278219038e07c404181cb09ca059a041c1830c96193c10c81810aba001460081c700c2020c0af8e830c32325c156415f82be14820e5c06b1ca61d420e3c619010e142c3358e8907ca0c2415641818306131c2848c550aba001c30c81810c661c8a0e1c46f0fa600446b281fa8307060c23787d308d618641a9855d105607ec28785191c61060e09b8c5309ca139c00281c3010e01ac00286190305070e52485228383192c71e41ad842e06dc4a580070c32059c2728481011e1434024416782ce3a220cfc0af1165008601085e0832f008412441958042224a0c7c0210d810636010887683170084138418580420d1a0c0c0210e6d05e601085b882ef0084631416580420d220b0c0210a81055e0108d00829f00845f1413b80420a0a09cc0210f2104de010889e8263008462b41258042316a08ec0211b8d046e0108ebc821f008473f40ff8042370a07bc02118b103c60108e0881cf00845e840e38042175a070c0211bf103760108ec881b700846d540cf8042084a066c0211aa102be010833e81530084606409b804217f204bc0210ca102265808ae109062bfa02dc0210112025c15a87d300b6026c05784c717aa008422f8f2b0efa001c3f380a917a202ce2c485688153210400387e70c7602a2057c05b0112025c38c802881370084044809704be12dc15a405b8112025c15a805b1176097a02dc0890136025c3e98885108218dc22f8f2b0efa02bc263805b015302a4403405b8042016a057c45f1e561e0c3a981d710f5026e04480970fa6026c01082d304be221415a845f1e561de45f3809d043e21ea04ec2b50cb6046c24a409b8dfe025a04cc88b10c1025e04487d308be002404c80970f0a1c2c3bc86f50ef61bac3df8d3f0f9232cc44881c304ed026600487fa812f37fc4c54089878a1f4c04b80890256066404c84671efa21ea04cc12b0332016404c89411109026609581991bfe1dec37580990fca32cc43d887107ee063425687e6813304ac0cc8941100d022604480590ff5022604b862505663fac37f8dff0ef22f9c31287d306a611ec5d3808916f1025e01080970992370a04bc09700b2324c09581991efa22046978196812f008416b80590fa6164c0f98bbf1a0200743f381990132181404b867d1039025e01082d7177e00740cc81f30fa6025c7be8870813320e446b809788ca0372044c02105b209842ca82431e061f9a040c71d0fa501e61b4803f18c9016e15a82d518ad0146010818a809300841ae403b99c2257a014c0090052297c1808e011dc6188447585af025600ec277802109860d7433a403b86021be468e8a5f1cf2055a014c12b056a00240d18c1b0b4e164c0038d8f0416081427a8e2880470df43e940218bd2008c01080290b8a19a2014c0510045008602d807900460ffc20083e30076008432385eb0bd219242ff86010c8a17b40a9814f19f6376c72984ef0ce2002425385e3002e0abc5228098804700ec02d80210c8e) (ReplayFast.packedGroup 6 0x10c750806f107503de459843c81e705047504013802609cc61481871c263a82078c09f144d03be53889d9013e2032076c51d04b20262072c0e5176d03a602a8051011d02c64f78adf04522b6a026ca31175602d45da404193ca02d45614039807203a4766403989920b6406682d901622d040b680ed01de0cc463780390082301c624800680730b640588b41007205b4264812301da0134031814d001a155a077c25d02da132416c81231a521aec1328039168236d402681c3000d03b60b684c90a3e0b6406640e98372001a072cbbd09062bda05fc047017d038e1b887d281bb0ddc3e940b586ea1f4a059c3790fa502b61bf87d281470e043e940a186e61f4a04fc3830fa502761b087d2813311f427b409189461f9a047c4a50fcd021e25387e680ff12a43f3406f87521f9a035c4970fcd015607687e680a313143f3404789861f9a01ec15503a9003600385630c32003400b803d0e32077a01ec03d000e165400682db1baa005c0e8403d855600360228017001a011c0ee80590fa6001c425805103462284469889b101e21a442483f7007a06bc58f8aed1501014602c87d3001a011c022801710960154028885b11da20cc0ac823480ab3b44403887b1082056401e858f04aa05740fe4051835e27a40488856808f016402285651c2209b418082e10b8a016452f800d1a3a18840228dbf008e18cc31e8c271b760612023c7d3034600944d7400d801a005c60d400d801a1864003400d801a011408181bf00920b4c00b8051099a1b7c0ee804700aa19a433585c50b8e13ac249806b0596023c10382ad0e450156024801700a2133436f8595008a0c140038d0d0ac61f4c6df835300aa1b7c1828d0d020601ac02482d30b2a01142e280870cce3ecc110848f057e12340bc40478092005c02884cd0dbe011408182d30b2a074c3cc8047000e028405a8563091a0cdc6df87d303f60bb2023c59505a6012400b8051099a1b7c0e981dd008a19a433585c518e208842468337000e0db4023817c80a30b4c2ca80171e2a001c02882091151014600b8595001a0b4c78a80070ac604b43e980451b7e0124037805080e710c4057853719f101be08b8e5c80b72c343198b1280b3158c003405783461f4c0128114809702a40254055808e174a028c1fb0175011e0fd8c42808b15740034017802e001a014c3f70fa5001e00387f8801b18841808e0111d61be413682d31dee01246dd8107031603ca005c4110fcd0026136809a800f001c00582d5001a0bd4004401d9d0e06f41238f16801b00a4006801d0c4a01141e281a3055e011c7418722808f00a402283c50c4a00340058007055e068c2c8801d008e17ec2fa80f10e45011e16a82c706160b346fd824b01da38a2022c029078a002c003800d0052093c16a859101c60074571852f0e32053c3c280a30ebe1c2c70e858f013e09dc4204029801a001c16a800b03c200a412d8261061617e42e38c80805307842c98c7300de015c03f400d800e0b54005805500161644297877b0e86001c16a826d001602b4028801d0c4a01140238e83001a13140768d63024e0b7401484cf083e368c471400d8016007400380510a5e1dec3a18045001a011c741826d015a1894392802905ba34440728616805314bc3c2870b0051003629787850e16002c0568007001a0054117872505ba00a67908028808f14bc3c2870b0ef61d0c00580ad04da014400382d5059a0b1c06c80e901da0b743f380470b2e16042c18a210bee0e743768dcf10a2222c447404585aa09b402b81e1008a383c3f38ff90f1e03640748d0d0b52291c61085830bee1bb41ce876d1b9e122c46b84d31191014600e8298808f14bc3c2870b0ee200a604c88a6800f001c00580290d5e088a003c007001600a402c825f003a21a4403887f10f63e443c187850ea61c2c0fc400780520024111800b000e131c023805b08d204ac69c807e808f088c01485c3001500a6005822300a21fec005802904461af416e82d304da078429787850e161de45f386090b261dc47908597146a2914127831100e603e4098402984be088c0c88885005221c43bc8be705a602746c7887a805300747c8887e803b00742af805a803b09b4014800b0b2200740d180e702550076311852d013620fc52a89bd073a101c297877b0e86011c67787e70eda0072023c6230a5a026c41f8a55137a101c29780b7008e157c08040298052002c2c9852d0c46026c05985b301ba04dc41f8131025605dc7ab8a588167164c0598aa281bb081416d812a816704dc0ab8205025500a6005852f0a5a188c04d84070052002405b8047107e127c70740478ef61d0c3f3872517e6121a014c52d0c46026c203852f0ef61d0c67787e70eda20fc142839d003b1c94243400b803a002c111401d8052002c00e813f0c12189c3bd88391f56240a00ec7f7008e0124255801d03320872023c58b001620447e7400b81ba1f9c0238caf0efa002c2648049016603da06ec047195e1de45f3800b0992012407683c5056a051457c404780521fea005c0291926002c2ca80ef008e0ad406e86ff04c213143f380fb110a240c46b860b084103ee15a8625042a3f02023c029001614bc1368779008e2f9c08280fb0fce2be426280ed028b0b7470b8a74820b09b4023852f0ef6324c7ff890281f70b6c08240ef8052))) (q (q (ReplayFast.packedGroup 6 0x40c51e80dd1485040e04f80b3179d00c60818031141905165a882291691040e1748e5f0452282a080ca0102062c6202dc04500a9001e02d8006807704040034005800a00ea0a0c0050f95035606a8006827f00146bf4109800a042203ac00500e904e60028816826b00143e341318f16001a097c0051a7d04b60028dfa825700143d34125800a346208ece2b000d046e00287e0822f1c5c0034115800a150a089c00504cd042e00288c0820f001421540ff88de001a07cc631000d03de317800681eb187400340ef8c36001a072c46d000d02f6002889c817300140b840b5800a05d204ac0050f91024e00288a0811f001443440898c66001a042c635000d020e002886680fb11ac00340778002002c07b87c4803f001c2b1801f177601f403b8bae80fb28ac022801f1776028c63b8ba480ef08a4515401f80ee2e9400f864c80ef0d4c00fc045010602040038005008a020c5d7846b083a01f45628453086e18bc515801f00ee05d407a809d0fda021457b809501721a8c35880891cae2b72044c00502ea2fb477481431fca20b409c8b8b05b6241c0e48b36810b05544dc810b012e162447f4077800e00140228083175e11ac587807701ea02743e54077800e28ac587807d158a007c235841d00ee2bdc04a80b90d461ac4435800d010901de0228083175e2c3c044807d083a10dc515808f00ee2b1400f8ef502262b7404b8093025e084439080b917162edc35388e70d92094c0ad408f961e2b1454680fd0b1a022604e87ac810b00ac083407d818a2e94326800700fa18bc21780830a9e04746d64083800e302c2358d6d1b7e382c5de407d818a020203cc00708a618cc02d8d55016a2c2a039cd67022900a601488e080ab000403c4041800a26fc0a38098807b0014156403983b6001a018c0dd1cbd001600380050c66001c0188005007a00e4756403d800e01542048045001a00f400284530062010405b84270e621cec5f3873d0de60b440d8820300061e946678e970f821f0c3de894309ae14f42274041800e102401e803101860114002808313ca01c45618041013a1eb40d881350f810156003803d0062030c02280050fba0154041809d13ca2b0c038c03f1fe22b040568ac480ab001c018807c80a72ccc1a68a0500a602b47f88b36802300440474053966a2ccc05a8a04809f0434015820e807b001c02c82d90062001423984c900e22e1201ac9e501662b0a018c007000a18cc01a8007000a00c421b80fe806b001c0188005006a10dc2e588da806b001c2ae8031007e001423680568063001c01a80cf0aba0014319803108da06e4006810d007a0204605836b06d2019c00a8ea101c900f600381b9000a11b40188b63000e00143198f130346001c00286331e2606e401a80cf001a0434012802b167500d600380310372001401a8c1308da157412b83690c661e1c0404035800e0014236855d0062095c1b481e50c66020401a81bd000e001431985d11e26068c39140358362001a008c011003500c600381b90e3100be02a8d10805b31dc54f8b9b015a2e7a015c4db1999006645880808027288c59881c9170d00460d080b501f1000600385630001003e5a68b570452283a000c007001e004431a85f30882187465a861b00020014263864b129e205c05d85d10346214a008c007001e000426584c7008e1ec400c8441002619ec4e783650312018c033804f14ca004200cc0070996003c3d88001098e06ac21981e50aba0da400c80bb11be174415388528027003c00080128023001c0d1800502ea009452d80108027001c0d184410996001426381750176045c5768a65004a296c3d5400f800e10c40078631002617e433f81da802710c40098161007d004e003843b0862003c31880010996228c6a684c7008e193c2ae81db0032004c65080d480273a3401280128033131c325811b024a349445c4013800e00140ba800d021a3aec42985d11182099c75083c301de004601887a8801f001c6a68001098e192c31a861b0c3a00fc0d4894f005d00060078007002210cc0008019000e193c3258011098e157405d811710ca1744029816310a5000600380110866001426584c702ea004c016802b022e29943d5800114e202844f0402b800e10cc00cc55d0461004e32784cb002217cc0098be0801f10c46a6800f034e001c01586350c3a186c7468431001e353400c833b0996193c3258df717b600be39185d1017900ae0038d4d0c62228c2ae8072802310f42208ef1001e00441af864f0c96174411b4011800e01642208ef10022186c05d825706d1004602c80bb002205840b240118882003c77885f902d1003e0038563000e2b94008800f088200ac2ae8368801f2b94017803503821744003855d001d00c6044803d010a2d5c2418aee801f00d4572800f006201ca093cbcd17ae08a45204073800e001431a82ad04da132c71b80728063001c30d863118ee02f2015c033006200ac05d85d10381045e21888df0175045660580a8820f04345de40bf945a2e9c05a8bb08153002c05f40138026002c054410580ca317a072c0e5003602b40d0410384522c42080cd55140203744ff40fb81ca068405980f997662bd42418bac81c7038c51280b31741038e07180ad144d01be0208ac0808732142d482811a1a1e3c0f08a5304ea0b4c165863f00be) (ReplayFast.packedGroup 6 0x32c16a8013004600040228003006a044409d80cd00610016009826d003a00140f28007008a04fc05c8115028638ba003c005002609b40118007003e00b477a8c1f059e3bdc01980750075001e011803f001600e40928006807300fc005800d0aaa003e01e80230002003a005c00d0046000408d80ed00d2002c01c8086807f00140f2801304da007403282ff055201140dd4005804600043e2800500d200fc007c049001d00160118001002609b402082ff1dee10fc20a87c500860544002800e8087004c17f806504da007415480450155010601180010f8a003405c80ed0056043400bc1030b9603840074015802e008c000805f00c629e404c800b002a032201fc023000210fc20a87c500d203cc28e4039808e002c0118039087900f6023800b004610f40548039867a01da01bc04500aa00540044027802614e42cb8037007200fc02c8591034600f40128027013a2822013c1a3003a008c051809f04522d140a285d11cbe009c74180af0b06031c03b8352807f016401c8037004614e42cb8025034602745a5803d84da164400e80eb01b6174c08983668073165c01b859304da1af470781e101c20b7406c8583095615b403540378b321fda001c0d5000500d60998002805b0a4400140278516000a011c0890005007e1478002803b03d40094019816a010408b4015800603e421a88b30682026c1368038800f001c0804013807a000a008c09504aa3b343d5819d04fa1bbc371879e8013000c04480ba800700340098023002a03fc09880450086000c004806f0186089409b802500a5000e0098015004603fc02280f5003a3bd400480031d060a5c0b280810a1e172c2e2851507fa00440bb818d155616042fb80908007000c0048013002a008c07f804502621c8c088848d03460da401681370b8a01742984009806e0052001c01d002a004c01180ff008a04c42e885cd0006042c09c803501a1000e00980150ba2007401180ff008a04c407a813704b614c400182970376059400c4003802a174400f85c7004603fc022800301c61c5400440038026000c00a802301fe0114098803f1c4e009a00ec013008a007402181490012004c00a8131008a008c07f81370a621ecc7418353010217140268b270b321f7a021c013002a008c07f804501ea09b40b2401d8026068c00a802301fe0114098802506a6014a004c01301ea00740044015808a005200ec18f0025005602c87f50ff61fac04e84d7002a2ecc605803f153e2ee45d483b5003d00560118473002603d408681051ada002c02381850096289c7808002802701640098015008a034c73e8f57027900560098045002a004c011801f1c8a3a2c47b804501c6023407b810f00060484021801d0e42263c3d24043803e038c60a811f01221c8407d40359856020200ec0fb00fd00561b4836b002a019c06b401b80a20472009c0450026006c047801d0125006e00d87bf0326010a00dc01b0026015c02780610f7a00d43f64061817a0074041404f809e1ef202bc4d70087004c021804f801a1ff400ec01d00f5010e00687c2806b06bc1718035000500b60408eed0ba5004e0168045002601840df800300be006c00688bf020e015c02781a30b2a098c02180e1014a1d1c07782ea80af008c072806306d610e43b58053038a0212009c045004600b400d80b501ca004c0f2825708721dac0de8369010201e40298003028207140534013801a0114016802301ca006c05a801300061e94027848d03460da42ca80e1008e10dc6a0802b021a01bc03c80fd151d013e011802d0026000c00d800d01ca1c8c02785cd0ba2033c0238073012e0b4c02b4013801a01141238f591ea604bc009402d80b2006c0164035848e3d647a98012805b11cc011401b808a01b401180ff002e006c1b5812d005a288a00dc02300fa006c01a8f9b0a6201b407f80df173a06bc08c4035804601f400d80c300da2afc00b80ff025a0dac01a406d804601f400d80c301fe005c03689e500e2005c011807d003601b406180ff006b2a445618035003e143c2268ac880db1ecc7cd82e30255006e00d8037804601f407f83528037008c07f80a1003e02040368c0b006e1444074802301fe0204605801f003628941da8a288037008c288801f01fe02b400d8109151100de16a84c9002e3b1401b812307da053404c40a18b96039a042c9ef145e1134513406d804601f407f8fdd00da038c022836880db008c07f80c48047016404280dd0046011454f806d0ba2028474580b10166112c01180bf0ba2011454f8b89144e07240bf40a1817e008c2e88045153e01b41fe8403034602840b983531a9a147409381bd10a5008e022801f00b2008a05fc059017d03be26b8134817f0114011801f153e02842e885950b8a037451c83fd02e60122050c0a1017d021604280ef01e101b607a808480bb000c036805d0a7a3bfa06ec0dd008a021401185f301ea007c2e58a9f0142253c1a98d4d00022b940d3872281bb011406e80f180b21744011801e81bb021407a80b3904a3d4c59c4023804602cc01f80f11761008e06e8023013e289206ecba7015a28b2059c0dd016628b2093c0010da102860508a2701462e82050c0a10452289201dc1a3004a00ea007c1a3001a00ac012800e8077397c50682290142281a003c03b013e02cc0034103824e)) (q (ReplayFast.packedGroup 3 0x843fb83a30035000602c80010fd602dc3ed84550036134c32680288007001c00087db097a000c3758733119601643264003804e18343ce8659000a14e400982dd000500163da800100220014003c00d0ff500160098095000a0b7401287b504aa0b54136802f0c860b1a002c027018209543da400385a6000a000c0590046003400380050002022c01b87c5003205ac38c4001800e00140068001002a22fc00740018046001c002806300be003400087c501da02640158016800f008c02d4005800a032c003800b003a172c004401d802609b400e819e80170b54009826d0046000400e8445025202bc6284007800a) (ReplayFast.packedGroup 0 0x1008a1fd2000c00d000600143d587fb0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28760 : (runProg 6 (evenMask 217) (s28760,get4 s28760 0) p28760).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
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
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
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
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 17] [60] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6551 := (m.poolC false [27, 39] [60] 0 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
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
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h38 h50 h64 h68 h76 h84 h90 h93 h102 h107 h114 h116 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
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
  have u7 := Z300
  have u71 := Z301
  have u29 := (R u93 Z1447 93)
  have u52 := (R u116 Z2666 116)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4025 u12 12) u50 50) u76 76) u114 114)
  have u67 := (R (R (R (R Z4026 u12 12) u50 50) u76 76) u114 114)
  have u5 := (R (R (R (R Z4027 u12 12) u50 50) u76 76) u114 114)
  have u69 := (R (R (R (R Z4028 u12 12) u50 50) u76 76) u114 114)
  have u20 := (R (R (R (R (R Z4762 u12 12) u50 50) u76 76) u84 84) u114 114)
  have u43 := (R (R (R (R (R Z4870 u12 12) u50 50) u76 76) u107 107) u114 114)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s28760 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4931 u50 50) u114 114),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1104,(R Z6788 u68 68),Z1104,Z1104⟩,(R u120 Z2075 120),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨(R u7 Z344 7),(R (R Z5495 u50 50) u114 114),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1352,Z6946,Z1352,Z1352⟩,Z2304,Z3341⟩,⟨⟨(R Z676 u30 30),(R (R Z5858 u50 50) u114 114),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u93 Z1592 93),Z7408,(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2472,Z3612⟩,⟨⟨(R u1 Z817 1),Z6386,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1833,Z7623,Z1833,Z1833⟩,(R Z2767 u125 125),Z3862⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5017,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1128,(R Z6835 u68 68),Z1128,Z1128⟩,Z2149,(R u121 Z3057 121)⟩,⟨⟨(R u65 Z421 65),(R (R Z5638 u50 50) u114 114),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,Z7068,Z1389,Z1389⟩,(R Z2342 u125 125),Z3390⟩,⟨⟨Z700,(R Z5998 u68 68),Z700,Z700⟩,⟨Z1640,Z7497,Z1640,Z1640⟩,(R Z2505 u128 128),Z3670⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z6478,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u38 Z1874 38),(R Z7741 u28 28),(R u38 Z1874 38),(R u38 Z1874 38)⟩,(R Z2850 u56 56),Z3885⟩⟩,⟨⟨⟨Z284,(R (R Z5216 u50 50) u114 114),Z284,Z284⟩,⟨(R u71 Z1167 71),(R Z6875 u68 68),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2186,(R u62 Z3191 62)⟩,⟨⟨(R Z488 u76 76),Z5761,(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u93 Z1485 93),(R Z7129 u28 28),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R u126 Z2377 126),Z3456⟩,⟨⟨(R u71 Z733 71),Z6115,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1695 65),Z7535,(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R u116 Z2642 116),Z3733⟩,⟨⟨(R Z969 u67 67),Z6586,(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u38 Z1940 38),Z7798,(R u38 Z1940 38),(R u38 Z1940 38)⟩,(R u120 (R u116 Z2905 116) 120),(R (R Z4808 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R (R Z5302 u50 50) u114 114),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u120 Z1223 120),Z6898,(R u120 Z1223 120),(R u120 Z1223 120)⟩,Z2253,Z3255⟩,⟨⟨(R (R Z625 u5 5) u29 29),(R (R Z5823 u50 50) u114 114),(R (R Z625 u5 5) u29 29),(R (R Z625 u5 5) u29 29)⟩,⟨Z1559,Z7293,Z1559,Z1559⟩,Z2430,Z3528⟩,⟨⟨(R Z783 u12 12),Z6214,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u43 Z1773 43),Z7581,(R u43 Z1773 43),(R u43 Z1773 43)⟩,(R u116 Z2700 116),Z3821⟩,⟨⟨(R u93 Z1058 93),(R Z6733 u68 68),(R u93 Z1058 93),(R u93 Z1058 93)⟩,(R u71 Z2010 71),(R u57 Z2945 57),(R (R Z4866 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4962,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1110,(R Z6799 u68 68),Z1110,Z1110⟩,(R u57 (R u43 Z2086 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,⟨⟨(R u71 Z368 71),Z5504,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R Z6993 u28 28),(R Z1364 u28 28),(R Z1364 u28 28)⟩,Z2318,Z3355⟩,⟨⟨Z680,Z5939,Z680,Z680⟩,⟨Z1598,Z7418,Z1598,Z1598⟩,Z2481,Z3617⟩,⟨⟨(R u65 Z845 65),(R Z6411 u28 28),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1846,(R Z7690 u28 28),Z1846,Z1846⟩,Z2772,Z3868⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5032,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u7 Z1137 7),(R (R Z6842 u28 28) u68 68),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2161 u58 58),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z428 65),Z5648,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,Z7075,Z1393,Z1393⟩,(R Z2347 u125 125),Z3422⟩,⟨⟨Z704,(R Z6014 u68 68),Z704,Z704⟩,⟨Z1649,Z7515,Z1649,Z1649⟩,(R u57 Z2524 57),Z3691⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z6514,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨Z1914,(R Z7745 u28 28),Z1914,Z1914⟩,(R u120 Z2854 120),(R (R Z4744 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R (R Z5241 u50 50) u114 114),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u71 Z1174 71),Z6886,(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R u43 Z2196 43),(R u126 Z3206 126)⟩,⟨⟨(R (R Z492 u76 76) u90 90),(R (R Z5768 u50 50) u114 114),(R (R Z492 u76 76) u90 90),(R (R Z492 u76 76) u90 90)⟩,⟨(R (R u93 Z1496 93) u125 125),(R Z7134 u28 28),(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,(R u126 Z2390 126),Z3471⟩,⟨⟨(R u71 Z742 71),Z6138,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u65 Z1703 65),Z7547,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u116 Z2646 116),Z3753⟩,⟨⟨(R u20 Z982 20),Z6626,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z1977,Z7811,Z1977,Z1977⟩,(R u120 Z2914 120),(R (R (R (R Z4832 u12 12) u50 50) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R (R Z5437 u50 50) u114 114),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1235,(R Z6922 u28 28),Z1235,Z1235⟩,Z2279,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u93 Z631 93),Z5833,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1578,Z7300,Z1578,Z1578⟩,Z2441,Z3563⟩,⟨⟨Z798,(R Z6254 u28 28),Z798,Z798⟩,⟨(R (R Z1815 u67 67) u107 107),(R Z7590 u28 28),(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,Z2731,Z3825⟩,⟨⟨Z1076,(R Z6750 u68 68),Z1076,Z1076⟩,(R u71 Z2018 71),(R u121 Z2949 121),(R (R Z4882 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4986,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1118,(R (R Z6808 u28 28) u68 68),Z1118,Z1118⟩,(R u121 Z2115 121),(R u57 Z3031 57)⟩,⟨⟨Z387,Z5612,Z387,Z387⟩,⟨Z1375,(R Z7043 u28 28),Z1375,Z1375⟩,Z2323,Z3375⟩,⟨⟨Z684,(R Z5966 u68 68),Z684,Z684⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z7469,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2487,Z3644⟩,⟨⟨(R u65 Z853 65),Z6430,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 Z1852 116),(R Z7696 u28 28),(R u116 Z1852 116),(R u116 Z1852 116)⟩,(R u126 (R u120 Z2800 120) 126),Z3876⟩⟩,⟨⟨⟨(R u65 Z69 65),Z5041,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1145 7),(R (R Z6847 u28 28) u68 68),(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2167,(R u116 Z3106 116)⟩,⟨⟨Z440,Z5668,Z440,Z440⟩,⟨(R (R Z1443 u76 76) u90 90),Z7084,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,(R u62 (R u38 Z2356 38) 62),Z3441⟩,⟨⟨(R u7 Z713 7),Z6046,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1658 u128 128),(R Z7522 u28 28),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u121 Z2548 121),Z3707⟩,⟨⟨(R Z943 u3 3),(R Z6538 u28 28),(R Z943 u3 3),(R Z943 u3 3)⟩,⟨(R (R Z1922 u69 69) u102 102),(R Z7750 u28 28),(R (R Z1922 u69 69) u102 102),(R (R Z1922 u69 69) u102 102)⟩,(R u120 Z2860 120),(R (R Z4749 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z298 u69 69) u102 102),(R (R Z5271 u50 50) u114 114),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨(R u20 Z1183 20),Z6890,(R u20 Z1183 20),(R u20 Z1183 20)⟩,(R u43 Z2212 43),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R (R Z5774 u50 50) u114 114),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u126 (R u93 Z1530 93) 126),Z7202,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,(R u43 Z2402 43),Z3501⟩,⟨⟨(R u71 Z749 71),Z6166,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1753,Z7557,Z1753,Z1753⟩,Z2651,Z3760⟩,⟨⟨(R (R Z1044 u5 5) u29 29),Z6674,(R (R Z1044 u5 5) u29 29),(R (R Z1044 u5 5) u29 29)⟩,⟨(R u7 Z1987 7),Z7831,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u120 (R u116 Z2923 116) 120),(R (R Z4842 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5467 u50 50) u114 114),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1277 121),Z6928,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R Z2289 u107 107),Z3319⟩,⟨⟨(R u93 Z644 93),(R (R Z5841 u50 50) u114 114),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1582 93),(R Z7322 u28 28),(R u93 Z1582 93),(R u93 Z1582 93)⟩,(R Z2450 u107 107),Z3569⟩,⟨⟨(R Z805 u76 76),Z6350,(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1819,(R Z7594 u28 28),Z1819,Z1819⟩,Z2743,Z3837⟩,⟨⟨Z1088,(R Z6760 u68 68),Z1088,Z1088⟩,(R u71 Z2023 71),(R u121 Z2955 121),(R (R Z4887 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z4996 u50 50) u114 114),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1124,(R Z6814 u68 68),Z1124,Z1124⟩,(R u121 Z2128 121),(R u121 Z3045 121)⟩,⟨⟨(R u1 Z396 1),(R (R Z5626 u50 50) u114 114),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1384,Z7060,Z1384,Z1384⟩,Z2332,Z3384⟩,⟨⟨Z693,(R Z5982 u68 68),Z693,Z693⟩,⟨Z1633,Z7479,Z1633,Z1633⟩,Z2498,Z3653⟩,⟨⟨Z864,Z6450,Z864,Z864⟩,⟨(R u116 Z1861 116),Z7723,(R u116 Z1861 116),(R u116 Z1861 116)⟩,Z2836,Z3880⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u12 12),(R (R Z5046 u50 50) u114 114),(R (R Z163 u3 3) u12 12),(R (R Z163 u3 3) u12 12)⟩,⟨(R u71 Z1158 71),(R Z6864 u68 68),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2177,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R Z462 u12 12),(R (R Z5693 u50 50) u114 114),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u93 Z1475 93),Z7094,(R u93 Z1475 93),(R u93 Z1475 93)⟩,(R u62 Z2364 62),Z3447⟩,⟨⟨(R u7 Z720 7),Z6070,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u1 Z1672 1),(R Z7527 u28 28),(R u1 Z1672 1),(R u1 Z1672 1)⟩,Z2613,Z3713⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z6551 u28 28),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R u38 Z1928 38),(R Z7756 u28 28),(R u38 Z1928 38),(R u38 Z1928 38)⟩,Z2866,(R (R Z4782 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z315 7),Z5294,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R Z1206 u56 56),Z6894,(R Z1206 u56 56),(R Z1206 u56 56)⟩,(R u43 Z2245 43),(R Z3233 u64 64)⟩,⟨⟨Z599,Z5784,Z599,Z599⟩,⟨(R u126 Z1542 126),(R Z7217 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R u43 Z2408 43),Z3519⟩,⟨⟨Z774,(R Z6194 u28 28),Z774,Z774⟩,⟨(R Z1762 u114 114),Z7563,(R Z1762 u114 114),(R Z1762 u114 114)⟩,Z2659,Z3803⟩,⟨⟨(R u93 Z1051 93),(R Z6715 u68 68),(R u93 Z1051 93),(R u93 Z1051 93)⟩,(R u7 Z1995 7),(R u57 Z2940 57),(R (R Z4861 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z5483,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z6938,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,(R (R Z2293 u76 76) u107 107),Z3328⟩,⟨⟨Z654,Z5852,Z654,Z654⟩,⟨Z1588,Z7398,Z1588,Z1588⟩,Z2454,Z3579⟩,⟨⟨(R Z809 u76 76),Z6366,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨Z1825,Z7608,Z1825,Z1825⟩,Z2758,Z3858⟩,⟨⟨(R Z1100 u30 30),(R Z6780 u68 68),(R Z1100 u30 30),(R Z1100 u30 30)⟩,(R Z2055 u56 56),(R u121 Z2962 121),(R (R (R (R Z4892 u12 12) u50 50) u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4953,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,(R Z6789 u68 68),Z1105,Z1105⟩,(R u120 Z2076 120),Z3018⟩,⟨⟨(R u71 Z362 71),(R (R Z5497 u50 50) u114 114),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1358,Z6950,Z1358,Z1358⟩,Z2310,Z3351⟩,⟨⟨(R Z677 u30 30),(R (R Z5859 u50 50) u114 114),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u93 Z1594 93),Z7410,(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R Z2475 u64 64),Z3613⟩,⟨⟨(R u1 Z823 1),Z6390,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1836,Z7624,Z1836,Z1836⟩,(R Z2769 u125 125),Z3863⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5019,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1129,(R (R Z6839 u28 28) u68 68),Z1129,Z1129⟩,Z2151,(R u121 Z3059 121)⟩,⟨⟨(R u65 Z422 65),(R (R Z5639 u50 50) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,Z7069,Z1390,Z1390⟩,(R Z2344 u125 125),Z3412⟩,⟨⟨Z701,(R Z6002 u68 68),Z701,Z701⟩,⟨Z1643,Z7498,Z1643,Z1643⟩,(R Z2506 u128 128),Z3675⟩,⟨⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R Z6494 u28 28),(R (R (R Z912 u84 84) u90 90) u114 114),(R (R (R Z912 u84 84) u90 90) u114 114)⟩,⟨(R u38 Z1879 38),(R Z7742 u28 28),(R u38 Z1879 38),(R u38 Z1879 38)⟩,Z2851,Z3886⟩⟩,⟨⟨⟨Z285,Z5220,Z285,Z285⟩,⟨(R u71 Z1169 71),(R Z6878 u68 68),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2187,(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩,⟨⟨(R (R Z489 u76 76) u90 90),(R (R Z5762 u50 50) u114 114),(R (R Z489 u76 76) u90 90),(R (R Z489 u76 76) u90 90)⟩,⟨(R u93 Z1487 93),(R Z7130 u28 28),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R u126 Z2380 126),Z3458⟩,⟨⟨(R u71 Z736 71),Z6126,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1698 65),Z7536,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u116 Z2643 116),Z3735⟩,⟨⟨(R u20 Z971 20),Z6602,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u38 Z1945 38),Z7799,(R u38 Z1945 38),(R u38 Z1945 38)⟩,(R u120 Z2908 120),(R (R Z4812 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z322 71),Z5308,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u120 Z1224 120),Z6900,(R u120 Z1224 120),(R u120 Z1224 120)⟩,Z2254,Z3256⟩,⟨⟨Z626,(R (R Z5824 u50 50) u114 114),Z626,Z626⟩,⟨Z1560,Z7294,Z1560,Z1560⟩,Z2431,Z3531⟩,⟨⟨Z787,Z6218,Z787,Z787⟩,⟨(R Z1788 u3 3),Z7584,(R Z1788 u3 3),(R Z1788 u3 3)⟩,(R u120 (R u116 Z2709 116) 120),Z3822⟩,⟨⟨(R u93 Z1064 93),(R Z6734 u68 68),(R u93 Z1064 93),(R u93 Z1064 93)⟩,(R u71 Z2012 71),(R u57 Z2946 57),(R (R Z4867 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z4983,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1113,(R Z6801 u68 68),Z1113,Z1113⟩,(R u57 Z2089 57),(R u57 Z3022 57)⟩,⟨⟨(R u71 Z369 71),Z5609,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1369,(R Z6995 u28 28),Z1369,Z1369⟩,Z2319,Z3359⟩,⟨⟨Z681,(R Z5954 u68 68),Z681,Z681⟩,⟨Z1604,(R Z7445 u28 28),Z1604,Z1604⟩,Z2482,Z3619⟩,⟨⟨(R u65 Z847 65),Z6418,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 Z1847 116),(R Z7692 u28 28),(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u62 (R u38 Z2780 38) 62),Z3873⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5036 u50 50) u114 114),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1139 7),(R (R Z6843 u28 28) u68 68),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2162 u58 58),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u65 Z430 65),Z5664,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1427,Z7077,Z1427,Z1427⟩,Z2348,Z3425⟩,⟨⟨Z705,(R Z6018 u68 68),Z705,Z705⟩,⟨(R Z1654 u128 128),Z7517,(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u57 Z2525 57),Z3692⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z6518,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨(R (R Z1919 u69 69) u102 102),(R Z7747 u28 28),(R (R Z1919 u69 69) u102 102),(R (R Z1919 u69 69) u102 102)⟩,(R u120 Z2855 120),(R (R (R (R Z4745 u12 12) u50 50) u76 76) u114 114)⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u102 102),Z5243,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨(R u71 Z1175 71),Z6887,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R u43 Z2198 43),(R u126 Z3207 126)⟩,⟨⟨(R u43 Z506 43),Z5770,(R u43 Z506 43),(R u43 Z506 43)⟩,⟨(R (R u93 Z1497 93) u125 125),Z7146,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,(R u126 Z2393 126),Z3472⟩,⟨⟨(R u71 Z745 71),Z6142,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1704 65),Z7548,(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R u116 Z2647 116),Z3754⟩,⟨⟨(R (R (R u20 Z992 20) u28 28) u52 52),Z6634,(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨(R u7 Z1981 7),Z7823,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u120 (R u116 Z2916 116) 120),(R (R Z4833 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5448 u50 50) u114 114),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z6924,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,Z2280,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z632,Z5837,Z632,Z632⟩,⟨(R Z1579 u29 29),Z7302,(R Z1579 u29 29),(R Z1579 u29 29)⟩,Z2443,Z3564⟩,⟨⟨Z799,Z6294,Z799,Z799⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z7591 u28 28),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,Z2735,Z3830⟩,⟨⟨Z1077,(R Z6751 u68 68),Z1077,Z1077⟩,(R u71 Z2019 71),(R u121 Z2951 121),(R (R (R (R Z4883 u12 12) u50 50) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4987,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1119,(R Z6810 u68 68),Z1119,Z1119⟩,(R u121 Z2117 121),(R u57 (R u43 Z3032 43) 57)⟩,⟨⟨(R u1 Z389 1),Z5613,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1376,Z7054,Z1376,Z1376⟩,Z2325,Z3376⟩,⟨⟨Z686,(R Z5970 u68 68),Z686,Z686⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z7470,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2489,Z3645⟩,⟨⟨(R u65 Z854 65),Z6434,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1855,Z7705,Z1855,Z1855⟩,(R u126 Z2807 126),Z3877⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5042 u50 50) u114 114),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1146 7),(R Z6856 u68 68),(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2169,(R u116 Z3117 116)⟩,⟨⟨(R u26 Z450 26),(R (R Z5681 u50 50) u114 114),(R u26 Z450 26),(R u26 Z450 26)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z7088,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,(R u62 Z2358 62),Z3443⟩,⟨⟨(R u7 Z714 7),Z6054,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1659,(R Z7523 u28 28),Z1659,Z1659⟩,(R u121 Z2550 121),Z3708⟩,⟨⟨Z954,(R Z6542 u28 28),Z954,Z954⟩,⟨(R Z1923 u69 69),(R Z7751 u28 28),(R Z1923 u69 69),(R Z1923 u69 69)⟩,Z2863,(R (R Z4750 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z5286 u50 50) u114 114),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u20 Z1187 20),(R Z6891 u28 28),(R u20 Z1187 20),(R u20 Z1187 20)⟩,Z2242,Z3211⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R (R Z5775 u50 50) u114 114),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u126 (R u93 Z1535 93) 126),Z7204,(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,Z2404,Z3505⟩,⟨⟨(R u71 Z751 71),Z6178,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R (R Z1759 u102 102) u114 114),Z7558,(R (R Z1759 u102 102) u114 114),(R (R Z1759 u102 102) u114 114)⟩,Z2655,Z3762⟩,⟨⟨(R Z1046 u5 5),Z6690,(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u7 Z1990 7),Z7833,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R u120 Z2928 120) u128 128),(R (R (R (R Z4843 u12 12) u50 50) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z5468,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 (R u93 Z1279 93) 121),Z6932,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R (R Z2290 u76 76) u107 107),Z3321⟩,⟨⟨(R Z647 u69 69),(R (R Z5842 u50 50) u114 114),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R u93 Z1583 93),(R Z7354 u28 28),(R u93 Z1583 93),(R u93 Z1583 93)⟩,Z2451,Z3570⟩,⟨⟨(R Z806 u76 76),Z6354,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨Z1820,(R Z7596 u28 28),Z1820,Z1820⟩,Z2744,Z3840⟩,⟨⟨Z1089,(R Z6764 u68 68),Z1089,Z1089⟩,Z2024,(R u121 Z2956 121),(R (R Z4888 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨Z35,Z5014,Z35,Z35⟩,⟨Z1125,(R (R Z6829 u28 28) u68 68),Z1125,Z1125⟩,(R Z2131 u107 107),(R u121 Z3046 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z5632 u50 50) u114 114),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1386,Z7061,Z1386,Z1386⟩,Z2334,Z3385⟩,⟨⟨Z695,(R Z5986 u68 68),Z695,Z695⟩,⟨Z1635,(R Z7491 u28 28),Z1635,Z1635⟩,(R Z2501 u128 128),Z3661⟩,⟨⟨(R u26 Z869 26),(R Z6454 u28 28),(R u26 Z869 26),(R u26 Z869 26)⟩,⟨(R Z1866 u68 68),(R Z7733 u28 28),(R Z1866 u68 68),(R Z1866 u68 68)⟩,Z2838,Z3881⟩⟩,⟨⟨⟨Z247,Z5052,Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z6865 u68 68),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2180,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨Z473,(R (R Z5694 u50 50) u114 114),Z473,Z473⟩,⟨(R u93 Z1476 93),(R Z7097 u28 28),(R u93 Z1476 93),(R u93 Z1476 93)⟩,(R u62 (R u38 Z2365 38) 62),Z3449⟩,⟨⟨(R u7 Z722 7),Z6082,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1689 65),(R Z7528 u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2625,Z3715⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R Z6554 u28 28),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u38 Z1931 38),(R Z7759 u28 28),(R u38 Z1931 38),(R u38 Z1931 38)⟩,Z2868,(R (R Z4803 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z316 7),(R (R Z5298 u50 50) u114 114),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u120 Z1212 120),Z6895,(R u120 Z1212 120),(R u120 Z1212 120)⟩,(R u43 Z2247 43),(R Z3234 u64 64)⟩,⟨⟨(R (R Z620 u5 5) u29 29),Z5785,(R (R Z620 u5 5) u29 29),(R (R Z620 u5 5) u29 29)⟩,⟨(R u126 Z1546 126),(R Z7250 u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u43 Z2413 43),Z3521⟩,⟨⟨(R Z779 u12 12),Z6198,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1763 u102 102) u114 114),Z7565,(R (R Z1763 u102 102) u114 114),(R (R Z1763 u102 102) u114 114)⟩,Z2665,Z3805⟩,⟨⟨Z1053,(R Z6716 u68 68),Z1053,Z1053⟩,(R u7 Z1996 7),(R u57 Z2941 57),(R (R (R (R Z4862 u12 12) u50 50) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 Z341 7),(R (R Z5488 u50 50) u114 114),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z6939,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,(R Z2294 u76 76),Z3333⟩,⟨⟨Z657,(R (R Z5853 u50 50) u114 114),Z657,Z657⟩,⟨Z1589,Z7400,Z1589,Z1589⟩,Z2459,Z3606⟩,⟨⟨(R Z810 u76 76),Z6370,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1827,Z7613,Z1827,Z1827⟩,Z2761,Z3859⟩,⟨⟨(R Z1101 u30 30),(R Z6782 u68 68),(R Z1101 u30 30),(R Z1101 u30 30)⟩,(R u120 Z2062 120),(R u121 Z2963 121),(R (R (R (R Z4893 u12 12) u50 50) u76 76) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4959,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1107,(R (R Z6796 u28 28) u68 68),Z1107,Z1107⟩,(R Z2078 u102 102),(R u57 Z3019 57)⟩,⟨⟨(R u71 Z363 71),(R (R Z5498 u50 50) u114 114),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1359,(R Z6961 u28 28),Z1359,Z1359⟩,Z2313,Z3352⟩,⟨⟨(R Z678 u30 30),(R (R Z5862 u50 50) u114 114),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u93 Z1595 93),Z7412,(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R Z2477 u64 64),Z3615⟩,⟨⟨(R u65 Z840 65),Z6406,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1839 u52 52),Z7627,(R Z1839 u52 52),(R Z1839 u52 52)⟩,(R Z2770 u125 125),Z3864⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5020,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1132 7),(R (R Z6840 u28 28) u68 68),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2157 u58 58),Z3071⟩,⟨⟨(R u65 Z424 65),(R (R Z5641 u50 50) u114 114),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R Z7072 u28 28),Z1391,Z1391⟩,(R Z2345 u125 125),Z3413⟩,⟨⟨Z702,(R Z6006 u68 68),Z702,Z702⟩,⟨Z1644,(R Z7512 u28 28),Z1644,Z1644⟩,Z2507,Z3677⟩,⟨⟨(R (R Z913 u84 84) u114 114),Z6502,(R (R Z913 u84 84) u114 114),(R (R Z913 u84 84) u114 114)⟩,⟨(R Z1897 u5 5),(R Z7743 u28 28),(R Z1897 u5 5),(R Z1897 u5 5)⟩,(R u120 Z2852 120),(R (R Z4736 u12 12) u76 76)⟩⟩,⟨⟨⟨Z287,Z5235,Z287,Z287⟩,⟨(R u71 Z1171 71),Z6884,(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2188,(R u126 Z3204 126)⟩,⟨⟨(R (R Z490 u76 76) u90 90),Z5763,(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R u93 Z1490 93),(R Z7132 u28 28),(R u93 Z1490 93),(R u93 Z1490 93)⟩,(R u126 Z2384 126),Z3469⟩,⟨⟨(R u71 Z739 71),(R Z6130 u28 28),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u65 Z1700 65),Z7539,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u116 Z2644 116),Z3737⟩,⟨⟨(R u20 Z973 20),Z6610,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u38 Z1948 38),Z7800,(R u38 Z1948 38),(R u38 Z1948 38)⟩,(R u120 (R u116 Z2910 116) 120),(R (R Z4828 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5433,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u120 Z1228 120),Z6918,(R u120 Z1228 120),(R u120 Z1228 120)⟩,Z2256,Z3257⟩,⟨⟨(R u93 Z628 93),(R (R Z5826 u50 50) u114 114),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨Z1562,(R Z7297 u28 28),Z1562,Z1562⟩,Z2435,Z3534⟩,⟨⟨Z788,Z6222,Z788,Z788⟩,⟨(R (R Z1813 u67 67) u107 107),(R Z7588 u28 28),(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,(R u116 (R (R Z2716 u84 84) u114 114) 116),Z3823⟩,⟨⟨(R u93 Z1067 93),(R (R Z6738 u28 28) u68 68),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u71 Z2013 71),(R u57 Z2947 57),(R (R Z4876 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4984,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1114,(R Z6802 u68 68),Z1114,Z1114⟩,(R u57 (R u43 Z2095 43) 57),(R u57 Z3029 57)⟩,⟨⟨(R u71 Z370 71),Z5610,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1372,(R Z6996 u28 28),Z1372,Z1372⟩,Z2320,Z3372⟩,⟨⟨Z682,(R Z5958 u68 68),Z682,Z682⟩,⟨Z1606,(R Z7446 u28 28),Z1606,Z1606⟩,Z2484,Z3620⟩,⟨⟨(R u65 Z849 65),Z6422,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1849,(R Z7693 u28 28),Z1849,Z1849⟩,(R u62 Z2781 62),Z3874⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5038,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1141 7),(R (R Z6844 u28 28) u68 68),(R u7 Z1141 7),(R u7 Z1141 7)⟩,Z2164,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z431 65),Z5665,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z7078,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,(R u62 Z2351 62),Z3427⟩,⟨⟨(R u7 Z707 7),Z6030,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R Z1655 u128 128),Z7518,(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u121 Z2544 121),Z3694⟩,⟨⟨Z917,Z6522,Z917,Z917⟩,⟨(R (R Z1920 u69 69) u102 102),(R Z7748 u28 28),(R (R Z1920 u69 69) u102 102),(R (R Z1920 u69 69) u102 102)⟩,(R u120 Z2856 120),(R (R Z4746 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u102 102),Z5248,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1177,Z6888,Z1177,Z1177⟩,(R u43 Z2207 43),(R u126 Z3208 126)⟩,⟨⟨(R (R Z514 u3 3) u12 12),Z5772,(R (R Z514 u3 3) u12 12),(R (R Z514 u3 3) u12 12)⟩,⟨(R (R u93 Z1498 93) u125 125),Z7147,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,(R Z2396 u102 102),Z3475⟩,⟨⟨(R u71 Z746 71),Z6154,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1712,Z7549,Z1712,Z1712⟩,(R u116 Z2648 116),Z3756⟩,⟨⟨(R (R (R u20 Z995 20) u28 28) u52 52),Z6638,(R (R (R u20 Z995 20) u28 28) u52 52),(R (R (R u20 Z995 20) u28 28) u52 52)⟩,⟨(R u7 Z1984 7),Z7824,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u120 (R u116 Z2917 116) 120),(R (R Z4834 u12 12) u76 76)⟩⟩,⟨⟨⟨Z334,Z5465,Z334,Z334⟩,⟨(R u121 (R u93 Z1274 93) 121),Z6925,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,Z2282,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u93 Z635 93),(R (R Z5838 u50 50) u114 114),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1580 93),Z7303,(R u93 Z1580 93),(R u93 Z1580 93)⟩,(R Z2448 u107 107),Z3566⟩,⟨⟨Z800,(R Z6310 u28 28),Z800,Z800⟩,⟨(R (R Z1817 u67 67) u107 107),(R Z7592 u28 28),(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,Z2740,Z3833⟩,⟨⟨Z1079,(R Z6753 u68 68),Z1079,Z1079⟩,(R u71 Z2021 71),(R u121 Z2952 121),(R (R Z4884 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4989,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1121,(R Z6811 u68 68),Z1121,Z1121⟩,(R u121 Z2119 121),(R u57 Z3033 57)⟩,⟨⟨(R u1 Z392 1),Z5615,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1379,Z7055,Z1379,Z1379⟩,Z2326,Z3380⟩,⟨⟨Z687,(R Z5974 u68 68),Z687,Z687⟩,⟨(R (R Z1630 u30 30) u64 64),Z7475,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,Z2491,Z3649⟩,⟨⟨(R u65 Z856 65),Z6438,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 Z1856 116),Z7708,(R u116 Z1856 116),(R u116 Z1856 116)⟩,(R u126 (R u120 Z2813 120) 126),Z3878⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5043 u50 50) u114 114),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1148 7),(R Z6858 u68 68),(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2171,(R Z3120 u128 128)⟩,⟨⟨(R u26 Z459 26),(R (R Z5687 u50 50) u114 114),(R u26 Z459 26),(R u26 Z459 26)⟩,⟨(R (R Z1445 u76 76) u84 84),Z7091,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,(R u62 Z2360 62),Z3445⟩,⟨⟨(R u7 Z716 7),Z6058,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u1 Z1663 1),(R Z7524 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u121 Z2551 121),Z3710⟩,⟨⟨Z956,(R Z6546 u28 28),Z956,Z956⟩,⟨(R u38 Z1925 38),(R Z7753 u28 28),(R u38 Z1925 38),(R u38 Z1925 38)⟩,Z2864,(R (R (R (R Z4778 u12 12) u50 50) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z5287,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z1193 20),Z6892,(R u20 Z1193 20),(R u20 Z1193 20)⟩,(R u43 Z2243 43),Z3231⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R (R Z5777 u50 50) u114 114),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u126 (R u93 Z1536 93) 126),Z7212,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,(R u43 Z2406 43),Z3512⟩,⟨⟨Z758,Z6182,Z758,Z758⟩,⟨(R Z1760 u102 102),Z7560,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2656,Z3763⟩,⟨⟨(R (R Z1047 u5 5) u29 29),Z6698,(R (R Z1047 u5 5) u29 29),(R (R Z1047 u5 5) u29 29)⟩,⟨(R u7 Z1992 7),Z7837,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2938 57),(R (R Z4847 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z5472,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z6933,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R (R Z2291 u76 76) u107 107),Z3323⟩,⟨⟨Z652,Z5848,Z652,Z652⟩,⟨Z1585,(R Z7355 u28 28),Z1585,Z1585⟩,(R Z2452 u107 107),Z3572⟩,⟨⟨(R Z807 u76 76),Z6358,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨Z1822,Z7605,Z1822,Z1822⟩,Z2745,Z3841⟩,⟨⟨Z1095,(R (R Z6769 u28 28) u68 68),Z1095,Z1095⟩,Z2030,(R u121 Z2957 121),(R (R (R (R Z4889 u12 12) u50 50) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5015 u50 50) u114 114),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1126,(R Z6832 u68 68),Z1126,Z1126⟩,Z2136,(R u121 Z3048 121)⟩,⟨⟨(R u65 Z415 65),Z5633,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1387,Z7063,Z1387,Z1387⟩,Z2336,Z3386⟩,⟨⟨Z696,(R (R Z5990 u28 28) u68 68),Z696,Z696⟩,⟨Z1637,Z7494,Z1637,Z1637⟩,(R Z2503 u128 128),Z3663⟩,⟨⟨(R u26 (R u20 Z875 20) 26),Z6462,(R u26 (R u20 Z875 20) 26),(R u26 (R u20 Z875 20) 26)⟩,⟨Z1871,(R Z7734 u28 28),Z1871,Z1871⟩,(R Z2848 u56 56),Z3882⟩⟩,⟨⟨⟨(R u38 Z267 38),Z5214,(R u38 Z267 38),(R u38 Z267 38)⟩,⟨(R u71 Z1163 71),(R Z6866 u68 68),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2183,(R u62 Z3181 62)⟩,⟨⟨Z484,(R (R Z5696 u50 50) u114 114),Z484,Z484⟩,⟨(R u93 Z1481 93),(R Z7118 u28 28),(R u93 Z1481 93),(R u93 Z1481 93)⟩,(R u62 Z2367 62),Z3452⟩,⟨⟨(R u7 Z723 7),Z6110,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1692 65),(R Z7530 u28 28),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2632,Z3716⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z6558 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u38 Z1937 38),(R Z7760 u28 28),(R u38 Z1937 38),(R u38 Z1937 38)⟩,Z2869,(R (R Z4806 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R (R Z5299 u50 50) u114 114),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,⟨(R u120 Z1217 120),Z6896,(R u120 Z1217 120),(R u120 Z1217 120)⟩,(R u43 Z2248 43),(R Z3235 u64 64)⟩,⟨⟨(R Z621 u5 5),(R (R Z5817 u50 50) u114 114),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨Z1553,(R Z7252 u28 28),Z1553,Z1553⟩,Z2425,Z3524⟩,⟨⟨(R Z780 u12 12),Z6202,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1764 u102 102) u114 114),(R Z7568 u28 28),(R (R Z1764 u102 102) u114 114),(R (R Z1764 u102 102) u114 114)⟩,(R u120 (R u116 Z2697 116) 120),Z3806⟩,⟨⟨(R u93 Z1054 93),(R Z6727 u68 68),(R u93 Z1054 93),(R u93 Z1054 93)⟩,(R u7 Z1997 7),(R u57 Z2943 57),(R (R Z4863 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z342 7),Z5489,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z6941,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,Z2295,Z3337⟩,⟨⟨Z663,(R (R Z5855 u50 50) u114 114),Z663,Z663⟩,⟨(R u93 Z1590 93),Z7402,(R u93 Z1590 93),(R u93 Z1590 93)⟩,Z2461,Z3610⟩,⟨⟨Z811,Z6374,Z811,Z811⟩,⟨Z1829,Z7614,Z1829,Z1829⟩,Z2764,Z3860⟩,⟨⟨(R Z1102 u30 30),(R (R Z6783 u28 28) u68 68),(R Z1102 u30 30),(R Z1102 u30 30)⟩,(R u120 Z2064 120),(R (R u121 Z2964 121) u125 125),(R (R Z4897 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4960 u50 50) u114 114),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1108,(R Z6798 u68 68),Z1108,Z1108⟩,Z2083,(R u57 Z3020 57)⟩,⟨⟨(R u71 Z364 71),Z5502,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1363 u28 28),Z6983,(R Z1363 u28 28),(R Z1363 u28 28)⟩,Z2316,Z3353⟩,⟨⟨Z679,Z5871,Z679,Z679⟩,⟨Z1597,(R Z7413 u28 28),Z1597,Z1597⟩,(R Z2480 u64 64),Z3616⟩,⟨⟨(R u65 Z843 65),(R Z6410 u28 28),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1845,(R Z7688 u28 28),Z1845,Z1845⟩,(R Z2771 u125 125),Z3866⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5030 u50 50) u114 114),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u7 Z1135 7),(R (R Z6841 u28 28) u68 68),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2159 u58 58),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R u65 Z427 65),(R (R Z5642 u50 50) u114 114),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,Z7074,Z1392,Z1392⟩,(R Z2346 u125 125),Z3415⟩,⟨⟨Z703,(R Z6010 u68 68),Z703,Z703⟩,⟨Z1646,Z7513,Z1646,Z1646⟩,(R u57 Z2518 57),Z3689⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z6506,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨Z1911,(R Z7744 u28 28),Z1911,Z1911⟩,(R u120 Z2853 120),(R (R Z4738 u12 12) u76 76)⟩⟩,⟨⟨⟨Z290,Z5237,Z290,Z290⟩,⟨(R u71 Z1172 71),Z6885,(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R u43 Z2194 43),(R u126 Z3205 126)⟩,⟨⟨(R Z491 u90 90),Z5767,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R (R u93 Z1495 93) u125 125),(R Z7133 u28 28),(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,(R u126 Z2386 126),Z3470⟩,⟨⟨(R u71 Z740 71),Z6134,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u65 Z1701 65),Z7543,(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R u116 Z2645 116),Z3739⟩,⟨⟨(R u20 Z976 20),Z6614,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u38 Z1949 38),Z7808,(R u38 Z1949 38),(R u38 Z1949 38)⟩,(R u120 (R u116 Z2911 116) 120),(R (R Z4831 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5436,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1229 u84 84),Z6919,(R Z1229 u84 84),(R Z1229 u84 84)⟩,Z2259,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨Z629,(R (R Z5827 u50 50) u114 114),Z629,Z629⟩,⟨(R Z1574 u29 29),Z7299,(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2437,Z3550⟩,⟨⟨Z794,Z6230,Z794,Z794⟩,⟨(R Z1814 u67 67),(R Z7589 u28 28),(R Z1814 u67 67),(R Z1814 u67 67)⟩,Z2719,Z3824⟩,⟨⟨(R Z1072 u69 69),(R Z6744 u68 68),(R Z1072 u69 69),(R Z1072 u69 69)⟩,(R u71 Z2016 71),(R (R u57 Z2948 57) u58 58),(R (R (R (R Z4877 u12 12) u50 50) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4985 u50 50) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1116,(R Z6803 u68 68),Z1116,Z1116⟩,(R u57 (R u43 Z2099 43) 57),(R u57 (R u43 Z3030 43) 57)⟩,⟨⟨(R Z386 u68 68),(R (R Z5611 u50 50) u114 114),(R Z386 u68 68),(R Z386 u68 68)⟩,⟨Z1373,(R Z6998 u28 28),Z1373,Z1373⟩,Z2322,Z3373⟩,⟨⟨Z683,(R Z5962 u68 68),Z683,Z683⟩,⟨Z1614,(R Z7448 u28 28),Z1614,Z1614⟩,Z2485,Z3642⟩,⟨⟨(R u65 Z851 65),Z6426,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u116 Z1850 116),(R Z7694 u28 28),(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u62 (R u38 Z2792 38) 62),Z3875⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5040,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1143 7),(R (R Z6845 u28 28) u68 68),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2166,(R u116 Z3105 116)⟩,⟨⟨Z436,(R (R Z5666 u50 50) u114 114),Z436,Z436⟩,⟨(R (R Z1442 u84 84) u90 90),Z7082,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,(R u62 Z2354 62),Z3430⟩,⟨⟨(R u7 Z710 7),Z6031,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1656 u128 128),Z7519,(R Z1656 u128 128),(R Z1656 u128 128)⟩,(R u121 Z2547 121),Z3696⟩,⟨⟨(R u20 Z926 20),(R Z6534 u28 28),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1921 u69 69) u102 102),(R Z7749 u28 28),(R (R Z1921 u69 69) u102 102),(R (R Z1921 u69 69) u102 102)⟩,(R u120 Z2859 120),(R (R Z4747 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u102 102),(R (R Z5252 u50 50) u114 114),(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1182,Z6889,Z1182,Z1182⟩,(R u43 Z2210 43),(R u126 Z3209 126)⟩,⟨⟨(R (R Z540 u67 67) u76 76),Z5773,(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R (R u93 Z1499 93) u125 125),Z7158,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,Z2401,Z3500⟩,⟨⟨(R u71 Z748 71),Z6158,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u38 Z1723 38),Z7554,(R u38 Z1723 38),(R u38 Z1723 38)⟩,(R u116 Z2649 116),Z3759⟩,⟨⟨Z1023,Z6650,Z1023,Z1023⟩,⟨(R u7 Z1986 7),Z7827,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u120 Z2920 120),(R (R Z4839 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z5466,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1276 121),Z6927,(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2285,Z3317⟩,⟨⟨(R u93 Z641 93),(R (R Z5839 u50 50) u114 114),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1581 93),Z7316,(R u93 Z1581 93),(R u93 Z1581 93)⟩,(R Z2449 u107 107),Z3568⟩,⟨⟨Z804,(R Z6311 u28 28),Z804,Z804⟩,⟨Z1818,(R Z7593 u28 28),Z1818,Z1818⟩,Z2741,Z3835⟩,⟨⟨Z1082,(R (R Z6754 u28 28) u68 68),Z1082,Z1082⟩,(R u71 Z2022 71),(R u121 Z2953 121),(R (R Z4885 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4992,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1123,(R Z6813 u68 68),Z1123,Z1123⟩,(R u121 Z2126 121),(R u57 (R u43 Z3034 43) 57)⟩,⟨⟨(R u1 Z395 1),Z5625,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1381,(R Z7058 u28 28),Z1381,Z1381⟩,Z2330,Z3382⟩,⟨⟨Z689,(R Z5978 u68 68),Z689,Z689⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z7476,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2495,Z3651⟩,⟨⟨Z859,Z6446,Z859,Z859⟩,⟨(R u116 Z1858 116),Z7714,(R u116 Z1858 116),(R u116 Z1858 116)⟩,Z2825,Z3879⟩⟩,⟨⟨⟨(R Z87 u68 68),(R (R Z5045 u50 50) u114 114),(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R u7 Z1149 7),(R Z6859 u68 68),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2173,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u26 Z460 26),Z5691,(R u26 Z460 26),(R u26 Z460 26)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z7092,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,(R u62 (R u38 Z2362 38) 62),Z3446⟩,⟨⟨(R u7 Z719 7),(R Z6062 u28 28),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u1 Z1666 1),(R Z7526 u28 28),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R Z2556 u114 114),Z3712⟩,⟨⟨Z958,(R Z6550 u28 28),Z958,Z958⟩,⟨(R u38 Z1927 38),(R Z7754 u28 28),(R u38 Z1927 38),(R u38 Z1927 38)⟩,Z2865,(R (R Z4780 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z314 7),(R (R Z5292 u50 50) u114 114),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1196,Z6893,Z1196,Z1196⟩,(R u43 Z2244 43),(R Z3232 u64 64)⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z5778 u50 50) u114 114),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u126 Z1541 126),Z7216,(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R u43 Z2407 43),Z3517⟩,⟨⟨Z773,Z6190,Z773,Z773⟩,⟨(R (R Z1761 u102 102) u114 114),Z7561,(R (R Z1761 u102 102) u114 114),(R (R Z1761 u102 102) u114 114)⟩,Z2658,Z3801⟩,⟨⟨(R (R Z1049 u5 5) u29 29),(R Z6713 u68 68),(R (R Z1049 u5 5) u29 29),(R (R Z1049 u5 5) u29 29)⟩,⟨(R u7 Z1993 7),Z7843,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57),(R (R Z4848 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z339 7),(R (R Z5482 u50 50) u114 114),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R Z6936 u28 28),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,(R (R Z2292 u76 76) u107 107),Z3326⟩,⟨⟨Z653,Z5849,Z653,Z653⟩,⟨Z1586,(R Z7357 u28 28),Z1586,Z1586⟩,(R Z2453 u107 107),Z3575⟩,⟨⟨Z808,(R Z6362 u28 28),Z808,Z808⟩,⟨Z1823,Z7607,Z1823,Z1823⟩,Z2757,Z3854⟩,⟨⟨(R Z1098 u30 30),(R Z6779 u68 68),(R Z1098 u30 30),(R Z1098 u30 30)⟩,(R u38 Z2041 38),(R u121 Z2961 121),(R (R (R (R Z4890 u12 12) u50 50) u76 76) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5016,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1127,(R Z6834 u68 68),Z1127,Z1127⟩,Z2140,(R u121 Z3055 121)⟩,⟨⟨(R u65 Z418 65),Z5636,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,Z7064,Z1388,Z1388⟩,Z2339,Z3388⟩,⟨⟨Z699,(R Z5994 u68 68),Z699,Z699⟩,⟨Z1638,Z7496,Z1638,Z1638⟩,(R Z2504 u128 128),Z3666⟩,⟨⟨(R u26 Z881 26),Z6466,(R u26 Z881 26),(R u26 Z881 26)⟩,⟨(R u38 Z1873 38),(R Z7736 u28 28),(R u38 Z1873 38),(R u38 Z1873 38)⟩,(R Z2849 u56 56),Z3883⟩⟩,⟨⟨⟨(R Z268 u5 5),Z5215,(R Z268 u5 5),(R Z268 u5 5)⟩,⟨(R u71 Z1165 71),(R Z6874 u68 68),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2185,(R u62 Z3182 62)⟩,⟨⟨(R (R Z487 u76 76) u90 90),(R (R Z5697 u50 50) u114 114),(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨(R u93 Z1484 93),(R Z7128 u28 28),(R u93 Z1484 93),(R u93 Z1484 93)⟩,(R u62 (R u38 Z2368 38) 62),Z3454⟩,⟨⟨(R u7 Z725 7),Z6114,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1694 65),Z7534,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u116 Z2640 116),Z3722⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z6566 u28 28),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u38 Z1939 38),Z7781,(R u38 Z1939 38),(R u38 Z1939 38)⟩,Z2877,(R (R (R (R Z4807 u12 12) u50 50) u76 76) u114 114)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R (R Z5301 u50 50) u114 114),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1222,Z6897,Z1222,Z1222⟩,(R u43 Z2250 43),Z3254⟩,⟨⟨(R (R Z623 u5 5) u29 29),Z5821,(R (R Z623 u5 5) u29 29),(R (R Z623 u5 5) u29 29)⟩,⟨Z1558,(R Z7253 u28 28),Z1558,Z1558⟩,Z2429,Z3525⟩,⟨⟨Z782,Z6206,Z782,Z782⟩,⟨Z1765,(R Z7578 u28 28),Z1765,Z1765⟩,(R u120 (R u116 Z2698 116) 120),Z3818⟩,⟨⟨Z1056,(R Z6732 u68 68),Z1056,Z1056⟩,(R u71 Z2007 71),(R u57 Z2944 57),(R (R Z4864 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u7 Z343 7),(R (R Z5494 u50 50) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1341,Z6942,Z1341,Z1341⟩,Z2296,Z3339⟩,⟨⟨(R Z675 u30 30),(R (R Z5856 u50 50) u114 114),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u93 Z1591 93),Z7405,(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2463,Z3611⟩,⟨⟨(R u1 Z814 1),Z6382,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1831,Z7615,Z1831,Z1831⟩,(R Z2766 u125 125),Z3861⟩,⟨⟨Z1103,(R Z6786 u68 68),Z1103,Z1103⟩,(R u120 Z2073 120),(R u126 (R u121 Z2992 121) 126),(R (R Z4900 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28760 ok28760)
