import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1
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
private def s34469 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 12214239243) (lf 90117) (lf 90117)) (node (lf 6644097059) (lf 981870486714236956) (lf 6644097059) (lf 6644097059)) (node (lf 16040714439) (lf 1035947773545726042) (lf 16040714439) (lf 16040714439)) (node (lf 3211529) (lf 8191075026037589147668) (lf 3211529) (lf 3211529))) (node (node (lf 42333143932933) (lf 109960223178824) (lf 42333143932933) (lf 42333143932933)) (node (lf 129205167022243) (lf 1026937269984591912) (lf 129205167022243) (lf 129205167022243)) (node (lf 6376087639) (lf 1026940568519524438) (lf 6376087639) (lf 6376087639)) (node (lf 3424565) (lf 999917874599149590) (lf 3424565) (lf 3424565))) (node (node (lf 7748434236364146507923) (lf 128650914381831) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828762948696850582) (lf 954857687056285740) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 131407143526567) (lf 6493992579054663139336) (lf 131407143526567) (lf 131407143526567)) (node (lf 3441003) (lf 972874287541518372) (lf 3441003) (lf 3441003))) (node (node (lf 7969822190145161576584) (lf 1053925883742339096) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 57729796874249) (lf 116560716283988) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040943823) (lf 7305604284502109274124) (lf 16040943823) (lf 16040943823)) (node (lf 774704900767711243) (lf 118759605272624) (lf 774704900767711243) (lf 774704900767711243)))) (node (node (node (lf 1597579) (lf 125353654517812) (lf 1597579) (lf 1597579)) (node (lf 29139809902597) (lf 94563100622888) (lf 29139809902597) (lf 29139809902597)) (node (lf 5839151171) (lf 954873080219074632) (lf 5839151171) (lf 5839151171)) (node (lf 3326223) (lf 8560081965106489327636) (lf 3326223) (lf 3326223))) (node (node (lf 1433745) (lf 125351037075467) (lf 1433745) (lf 1433745)) (node (lf 11068262641749675245580) (lf 126451891093544) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 193520355377184) (lf 1053967665184194660) (lf 193520355377184) (lf 193520355377184)) (node (lf 3293511) (lf 999917874867585050) (lf 3293511) (lf 3293511))) (node (node (lf 954848893111279762) (lf 83570937102360) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 401441) (lf 12214435892) (lf 401441) (lf 401441)) (node (lf 66527500755017) (lf 828759097586614280) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473785) (lf 8560289139485441769508) (lf 3473785) (lf 3473785))) (node (node (lf 6862900449933387776138) (lf 8412490002516081475612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 14564270217) (lf 119858981978188) (lf 14564270217) (lf 14564270217)) (node (lf 130857454665904) (lf 6494001588452941152268) (lf 130857454665904) (lf 130857454665904)) (node (lf 1026906486276390940) (lf 936857586492899398) (lf 1026906486276390940) (lf 1026906486276390940)))) (node (node (node (lf 1122439) (lf 12214517771) (lf 1122439) (lf 1122439)) (node (lf 1324114368157466630) (lf 12214435880) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 118761551708308) (lf 1026937269984591948) (lf 118761551708308) (lf 118761551708308)) (node (lf 3293467) (lf 8560289130689348747284) (lf 3293467) (lf 3293467))) (node (node (lf 5435957261) (lf 1053958870366240852) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 1035927981396901932) (lf 16040468655) (lf 16040468655)) (node (lf 15772442787) (lf 5682263782215928414216) (lf 15772442787) (lf 15772442787)) (node (lf 3391829) (lf 828759099197227040) (lf 3391829) (lf 3391829))) (node (node (lf 819738705199775878) (lf 102266796441624) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 15369576643) (lf 12483231796) (lf 15369576643) (lf 15369576643)) (node (lf 128108541542600) (lf 8560181037701221892104) (lf 128108541542600) (lf 128108541542600)) (node (lf 3506559) (lf 1071957877524906022) (lf 3506559) (lf 3506559))) (node (node (lf 86322065875085) (lf 954863187030343708) (lf 86322065875085) (lf 86322065875085)) (node (lf 1053955576127045770) (lf 1035953270835429476) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 135255098540210) (lf 7453376395475658784780) (lf 135255098540210) (lf 135255098540210)) (node (lf 109960223064104) (lf 1071978769453793374) (lf 109960223064104) (lf 109960223064104)))) (node (node (node (lf 110511187435657) (lf 12483354710) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727112224777) (lf 109956263641128) (lf 57727112224777) (lf 57727112224777)) (node (lf 52232909840411) (lf 1053968763756265548) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 8560054944608236683286) (lf 3162411) (lf 3162411))) (node (node (lf 14027202705) (lf 1053962168632688730) (lf 14027202705) (lf 14027202705)) (node (lf 12282388643) (lf 8412616112101741101100) (lf 12282388643) (lf 12282388643)) (node (lf 57731273252903) (lf 972859992011096072) (lf 57731273252903) (lf 57731273252903)) (node (lf 3440993) (lf 972891879459389472) (lf 3440993) (lf 3440993))) (node (node (lf 119307280507017) (lf 8633977029991542095896) (lf 119307280507017) (lf 119307280507017)) (node (lf 98531217785703672605851654) (lf 116556286296116) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 130857656139946) (lf 6124985642184786214924) (lf 130857656139946) (lf 130857656139946)) (node (lf 83572212465688) (lf 828759099868315690) (lf 83572212465688) (lf 83572212465688))) (node (node (lf 2214830105) (lf 8486403079600620503068) (lf 2214830105) (lf 2214830105)) (node (lf 6376005711) (lf 125356808634444) (lf 6376005711) (lf 6376005711)) (node (lf 206716307161204) (lf 972859992816402452) (lf 206716307161204) (lf 206716307161204)) (node (lf 94563100622855) (lf 8781695125257353756746) (lf 94563100622855) (lf 94563100622855))))) (node (node (node (node (lf 155659) (lf 109960223064116) (lf 155659) (lf 155659)) (node (lf 15235063971) (lf 8412697168098940895260) (lf 15235063971) (lf 15235063971)) (node (lf 5436465225) (lf 1053967669613379684) (lf 5436465225) (lf 5436465225)) (node (lf 3326217) (lf 6494001592850987663380) (lf 3326217) (lf 3326217))) (node (node (lf 81000834017446539126980612) (lf 1026930675263766600) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8633913990596238000266) (lf 119852807929896) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 778319) (lf 1035953265466703958) (lf 778319) (lf 778319)) (node (lf 3350935) (lf 8781695096670051434518) (lf 3350935) (lf 3350935))) (node (node (lf 29139004497941) (lf 7379400274593406222360) (lf 29139004497941) (lf 29139004497941)) (node (lf 1107986675685179542) (lf 1053936877918928940) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 131407143297191) (lf 972867688592605192) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244399) (lf 118759605174308) (lf 3244399) (lf 3244399))) (node (node (lf 10404368996933625331722) (lf 954848888546983964) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 14564270279) (lf 126456320933990) (lf 14564270279) (lf 14564270279)) (node (lf 131407411994831) (lf 6272613637970259607564) (lf 131407411994831) (lf 131407411994831)) (node (lf 100066028216348) (lf 7674737344151785357360) (lf 100066028216348) (lf 100066028216348)))) (node (node (node (lf 873787397950750854) (lf 128652189450292) (lf 873787397950750854) (lf 873787397950750854)) (node (lf 88255274378863047984037892) (lf 1053936877918584872) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14295916691) (lf 1053952271081717832) (lf 14295916691) (lf 14295916691)) (node (lf 3277077) (lf 999900282278887444) (lf 3277077) (lf 3277077))) (node (node (lf 1695883) (lf 128649974611979) (lf 1695883) (lf 1695883)) (node (lf 11068532859376786243596) (lf 94563100688428) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 7181475939) (lf 936825696159399948) (lf 7181475939) (lf 7181475939)) (node (lf 3457353) (lf 7674584212968361459744) (lf 3457353) (lf 3457353))) (node (node (lf 1237015) (lf 774702703892070424) (lf 1237015) (lf 1237015)) (node (lf 6644392003) (lf 125356540198964) (lf 6644392003) (lf 6644392003)) (node (lf 66527500738601) (lf 972874285662470152) (lf 66527500738601) (lf 66527500738601)) (node (lf 3219847) (lf 7305703377987562766374) (lf 3219847) (lf 3219847))) (node (node (lf 8043618172539877081226) (lf 100066027536412) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 128107132035209) (lf 116560447062100) (lf 128107132035209) (lf 128107132035209)) (node (lf 974931) (lf 7674593209172499939340) (lf 974931) (lf 974931)) (node (lf 1053928081825431563) (lf 1071965575314260038) (lf 1053928081825431563) (lf 1053928081825431563)))) (node (node (node (lf 1122313) (lf 12214796299) (lf 1122313) (lf 1122313)) (node (lf 1035923583015338118) (lf 125356540198952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12618104422856248672326) (lf 119852807929932) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3473693) (lf 828750302432985110) (lf 3473693) (lf 3473693))) (node (node (lf 3288604689) (lf 119855827861590) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 102266124730412) (lf 1450033) (lf 1450033)) (node (lf 13134604257418583777378) (lf 828743704423596040) (lf 13134604257418583777378) (lf 13134604257418583777378)) (node (lf 3359063) (lf 891813892027105312) (lf 3359063) (lf 3359063))) (node (node (lf 18143619768341) (lf 1026920780799967256) (lf 18143619768341) (lf 18143619768341)) (node (lf 15302459586) (lf 1053952271081603124) (lf 15302459586) (lf 15302459586)) (node (lf 61030076801099) (lf 8191291192222633558024) (lf 61030076801099) (lf 61030076801099)) (node (lf 12483354635) (lf 8191246172719034187814) (lf 12483354635) (lf 12483354635))) (node (node (lf 87971467575436) (lf 100066028093468) (lf 87971467575436) (lf 87971467575436)) (node (lf 59928820162635) (lf 128655075246186) (lf 59928820162635) (lf 59928820162635)) (node (lf 958517) (lf 8560181039900245147660) (lf 958517) (lf 958517)) (node (lf 119855827861544) (lf 972891882009526342) (lf 119855827861544) (lf 119855827861544)))) (node (node (node (lf 109961364447366) (lf 119859250815066) (lf 109961364447366) (lf 109961364447366)) (node (lf 1400875) (lf 1026930672914726952) (lf 1400875) (lf 1400875)) (node (lf 1558297154224209946) (lf 1026937269984608340) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3309867) (lf 936849887629803542) (lf 3309867) (lf 3309867))) (node (node (lf 1812111379) (lf 119855828107354) (lf 1812111379) (lf 1812111379)) (node (lf 837769598262853778) (lf 954857684640301100) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 108203214782563847118798886) (lf 7674539163777948139528) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391845) (lf 8560289137286418513952) (lf 3391845) (lf 3391845))) (node (node (lf 119307817394325) (lf 1026904284635693080) (lf 119307817394325) (lf 119307817394325)) (node (lf 127007083520195) (lf 128649974693940) (lf 127007083520195) (lf 127007083520195)) (node (lf 7315742821) (lf 7305577262904345001996) (lf 7315742821) (lf 7315742821)) (node (lf 981868290710913048) (lf 999900283755282474) (lf 981868290710913048) (lf 981868290710913048))) (node (node (lf 88521357631641) (lf 85767678951452) (lf 88521357631641) (lf 88521357631641)) (node (lf 7449731147) (lf 116560715497556) (lf 7449731147) (lf 7449731147)) (node (lf 210014640652382) (lf 7305604288900155785236) (lf 210014640652382) (lf 210014640652382)) (node (lf 954857684640038923) (lf 8560289163674697580624) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 548883) (lf 9328754740) (lf 548883) (lf 548883)) (node (lf 12013887651) (lf 8634103132980131954716) (lf 12013887651) (lf 12013887651)) (node (lf 12396576851988690042896) (lf 128655343681642) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3260685) (lf 8191102047635353419796) (lf 3260685) (lf 3260685))) (node (node (lf 85771571798154) (lf 1053952273028038728) (lf 85771571798154) (lf 85771571798154)) (node (lf 26941055131661) (lf 8053768232) (lf 26941055131661) (lf 26941055131661)) (node (lf 14967062686) (lf 126451891093590) (lf 14967062686) (lf 14967062686)) (node (lf 3506497) (lf 7453205266386399789082) (lf 3506497) (lf 3506497))) (node (node (lf 46732801187861) (lf 702645112806801432) (lf 46732801187861) (lf 46732801187861)) (node (lf 12416630936) (lf 8634058105779951190060) (lf 12416630936) (lf 12416630936)) (node (lf 8781695141208057757862) (lf 7453232278088559411208) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3482023) (lf 7674737337554715590692) (lf 3482023) (lf 3482023))) (node (node (lf 120407194837147) (lf 1053928081825529884) (lf 120407194837147) (lf 120407194837147)) (node (lf 128107132035271) (lf 954873084379824200) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040927409) (lf 7674566187574735667212) (lf 16040927409) (lf 16040927409)) (node (lf 102265051504668) (lf 8560199074089963962416) (lf 102265051504668) (lf 102265051504668)))) (node (node (node (lf 1409392645) (lf 12483739783) (lf 1409392645) (lf 1409392645)) (node (lf 15302172834) (lf 109955995041832) (lf 15302172834) (lf 15302172834)) (node (lf 1744981) (lf 981894677983346760) (lf 1744981) (lf 1744981)) (node (lf 3227927) (lf 972886381095862292) (lf 3227927) (lf 3227927))) (node (node (lf 1433759) (lf 9329115212) (lf 1433759) (lf 1433759)) (node (lf 97318390243469) (lf 1035922479140732972) (lf 97318390243469) (lf 97318390243469)) (node (lf 15504023779) (lf 5682227753418909384712) (lf 15504023779) (lf 15504023779)) (node (lf 3342667) (lf 6494001599448057430048) (lf 3342667) (lf 3342667))) (node (node (lf 1252047977019793414) (lf 102264782356504) (lf 1252047977019793414) (lf 1252047977019793414)) (node (lf 1728707) (lf 109963645616180) (lf 1728707) (lf 1728707)) (node (lf 13282128667113555558440) (lf 936849886690279432) (lf 13282128667113555558440) (lf 13282128667113555558440)) (node (lf 3441021) (lf 8560081975002093977638) (lf 3441021) (lf 3441021))) (node (node (lf 15944730714125) (lf 85767678754844) (lf 15944730714125) (lf 15944730714125)) (node (lf 58829979623499) (lf 116560447340628) (lf 58829979623499) (lf 58829979623499)) (node (lf 679987) (lf 7305676342096147333132) (lf 679987) (lf 679987)) (node (lf 85771236081692) (lf 118761215950928) (lf 85771236081692) (lf 85771236081692)))) (node (node (node (lf 22541666230281) (lf 109963646165064) (lf 22541666230281) (lf 22541666230281)) (node (lf 26940786663461) (lf 109963645616168) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311307448473) (lf 8053768268) (lf 119311307448473) (lf 119311307448473)) (node (lf 3309861) (lf 8191075027137100775446) (lf 3309861) (lf 3309861))) (node (node (lf 10805715085) (lf 128651921014870) (lf 10805715085) (lf 10805715085)) (node (lf 1369121227708629008) (lf 1026922981165400108) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 13134604257418583777316) (lf 8191020976244990836744) (lf 13134604257418583777316) (lf 13134604257418583777316)) (node (lf 3359067) (lf 999900283084193824) (lf 3359067) (lf 3359067))) (node (node (lf 88520954929301) (lf 102264782553112) (lf 88520954929301) (lf 88520954929301)) (node (lf 1630279) (lf 119852807847988) (lf 1630279) (lf 1630279)) (node (lf 13355938164705535475754) (lf 1071975467697684488) (lf 13355938164705535475754) (lf 13355938164705535475754)) (node (lf 702645113813434392) (lf 972891879862042662) (lf 702645113813434392) (lf 702645113813434392))) (node (node (lf 10805829783) (lf 102265051070492) (lf 10805829783) (lf 10805829783)) (node (lf 1495254455284244554) (lf 981894682412531784) (lf 1495254455284244554) (lf 1495254455284244554)) (node (lf 8121147479) (lf 8191291194421656813580) (lf 8121147479) (lf 8121147479)) (node (lf 126453166161960) (lf 999917877820375110) (lf 126453166161960) (lf 126453166161960)))) (node (node (node (lf 221195) (lf 125356808953956) (lf 221195) (lf 221195)) (node (lf 96218878664867) (lf 116553870311464) (lf 96218878664867) (lf 96218878664867)) (node (lf 122610245001371) (lf 8412697198885266473044) (lf 122610245001371) (lf 122610245001371)) (node (lf 3457325) (lf 1071957876451164182) (lf 3457325) (lf 3457325))) (node (node (lf 10403094675) (lf 1053967666459263076) (lf 10403094675) (lf 10403094675)) (node (lf 1387172460461588500) (lf 1035922479140929580) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 128108608643239) (lf 6493974564656153624584) (lf 128108608643239) (lf 128108608643239)) (node (lf 3424615) (lf 7674593222366639472676) (lf 3424615) (lf 3424615))) (node (node (lf 101715631349897) (lf 8486457120597125791768) (lf 101715631349897) (lf 101715631349897)) (node (lf 8486430125394151096454) (lf 119854821228596) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315693613) (lf 8191020978444014092300) (lf 7315693613) (lf 7315693613)) (node (lf 1035911486507892760) (lf 8560199070791429079082) (lf 1035911486507892760) (lf 1035911486507892760))) (node (node (lf 88521290514576) (lf 1053928081825824796) (lf 88521290514576) (lf 88521290514576)) (node (lf 14027448523) (lf 1053958873520357460) (lf 14027448523) (lf 14027448523)) (node (lf 3252619) (lf 8781343814799604269076) (lf 3252619) (lf 3252619)) (node (lf 1026915282369413164) (lf 8781695136252470034526) (lf 1026915282369413164) (lf 1026915282369413164))))) (node (node (node (node (lf 1335431) (lf 119855827861556) (lf 1335431) (lf 1335431)) (node (lf 29139809902627) (lf 1053928082765594652) (lf 29139809902627) (lf 29139809902627)) (node (lf 1728595) (lf 1053952271081635912) (lf 1728595) (lf 1728595)) (node (lf 3211535) (lf 828759098391920660) (lf 3211535) (lf 3211535))) (node (node (lf 1216014781417340934) (lf 116553870311435) (lf 1216014781417340934) (lf 1216014781417340934)) (node (lf 26941055082509) (lf 1035953265466703912) (lf 26941055082509) (lf 26941055082509)) (node (lf 6376005665) (lf 1026940569861783642) (lf 6376005665) (lf 6376005665)) (node (lf 3162439) (lf 828753601236353050) (lf 3162439) (lf 3162439))) (node (node (lf 117108257235091) (lf 102264782258200) (lf 117108257235091) (lf 117108257235091)) (node (lf 12550815898) (lf 8634112148975479734316) (lf 12550815898) (lf 12550815898)) (node (lf 1908841) (lf 8560036922513145774088) (lf 1908841) (lf 1908841)) (node (lf 3375481) (lf 8560226089090658467876) (lf 3375481) (lf 3375481))) (node (node (lf 102815008776339) (lf 774704902915325980) (lf 102815008776339) (lf 102815008776339)) (node (lf 14564335817) (lf 1053952276182155336) (lf 14564335817) (lf 14564335817)) (node (lf 1908945) (lf 828752500785184780) (lf 1908945) (lf 1908945)) (node (lf 85770967367708) (lf 1044953872617766960) (lf 85770967367708) (lf 85770967367708)))) (node (node (node (lf 73735) (lf 12214435851) (lf 73735) (lf 73735)) (node (lf 56627600613411) (lf 128649974415400) (lf 56627600613411) (lf 56627600613411)) (node (lf 14564368595) (lf 1035937873511891016) (lf 14564368595) (lf 14564368595)) (node (lf 3162395) (lf 8560226080294565445652) (lf 3162395) (lf 3162395))) (node (node (lf 1187857) (lf 1026937272601968724) (lf 1187857) (lf 1187857)) (node (lf 95119165653132) (lf 900819992575541292) (lf 95119165653132) (lf 95119165653132)) (node (lf 15772475619) (lf 7674476113383164837896) (lf 15772475619) (lf 15772475619)) (node (lf 3178833) (lf 972868789714862112) (lf 3178833) (lf 3178833))) (node (node (lf 100615985504407) (lf 83568655499288) (lf 100615985504407) (lf 100615985504407)) (node (lf 15235342531) (lf 119859250413620) (lf 15235342531) (lf 15235342531)) (node (lf 15638257893) (lf 1071957875511640072) (lf 15638257893) (lf 15638257893)) (node (lf 3359103) (lf 936849888703545382) (lf 3359103) (lf 3359103))) (node (node (lf 1279038238836817932) (lf 1053928081825628188) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 120410416439491) (lf 128655075131478) (lf 120410416439491) (lf 120410416439491)) (node (lf 2023603) (lf 972874285930905612) (lf 2023603) (lf 2023603)) (node (lf 12214140939) (lf 122060287705182) (lf 12214140939) (lf 12214140939)))) (node (node (node (lf 79791760533807327459983364) (lf 12483387468) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 125356808634408) (lf 57727649128487) (lf 57727649128487)) (node (lf 119311240331416) (lf 119854821228620) (lf 119311240331416) (lf 119311240331416)) (node (lf 3260711) (lf 7674593214670058078230) (lf 3260711) (lf 3260711))) (node (node (lf 11879456905) (lf 1026940568519524363) (lf 11879456905) (lf 11879456905)) (node (lf 1466419) (lf 900814488574951468) (lf 1466419) (lf 1466419)) (node (lf 127558718603428) (lf 6493929528659879837704) (lf 127558718603428) (lf 127558718603428)) (node (lf 3490139) (lf 972886381901168672) (lf 3490139) (lf 3490139))) (node (node (lf 88520954929289) (lf 1053944577587494936) (lf 88520954929289) (lf 88520954929289)) (node (lf 56630687899719) (lf 8053686324) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962059) (lf 5534689831825006821388) (lf 131407411962059) (lf 131407411962059)) (node (lf 83572212269080) (lf 1044953871946678310) (lf 83572212269080) (lf 83572212269080))) (node (node (lf 14966579351) (lf 1053944577855930396) (lf 14966579351) (lf 14966579351)) (node (lf 1495254455284244492) (lf 109963646009416) (lf 1495254455284244492) (lf 1495254455284244492)) (node (lf 16577781943) (lf 8560289126291302236172) (lf 16577781943) (lf 16577781943)) (node (lf 94561490010123) (lf 8560226109981379395658) (lf 94561490010123) (lf 94561490010123)))) (node (node (node (lf 1269899) (lf 12483354744) (lf 1269899) (lf 1269899)) (node (lf 129204227498147) (lf 126450682921000) (lf 129204227498147) (lf 129204227498147)) (node (lf 122060489179290) (lf 8634103163766457532500) (lf 122060489179290) (lf 122060489179290)) (node (lf 3244337) (lf 8560181045397803286550) (lf 3244337) (lf 3244337))) (node (node (lf 12013723795) (lf 126451891093511) (lf 12013723795) (lf 12013723795)) (node (lf 135802102669479) (lf 8043735273822407524396) (lf 135802102669479) (lf 135802102669479)) (node (lf 135805324288199) (lf 7674566185375712411656) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309929) (lf 972870989006585892) (lf 3309929) (lf 3309929))) (node (node (lf 6789122479188201341064) (lf 83570937479192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1646665) (lf 126451891093556) (lf 1646665) (lf 1646665)) (node (lf 7449960551) (lf 7674521151578461880332) (lf 7449960551) (lf 7449960551)) (node (lf 83572212826136) (lf 8560289142783976652842) (lf 83572212826136) (lf 83572212826136))) (node (node (lf 2617548835) (lf 8412670146501176623132) (lf 2617548835) (lf 2617548835)) (node (lf 13893198023) (lf 126456320278614) (lf 13893198023) (lf 13893198023)) (node (lf 3350935) (lf 7305631310497920057364) (lf 3350935) (lf 3350935)) (lf 94566053412871))))) (node (node (node (node (node (lf 155653) (lf 12483354676) (lf 155653) (lf 155653)) (node (lf 11208532131) (lf 1026906483659030556) (lf 11208532131) (lf 11208532131)) (node (lf 16040845519) (lf 1053962172055240794) (lf 16040845519) (lf 16040845519)) (node (lf 3227913) (lf 8560009907512451268628) (lf 3227913) (lf 3227913))) (node (node (lf 42334217805837) (lf 109960491614280) (lf 42334217805837) (lf 42334217805837)) (node (lf 6862972516324592599178) (lf 1035944469373550632) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 778331) (lf 1035947767908483158) (lf 778331) (lf 778331)) (node (lf 3473717) (lf 1044953870872936470) (lf 3473717) (lf 3473717))) (node (node (lf 1220629) (lf 128650914381835) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277862) (lf 981879282807259180) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 127008828350631) (lf 828752500516749320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3457387) (lf 8191147092427720228900) (lf 3457387) (lf 3457387))) (node (node (lf 7969822190145161560200) (lf 100066027438108) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1477237857751474246) (lf 12483739734) (lf 1477237857751474246) (lf 1477237857751474246)) (node (lf 16040943791) (lf 7453178237092054122508) (lf 16040943791) (lf 16040943791)) (node (lf 85770967089180) (lf 999900284157935664) (lf 85770967089180) (lf 85770967089180)))) (node (node (node (lf 1335443) (lf 126450682724363) (lf 1335443) (lf 1335443)) (node (lf 55528894308389) (lf 954857684640038952) (lf 55528894308389) (lf 55528894308389)) (node (lf 5839151123) (lf 981894675970048072) (lf 5839151123) (lf 5839151123)) (node (lf 3178773) (lf 891813891221798932) (lf 3178773) (lf 3178773))) (node (node (lf 1695889) (lf 125353654517836) (lf 1695889) (lf 1695889)) (node (lf 11068532859376786292772) (lf 128650914381864) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 23622975520) (lf 1053968764695822438) (lf 23622975520) (lf 23622975520)) (node (lf 3342663) (lf 1044953871141371930) (lf 3342663) (lf 3342663))) (node (node (lf 116558434312338) (lf 774702702281457688) (lf 116558434312338) (lf 116558434312338)) (node (lf 21475229728) (lf 116560447045684) (lf 21475229728) (lf 21475229728)) (node (lf 66527500754985) (lf 7305703361494888349704) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506553) (lf 828755801064947750) (lf 3506553) (lf 3506553))) (node (node (lf 8043492070650799079562) (lf 8486276978811053899804) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 15638012041) (lf 125356540198988) (lf 15638012041) (lf 15638012041)) (node (lf 958563) (lf 828753600296828940) (lf 958563) (lf 958563)) (node (lf 1035913685262712860) (lf 118760544862278) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 1237127) (lf 119858982346842) (lf 1237127) (lf 1237127)) (node (lf 127005875298467) (lf 116560447045672) (lf 127005875298467) (lf 127005875298467)) (node (lf 47834326425623) (lf 1035944469373550668) (lf 47834326425623) (lf 47834326425623)) (node (lf 3375389) (lf 8559982887014198624278) (lf 3375389) (lf 3375389))) (node (node (lf 2214731785) (lf 116556286296071) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 1053942379906416684) (lf 11745452199) (lf 11745452199)) (node (lf 1876069) (lf 5903624711100845686792) (lf 1876069) (lf 1876069)) (node (lf 3424597) (lf 7305703374689027883040) (lf 3424597) (lf 3424597))) (node (node (lf 819742003801809030) (lf 900819991233363992) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 15369674947) (lf 109956263641140) (lf 15369674947) (lf 15369674947)) (node (lf 1925227) (lf 7674755336560062316552) (lf 1925227) (lf 1925227)) (node (lf 85770966892555) (lf 7453376409769309945894) (lf 85770966892555) (lf 85770966892555))) (node (node (lf 88521223348365) (lf 981884784794615836) (lf 88521223348365) (lf 88521223348365)) (node (lf 1053962173398212746) (lf 1053967669344944228) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 991349) (lf 7674737324360576057356) (lf 991349) (lf 991349)) (node (lf 5100601355) (lf 1071984267011932264) (lf 5100601355) (lf 5100601355)))) (node (node (node (lf 83572548509830) (lf 12482953227) (lf 83572548509830) (lf 83572548509830)) (node (lf 57727649128457) (lf 954873077803057192) (lf 57727649128457) (lf 57727649128457)) (node (lf 50033349713947) (lf 126451891093580) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 7674638250666331865110) (lf 3195179) (lf 3195179))) (node (node (lf 7674638256168252833928) (lf 1053962166686400523) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12282388627) (lf 8486403088396713525292) (lf 12282388627) (lf 12282388627)) (node (lf 56631493189671) (lf 8191029983444245594120) (lf 56631493189671) (lf 56631493189671)) (node (lf 3490145) (lf 8560226086891635212320) (lf 3490145) (lf 3490145))) (node (node (lf 119309428007063) (lf 900803496411463704) (lf 119309428007063) (lf 119309428007063)) (node (lf 98531217821732469624815622) (lf 119852807929908) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 130857655943338) (lf 6272559594774731063308) (lf 130857655943338) (lf 130857655943338)) (node (lf 954846692946640920) (lf 972874287944171562) (lf 954846692946640920) (lf 954846692946640920))) (node (node (lf 270365) (lf 8633977032190565351452) (lf 270365) (lf 270365)) (node (lf 7449747535) (lf 126456320278604) (lf 7449747535) (lf 7449747535)) (node (lf 958573) (lf 8559964871516177481748) (lf 958573) (lf 958573)) (node (lf 94567060308012) (lf 999917878491463760) (lf 94567060308012) (lf 94567060308012))))) (node (node (node (node (lf 286731) (lf 5100699655) (lf 286731) (lf 286731)) (node (lf 11476983971) (lf 8634058096983858167836) (lf 11476983971) (lf 11476983971)) (node (lf 5436448841) (lf 125356808798308) (lf 5436448841) (lf 5436448841)) (node (lf 3178765) (lf 828753600833699860) (lf 3178765) (lf 3178765))) (node (node (lf 81000834017453136398098442) (lf 1035937874518523976) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 8633913991695749628042) (lf 125351037157416) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 6376087639) (lf 1053967664244621398) (lf 6376087639) (lf 6376087639)) (node (lf 3375425) (lf 6272613645666841002010) (lf 3375425) (lf 3375425))) (node (node (lf 46731190542357) (lf 702645109854011416) (lf 46731190542357) (lf 46731190542357)) (node (lf 1107986125593821334) (lf 94566053756972) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 135805189808295) (lf 8191093033839028895752) (lf 135805189808295) (lf 135805189808295)) (node (lf 3285391) (lf 999900283352629284) (lf 3285391) (lf 3285391))) (node (node (lf 1270064574753816586) (lf 85767678656540) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 15638012103) (lf 128655344189546) (lf 15638012103) (lf 15638012103)) (node (lf 1076488969238724782) (lf 828750301761896460) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 100066027339787) (lf 972886382974910512) (lf 100066027339787) (lf 100066027339787)))) (node (node (node (lf 872488965) (lf 9060679732) (lf 872488965) (lf 872488965)) (node (lf 125905692565667) (lf 94566053412904) (lf 125905692565667) (lf 125905692565667)) (node (lf 14698569923) (lf 109959216545864) (lf 14698569923) (lf 14698569923)) (node (lf 3293461) (lf 1044936278552674324) (lf 3293461) (lf 3293461))) (node (node (lf 1302663) (lf 128652189450316) (lf 1302663) (lf 1302663)) (node (lf 97318390292645) (lf 954857684640104492) (lf 97318390292645) (lf 97318390292645)) (node (lf 6778806307) (lf 936836691275677728) (lf 6778806307) (lf 6778806307)) (node (lf 3162443) (lf 972867690203217952) (lf 3162443) (lf 3162443))) (node (node (lf 1252013892092182534) (lf 8412490000317058220056) (lf 1252013892092182534) (lf 1252013892092182534)) (node (lf 11880144581317376917571) (lf 126456051843124) (lf 11880144581317376917571) (lf 11880144581317376917571)) (node (lf 57731139051561) (lf 8191147077034557440008) (lf 57731139051561) (lf 57731139051561)) (node (lf 3375485) (lf 7674638259462424887334) (lf 3375485) (lf 3375485))) (node (node (lf 1286173) (lf 900805692213329948) (lf 1286173) (lf 1286173)) (node (lf 128107668906121) (lf 981901279213862996) (lf 128107668906121) (lf 128107668906121)) (node (lf 974899) (lf 8560036924712169029644) (lf 974899) (lf 974899)) (node (lf 1053928084040663068) (lf 118760813297738) (lf 1053928084040663068) (lf 1053928084040663068)))) (node (node (node (lf 22541666164741) (lf 12214952056) (lf 22541666164741) (lf 22541666164741)) (node (lf 1035927981061849222) (lf 126456051843112) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12618104422856248672278) (lf 125351037157452) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3490077) (lf 7305631311597431685142) (lf 3490077) (lf 3490077))) (node (node (lf 5436088337) (lf 119856096297046) (lf 5436088337) (lf 5436088337)) (node (lf 3288703017) (lf 954865387127341100) (lf 3288703017) (lf 3288703017)) (node (lf 107598678076773038304280612) (lf 7305577260705321746440) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3408215) (lf 909828290536620064) (lf 3408215) (lf 3408215))) (node (node (lf 13745439023113) (lf 1035927980054724632) (lf 13745439023113) (lf 13745439023113)) (node (lf 125358554284226) (lf 109959216431156) (lf 125358554284226) (lf 125358554284226)) (node (lf 61030076604459) (lf 8560226073697495678984) (lf 61030076604459) (lf 61030076604459)) (node (lf 9060319243) (lf 8560181054193896308774) (lf 9060319243) (lf 9060319243))) (node (node (lf 86321998758028) (lf 900822190525055004) (lf 86321998758028) (lf 86321998758028)) (node (lf 44535388921869) (lf 109963645648968) (lf 44535388921869) (lf 44535388921869)) (node (lf 2023543) (lf 8781541968785162420236) (lf 2023543) (lf 2023543)) (node (lf 119856096297000) (lf 8191291226307494019142) (lf 119856096297000) (lf 119856096297000)))) (node (node (node (lf 900803498022609030) (lf 125356808634375) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1342096881098178570) (lf 1035937872303685672) (lf 1342096881098178570) (lf 1342096881098178570)) (node (lf 1558295504352788506) (lf 1035944469373567060) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3326251) (lf 118759605059606) (lf 3326251) (lf 3326251))) (node (node (lf 1812127763) (lf 119854821228555) (lf 1812127763) (lf 1812127763)) (node (lf 1387172460461703204) (lf 94563771973676) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 108203214755541699262988326) (lf 972862191034384392) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3424613) (lf 8781695102167609573408) (lf 3424613) (lf 3424613))) (node (node (lf 101715094446217) (lf 1035911484024651800) (lf 101715094446217) (lf 101715094446217)) (node (lf 127007486189767) (lf 8053768244) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742797) (lf 7453151215494289850380) (lf 7315742797) (lf 7315742797)) (node (lf 981868290979348504) (lf 1044936280029069354) (lf 981868290979348504) (lf 981868290979348504))) (node (node (lf 88521223381137) (lf 981870486714155036) (lf 88521223381137) (lf 88521223381137)) (node (lf 6375989319) (lf 981901279482298452) (lf 6375989319) (lf 6375989319)) (node (lf 3187075) (lf 7453178241490100633620) (lf 3187075) (lf 3187075)) (node (lf 981879285827190828) (lf 1044957173837004894) (lf 981879285827190828) (lf 981879285827190828))))) (node (node (node (node (lf 548899) (lf 116557561364532) (lf 548899) (lf 548899)) (node (lf 15235113123) (lf 1026906485001322524) (lf 15235113123) (lf 15235113123)) (node (lf 14027448521) (lf 109956934762568) (lf 14027448521) (lf 14027448521)) (node (lf 3293453) (lf 8560036929110215540756) (lf 3293453) (lf 3293453))) (node (node (lf 94567664820362) (lf 109959216431111) (lf 94567664820362) (lf 94567664820362)) (node (lf 24741897609229) (lf 1026940568519524392) (lf 24741897609229) (lf 24741897609229)) (node (lf 122610177917086) (lf 128650914381910) (lf 122610177917086) (lf 122610177917086)) (node (lf 3522881) (lf 7674566195271317061658) (lf 3522881) (lf 3522881))) (node (node (lf 46732801122309) (lf 774702701744554008) (lf 46732801122309) (lf 46732801122309)) (node (lf 12416630936) (lf 981879284820557868) (lf 12416630936) (lf 12416630936)) (node (lf 9076843046387410583718) (lf 7674593206973476683784) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3359091) (lf 972886382169604132) (lf 3359091) (lf 3359091))) (node (node (lf 102814874558611) (lf 85769960357916) (lf 102814874558611) (lf 102814874558611)) (node (lf 114912455614601) (lf 109963377295432) (lf 114912455614601) (lf 114912455614601)) (node (lf 1958097) (lf 972865489837752332) (lf 1958097) (lf 1958097)) (node (lf 85767007469579) (lf 972891880533131312) (lf 85767007469579) (lf 85767007469579)))) (node (node (node (lf 2483134469) (lf 12483739659) (lf 2483134469) (lf 2483134469)) (node (lf 125355869642914) (lf 5771788328) (lf 125355869642914) (lf 125355869642914)) (node (lf 186924762046546) (lf 8486529204579442917448) (lf 186924762046546) (lf 186924762046546)) (node (lf 3277079) (lf 8191246162823429537812) (lf 3277079) (lf 3277079))) (node (node (lf 1695903) (lf 116557292945492) (lf 1695903) (lf 1695903)) (node (lf 96768634470564) (lf 1053936877918650412) (lf 96768634470564) (lf 96768634470564)) (node (lf 15772459235) (lf 5903588682303826657288) (lf 15772459235) (lf 15772459235)) (node (lf 3391821) (lf 828753601639006240) (lf 3391821) (lf 3391821))) (node (node (lf 1252047976952643590) (lf 900803493190074392) (lf 1252047976952643590) (lf 1252047976952643590)) (node (lf 1859779) (lf 12482871348) (lf 1859779) (lf 1859779)) (node (lf 108807751456828358694338600) (lf 118759604944904) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3473789) (lf 8781442903887011250214) (lf 3473789) (lf 3473789))) (node (node (lf 18143888187405) (lf 981870486713958428) (lf 18143888187405) (lf 18143888187405)) (node (lf 99739700883462732043010058) (lf 119858981978198) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13651122103079349665842) (lf 972870987395973132) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 94567328481320) (lf 999913478834339920) (lf 94567328481320) (lf 94567328481320)))) (node (node (node (lf 40134926016521) (lf 12482871303) (lf 40134926016521) (lf 40134926016521)) (node (lf 22542605918217) (lf 12482871336) (lf 22542605918217) (lf 22542605918217)) (node (lf 14564360392) (lf 1026940568519524428) (lf 14564360392) (lf 14564360392)) (node (lf 3162407) (lf 8560009908611962896406) (lf 3162407) (lf 3162407))) (node (node (lf 11879456909) (lf 128649974693899) (lf 11879456909) (lf 11879456909)) (node (lf 11879702701) (lf 1035930180420157484) (lf 11879702701) (lf 11879702701)) (node (lf 15638241507) (lf 8559955857719852957704) (lf 15638241507) (lf 15638241507)) (node (lf 3391835) (lf 1044936279357980704) (lf 3391835) (lf 3391835))) (node (node (lf 84122774184073) (lf 102264782635032) (lf 84122774184073) (lf 84122774184073)) (node (lf 47833655337027) (lf 125351037075508) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355938164705535279146) (lf 8560289124092278980616) (lf 13355938164705535279146) (lf 13355938164705535279146)) (node (lf 702645114081869848) (lf 8560226090190170095654) (lf 702645114081869848) (lf 702645114081869848))) (node (node (lf 14966595743) (lf 981886983817871388) (lf 14966595743) (lf 14966595743)) (node (lf 1495239061920104460) (lf 1026930678686318664) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 974951) (lf 8560226075896518934540) (lf 974951) (lf 974951)) (node (lf 128652189450280) (lf 1044953874094161990) (lf 128652189450280) (lf 128652189450280)))) (node (node (node (lf 352267) (lf 126456320548966) (lf 352267) (lf 352267)) (node (lf 102816082665643) (lf 5771984936) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410684874907) (lf 8634058127770183745620) (lf 120410684874907) (lf 120410684874907)) (node (lf 3522861) (lf 7674737329858134196246) (lf 3522861) (lf 3522861))) (node (node (lf 12013707411) (lf 125352379449351) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 1053936877918847020) (lf 101717107957927) (lf 101717107957927)) (node (lf 135805726957799) (lf 828750301493461000) (lf 135805726957799) (lf 135805726957799)) (node (lf 3457383) (lf 972868789983297572) (lf 3457383) (lf 3457383))) (node (node (lf 119307817394313) (lf 954846691940007960) (lf 119307817394313) (lf 119307817394313)) (node (lf 1035937878814244998) (lf 1035953265466703924) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 7315497005) (lf 8559955859918876213260) (lf 7315497005) (lf 7315497005)) (node (lf 1053925884748972056) (lf 8560226092389193351210) (lf 1053925884748972056) (lf 1053925884748972056))) (node (node (lf 88521290481808) (lf 85769960652828) (lf 88521290481808) (lf 88521290481808)) (node (lf 14027448519) (lf 116560715776084) (lf 14027448519) (lf 14027448519)) (node (lf 3260675) (lf 6051252713483388846100) (lf 3260675) (lf 3260675)) (lf 1035922481624170540)))) (node (node (node (node (lf 1597575) (lf 119852807651339) (lf 1597575) (lf 1597575)) (node (lf 55528357404707) (lf 100067101212712) (lf 55528357404707) (lf 55528357404707)) (node (lf 5839167571) (lf 109959216463944) (lf 5839167571) (lf 5839167571)) (node (lf 3244303) (lf 7305703368091958116372) (lf 3244303) (lf 3244303))) (node (node (lf 1187979) (lf 9060401228) (lf 1187979) (lf 1187979)) (node (lf 59926672416805) (lf 1053967664244621352) (lf 59926672416805) (lf 59926672416805)) (node (lf 23623090256) (lf 1035947769116541018) (lf 23623090256) (lf 23623090256)) (node (lf 3211591) (lf 8560054946807259938842) (lf 3211591) (lf 3211591))) (node (node (lf 117108525670547) (lf 83567984312344) (lf 117108525670547) (lf 117108525670547)) (node (lf 12550750362) (lf 1035922480349102124) (lf 12550750362) (lf 12550750362)) (node (lf 66527500755045) (lf 8781397851398063046664) (lf 66527500755045) (lf 66527500755045)) (node (lf 3408249) (lf 999917875538673700) (lf 3408249) (lf 3408249))) (node (node (lf 120407194820755) (lf 7822194192156302082076) (lf 120407194820755) (lf 120407194820755)) (node (lf 15638077641) (lf 109963377573960) (lf 15638077641) (lf 15638077641)) (node (lf 1908913) (lf 7674584201973245181964) (lf 1908913) (lf 1908913)) (node (lf 85771235803164) (lf 1071975470382039088) (lf 85771235803164) (lf 85771235803164)))) (node (node (node (lf 188423) (lf 116560447463508) (lf 188423) (lf 188423)) (node (lf 1324080283297005574) (lf 8053489704) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 119311307530389) (lf 1053952272021405768) (lf 119311307530389) (lf 119311307530389)) (node (lf 3195163) (lf 8781587009179482718228) (lf 3195163) (lf 3195163))) (node (node (lf 1140957193) (lf 1035944471588290644) (lf 1140957193) (lf 1140957193)) (node (lf 96768634421388) (lf 100067101474860) (lf 96768634421388) (lf 96768634421388)) (node (lf 15504007363) (lf 972854494452875272) (lf 15504007363) (lf 15504007363)) (node (lf 3211601) (lf 8191102054232423186464) (lf 3211601) (lf 3211601))) (node (node (lf 100615985488019) (lf 1026904284635496472) (lf 100615985488019) (lf 100615985488019)) (node (lf 14161633475) (lf 125356808634420) (lf 14161633475) (lf 14161633475)) (node (lf 128108608659657) (lf 7674737322161552801800) (lf 128108608659657) (lf 128108608659657)) (node (lf 3383707) (lf 118759605190694) (lf 3383707) (lf 3383707))) (node (node (lf 1279039888305586188) (lf 85769960456220) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 129207314800843) (lf 12214796374) (lf 129207314800843) (lf 129207314800843)) (node (lf 1859795) (lf 8560081960708442816524) (lf 1859795) (lf 1859795)) (node (lf 12483354664) (lf 127557845844072) (lf 12483354664) (lf 12483354664)))) (node (node (node (lf 79791760605864921497911300) (lf 116560715898964) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241161) (lf 126456320278568) (lf 57727112241161) (lf 57727112241161)) (node (lf 14564262040) (lf 1035953265466703948) (lf 14564262040) (lf 14564262040)) (node (lf 3309863) (lf 8191102048734865047574) (lf 3309863) (lf 3309863))) (node (node (lf 14026940553) (lf 1026940571136852058) (lf 14026940553) (lf 14026940553)) (node (lf 3557187619) (lf 7822320301741961707564) (lf 3557187619) (lf 3557187619)) (node (lf 1892455) (lf 828744803935240200) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 8191246169420499304480) (lf 3318163) (lf 3318163))) (node (node (lf 101715631349911) (lf 102264782913560) (lf 101715631349911) (lf 101715631349911)) (node (lf 56630687883331) (lf 1026937269984591924) (lf 56630687883331) (lf 56630687883331)) (node (lf 131407411765419) (lf 5682263784414951669772) (lf 131407411765419) (lf 131407411765419)) (node (lf 100065759780888) (lf 1071975469710950438) (lf 100065759780888) (lf 100065759780888))) (node (node (lf 999887088878043286) (lf 102265051349020) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 1695823) (lf 116560715481164) (lf 1695823) (lf 1695823)) (node (lf 16577773750) (lf 8781695091172493295628) (lf 16577773750) (lf 16577773750)) (node (lf 100067101212683) (lf 999917878088810570) (lf 100067101212683) (lf 100067101212683)))) (node (node (node (lf 1400971) (lf 12483231755) (lf 1400971) (lf 1400971)) (node (lf 129205167038635) (lf 128649974612008) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410617757850) (lf 1026937271326900308) (lf 120410617757850) (lf 120410617757850)) (node (lf 3309873) (lf 8560199059796312801302) (lf 3309873) (lf 3309873))) (node (node (lf 14161207443) (lf 126452897874022) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669463) (lf 8412670155297269645356) (lf 135802102669463) (lf 135802102669463)) (node (lf 135805324288167) (lf 972865489569316872) (lf 135805324288167) (lf 135805324288167)) (node (lf 3342697) (lf 828759099465662500) (lf 3342697) (lf 3342697))) (node (node (lf 7969714099905612644488) (lf 8412697165899917639704) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 57729796874311) (lf 128650914381876) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927759) (lf 8559964867118130970636) (lf 7449927759) (lf 7449927759)) (node (lf 85770966990876) (lf 8781650071668893925418) (lf 85770966990876) (lf 85770966990876))) (node (node (lf 2885984291) (lf 8486457122796149047324) (lf 2885984291) (lf 2885984291)) (node (lf 14966972619) (lf 128655343566934) (lf 14966972619) (lf 14966972619)) (node (lf 3514795) (lf 7453205263087864905748) (lf 3514795) (lf 3514795)) (lf 94566053412875))))) (node (node (node (node (node (lf 286725) (lf 12482674699) (lf 286725) (lf 286725)) (node (lf 11476967587) (lf 1053928081825906716) (lf 11476967587) (lf 11476967587)) (node (lf 8781650092566125297862) (lf 119859250659418) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3260681) (lf 8781370836397368541204) (lf 3260681) (lf 3260681))) (node (node (lf 80999653353768227677749252) (lf 981894678989979720) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8633859947400709554314) (lf 1053958868151468072) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 6376054863) (lf 1053962166686400598) (lf 6376054863) (lf 6376054863)) (node (lf 3506485) (lf 1071975468637208598) (lf 3506485) (lf 3506485))) (node (node (lf 29139004465171) (lf 702645107438092312) (lf 29139004465171) (lf 29139004465171)) (node (lf 1107986675685277846) (lf 1026915279752052780) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 135805726941383) (lf 7305649318299359805448) (lf 135805726941383) (lf 135805726941383)) (node (lf 3342701) (lf 891813892295540772) (lf 3342701) (lf 3342701))) (node (node (lf 1269787) (lf 102265050693660) (lf 1269787) (lf 1269787)) (node (lf 12101532530700077023240) (lf 119859251167322) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 16040911055) (lf 7674539165976971395084) (lf 16040911055) (lf 16040911055)) (node (lf 85765396856843) (lf 1044936280431722544) (lf 85765396856843) (lf 85765396856843)))) (node (node (node (lf 1597587) (lf 126453166161972) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 1026915279751708712) (lf 55528894341157) (lf 55528894341157)) (node (lf 14698586323) (lf 1026930672914841672) (lf 14698586323) (lf 14698586323)) (node (lf 3195157) (lf 936849887495585812) (lf 3195157) (lf 3195157))) (node (node (lf 1302667) (lf 126450682920971) (lf 1302667) (lf 1302667)) (node (lf 11068532859376786292748) (lf 102266124533804) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 1859683) (lf 666609718516678668) (lf 1859683) (lf 1859683)) (node (lf 3408201) (lf 6125057710773940551712) (lf 3408201) (lf 3408201))) (node (node (lf 116558702747794) (lf 837764098891808792) (lf 116558702747794) (lf 116558702747794)) (node (lf 1597507) (lf 12214517812) (lf 1597507) (lf 1597507)) (node (lf 57731273269289) (lf 7453277314084833198088) (lf 57731273269289) (lf 57731273269289)) (node (lf 3539321) (lf 8560054953404329705510) (lf 3539321) (lf 3539321))) (node (node (lf 8043618172539944263818) (lf 8633850931400998748188) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 128107668971721) (lf 128655075131468) (lf 128107668971721) (lf 128107668971721)) (node (lf 958547) (lf 7305658327697637818380) (lf 958547) (lf 958547)) (node (lf 1035913685531148316) (lf 999907981276201030) (lf 1035913685531148316) (lf 1035913685531148316)))) (node (node (node (lf 1368199) (lf 125356540198923) (lf 1368199) (lf 1368199)) (node (lf 127005875364007) (lf 12214517800) (lf 127005875364007) (lf 127005875364007)) (node (lf 52232641372183) (lf 1053958868151468108) (lf 52232641372183) (lf 52232641372183)) (node (lf 3391773) (lf 6125039690877872898070) (lf 3391773) (lf 3391773))) (node (node (lf 3288473609) (lf 116557293224020) (lf 3288473609) (lf 3288473609)) (node (lf 16040452267) (lf 100067101835308) (lf 16040452267) (lf 16040452267)) (node (lf 59930162520101) (lf 6124985639985762959368) (lf 59930162520101) (lf 59930162520101)) (node (lf 3490133) (lf 972874287273082912) (lf 3490133) (lf 3490133))) (node (node (lf 819742003734659206) (lf 100065759297560) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 15369674953) (lf 109956934729780) (lf 15369674953) (lf 15369674953)) (node (lf 61030211084363) (lf 8560199052099731406856) (lf 61030211084363) (lf 61030211084363)) (node (lf 9060024331) (lf 7674737338654227218470) (lf 9060024331) (lf 9060024331))) (node (node (lf 720662262378037388) (lf 1026920781068402716) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1053962173196812426) (lf 125356540362852) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 958565) (lf 972886380558991372) (lf 958565) (lf 958565)) (node (lf 116557561364520) (lf 8560199086184591867974) (lf 116557561364520) (lf 116557561364520)))) (node (node (node (lf 900803498022609030) (lf 119859250782298) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 10920940892388331929636) (lf 109956934729768) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 1558297154224275530) (lf 128650914381900) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 8560081966206000955414) (lf 3244331) (lf 3244331))) (node (node (lf 1204243) (lf 1053962168901124186) (lf 1204243) (lf 1204243)) (node (lf 12550824099) (lf 8633977040986658373676) (lf 12550824099) (lf 12550824099)) (node (lf 61029808136231) (lf 8559964864919107715080) (lf 61029808136231) (lf 61029808136231)) (node (lf 3514795) (lf 999917875270238240) (lf 3514795) (lf 3514795))) (node (node (lf 88520954912905) (lf 954846689524023320) (lf 88520954912905) (lf 88520954912905)) (node (lf 98531217821735768226848774) (lf 125351037157428) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 129207784521898) (lf 6493920523659648335884) (lf 129207784521898) (lf 129207784521898)) (node (lf 954846693215076376) (lf 8560081977201117233194) (lf 954846693215076376) (lf 954846693215076376))) (node (node (lf 270361) (lf 900805695434719260) (lf 270361) (lf 270361)) (node (lf 5302214727) (lf 128655343566924) (lf 5302214727) (lf 5302214727)) (node (lf 25502318700) (lf 6272586620770541846548) (lf 25502318700) (lf 25502318700)) (node (lf 94563100622859) (lf 1044953874765250640) (lf 94563100622859) (lf 94563100622859))))) (node (node (node (node (lf 548875) (lf 9060319284) (lf 548875) (lf 548875)) (node (lf 12013854883) (lf 981870488727535644) (lf 12013854883) (lf 12013854883)) (node (lf 5436448785) (lf 1053968769125007462) (lf 5436448785) (lf 5436448785)) (node (lf 3195149) (lf 7305658332095684329492) (lf 3195149) (lf 3195149))) (node (node (lf 95118293082253) (lf 1035937872303685643) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 126450683002920) (lf 1417261) (lf 1417261)) (node (lf 14967062734) (lf 125352379449430) (lf 14967062734) (lf 14967062734)) (node (lf 3408193) (lf 828750302701420570) (lf 3408193) (lf 3408193))) (node (node (lf 46732801155093) (lf 8412417942723020161048) (lf 46732801155093) (lf 46732801155093)) (node (lf 1515702) (lf 8412697176895033917484) (lf 1515702) (lf 1515702)) (node (lf 9076870068535266394310) (lf 828753600028393480) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309935) (lf 1044936279626416164) (lf 3309935) (lf 3309935))) (node (node (lf 87421711769747) (lf 1026906483658653724) (lf 87421711769747) (lf 87421711769747)) (node (lf 13490512009) (lf 12483739768) (lf 13490512009) (lf 13490512009)) (node (lf 1958121) (lf 7305631306099873546252) (lf 1958121) (lf 1958121)) (node (lf 102265051471900) (lf 8191246178216592326704) (lf 102265051471900) (lf 102265051471900)))) (node (node (node (lf 1409359877) (lf 8053489675) (lf 1409359877) (lf 1409359877)) (node (lf 11544076450) (lf 12214239272) (lf 11544076450) (lf 11544076450)) (node (lf 14698569875) (lf 8412697192288196706376) (lf 14698569875) (lf 14698569875)) (node (lf 3162391) (lf 1071957876316946452) (lf 3162391) (lf 3162391))) (node (node (lf 1433735) (lf 9060679756) (lf 1433735) (lf 1433735)) (node (lf 97318390292621) (lf 94563771777068) (lf 97318390292621) (lf 97318390292621)) (node (lf 7181492323) (lf 122060287156318) (lf 7181492323) (lf 7181492323)) (node (lf 3195211) (lf 8191093047033168429088) (lf 3195211) (lf 3195211))) (node (node (lf 10256777027746147745798) (lf 774702706844860440) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1630403) (lf 128655075131444) (lf 1630403) (lf 1630403)) (node (lf 66527500509225) (lf 8560081958509419560968) (lf 66527500509225) (lf 66527500509225)) (node (lf 3391869) (lf 972874287675736102) (lf 3391869) (lf 3391869))) (node (node (lf 18143888236565) (lf 85767007666204) (lf 18143888236565) (lf 18143888236565)) (node (lf 8560262142083443769480) (lf 1026937275487649876) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 811091) (lf 8781397853597086302220) (lf 811091) (lf 811091)) (node (lf 85770967646236) (lf 999910180299456586) (lf 85770967646236) (lf 85770967646236)))) (node (node (node (lf 40133852209157) (lf 109963646132296) (lf 40133852209157) (lf 40133852209157)) (node (lf 1035927981531652230) (lf 128655075131432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12618104419007622332438) (lf 126450683002956) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3522845) (lf 7674566193072293806102) (lf 3522845) (lf 3522845))) (node (node (lf 5436219409) (lf 126452897726550) (lf 5436219409) (lf 5436219409)) (node (lf 26941055115281) (lf 102266124812332) (lf 26941055115281) (lf 26941055115281)) (node (lf 13134604255219359170596) (lf 7674512142180183867400) (lf 13134604255219359170596) (lf 13134604255219359170596)) (node (lf 3424599) (lf 936849888300892192) (lf 3424599) (lf 3424599))) (node (node (lf 18143619768329) (lf 100065759658008) (lf 18143619768329) (lf 18143619768329)) (node (lf 15302557890) (lf 116553870311476) (lf 15302557890) (lf 15302557890)) (node (lf 58830516477995) (lf 999917873659625480) (lf 58830516477995) (lf 58830516477995)) (node (lf 9060401163) (lf 8560199068592405823526) (lf 9060401163) (lf 9060401163))) (node (node (lf 87971467526284) (lf 102265050988572) (lf 87971467526284) (lf 87971467526284)) (node (lf 59928551710733) (lf 954873084648259656) (lf 59928551710733) (lf 59928551710733)) (node (lf 991351) (lf 8560199054298754662412) (lf 991351) (lf 991351)) (node (lf 125353654517800) (lf 8560226107782356140102) (lf 125353654517800) (lf 125353654517800)))) (node (node (node (lf 1138699) (lf 125356808921188) (lf 1138699) (lf 1138699)) (node (lf 10994736873683535806474) (lf 1053952271081603112) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 122610245066955) (lf 1053958868151484500) (lf 122610245066955) (lf 122610245066955)) (node (lf 3391789) (lf 999900282413105174) (lf 3391789) (lf 3391789))) (node (node (lf 5570224147) (lf 1035953265466703883) (lf 5570224147) (lf 5570224147)) (node (lf 1387172460461703188) (lf 981879282807177260) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 131407277777123) (lf 6051252706886319079432) (lf 131407277777123) (lf 131407277777123)) (node (lf 3457381) (lf 828753601907441700) (lf 3457381) (lf 3457381))) (node (node (lf 119307280490633) (lf 1053925882802569240) (lf 119307280490633) (lf 119307280490633)) (node (lf 127007486173379) (lf 1026940568519524404) (lf 127007486173379) (lf 127007486173379)) (node (lf 7315742765) (lf 7674512144379207122956) (lf 7315742765) (lf 7315742765)) (node (lf 1026904287253135384) (lf 7674737340853250474026) (lf 1026904287253135384) (lf 1026904287253135384))) (node (node (lf 725166411895472272) (lf 1026906483658948636) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 7449731143) (lf 1026937275756085332) (lf 7449731143) (lf 7449731143)) (node (lf 3195139) (lf 7674539170375017906196) (lf 3195139) (lf 3195139)) (node (lf 981879282806915083) (lf 1071978771601277022) (lf 981879282806915083) (lf 981879282806915083))))) (node (node (node (node (lf 77978150488493595035746308) (lf 9060401204) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 8338730055520019054755) (lf 8634112140179386712092) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 14027399313) (lf 981894675969966152) (lf 14027399313) (lf 14027399313)) (node (lf 3326221) (lf 972870987932844052) (lf 3326221) (lf 3326221))) (node (node (lf 94568470126730) (lf 109960223457352) (lf 94568470126730) (lf 94568470126730)) (node (lf 59926403964965) (lf 1035947767908483112) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966964382) (lf 8486529214475047567450) (lf 14966964382) (lf 14966964382)) (node (lf 3547567) (lf 972865490777276442) (lf 3547567) (lf 3547567))) (node (node (lf 83418980732527781374738436) (lf 83566373699608) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1515672) (lf 8634103141776224976940) (lf 1515672) (lf 1515672)) (node (lf 9076870068535266164902) (lf 972868788104249352) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3391859) (lf 8191246171619522560036) (lf 3391859) (lf 3391859))) (node (node (lf 120407060603027) (lf 774704901304713244) (lf 120407060603027) (lf 120407060603027)) (node (lf 128107668906183) (lf 1026930678417883208) (lf 128107668906183) (lf 128107668906183)) (node (lf 1958065) (lf 8560009903114404757516) (lf 1958065) (lf 1958065)) (node (lf 85771235721244) (lf 8560226095687728234544) (lf 85771235721244) (lf 85771235721244)))) (node (node (node (lf 2483200005) (lf 109963377696840) (lf 2483200005) (lf 2483200005)) (node (lf 15302230181) (lf 119852807651368) (lf 15302230181) (lf 15302230181)) (node (lf 1531287650685304852) (lf 8634103157169387765832) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 3293463) (lf 8560181044298291658772) (lf 3293463) (lf 3293463))) (node (node (lf 1695919) (lf 981901276328181844) (lf 1695919) (lf 1695919)) (node (lf 792728653582860428) (lf 94566053478444) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 15369789635) (lf 6124949611188743929864) (lf 15369789635) (lf 15369789635)) (node (lf 3457357) (lf 7305658338692754096160) (lf 3457357) (lf 3457357))) (node (node (lf 87421443301523) (lf 83567984410648) (lf 87421443301523) (lf 87421443301523)) (node (lf 13624729795) (lf 116560715481140) (lf 13624729795) (lf 13624729795)) (node (lf 13282196222757367775272) (lf 999900281473581064) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3506557) (lf 891813892429758502) (lf 3506557) (lf 3506557))) (node (node (lf 1279039888305635348) (lf 1026906483658752028) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 99740291179273090748661770) (lf 125356540198998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2023651) (lf 8560054939110678544396) (lf 2023651) (lf 2023651)) (node (lf 3489988619) (lf 1044949475108126800) (lf 3489988619) (lf 3489988619)))) (node (node (node (lf 40134926082057) (lf 12483354700) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 116560715481128) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311240331416) (lf 1035947767908483148) (lf 119311240331416) (lf 119311240331416)) (node (lf 3211559) (lf 7674584207470803320854) (lf 3211559) (lf 3211559))) (node (node (lf 14026940557) (lf 9060679766) (lf 14026940557) (lf 14026940557)) (node (lf 11879686289) (lf 1053944578929672236) (lf 11879686289) (lf 11879686289)) (node (lf 15369789605) (lf 5903633718300100444168) (lf 15369789605) (lf 15369789605)) (node (lf 3440987) (lf 1071957877122252832) (lf 3440987) (lf 3440987))) (node (node (lf 101715094462613) (lf 1026922979823222808) (lf 101715094462613) (lf 101715094462613)) (node (lf 47834058006599) (lf 126450682921012) (lf 47834058006599) (lf 47834058006599)) (node (lf 13355929156955920744490) (lf 8781650052977196253192) (lf 13355929156955920744490) (lf 13355929156955920744490)) (node (lf 83565568262155) (lf 8781587019075087368230) (lf 83565568262155) (lf 83565568262155))) (node (node (lf 10671579287) (lf 1026922980091658268) (lf 10671579287) (lf 10671579287)) (node (lf 12249124497688531386380) (lf 1035937877941076040) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 974935) (lf 999917873928060940) (lf 974935) (lf 974935)) (node (lf 9060679720) (lf 8560289158177139441734) (lf 9060679720) (lf 9060679720)))) (node (node (node (lf 614411) (lf 128655343566859) (lf 614411) (lf 614411)) (node (lf 129204361732267) (lf 119852807847976) (lf 129204361732267) (lf 129204361732267)) (node (lf 122060489244874) (lf 981901275053113428) (lf 122060489244874) (lf 122060489244874)) (node (lf 3178801) (lf 972886381230080022) (lf 3178801) (lf 3178801))) (node (node (lf 14161191059) (lf 125352379449355) (lf 14161191059) (lf 14161191059)) (node (lf 101717107957911) (lf 94566053675052) (lf 101717107957911) (lf 101717107957911)) (node (lf 131407277777095) (lf 7305631303900850290696) (lf 131407277777095) (lf 131407277777095)) (node (lf 3178857) (lf 8191102056431446442020) (lf 3178857) (lf 3178857))) (node (node (lf 119309428072601) (lf 981868287690981400) (lf 119309428072601) (lf 119309428072601)) (node (lf 1035941177416278150) (lf 1053967664244621364) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 13429720636300764741676) (lf 8781316788803793485836) (lf 13429720636300764741676) (lf 13429720636300764741676)) (node (lf 1053925885017407512) (lf 999917875941326890) (lf 1053925885017407512) (lf 1053925885017407512))) (node (node (lf 88521156264080) (lf 954848888681562140) (lf 88521156264080) (lf 88521156264080)) (node (lf 14966989007) (lf 119859250413654) (lf 14966989007) (lf 14966989007)) (node (lf 3318163) (lf 6272613642368306118676) (lf 3318163) (lf 3318163)) (lf 1053936877918584839)))) (node (node (node (node (lf 1204363) (lf 119856096297012) (lf 1204363) (lf 1204363)) (node (lf 29140078370853) (lf 102266124468264) (lf 29140078370853) (lf 29140078370853)) (node (lf 6107603027) (lf 8486457146985404858440) (lf 6107603027) (lf 6107603027)) (node (lf 3260687) (lf 7674638249566820237332) (lf 3260687) (lf 3260687))) (node (node (lf 1187975) (lf 119852807847947) (lf 1187975) (lf 1187975)) (node (lf 59926672416781) (lf 125352379449384) (lf 59926672416781) (lf 59926672416781)) (node (lf 23623090208) (lf 1053962167626055770) (lf 23623090208) (lf 23623090208)) (node (lf 3227975) (lf 999900282681540634) (lf 3227975) (lf 3227975))) (node (node (lf 117108525703317) (lf 1026904284635398168) (lf 117108525703317) (lf 117108525703317)) (node (lf 102816283967642) (lf 1053936878858616876) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731273498697) (lf 8191120055436793167880) (lf 57731273498697) (lf 57731273498697)) (node (lf 3424633) (lf 1044953871812460580) (lf 3424633) (lf 3424633))) (node (node (lf 120409073901723) (lf 774704903586414620) (lf 120409073901723) (lf 120409073901723)) (node (lf 14027399305) (lf 116560447045708) (lf 14027399305) (lf 14027399305)) (node (lf 15638077617) (lf 972867688861040652) (lf 15638077617) (lf 15638077617)) (node (lf 981870490002604060) (lf 8560289146082511536176) (lf 981870490002604060) (lf 981870490002604060)))) (node (node (node (lf 319495) (lf 116560447045643) (lf 319495) (lf 319495)) (node (lf 10847144904496058220550) (lf 12483739688) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 14295916693) (lf 116554004594764) (lf 14295916693) (lf 14295916693)) (node (lf 3244315) (lf 999917874464931860) (lf 3244315) (lf 3244315))) (node (node (lf 2214731789) (lf 1035944469373550603) (lf 2214731789) (lf 2214731789)) (node (lf 11879702699) (lf 100067101556780) (lf 11879702699) (lf 11879702699)) (node (lf 15504007331) (lf 8559919828922833928200) (lf 15504007331) (lf 15504007331)) (node (lf 3342673) (lf 8560036935707285307424) (lf 3342673) (lf 3342673))) (node (node (lf 6715326495144419672198) (lf 1035911484024455192) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 15235375299) (lf 126456320278580) (lf 15235375299) (lf 15235375299)) (node (lf 15638257865) (lf 972886380290555912) (lf 15638257865) (lf 15638257865)) (node (lf 3408255) (lf 999900283486847014) (lf 3408255) (lf 3408255))) (node (node (lf 88521223397525) (lf 900819991501799452) (lf 88521223397525) (lf 88521223397525)) (node (lf 129207314768067) (lf 1026940574022533210) (lf 129207314768067) (lf 129207314768067)) (node (lf 1859763) (lf 118759604977676) (lf 1859763) (lf 1859763)) (node (lf 12482576395) (lf 130856380727406) (lf 12482576395) (lf 12482576395)))) (node (node (node (lf 79791760605869319544422404) (lf 116560715481099) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26940786647049) (lf 128655343566888) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311240331416) (lf 1053967664244621388) (lf 119311240331416) (lf 119311240331416)) (node (lf 3326247) (lf 7674611229068567592982) (lf 3326247) (lf 3326247))) (node (node (lf 11879587985) (lf 1035947770123173978) (lf 11879587985) (lf 11879587985)) (node (lf 3557187603) (lf 900814489246040108) (lf 3557187603) (lf 3557187603)) (node (lf 61029942616135) (lf 7305586267904576503816) (lf 61029942616135) (lf 61029942616135)) (node (lf 3375457) (lf 8560181050895361425440) (lf 3375457) (lf 3375457))) (node (node (lf 119307817394327) (lf 900803493458673688) (lf 119307817394327) (lf 119307817394327)) (node (lf 56630687948871) (lf 1035944469373550644) (lf 56630687948871) (lf 56630687948871)) (node (lf 129207851638955) (lf 5903624713299868942348) (lf 129207851638955) (lf 129207851638955)) (node (lf 102264783036440) (lf 8560289140584953397286) (lf 102264783036440) (lf 102264783036440))) (node (node (lf 1318945) (lf 900805692481929244) (lf 1318945) (lf 1318945)) (node (lf 5436465227) (lf 12482953292) (lf 5436465227) (lf 5436465227)) (node (lf 1693419988264583272) (lf 828744804740546580) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 102266124468235) (lf 1044953874362597450) (lf 102266124468235) (lf 102266124468235)))) (node (node (node (lf 1663115) (lf 12483387512) (lf 1663115) (lf 1663115)) (node (lf 129204361715875) (lf 8053686312) (lf 129204361715875) (lf 129204361715875)) (node (lf 999919527894007962) (lf 1035944470581657684) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3375413) (lf 972891878788300822) (lf 3375413) (lf 3375413))) (node (node (lf 12013756563) (lf 126451891093515) (lf 12013756563) (lf 12013756563)) (node (lf 100617327796375) (lf 8486457131592242069548) (lf 100617327796375) (lf 100617327796375)) (node (lf 128108608413863) (lf 8191075019440519381000) (lf 128108608413863) (lf 128108608413863)) (node (lf 3359083) (lf 7305703376888051138596) (lf 3359083) (lf 3359083))) (node (node (lf 7969822190145161576596) (lf 981868289704280088) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 44535120453641) (lf 109963646517320) (lf 44535120453641) (lf 44535120453641)) (node (lf 1648378493627318350) (lf 6272586616372495335436) (lf 1648378493627318350) (lf 1648378493627318350)) (node (lf 85771235426332) (lf 891813893100847152) (lf 85771235426332) (lf 85771235426332))) (node (node (lf 2886000675) (lf 8634031075386093895708) (lf 2886000675) (lf 2886000675)) (node (lf 16040714443) (lf 12483231830) (lf 16040714443) (lf 16040714443)) (node (lf 3383707) (lf 7674566191972782178324) (lf 3383707) (lf 3383707)) (lf 94567329103916))))) (node (node (node (node (node (lf 548869) (lf 12483387444) (lf 548869) (lf 548869)) (node (lf 12013838499) (lf 85769960734748) (lf 12013838499) (lf 12013838499)) (node (lf 1712209) (lf 1035953271103864932) (lf 1712209) (lf 1712209)) (node (lf 3293449) (lf 7674584206371291693076) (lf 3293449) (lf 3293449))) (node (node (lf 81000833945388945089052676) (lf 981894679258415176) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8633913991695816810634) (lf 116556286296104) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 778327) (lf 119854821228630) (lf 778327) (lf 778327)) (node (lf 3522869) (lf 8560289131788860375062) (lf 3522869) (lf 3522869))) (node (node (lf 46732801122323) (lf 702645108243398680) (lf 46732801122323) (lf 46732801122323)) (node (lf 9076626847213796245654) (lf 1035922479141011500) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 135805726941351) (lf 7674584199774221926408) (lf 135805726941351) (lf 135805726941351)) (node (lf 3162479) (lf 936849888569327652) (lf 3162479) (lf 3162479))) (node (node (lf 1270030489893355530) (lf 900805692213231644) (lf 1270030489893355530) (lf 1270030489893355530)) (node (lf 14027399367) (lf 125356809306212) (lf 14027399367) (lf 14027399367)) (node (lf 16040911023) (lf 972862191302819852) (lf 16040911023) (lf 16040911023)) (node (lf 85771235524636) (lf 1071957878195994672) (lf 85771235524636) (lf 85771235524636)))) (node (node (node (lf 1597603) (lf 128651921014836) (lf 1597603) (lf 1597603)) (node (lf 55528357404677) (lf 1035922479140667432) (lf 55528357404677) (lf 55528357404677)) (node (lf 14295916739) (lf 1035937872303800392) (lf 14295916739) (lf 14295916739)) (node (lf 3227925) (lf 118759605043220) (lf 3227925) (lf 3227925))) (node (node (lf 1433739) (lf 128649974611975) (lf 1433739) (lf 1433739)) (node (lf 11068532857727317475340) (lf 900814488306352172) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 6913040483) (lf 720652914045222924) (lf 6913040483) (lf 6913040483)) (node (lf 3424585) (lf 6493992592248802672672) (lf 3424585) (lf 3424585))) (node (node (lf 116558702772373) (lf 7379472332187444281368) (lf 116558702772373) (lf 116558702772373)) (node (lf 5033746499) (lf 119858981978164) (lf 5033746499) (lf 5033746499)) (node (lf 66527500738633) (lf 7674638242969750470664) (lf 66527500738633) (lf 66527500738633)) (node (lf 3187075) (lf 828759099599880230) (lf 3187075) (lf 3187075))) (node (node (lf 8043618171440365453450) (lf 774704905868115996) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 119311039013001) (lf 12214796364) (lf 119311039013001) (lf 119311039013001)) (node (lf 974947) (lf 7453232280287582666764) (lf 974947) (lf 974947)) (node (lf 1053928083772227612) (lf 1044943977549987910) (lf 1053928083772227612) (lf 1053928083772227612)))) (node (node (node (lf 1630343) (lf 12214919288) (lf 1630343) (lf 1630343)) (node (lf 819750800901554310) (lf 119858981978152) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 65426780905495) (lf 116556286296140) (lf 65426780905495) (lf 65426780905495)) (node (lf 3440925) (lf 6272613643467817746454) (lf 3440925) (lf 3440925))) (node (node (lf 5435957257) (lf 116557561659476) (lf 5435957257) (lf 5435957257)) (node (lf 16040452263) (lf 900822191598796844) (lf 16040452263) (lf 16040452263)) (node (lf 59930430971941) (lf 6493920521460625080328) (lf 59930430971941) (lf 59930430971941)) (node (lf 3539285) (lf 8560081971703559094304) (lf 3539285) (lf 3539285))) (node (node (lf 1253401) (lf 100065759379480) (lf 1253401) (lf 1253401)) (node (lf 14228717762) (lf 981894675969933364) (lf 14228717762) (lf 14228717762)) (node (lf 59930564976683) (lf 972891877848776712) (lf 59930564976683) (lf 59930564976683)) (node (lf 12214919179) (lf 972886382303821862) (lf 12214919179) (lf 12214919179))) (node (node (lf 87971467575444) (lf 1053942378832674844) (lf 87971467575444) (lf 87971467575444)) (node (lf 8634058124478159274122) (lf 126456051990630) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 958549) (lf 8191246158425383026700) (lf 958549) (lf 958549)) (node (lf 9060401192) (lf 8781560015069509140550) (lf 9060401192) (lf 9060401192)))) (node (node (node (lf 109960827576454) (lf 119859250413579) (lf 109960827576454) (lf 109960827576454)) (node (lf 10920940892388331913224) (lf 981894675969933352) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 1558297154224275482) (lf 981901273039814740) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3260715) (lf 891813891356016662) (lf 3260715) (lf 3260715))) (node (node (lf 1543675923) (lf 119854821228551) (lf 1543675923) (lf 1543675923)) (node (lf 12550824083) (lf 900814491527741484) (lf 12550824083) (lf 12550824083)) (node (lf 108203214782563847118798918) (lf 5903651732698609958920) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3539297) (lf 1044953871544025120) (lf 3539297) (lf 3539297))) (node (node (lf 101715631349909) (lf 981868287690899480) (lf 101715631349909) (lf 101715631349909)) (node (lf 98531217821735768159698950) (lf 126450683002932) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071985919098699946) (lf 828743704692031500) (lf 1071985919098699946) (lf 1071985919098699946)) (node (lf 83571944112152) (lf 118759605223466) (lf 83571944112152) (lf 83571944112152))) (node (node (lf 270353) (lf 954848888547278876) (lf 270353) (lf 270353)) (node (lf 6375989323) (lf 12483231820) (lf 6375989323) (lf 6375989323)) (node (lf 909407) (lf 828747003763834900) (lf 909407) (lf 909407)) (node (lf 94567328743468) (lf 1071975472529522768) (lf 94567328743468) (lf 94567328743468))))) (node (node (node (node (lf 286739) (lf 5100699659) (lf 286739) (lf 286739)) (node (lf 15235080355) (lf 8486529180390187106332) (lf 15235080355) (lf 15235080355)) (node (lf 5436416017) (lf 126456320426086) (lf 5436416017) (lf 5436416017)) (node (lf 3244301) (lf 7674593213570546450452) (lf 3244301) (lf 3244301))) (node (node (lf 774704907479523466) (lf 1053952271081603079) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 26941055131685) (lf 128649974693928) (lf 26941055131685) (lf 26941055131685)) (node (lf 122610177917086) (lf 1053968763756265558) (lf 122610177917086) (lf 122610177917086)) (node (lf 3440961) (lf 7305631313796454940698) (lf 3440961) (lf 3440961))) (node (node (lf 29139004465157) (lf 8486204919017992585240) (lf 29139004465157) (lf 29139004465157)) (node (lf 12416630936) (lf 8486484153190006341676) (lf 12416630936) (lf 12416630936)) (node (lf 9076870068535266394278) (lf 7305658325498614562824) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3342703) (lf 1071957877390688292) (lf 3342703) (lf 3342703))) (node (node (lf 102815008792731) (lf 1035913683047612444) (lf 102815008792731) (lf 102815008792731)) (node (lf 119311039013063) (lf 109963377213512) (lf 119311039013063) (lf 119311039013063)) (node (lf 16040927441) (lf 7453205258689818394636) (lf 16040927441) (lf 16040927441)) (node (lf 102265050595339) (lf 8560181059691454447664) (lf 102265050595339) (lf 102265050595339)))) (node (node (node (lf 2483101701) (lf 9329115188) (lf 2483101701) (lf 2483101701)) (node (lf 125355869642914) (lf 12482674728) (lf 125355869642914) (lf 125355869642914)) (node (lf 981901281160872082) (lf 8634058121173113978952) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3211543) (lf 7674737328758622568468) (lf 3211543) (lf 3211543))) (node (node (lf 1695879) (lf 8053686283) (lf 1695879) (lf 1695879)) (node (lf 95119232770189) (lf 981879282806980652) (lf 95119232770189) (lf 95119232770189)) (node (lf 6913024067) (lf 5460866824533992112136) (lf 6913024067) (lf 6913024067)) (node (lf 3293515) (lf 8560027928508030550048) (lf 3293515) (lf 3293515))) (node (node (lf 10256777027746147745798) (lf 100065759100952) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1663171) (lf 12214796340) (lf 1663171) (lf 1663171)) (node (lf 13282196222757368004680) (lf 891813890416492552) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3416479) (lf 8191147093527231856678) (lf 3416479) (lf 3416479))) (node (node (lf 18143888236557) (lf 954848888547082268) (lf 18143888236557) (lf 18143888236557)) (node (lf 1663051) (lf 1053958873251922004) (lf 1663051) (lf 1663051)) (node (lf 811059) (lf 828755799320117260) (lf 811059) (lf 811059)) (node (lf 85769960259595) (lf 1044946176573243466) (lf 85769960259595) (lf 85769960259595)))) (node (node (node (lf 40134925950981) (lf 109963645616139) (lf 40134925950981) (lf 40134925950981)) (node (lf 8486322024707295297670) (lf 12214796328) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12618104422856248573974) (lf 128649974693964) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3195173) (lf 972865490508840982) (lf 3195173) (lf 3195173))) (node (node (lf 9731940489) (lf 128649974693895) (lf 9731940489) (lf 9731940489)) (node (lf 3288670225) (lf 981886984891613228) (lf 3288670225) (lf 3288670225)) (node (lf 13134604257418382426148) (lf 972858892499451912) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3490135) (lf 118759605141536) (lf 3490135) (lf 3490135))) (node (node (lf 18143619751945) (lf 900822190256619544) (lf 18143619751945) (lf 18143619751945)) (node (lf 15302557896) (lf 5771984948) (lf 15302557896) (lf 15302557896)) (node (lf 13355938164705535475786) (lf 1044953869933412360) (lf 13355938164705535475786) (lf 13355938164705535475786)) (node (lf 9060679691) (lf 8781559997477323096102) (lf 9060679691) (lf 9060679691))) (node (node (lf 10805829787) (lf 954865386053599260) (lf 10805829787) (lf 10805829787)) (node (lf 59928820162573) (lf 109963645730888) (lf 59928820162573) (lf 59928820162573)) (node (lf 8121147495) (lf 972891878117212172) (lf 8121147495) (lf 8121147495)) (node (lf 126452897726504) (lf 8781587036667273412678) (lf 126452897726504) (lf 126452897726504)))) (node (node (node (lf 106507) (lf 125356808634379) (lf 106507) (lf 106507)) (node (lf 1342130965958639626) (lf 109959216431144) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 122610245066907) (lf 116556286312532) (lf 122610245066907) (lf 122610245066907)) (node (lf 3440941) (lf 1044936278686892054) (lf 3440941) (lf 3440941))) (node (node (lf 10134659219) (lf 1035953267949748324) (lf 10134659219) (lf 10134659219)) (node (lf 11363716796102272647188) (lf 1026915279751970860) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 128108608643271) (lf 6125039683181291503624) (lf 128108608643271) (lf 128108608643271)) (node (lf 3359079) (lf 7305658340891777351716) (lf 3359079) (lf 3359079))) (node (node (lf 119309428007061) (lf 83570937397272) (lf 119309428007061) (lf 119309428007061)) (node (lf 927851487757353094) (lf 1053962166686400564) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 7315693645) (lf 972858892767887372) (lf 7315693645) (lf 7315693645)) (node (lf 1035911486239457304) (lf 8560181056392919564330) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 88521290514584) (lf 1035913683047907356) (lf 88521290514584) (lf 88521290514584)) (node (lf 7449862223) (lf 1035944475010842708) (lf 7449862223) (lf 7449862223)) (node (lf 3227907) (lf 972862191839690772) (lf 3227907) (lf 3227907)) (node (lf 1026915279751708683) (lf 1071984269159415912) (lf 1026915279751708683) (lf 1026915279751708683))))) (node (node (node (node (lf 1204359) (lf 5771788299) (lf 1204359) (lf 1204359)) (node (lf 1351717) (lf 1035913684256079900) (lf 1351717) (lf 1351717)) (node (lf 114912791167120) (lf 1026930672914759752) (lf 114912791167120) (lf 114912791167120)) (node (lf 3162383) (lf 8191120062033862934548) (lf 3162383) (lf 3162383))) (node (node (lf 647185) (lf 109960491892808) (lf 647185) (lf 647185)) (node (lf 59926403964941) (lf 119854821228584) (lf 59926403964941) (lf 59926403964941)) (node (lf 122610177917086) (lf 8634103167064992415834) (lf 122610177917086) (lf 122610177917086)) (node (lf 3457347) (lf 8560009910810986151962) (lf 3457347) (lf 3457347))) (node (node (lf 86321931657363) (lf 100065759002648) (lf 86321931657363) (lf 86321931657363)) (node (lf 12550815914) (lf 1026915281094344748) (lf 12550815914) (lf 12550815914)) (node (lf 9076870067985174806694) (lf 8191102041038283653128) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3252619) (lf 972891879727824932) (lf 3252619) (lf 3252619))) (node (node (lf 120409073885339) (lf 7379472334386467536924) (lf 120409073885339) (lf 120409073885339)) (node (lf 128106595147913) (lf 1035937877672640584) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040730801) (lf 6493992581253686394892) (lf 16040730801) (lf 16040730801)) (node (lf 954848892238331932) (lf 999917876343980080) (lf 954848892238331932) (lf 954848892238331932)))) (node (node (node (lf 1105927) (lf 12214435847) (lf 1105927) (lf 1105927)) (node (lf 1368103) (lf 126450682724392) (lf 1368103) (lf 1368103)) (node (lf 186924762046484) (lf 1026930674257133640) (lf 186924762046484) (lf 186924762046484)) (node (lf 3326231) (lf 972891878654083092) (lf 3326231) (lf 3326231))) (node (node (lf 7600842271574581133446) (lf 1026937269984591883) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 96768634470540) (lf 102266796605484) (lf 96768634470540) (lf 96768634470540)) (node (lf 15369789603) (lf 6493884492663606050824) (lf 15369789603) (lf 15369789603)) (node (lf 3490125) (lf 7674593220167616217120) (lf 3490125) (lf 3490125))) (node (node (lf 100615582834835) (lf 954846689523826712) (lf 100615582834835) (lf 100615582834835)) (node (lf 14161600707) (lf 12482953268) (lf 14161600707) (lf 14161600707)) (node (lf 13282196222757233557544) (lf 1044936277747367944) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3539325) (lf 909828290939273254) (lf 3539325) (lf 3539325))) (node (node (lf 1279039888305635340) (lf 1035913683047710748) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 99740291233317385788735498) (lf 126456051843158) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023635) (lf 7305703363693911605260) (lf 2023635) (lf 2023635)) (node (lf 9328558120) (lf 1071971072872398928) (lf 9328558120) (lf 9328558120)))) (node (node (node (lf 79790579942186610048679940) (lf 12482871307) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26940786663433) (lf 12482953256) (lf 26940786663433) (lf 26940786663433)) (node (lf 14564360344) (lf 1053962166686400588) (lf 14564360344) (lf 14564360344)) (node (lf 3227943) (lf 828753600967917590) (lf 3227943) (lf 3227943))) (node (node (lf 10805715081) (lf 8053768203) (lf 10805715081) (lf 10805715081)) (node (lf 97318457409680) (lf 102266125090860) (lf 97318457409680) (lf 97318457409680)) (node (lf 15638241445) (lf 6124994647185017716744) (lf 15638241445) (lf 15638241445)) (node (lf 3473755) (lf 7674737335355692335136) (lf 3473755) (lf 3473755))) (node (node (lf 119307280507029) (lf 1035930179077980184) (lf 119307280507029) (lf 119307280507029)) (node (lf 56630151028807) (lf 128649974612020) (lf 56630151028807) (lf 56630151028807)) (node (lf 13355938164155175485482) (lf 8781695088973470040072) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 83571943833624) (lf 999917875672891430) (lf 83571943833624) (lf 83571943833624))) (node (node (lf 14966579355) (lf 1035930179346415644) (lf 14966579355) (lf 14966579355)) (node (lf 1495254455082893324) (lf 1053952276450590792) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 7986798679) (lf 1044953870201847820) (lf 7986798679) (lf 7986798679)) (node (lf 8053391371) (lf 8781650087062056714310) (lf 8053391371) (lf 8053391371)))) (node (node (node (lf 1155211) (lf 128655343837290) (lf 1155211) (lf 1155211)) (node (lf 102815948431523) (lf 125351037075496) (lf 102815948431523) (lf 102815948431523)) (node (lf 122060489244826) (lf 8486529211176512684116) (lf 122060489244826) (lf 122060489244826)) (node (lf 3211569) (lf 8191246163922941165590) (lf 3211569) (lf 3211569))) (node (node (lf 10403111059) (lf 1053968763756265483) (lf 10403111059) (lf 10403111059)) (node (lf 101717107859607) (lf 954857684774584364) (lf 101717107859607) (lf 101717107859607)) (node (lf 131407277777063) (lf 7453205256490795139080) (lf 131407277777063) (lf 131407277777063)) (node (lf 3228009) (lf 828755800930730020) (lf 3228009) (lf 3228009))) (node (node (lf 119309428007049) (lf 1026904284635775000) (lf 119309428007049) (lf 119309428007049)) (node (lf 1035941177349128326) (lf 125352379449396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1957999) (lf 7305586270103599759372) (lf 1957999) (lf 1957999)) (node (lf 83571944390680) (lf 1044953872215113770) (lf 83571944390680) (lf 83571944390680))) (node (node (lf 1335331) (lf 8043735265026314502172) (lf 1335331) (lf 1335331)) (node (lf 16040730831) (lf 125356808634454) (lf 16040730831) (lf 16040730831)) (node (lf 3326211) (lf 828750302298767380) (lf 3326211) (lf 3326211)) (lf 1053936880133685292)))) (node (node (node (node (lf 1335435) (lf 125351036878859) (lf 1335435) (lf 1335435)) (node (lf 55528357437477) (lf 900814488306286632) (lf 55528357437477) (lf 55528357437477)) (node (lf 6107619411) (lf 8634031099575349706824) (lf 6107619411) (lf 6107619411)) (node (lf 3293455) (lf 972874286467776532) (lf 3293455) (lf 3293455))) (node (node (lf 1302673) (lf 119856096297036) (lf 1302673) (lf 1302673)) (node (lf 59926403915789) (lf 1053968763756265512) (lf 59926403915789) (lf 59926403915789)) (node (lf 193520355377184) (lf 1035953266674679908) (lf 193520355377184) (lf 193520355377184)) (node (lf 3260743) (lf 1044936278955327514) (lf 3260743) (lf 3260743))) (node (node (lf 85772108734610) (lf 1053925882802274328) (lf 85772108734610) (lf 85772108734610)) (node (lf 102816283967642) (lf 109963377180724) (lf 102816283967642) (lf 102816283967642)) (node (lf 57731273498665) (lf 8560054936911655288840) (lf 57731273498665) (lf 57731273498665)) (node (lf 3449251) (lf 1071975469576732708) (lf 3449251) (lf 3449251))) (node (node (lf 120409073868947) (lf 8043555121041219354652) (lf 120409073868947) (lf 120409073868947)) (node (lf 15638143177) (lf 12214517836) (lf 15638143177) (lf 15638143177)) (node (lf 1712305) (lf 6272640659568023879692) (lf 1712305) (lf 1712305)) (node (lf 1026906483658555403) (lf 8781695110963702595632) (lf 1026906483658555403) (lf 1026906483658555403)))) (node (node (node (lf 581639) (lf 12214919254) (lf 581639) (lf 581639)) (node (lf 1324114368224616454) (lf 109963377180712) (lf 1324114368224616454) (lf 1324114368224616454)) (node (lf 14564368533) (lf 981901273039798348) (lf 14564368533) (lf 14564368533)) (node (lf 3277083) (lf 1044953870738718740) (lf 3277083) (lf 3277083))) (node (node (lf 3288473613) (lf 1053958868151468043) (lf 3288473613) (lf 3288473613)) (node (lf 11879702695) (lf 1026920782142144556) (lf 11879702695) (lf 11879702695)) (node (lf 15772442819) (lf 5534689829625983565832) (lf 15772442819) (lf 15772442819)) (node (lf 3375445) (lf 828755800662294560) (lf 3375445) (lf 3375445))) (node (node (lf 711652314142883974) (lf 83570937200664) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 14295834819) (lf 128655343566900) (lf 14295834819) (lf 14295834819)) (node (lf 15638241481) (lf 8191246156226359771144) (lf 15638241481) (lf 15638241481)) (node (lf 3441023) (lf 1044936279760633894) (lf 3441023) (lf 3441023))) (node (node (lf 88521223397517) (lf 100066027733020) (lf 88521223397517) (lf 88521223397517)) (node (lf 981897982089117834) (lf 119858982223962) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1728691) (lf 1044936278015803404) (lf 1728691) (lf 1728691)) (node (lf 12483387432) (lf 1044957171689521246) (lf 12483387432) (lf 12483387432)))) (node (node (node (lf 79791760605869320014209030) (lf 116560715931732) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727649128485) (lf 12483231784) (lf 57727649128485) (lf 57727649128485)) (node (lf 1794139) (lf 125352379449420) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 8191120063133374562326) (lf 3457321) (lf 3457321))) (node (node (lf 14027071633) (lf 1035947770391609434) (lf 14027071633) (lf 14027071633)) (node (lf 12550856883) (lf 8043681230626878980140) (lf 12550856883) (lf 12550856883)) (node (lf 61029942616103) (lf 7674521149379438624776) (lf 61029942616103) (lf 61029942616103)) (node (lf 3408225) (lf 8560199065293870940192) (lf 3408225) (lf 3408225))) (node (node (lf 101715094462601) (lf 8412616101106624823320) (lf 101715094462601) (lf 101715094462601)) (node (lf 98530627489893313900199942) (lf 1053958868151468084) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 130857656139978) (lf 6051198665889813790732) (lf 130857656139978) (lf 130857656139978)) (node (lf 900803497418096664) (lf 8781695105466144456742) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 2214830105) (lf 900805693153017884) (lf 2214830105) (lf 2214830105)) (node (lf 5436465223) (lf 119859250413644) (lf 5436465223) (lf 5436465223)) (node (lf 1693419988264583272) (lf 7674521155976508391444) (lf 1693419988264583272) (lf 1693419988264583272)) (node (lf 900814492534374444) (lf 8560289160376162697290) (lf 900814492534374444) (lf 900814492534374444)))) (node (node (node (lf 1155085) (lf 109960223096904) (lf 1155085) (lf 1155085)) (node (lf 129205167055019) (lf 116554004594728) (lf 129205167055019) (lf 129205167055019)) (node (lf 1826911) (lf 1053958869091172436) (lf 1826911) (lf 1826911)) (node (lf 3391797) (lf 8560226081394077073430) (lf 3391797) (lf 3391797))) (node (node (lf 14161240211) (lf 126453166309478) (lf 14161240211) (lf 14161240211)) (node (lf 135801968320663) (lf 8634031084182186917932) (lf 135801968320663) (lf 135801968320663)) (node (lf 131407143526599) (lf 8560009900915381501960) (lf 131407143526599) (lf 131407143526599)) (node (lf 3391851) (lf 7674638258362913259556) (lf 3391851) (lf 3391851))) (node (node (lf 7969822186296669536392) (lf 1026904285978066968) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 57729259986953) (lf 12483739724) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040943847) (lf 828747003226963980) (lf 16040943847) (lf 16040943847)) (node (lf 774704906874748956) (lf 936849889374634032) (lf 774704906874748956) (lf 774704906874748956))) (node (node (lf 3422871587) (lf 954848890963263516) (lf 3422871587) (lf 3422871587)) (node (lf 14966972615) (lf 1026940574290968666) (lf 14966972615) (lf 14966972615)) (node (lf 3178761) (lf 972865490374623252) (lf 3178761) (lf 3178761)) (lf 12214919220))))))
set_option maxRecDepth 524288 in
private def p34469 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bc05f8299006602128a2c0e7029204aa8a1c0250699450603c81d7226144fe0788028a27b088c805513b840608c289cc137020144de101822ea1770dec85d500f8cc609ba30ec2c50b15019e020806688c7118c80740998c3a026287ec03d21f90e5e1cb8066a26b03841f980b6a267107c80a513181c21c2e1fa80b682a7194c044406382a6018a314c70b0c51428e01c80990072428a897c28d05a144b603990c48d731a642ff461781321ae430b512b807201d42fa9114a25301141c884fd06e9442e193910aa24f121c64250a5a14a0262356c7290d59449603d82bd016d0f0e03e83c2a14f00e404c86170e4e17fc02d800522091a7616a80b6825b0264853812c8c37026430b861b0e4e1c5c2ff869d00b2001c1af512381a6447a1e3c07d078d44865f2857917c5447e02282bf016d447603880eb2189444e88983c6a23700ac04451198c06199288ac3dd00720c9c88a5117807244561be8360a21303141f584e1221144468888098a227006c05b5087a10e0262888c61b0c06016a310c6210131115621f8454a21f00e40a6812ca21b14e4118510b8a960eda884c26306fe17c601c85f0a20f185c04c5105a10608f238ac72f0e2a16ca881c03904a600bc02b51018c0619e287fc14d018642be12b908d807242bc36d865b0476003c002908ca15f00e43038635215d4296852823ea1fb03ac039818721d218c431e508f802a026484785ec8cd31b6c334509180f642420a0c043028143ee10282b68d471a2435150f98db61902329c653013143de15790f5840a08b230cc619013143ce86e8322a1e3034c16b50ef82ce0c52876c0390176021402c90eb8c06183a874c0eb0255439e20f848108cd41ee022907a84d701cc13550e5a1a6099432f8720a1a7170c86950e385960c8a870c70b0ccd1af635e86890c290dbe02383f3065a0dba309c6690db6184a86fc0d305620b5a047c07701a60ac404750dd8e3a1a3a86dc2bf048d177e2ef90d98bca1c6c397872c8cbf1c4432f50d7808603bc0a045fb8bf61b1283dc2bf20f5435682b849ca1a717342ef50d18e7a1b4e39786d28e3b1c7c38e461f8c3e0262867c6cf0dca1d02360c72f0d81056606b815900c543361fb80b6a197080c11650c984da198e04c908f0cc519863938660a18f07f427282408caf1c5c32b46038e2e180a860c03d04ae4302862c03b0132429c099467781be07ca306c6770c19430e33186778cee0b42860c02d00ad42fe394860ca0ff41fc168500f8b6617948078712a16b1ca433150a5a14a195a850c03d2169194e30b87270c1517e603b808e8beb1a8c04c85f90c4117ae329865b0bd617d42ff86a1214142f630d80988be3026430b861b0bd617c42ff869d2143428402d50bb81320d8430d90b98e2e1a7285bc65b0db61a8285ac1fd047942ce193844506cd42c607590a8a15f015c001812a8cef1ca433b50ad80fa0fc405b50aba14e0262854d0a3013118c638b8630a14f18c4852c7170c35428e30e903f025519ee2fa867aa143001c1b0462d8e4e18b284fc14700c5427601d802f0186053484dc05720fb026483e85fea1331c2c31f50978af2296a844d0890ca542563938652a1270104031463b8e5218ea848c20505151a663938698a11f1ca430c5087a10e187a0d2c0790349196604f82d68c6718cc3858658a11b04ac02b908b8c5a422639385fe8c4b1ca4312502d80fa40b2843c23b210b17d432d46ff8e5e1bfa841c65b013217d430f508183fa08ea83fc0990cea41f63938616a0f7080c1234069808201a283cd0010bb941de023832d06e51ce6013822c8bfb1ce42fe872b8e5617920d4c0790351083e106820f0b8117ee2fd8722a0eb078424e467f8e5e19fa35cc5eb0d721042839c0df03e141c62eb8359089141a62f2849f20d21cb2837d031005141b624d906b8d8241a639786dea06707ac08e81c68d030bb42f290330d0117862e185e0a0cf191c361c71f0d85419635f86d18e761b42831c0dd05ad1b2639d86c8a0c30c6418d82e50509417e38f8680a0bb0b0c142505b8bba416624d90578e3a1c7c37050558b8e106c2195053804a0d1a828c207040a0c72827c04101b2018a826c041075601a280ec3352039412e03e83f9066a0f1a824ca71188e14a462050479a8e0dec69e5045813e028c2475043808e0dba032c04101ae059403250418d3e40fe3858632a07b13bc27c85c0a07702a481cc0af005140de2e284d1206b179437590338e3e1cc2818c20704121702817c04707f20dba816c3fb078d40ae07a842ea053074c2475027804a0492812c0d7008205c4031417381ae01040b983a100c907d604e80ab03e107be0fa809f03dd0ea602083a900cd408e05881f0a043010406c8066a03f01041d18066a03b01f41fc83bea02f01f4197901689230fcc0238387065a0dc2246c4910166123280dc04101b60e7403350198082036c1ce8064a02f0fc41df439387e60e4c1b75015876215ac809c46520231794368900f8e761caa806c20b0505402e2e185df0996402638d86e98e5e1ba2803c2a3200b179433887110e65400e1d8846aa0031c647ffc73b0e713ff62e185d10bc13fee07f81a29ff316ec2db85130a1a0b1c1234427884e10a40144ff784160b0c1274ff589023fce20f84648707102c1c145dd8b8617721c1c3590705) (ReplayFast.packedGroup 6 0xf4c47e51fb866a0dc20dcc64d037147e62e48696a3ef0cbc1a351b78d8a1c4a47bc483093923b6212844087a70f4c38d91d8914b15a48db43d3917a0f4c476856f114922f62e18702911b1b0437484c9104716b421943d3914a476438d86b323ee22f436084330b6219fc03a806f07a60f5c205856b111a14fc47b84b309b2085c1758822a3ef01d40378345111a22948fac40b07a5154e39586ef0aa547ce243849ca3e31a5c37e8554a3df0cc41a351ed84f60c728f5c4b30abd47a63258712a3cf1b7c24d51e5832e11da8f1d0570bc147862418468a3bf1b148eec7230bc1476e3618434a3b317342f051d78e3a10d42d485e0a3ab12dc25a8028a3a7109423a469d85a61a728e8c11d0881473e08881b8a39b1bf434b51cb84f615828e4c16f038d471e13d8316a38b081414251b780ea01cc8db47018e3a1c028e1d0d90bc146e68dc8646a38301c403791bf83c606da8ded0e723771b548dcc71d0bc146de2548554a36b107423551b3807a1a8485c9085236342f4005823ca35f01d41f486e4a35b01dc06880b6a3570cb41c49042a353098c8d3c32706fe1ae61b086b900b51c2e0e980df0e15469601d84450e2e410409951a3806200ec05e91a1228a18b430551a1836602128cfc4b90abd467635c80589ff7075407b81a088df11bc7fd519b89ba15f280fc0d9203d466626b8349069a0e7c22041a58342069407f8474a10f01c401e9086a32f0e9c03550c1898243028cac45f091d14161fa8494867313fc28285c0866f0ce419b85c0a01f01cc807519386fe138402e9089a11208f28c8d0e90c6608ea8c7d0c3068d46361f98370a317195c11d518983f2440c8c3d089047546161c58370a30743ac043518182be413a8bfc4a7099d45f605a8416a2f718e43308187001e09ba8bcc2df063945de2c080b6a2eb03bc0a2434ba1860d2a8b9c6b507a145c61ff8376a2df137c2be516d89661592313c6270c1d45ae3128114a2d30cb41ff9042a18f00ac05d90c6a2cf0e840344dc19b8213846e6516587e6410a8b1c633048117ce81f85f2a2c30fcc20b515f865a410a8aec32d068d456e0138348a2b31b9431085ff0d46016c003835ea2af1114099515582d6424a89ac32d06ed44ae1468092a23710041ba5117880202da104c22d04121592885c32d07160d2a883d035099d441626b834aa1db035404950c7810a184c13650c386660cc42e050b780ae422c8a950b3851e07ec861826c82cb035c0b29092a14b1c4c371849a8e77037c20b47378d6e1c4a39ac0ef027d183630680848e6705348a9430986f2116a180c3010b720c22398c23f216e0d820a9c06f02a51cbe01e91048e5b00f4852472987ca44aa2f5c03f0bd51c9e03a910a8e3f00fc863471787ce42ca388c06f21d90e5e02383968e1f011c89a470787be445a382c06f2235016e01c805a80af00e402b405d8072017202cc03900b1017e01c805e899b171426644cf8b8a133a0c3c071030d08ee01e823a811301bc044426d80e609b20c4c0710311062e038818a86c700fc1b14361807e0d82042c06f01090ed603a83b486bf00fc1af4367807e0d9a1b2c03f06c9090601e8240847b00f411e423f807a08fa099c03b026504be01d812e826300ec09843b380ea0eca043c06f010d022e037808a85df172417742ed8b920bb2178c5c905e110de2e38436886b171c21a42eb8b920baa137c07304dd0ede03a83b68867171c21944d18b8a1342264c5c50991132e2e284ca80c7010c03146f18e3e1bc2366c71f0d991a9e38f86a68dd71c7c37547038e5e1c12359c72f0d6519b6397866c8c8b1cbc32245ef8e2e17ba37bc7170ded189e38b86268dcb1c9c88346ab8e4e1c1a34ac7270d551a4e34a86928d0f1a5434346738d2a19ca326c6950c991b8e37286e28db31b9436c46cf8dca1b3a362c6e50d891ade37286b68c971b94325432b8e220caa37ec7110e051bce38886f28d6b1c4435a46a98e221aa2376c7110dd916ce39d85b28ddf1cec37e46898e761bba2bac6890ae91c36344870e8df71a2437d46db8db61c3237cc6db0df1194636d86508bdb1ca42f6464f8e52193a2f2c7370bc91c4e39a85e48e0b1cb42f246978e6617922fbc7310bc916ce38985b28aeb1c142ba432b8d2e0caa00ac5f7002917ce2f980148bdf17bc00a45ed8bda0052840c03d2101454e075812b807604aa8a8c0cf212544a61f99128a1b7011486d41598082056282ec07b20b90e4e0238392877f01f41df409580ee0252049c0770125091e0228246878301f41e043c580fa0f12127c045049d092e022824a84930114124424d808a0932145c07b05150a0e03d8282850b01ec142428780f60a1a806c07b20190a2603d828886e3011c1b8413d808604f20a2c043028901ae020806a812301dc048413f808604fa7fdc0791ff5068e03c81a2834301e40d041a780f2069a1b9c04706e50dd60238374a05f0cd481743a981b60ea27fbc0451fed435e0aa90d6a29f0a34116514d80e203a40d68186a18312fc01446718e2219c26fdc0c52181050e02181429b1f363c0d781ad1ad5363e6c781b11bf518fe039863f030d43e6067909f8082427a874c03d21d10dde02383768c7f18fc13750e183a6125231fd0e10c7d196e87c865aa297121c58146b18d121ac231cc7270c7145268418240a28f)) (q (ReplayFast.packedGroup 6 0x11c98480411a5e0e040218e67081e052c073924d1b8d3a3e08a843108a5371e02080471a5e010c733814b1f4e011479a91031e0a1d8e26b92be8c534c2402380430c524bb473b4629a6124bc405780ab008e18a43a5c4951c6518a61bc840f08164c243a5876325e6114c2188175028e0274023802d01ce4bb476d8d8d1b8e18a40d580908c5301140238f49005a02b408a86290c0a440c6fd8f1521be3e326c6c1b325fd36066c08e8f036236326c0c1b3035a3602979c0af01564c5a3b1d2f10e960e049848379015e02ac023804308b64bcc73a8e31091e052c47687770ece1d8c98dd0d30bf717ec82a52f181560274978931982ce07ca978c0af01564bc40b79317892a4bca98ac5b10b561122978c1030e960e04984837908b64bc43bb87670ba2434c38d87190cfe1b243ab82ed0b621122989c0470086392c0a58df8a6231d14372530f8b9a17a2986c041008e4bb469f530b88e2124a984c37d0e971024205840f06f202bc0558043008200dc24a8d4d1a6a338c22d814702de3344073874b21514c1e0ba81f2a60b10e4229530382de116a980c3270765339e318813099831c6c659c67f05d532c66588cc3195e06bc6604cb1996232cc0d88ce6996306cc0d68cb0a5cb02ac04e814703e64b9297fc0870c4f189c08a52fd8e9a04b297dc047008234bc1bd8d36a5f3011c0208cd306f6332a921c6c124851ae600980050d714bde023804119fe0dec67a52e58086010497252f586fa0dec6a952f3808e01046a6837d1fa14bc6023804306fa39d40a68ed89ddf3bbc12e8f289de301140208d131de2097479552ef84a2094c6945269a4d20baa880d10105a14bb605792eb81561252974c0411a994b9697192e51992010c02092e78292336a972c04325c6010467952e3a5c605340a78ddca5c737dc0a58e48a5c309043198132a5bf005c09152dd829a3b427f8c0ab013a07ca67ec0430082338c67e814919a13f5e7f88fd509be3f5a7f8c4e109ca3fc23afc1e50ebd4b6e023804506fe096c7a252d999de096467852d784b6098c75852d585560b5a969ce21198e096c70452d185be0c2a967c04500824b3c9688d079de2096c68352d1808a010412a82611a254b3e02280411a963d4c1298f18a59b01140208d0d1e4e097477652cb84ae094c77d52c9808601047348d31029a3b32963c2531a954b160238045258712c428952c1808e010469782571ef94afe00c8230a57b181434f837d06be001c02c455d8ab6157428645eb8bd608f295dc0fd01e6071a95cc28b256f0b7c18c52b588020dc2959cec704ae3af2958c0b3014605740f952af8b1212e428652ad814602842c552ab865e0efa954c0bf21794a9e10782468d5f0ed42be86db0d5d18461488611030e000c00786128c23190484c86690c2209ac0028084a54b11840c552a381d604ca950c03b0c3d4a7e19e85c082a3054409f529d857e0ab41058284a537033c03342cd807e139403a854b03fa0b3411e92990cb90b36166866b84da19ac94cc70d0af90b3616688ef0af915661fe8559067a0f0294bc6970dfa153a94ac6fd0dad4a4e0228249003e02da948c71b0dd21322947c5cf0bb94a362b983d0a51315bc944528b89521322930c5a90b564982944c52709914a1e25982750ac14a162b9808325071a5c35a83d8a503120c232527f868200a293ec571043e0b2c1545089a112016a93dc5c3238549e67b58dbf05223e1293bc6c9089536be14c8daea4eb01f403c8478a4e7488424e52718be64512451c5731145379e6fb8de7035e359a3f8c07d00f61fc2937c2ed0d0e1c942f047f18ade15ac3f8916d0fed49b603b807b003e08c415c526b80ee01ec15b52698dda1a0a6fac103039523be36d861e8fa323bc3e6851b0fa123be291852911dd06e60dc85e49b1312a42654d7d80f635f46c481af036237d26c4cd7d00ee01ec6b181ad1b11475e2e187130bee1b148eb48a380fa01ec2b685711145499e1d88464a4cb107421a476580fa01e474547538ea649943ac81110ec94996085810910251d4e3a98787021a1e5a931c3b10aa9498621a82ed24bf1a1c363525d80ee01e40e44e8b884a11ea276c4ed0b81379634b86ed099135f603b807b00f235f474581b31bc9473637e8550a34f0f948d348aba39a1542451c8ab22da228a92dc483202949662418466a4af00ac02c90eb0e09495608888069b0b06cc0d68d84a4a7476c2fb5251a36e10ca6c9c1b11b25493e161820b04914936845812aa4970afc91f52498b4e16b422452478b9219fc381829f05e1491610882130b81490e36f849ca48301cc30f523f840609228c2c32d230948f62728364a47701d41f386e4a473098c79f523781ba48d60e980b6a4670af41559231840a0a0a917d0090bb948b625484cea33b46741af50d1a1a2119a00ac6b1002948ae06f80d11ad948a62a590b2a44f00ac912c3cb010d184e14880850c2609aa911d0eb010948863718712a43f031c1ee812ca43b405c6b5521b81ce03ac6ad52198bda1802096c03b0259446688c826aa42f135c11852158976484e2ec85c0a42307ec147826ca41f0fb426e8360a41b075407b8144a3f70fe48fd50aba15604c2905c551241309a418b52078b4e17a2902c0d30125480e16f8316a403129c26551ff883610d28fec6e30e8123f607881a087a7) (q (ReplayFast.packedGroup 6 0x336c07393271a62371c31786251cd24bec00d8347069210c426b8d03006a38ba734c30900824c9c6988d8d19e5399e0bc845a9b8f0c2402084550086336c3e380e7015e02ac0978445092a34d2184c7c706f202bc04e837d06fe399c18480c50f8e0df42cd85991efd18ae04e801b0692024c71884c3051a18ac328822886131f1c1bf837d008a0c246e38f391f6a440c3b18f069b8f1154016830900ae39a42ce87631b8d39a63e3837f061211540228f3f1bf6167c7c243098f8e0dfc1be8379015e02741848e67882e3ed2184c6010612166422a87c706fa010c73480e706f21894016801b068e10c4717ce2f0229386e7e08fad0a963da2184c5ff0c5a1154021803706123b3c8a28e6a8613010422a8103008605e41844d77888a04ba3e3c7c7008e35dc1bc80af013a386c7d38381082e3e82717c1ab03e9386e3e38d77008e11540218e67029616647d080c7008a3cd401b8e1b1f4a0f842cd8f7d1c5e37ec98885fe9c3735dc02385991f4211fc3144d779aee1f1c0238e8f1d6a3e2c75a84550f8e011c0628e7502963c4470d82570ec646247894e31813a006c0488347035638c2788c04706f24c942d94e75808e010c73a4ed985320212761c0e702553ad69798d769d1f166c02392f30b3e16ca6bbc7c7008e35dc7478ec31d6a011c1bc80af013a0e0420b8ed69d6b166c76e4e8f88aa011c0218d771c96039c0228eb502061f1c9898e23a49a37ea6bbd3271aee388c3e38455029e0de40238045008636347a28e731f1237ec6e18fc89c6310c408a4e2f808e01149608f349c4736346bb93270f8e115402180471ce6039c0a780c3005a0de400d859b1f9a4b6c02b83470c0210c48b54dc381ce053c0168db78c0218947474d77a64e1f1c22a814f018602740238045035606cc6bb8f451b8617e41468db7011e0ab47888f6d220607e488c4db78086011c73980451e8a42bc7c44d7788aa06cc0d58047013a010c6db80911aed36de0d584550366011c04e80451b6e02446d24e1d892a11d26dbc45503561f1c1c081b3008e38746e4859b21fe36da70ec09d0121383e2e884490d9e4772703d0bf0109377e1298efc9bbb02b404e82d69b1b12643144d3d836602f40434ccd806202f46c647c786f24c9402080471a7634bc3e38d3d02ea33d424c930c8f8f0104023837908b634f2044c2990111115670e8379015e027400d8e23068e10fc22a87c706fa0dfc20b8e388f8f01041bc801b068e10fc057809d25f2105c66644559c3a0de400d8347087e0d247118ddd08aa02bc04e804109ae38bc0ba84170f8e330c24c8ccc8f8f0114021837d1bbe383c70384450f8d38be1848e1c9c47377470e84550156027402393271c4638bc24c93071bf138960fc823a9c4737749668e1c9c331a1c1784ddd86f2006c1a38e250082387422a8047008a010c21f8cc91c463774705837f088a38ac7188df71fe216740a393291c3138c60218ddd008233240ee814d02f21d9a712ce1d008e0104718843f1992388c1be8e249c63010470e845506f201140218e311db238946988e691e720dfc2228fb51e2a441478392c91d9a00bc12980c300ae17fc31681309db3115471880411c3a0df46649105093233ca718ce1d08aa011c7118fa1220a126476447c784a61f1a70ec45526424c9c97f8e311c3a02ac04e9319263d387697f8e1d008e3f247a384991db13876022804306fa3d4473e8f931c3a4ca61f58037088a1d3406282570dca04b42ff800300ad4c9e1bc9325815e027420b4e31808e4c94718837d1c6d4c960208ccea5ff011c97f8fa326470df47d85321808e01042cf859b263a16cc8238d40a63b4c5c98e531f808233ec24c8d46a63b011c02090471a9d4c5e1be837f1fc94c260fe872ea607094c8c452ff808234ca978c29920fd4bae128872ea5bf065c95b52cd887e05bc96f4f478156027498c4e1b808e01147a345b39f920e047e942018e361b0421b41ff840207fc2d944558082115470d92ed19a14afe34f90b9207e42f4004812e9c37386c18a8e1b08aa01040b792ed1a993b8625485690995386e1bc804108aa3c1469947d58962136228ac1e30f59115628a87d506f24c0c22a47d59c3614643148f8d0fa938ee35686548993129c2644e1d808639f4055809d028e05340f98ee08fab386c31480450032485c3ea8e1d04a609747a8859d1e5938767798f1704ae16747804e1b8a2a11543148e1b06f24c0c1bc80af013a011c20b8fc89c370de422a851526060dfc3a2c0af25d63faa28ac7450a2a0dfc9768e408e9719fc1784515815e02ac023874a8a2314542da85108e8b18a43a28519008e38bc2ce8e1b008a383412b92cc8e8b1154314859925e21d1495f8e068e8b011470780431bbe146412992ff1c3a1d143ea90d30b221c8c71d86e307da427425052ff9c6e011470780431bbe4bcc87f8dfca5e702ac04e9306a5e30114707851909ae381c12992cd8faa3e3682c90d288ab18a402384551c4a388c1bf85991c55115622a8f8d220b05a47f84f8d8c52011c7c685991f613e367d1837f1f7511561bc80431f1a051c22a8e6b029a3b3a7c6c629008e01140218f8d1f4639ac79d8fb11d9e0dfc0618fbb0b3a42bc7c04f8d86f23c1278ac01b2209371e96592cc8c530de402393090c523e8c6e38e231e0b10fc2294dc78c52) (ReplayFast.packedGroup 6 0x4c9e2e685d516d538b671685e71c514c8682f82eca63f170c2e38b60a63b00ec855531989c23772777c579095a3bbc2ab53178e36434a404c03510114c4e2e6900aa623166c26c530d85764c1e26b85a0a5ff1c6c2ee52fd890e2da297dc17d074205e297cc11125ef10dc92f82f0a0cf04449769067086d4bb60f181b4a5d7082c161828aa5cb03c40924b5b96b62d7c96dc5c5259b15a49664e379bfe38dc24c8e3ca5af10d4967c5b105d94b3625491f08e031c0486941b98b8e04440dc52c98b9a470a960d0d921a54af65bb856916f540060f19000a567078c65c52a9839e07c2357c3e90d5d46a61f291a8a52307640a2519384b6464a327c51b0c9d350e0648d42a47b031c95e4613817e184a916d2d72565488e03792a8a33700f485e472987da466a044c0c70e5100ce0198088a44315a4945521987da48f28d0c03123411c9e1f287268e2f00fc38b471180561c42788c20d1e2146c60eb8da89a7b00c469e415183a205428c4c5692459451601d91448e0b02ec3824d7989e235e23f8c5730fe111be0eb846ea01b0b0c806505da0ba024a8b5c32f0781453e1e183c1004e0cec8f28288a2570a1405a83c0a23313942f551058b5a11aa857c19708f1422e0cb907988ee16fc18e505d8142028c14280270781416e20182c5016d411e1ff91aaa003179432681b69fe301d44698ff511c53e2611282a69efb065c7184f6d8406091a7a8d00505493d1e16f83029e2b0afc126461b8c360004006919c9e230bcc1254ef18406092a777c7010bc13b662de85129d6f12cc26c4eb585d616c42194ea9829a423274ac0c50bd51ae684580588bd71ae42f54e8f83fa090273ecfaf1f86152c7b54d93987e15cc57c4447888e364c74a4e758bb212c428645b38b66411a734cd4f0b674c5c2d94dc38056370a731c0cf0121395615584d71c9b08141174e31884a11da711c1d711f937ee2e090c31bbf12f40144ddd8b9a41e42f444f589ea4ad26e8c20b20b9370e05d922300ad36de77782571bbd36a61fd930a9b3703740f94d8d805a031402b4d8784f60aca6bcc5b50b76083c3e3c2bf0491193e2e784a72522177222ac0ab013a059c0de81ec8613139411e4035815e027402183790f8e0c2401a845506fa105c73e44558086010467040358086010418480350f8e115432792f319a9193e1bf80430c9e4bcc2cc8e528c9f0df402192f31c99115618487c708aa361c1bc814f01860dfc1be802d008602bc04e80450036105c72c8e7f0692130c26b859b1caa398c12981f92206180485f864f1a8608a48958d789b0f01041848043264e363466f4d4383663b62693c1bf012133de20c8432913710742194629883a351a311c5e9200217821aac1f925d50c2601a83150f8e115401a830906aa188c44d83df02ea051c07380411a4e33dc03a8629081e11140964d2788aa1f1c01a830906aa188c6c6889a99734884251489b86f24c940ba814701ce01140208d431a2633e41f283271972349c44d812f0c6e1a8c1b384e10b36352a44dc041113532e60208d4307ca01d40a380e70ec6226e22292ed1a91188e1aa8309006a05d40a3845501ce1f1c0818379015e0274020801b264a0d1c1df8431113633e46c38d270c46032465c8091038e11c46a483eb088a4bf26c3c37900360d2405783c1113612cc9928355015a01046c38cb90b36437c26c489b8f8e102c44d84450c51361e1bc801b015e0c241a38431077e4c941aa803502ea051c3e384550082361c3114ce98afe1442311c03108be039c67c81b3022a188c31686391aee06246a4847119d1361e1aa8309006a05d42cd8d8d25ed1d8e064812c8c5709ac334924086ab4c9c3e3837f06fa11540168309006a05d40a380451c46030c6c383551ea636a402b859b0ec63bc21aac0c306fa00dc1aa8d9b0c5636a48818e689b530de401680e70c021894718462b86fe0df401680e706f24b3c3158f189b3700dc1aa837d06fe1d8c7ca82b11bb90d5606180e71bf6095c2ff86030c5a4254887835906aa46c26c3c37d06fe361c6cd87631ba5366e0d980c3005a00dc00c91450c5e42fc8a780849b0f030c1bf837d005a039c02280371b3636dc7a98d871e31366e061837d015e02ac0228da91b36440c2ff862d1aee12546e84db781860de41be802d01ce06cc6e18e751b6e015a73ac59b1de1370e061837906fa00b407380371b0e370c6fd8e698b363bfa6e1c1b31b85361e0378d869c470de41be837f005a039c02280371d6e3b8c7118d9100de02ec3b18ea91b0f07e46c3910306a64862711ce230ec63aa2711c0451d6e00b4129862b83f218aa6c3c0bb220617fc316812e9a8f1b042194745885e1702223c1b3035a361a184c7c7088e0c2422288d486131f1c184845502960df407380450e8a4c747a8859b1c463e4a3a2c37f0b321d12675c1dd0945111e3e3830906fa0dfc6758445088e416a675c4550612052c3e3837f06fa040c02180410ece434c0bd872303ba1b8c251430986120de4057809d082e010467d8d8d1a8d0c263e39327263a115407383090082351c1ef8041015602740f88ceb006e42a4066859b1a5133ae0378071197606fc6754e2f8646128c6e3c6e30d210c26020845502920c2467d4cdb8b6e16fc1854035806a115408192e48613051c7f8403580820c241bc84550086)))) (q (q (ReplayFast.packedGroup 6 0x15b49a2c69720f31bf499541b9810606e40c29078a68714e49d385110b4239d483d533d842e4e9a929d1b707722c8c2e38a390bca1934088934320f128e62b48a38a36f2c8c89585c7236e1c4c35b83af20ba494a8dbd12b0b8e1c4c37191b6a65712b42bc854ea36f078c24e8487155944ae2b6856b1551417604183d696b7020c55a4553a0f206148df43b9964644ac995855316b60ee482e8b15229f4e74636505d84d20ebc96d807d13f2453c0cb8c5d816a41821dccb2322564cac4d7914f07720d325adc553164644ac995826916b6172482e85c904d20ebc62e4b5b875e2c8c134912b2656154c5ad505d95fe311463c8b15044a4eea62ed2db18822bec51c93a4962b2c542b8856f15e52c5658a857318b928e62b6856b15dd154e591912b265641746e88269271e0ebc51c91b70b8e154c50c8b1d271631922a9d3c3259a47c42a98a13094a12b42bb8197278e327a8dbca39164644ac995905d1ba209a41d7933d27924d148db8a10a793065c0e5810326994d161d782690b8e4b349a2533d8b8e4e3c1d7933d15662d5c4dc938b8ae6065c0e5871308ee040c362841908694cf62e3939127164b342bb84a5136a4cf40cb93c78a2e476e2db847694732c8c51c912b0b8e4cac13483af270e476c58e8c65278e32828edc269075e171c96691daa78f08949dec5732777020c80282a694732c8c895932b075e09a451c53b98b8e4ee251cc1ab147144ae011802522554ee65598b57275315cc9d2c083270b1c4c35b83d6a6570cbc1e0903b042608145ba4a39a75a28e25bac4d90a7e0d1a4c4c52913112c8e5ba938527522c8c5af8c7f13fa17342f0932b0e492c8e9c28b751646279c4d789ff273315ac9d74b2396ea4ea459185c924062e742b585e526571a1c34981e3062e0c8c16c82c927720baa591c31705be2c8a947c51b251d419e2b5856916a52dd69c293a916ea419c90189c6a0cf4cac5bd8bc905be0c740c29066a6574e949c2932a96eb4ea49c28b7527314ede05082d32763024415b5399a732480c4e45399a77a4e649d7c5cd27114e662b591dda40626fa5bad3a916ea171c0f191dd273204449d5856b0bca1934343831703760b6403f93b105dd4eae9018ba6a7330c5c16f8b2ea3bb4e940f185c723ba15ac65c840b062e0b9416f82e70ffe4ebc58f51dd8b9a4774929c1e30dc612742438b4e96eb171c9d4938527322dd4650925316f52dd65ba8a1113e24e4e2b793aa96eb171c9d28b7527262d5a9ccc5c727524e141d7939927864eec50993b713e54eee9e185c727761794088864d25da4f160c2831aa78715ac2b48c5ea777171c5bb92bd16b24ede38986970d6e1bb49dd53b1842e0ae29d2d3a505924ee49d85399a7524e1483c8185276e4e649e0d3ab277f15ac2b489eca73341e40c29398a76f4edc9ded20313514eee8c483d7042e01fc15c53b9842e0aca9dbc1e30b8e17347028b53169e15a49ca53b58a7a14429d9c4531e754e96088926127494ec6088926126f14ebe03e927ea75b04442e682010bc14cae2e68b571372171c99581851c0b078c8e185e10e361c8c32286e3237e0f3c2514df19be238140d78d74a757171c96453a984ee4e849c1c32f27054e9e258853909b14e960f19354a74714e473a53a1885a067c23b5201844648029cfc3f107814cf65a98b75267a2dca9cec5d518fe4e262e491c2a67b15ac99e51db8b9204449c4856b23b54e2662581e32487121c92191fea4a728646328c93022215bc20d9252a36f4b6c2e4938902224d34632856f236e10da9a6d26126994e262e48a19140a27c42e89388a737106c6a3534593da15ac9a25399822249849a353938b9a4e262b791c2a42b0b7c90a4a39a70e4e4c51c85c7271128e65ba852914714e269c492cd136a2d949cbc1e3272b121c9395393a70e171c9c98b7516ae15bc9605393a7124b029c8d3890aa54e3e19a938d87f20f029c5d1f1271315ac96d8b52a70f2ddc96d8b7aa70b065c23b9079085a0cec13b9383a0760f029c0c18508d14dfe254856926fb40d42655297895215a494b4a998a5a148454c537b9f72179c7de53798e9617829bbc07d084e1104197811b005147f68fe849aa6eb046489c537380fa0cbc014490d83ca078c486537183c63b9289fc07d08820cbc89f536f893a4db62438c80a6d703c408f53698b8617145bb53678bc21c6c39187250c8a1b8c34992ed237e128c24e8323021e0f840668152a6cb00d444a5363806a22429b0c5c30b9220aa9afc5d123854d762e392529b8f371c191535b8da6479a9acc4d705754d5e1648322a6ab43cc2f053538b620baa882c1e9016d169636c87410bd111ae88285a30b4a155494a846aa20b1cac8f886d122094d46109820509b146ee2e691bb1cd14d3e0ea80f703454d362f092d78e3619fc36092d6a69716c421a53499982434a9a3d1b925d9476e8f885f70b5a476a9a2c5c9259a1c0c8f88a130e36169c2f05343830a4bb29a0c18506314cfe0f181ba9eff3dfc76084991f05319e241848718cd4cf625691f08e971d2c38d4e69883a4a022d9c5b31cd14cee2419126a673033430b513d8a5244f286ec32321ba177299bc6d10db94cd600c80ad05154cce05881f2a0af415c8695331832e4caa997c35909cd155e25685790aad4cb63668448a65711dc994c5bf0631) (ReplayFast.packedGroup 6 0x1144959840b1875229e21284771efa229c50893df13e1229e14685c9030a173470288a726cd40060dc87e11efa4e842128477030a1fd42e48b152372319450c900116394e2e2e491e8a37306e43f084251efa11dc0c293a10fea2c549d747f580fa0cbc1a283c126c600a4051809123720d149b1832f00fa00a425b842505ca17042e585c90fea319450c8b1d18764e0e20592848feb1fd44d289f10ae64e223fac5c91c0a1fd29b6c59b05751fd62e681e3275e178438d87250c8a1a4c8df8323053a1fd49b3532b89064db23f0c7e127994c862ec84bd0b814c36112822314554b3618c819326e5202e2e1880aa57b102c24d5297863609a48f845df8b86177a929c56926fd43760f190dca4a316f418b51b7a1aa178283cc6eb099d2d4e2948a4090470cbc1a447e18372109423b818527423df41d788230fc249444dd8b590ad62d4c94b9253236e41e45bc52979376078c5ac832f156a0f0404180a301224aa46535251875e17249289253278e172492983af236e192432686fd0bca15ac631855704d24eaa928c5c9271e0ebc19783c107e20ff49a1938b0ad61c4c395864b0dde4e749288083237d41e683c864890174e242fb85ab26411f8641187e103723df49d0880b275e06e47be93a110164e3c2e183af2775477624389b090170ebc2b5856d1332494c4f785cd0bc21c6c37f855704d247723f0c82310161f849bf51b9845609dc15c47e18ada15ac0dc842508ee06148dc87e126cd46e60dc93a10b9a109423b8185237246da405c1b9084a4e8423b938f0b86208c0c2880b16a74e3c26183af0e261cac32586ef236e0cbc1e091bf07e20ff45a9934301064cac5585253a74e08ac9c151b7a37e01fc8b5832f07e20ff481d930d096e08ac988480b8ad615b42e6880b164246dc2f081e30e361c6439186451ffe1b8c8df92ed261e128c01892cca36f15dc2bc93a316a92cae817851090474af42b481b91efa2cac2128477252e46dc2e49253134e089441153878dd64622929c1b9084a3df423b8b2b252e46dc1d79252a57b06e47be8b2b084a11dc94b91b7162e15b47be8a130b92078c9ca8c8ca36f06141d78ab513762ddc95e93690bee1c4c9c381e30dd6192c8db81b6a003020c8005391895a4f029b3c1e30b9a4d9a966c3e10182054a94bcb2b14724dfa777c0b52791316e1728316965706e47be8b2b18b60ebc77789c924a74f0c2e487130dc6078c24e8487191a179c94b4eefa78610941d782df24123bba928d32b142d3bbe2e4872b0dde4b342ab91f1193e12949094c5b965606e462d8eeea0cf1144220503987e20ff42d04eef8372109423b81851efa494c77793bf275d3bbe2e685c91c0a2e8a62dc5cd0b92316c2b491c29bf717646fd4c5b8b9a17242128477030a4e847be8c5b277e470a62dc2df084a01f462d85d9242a17041e084bd2071316e16f85c9062e17341d782691c0a17347778c5a965706e47be936920ce2ca49c783af252e4b6c2bb857904d24edc18b85b90b7a0b949f18b2aa0cf4da416f81b91efa0ebc83382df24124b6a833d067136a078c18b826924a24e429fac6d5268247829f9c5b125014fc62b5856918814fbe2dc8512a7db172438153eb9fea31ba945d3c523c148be2b4922f25154fa62b88702a7cf106c6435035a06a4a2a9f2c6db0d414f8e1238516a7c30ebc8dd53d18d0e4f429efc56f275d4f762b68712a7b70614134831ca7b315e42e985e8a7af10744d753d5843e402a9e9d2c916e14f462d582eaa79f04349a641b983724f3619783c496a72d4c995934316a94f2e24385e8a793028c1f882d70b414f061ac852127821782344c6890e314f0639086f309cd4ee62568579265d4e962b6937f8b9a49ea929c569275d49462f39272a29f079465c4b238d8a41524fcd055133926be2e392509313171c411c6970dda462235bc0d30b410f560cb8318877308948c441b98772422c59181b907aa26bc2e489fd133615b49c783af0d2e1bf499589fb0d6e27e419783c107e20ff49a146b793fa15b42e485f70dd612a411284cb131227fa2a9c5cf27110f5659181b907aa2bfc6228b5f0ae6453a1eac1b907724e3c59183af07aa0cbc1e083f107fa4d0c35b85c9104615b42f286970c9a1bf49958c430106154a411cae927822bf235bd12b16ba4c7c9a243d583722c8c1d7882316c217241d78a3916021c4c35b85e50ce631ec112929726fe15dc28c8c4701060f541548a15880e2652411ca39275e208a4cac2c90b41208e2e18a3915564e945a641b98772422c9c78b230372265492989f1134a15cc4118a11065e0f041f883fd2686285450c85cf27122862411c573044a171c38985f70d8a1bac41184cea4a72c8c1dc908b037226542e3938f075e494c19783c107e20ff49a193b9278f27cc50b93c18ad64d129dcd3b90ada4eba9dcd3991331494e59183b9211606e49dc89a7075e27cc9298a12a773422c9e049958b8e4e3c1d789ad132a26e42b593b927770cbc1e083f107fa4d0c9a289b6a77326e41d789ad136a494e2b585c70e2617dc96686b70dd60f5c8dbc293231106e61dc8b23236e494c9d68c65163a15cc0dc529f86764a7a70cce190bc9494e1d793b8a36f0ee49c78b23236e494c19783c107e20ff49a185c7075e4eb49c5856b0d2e1bf40dc939da6562c6a9c5caf518c6)) (q (ReplayFast.packedGroup 6 0x1bac82f82eb0b5e133a119c23308be514c2e2843b0bee1cac368848306320614a008467044a16b483c443ba8a617145bd8ab516d612a49ee8481083e1b64231846484671f8ca2983b91bea0c640cb8c9d091a2dc458982250cde065c643848716e2040c08e81bd05e225f434181e51dca1bf4756843b241608cc9908c9a9beb0c640cb8bbe9b1315a46c4466f993a2c4ca298a9705964e1c33745518a524f521dcc7e30772154457fc2df178915461dc87e318f6171c6508b170ada0f5464c93a30aa215242318c8c8773514c2e28c5d07722c7458984a92746118c58543b998ba2bfca2983b905b20b7c5e48bbf0b8a1cac3689259030a4e8c2a8854b1bea2cba1dcd4530b8a2bfc39586d118ba0ee464e9259179251560c292b687732bfca298c5d0b8a1cac34b86ed0da20c640c2925907722dc2a29c5710ad22c72a27c48312f92bfe63f84a915fe1714a278c752746118c637544f832e513aa28c57918f9513e95b8bb0a89b0894a0f544b8d2a182aa24c52914854026066907e95ff15c42b48afe9b1317748048d88a88f17148e154458d921c62889c07d2225481e11282cb0545118e39586d10baa439c231818505b20c622d4c5a908cd154624185c70e06154439e9206a88704349e2c5f70d021b0c9a545518e561b443779259278a15426fac2251be9452e241914a92eb120c2438974a82f12a42a85061832e479423d9061282d510610f8914a39b1a5c25491cca87f07ac071415582aa056c0e3543d87fa4a7c1e3535ba52a153a88bc047222d3a2e0cb8e8a962b102c9ad4a3994722c52a1dc33706ed50e616392a6a37b17448de54378166105aa1ac0fb028150ce1b4850ca8630fec1e1542f8da2119aa16c1e524e550ae205906da0da226aa13c21d05963bfa9f5c739068d4f9ea0b847aa393174c613482782ea47223f1c8270fc54cc6381873d0bd1209e0cb9331063216fc41353d387f60f023f1c7e327ce4c7c89593d30fc64f9c9f58b6116b24c7c20e8b7b283240529f5d3e70fc64c7c89592c8a7cf509c9fc93eb0fc631d49f389aea8530b1c12353eba7d64fe49eb53eb8fc617249fc87130db231fc62383b127d5509ea1393e3275d509ea1394290fc6503ca15942d175d50aea1487e3281e50aca16c3b10b924e8aa15c2df0b921c4c36c8319030a439c63654298fc61724a07872b1ffe311424193d91886316c9d354278b9a477c44d5059a0b21782a07d40f0ae615ac57f540f988a15b45744e69876239a2895d12b281e2acaa12c1c7039603440495423804e0d1a314c62927c5484e2589212a8430ec48dd541f8bca1a1c17585ab23854f8e9f1856b0ada2bb292cc41d24b1307660e85210a46298a6cccfab1f7a0fa48084c1d983a14b45414c5ba1ea316c11646139df63bdc6cc8d030056184a62ed331032e418424a80a918b941860529060a83b101405b541ba7fa0c5a99bd0430a21453e03c8318a06739ac79d8d331f0243fc76750119f7a3e8c79d8f811ece0b347d54b57827e0c023f1c7e3169310947be8197104f11ec406c3fb22d51f8e1a183c50fc60d142468b57282a2d240c290032812116c9fe8fdb1032209c1d8880ca0070474819809303952d5e3f1834526822d26a0a8b571692102c8018b6316d20ec499b4b4996962a9c5a48b470b8615cc8a7500389364d6c36f8aaf16e215cc45e4b5796a22d3c20f8b5716b2400c89585c320214d6e873848126b54cde24d933708d150662408b6aa82f0fec24a532da65a1b82a0ac48709062d8aa09c3150602176a801cb5716a2439c8018b4ea823170c960540f8ae62d5aa06c319063601ec9fe540b80f201ec18d5409813602940f9925ca80f4ff4a02c0292807064c18c54019626439c58553ff89323e4a9fec2e505ce00a29fdc07900ee072a90fc0e700ea487a340c5c90d014eee0e381cb01a207ca3f1c7e3251b10943b28f7d032e11ec1fd9061092949be2e6926ea29f0ec49d148ad85ca12dc2e047378e6e4a323f1c343068a22b49fc85cd229e15ac2b687e315da120c2f087191ffe4f6457893bb1575453e2e685e10e361c6439186d31ffe1b2437193e30b9a120c2f4849b093a0f8c06581e5229e313c2b9840b15c9453e20f90e71fe2112c858c03b216122b61a28343275e4fec2e4872b1ffe22b462c8c3108164a0c03f914f12fa04740e68c8703ba4e52456c48327464f641d88c63115a4eec5d353fba75e0d142e48c65193a30ec241840b250641a403f81dd03ca073408e8980a41712b42bc920aa7f34fe42b5856d15e94fe658e857318c94f1613493c4a7ef121c8fe930ea7c72c442b98c56a7bf087417553c989164c3a9e3c52125814eee16f85390962176418c85c100f2109c12193b78a26143c9d5c401208541860589060a7471cac36886970dfa478494081850b5a1554134831a8d1f121c6ee466f8cde1a3c19181dd062e0734134807f05494e7608892ec9beb17242fb869720be19c417782a700fe37d29b3c70324d31a341915075890e41d28dcc29905e1402e22486cd0da94006869900b0e3616bc6594e058b5649a23a5c74b21a51fd63fa93cc914f0b7c5e147f58fc21fd45bd87e103723df44dc8b57084a11dc0c285cd0b8638123fac5c90fc206e47be842508ee06149d087f52002229c6508c65143215bc389864b25da040c08488ed1302) (q (ReplayFast.packedGroup 6 0x168428c8fb308ea3e1c08e84411f6611d420b83711f823eb40c290d128d93f068698ddd0e461b8c958849a9f6712348d4849484e30474213843904e202dc0f4948f03053eb64138fc11e7a3eb47d28fb31a6a3c3e27280889c3b493c1568b150f76023494d8347004e0cb4198828b0162105c70e8f0ea6ef434c38c8fff17164f645c452b18b9a177c890840b0ad62f5a868cc110af2303a787c4931e1e3e1e241848717e93c3e2298fed1e363e5c7ed8fd11eae35347f183e909ca09446004f0b88164a0a600c0c521a12c563dd929b096647ac2b0928709b20ebc8fb832f055a493c13c8519287e02bc05983bb07f640ec9bb811b162a51e418a93bb01ee30042f38e719f0e0c8476a4c019cda3cf47c18d3521fe3b4258ac11b028e4a6c58a8c011a7306fc07b817898030f6c0e38f0b2562179c7a08f0f1a7239c47c3825117a30314846435589ca0d5258ac827030a2f448698bd9180a2ff458a8be697a31c6c39086d30d5247845fa8bd117be0e0c600547384ba0944686543fa3ee023403b92ab28de109405b9377032210fca398476a35306440f481c68f771eec8d494198b2a0aca8d4c2c5051616349a847bb8966163426c42018b0215fc439855b04f209d403d944d0966150c14682010a7e136491982af283206ac3dd927f287e0c54a4d824928321eec93f8345292a50fc18a84571b7a3e047d58f3b1f4634cc05f84e1005646a2a4dd01b0742022c7d58327071a3e8aa1fd44b016e018420a943ea8335254a0c54999a6e3e1412b8f3ea897063408b81e90389506629f81ab2896506418a804100c205ac812927f016e06340e2549586820ddaa0cc3790356512c18a8147283205d4a09544b9f760e64a25541986f206ac0a394130732512c0b781cca5ef107c2459070948f120c52342018b0215fc439855b04f209d4a2684b3051a08042c685950b2613641a182af256a09241a1807b0356150c97b9419285601042d994938f82222c2918894a857109c014811b088150667e98fdd064e524a97bc1ab0a8610fc0e681cb28ea073c0d4801701ee02dc0f583150602512ca2c8a3c840316042bf88730ab609e413a944d0966150c146858d09b20abc1248453068e0cb41929233042e414c0d59493292a105c04f80df03520714081820125ee2d645b08b7116965064a1552f7a5ee2fca100c5cd040152560d5949901160c54a4a816b0b662f62a4cc1ab0b9a525c045cdbd1f023eac7d880bf07960f740455497862a08040819495839a072c0f481a8a9273d646eb8f991fa63f7401e806f017e0f9404583cb1fca406c6a7949184ae41fa100c5e104023072a47c315061a04e40bd548d83d2076aa45cd331b8636f2a44c5bf0605521e5e8848b179d5066a0c8b70a90b3e041908ece9a433c9c9658d20a10f00fc30d4f0b9a6a3cf474e8f831e16031496581f9210d520e0c8847aa9032fa42458beaa8db51b4602547f977e2e9c5d8942b173551f607980f50b8151eea3c81c88cdf17343375479814602cc0f95477888205d40e6544b9f5e512c1938fa6a8eb019c0f58068a20b07ac8825459a8b23c9c12d8d20a8e7074c0e3547188a63e8c79d8f811b7a3eac7d8837b04b20f2c530544b9f5e3e9c7c28dbf1f6a0f9405f83cb01170ed4a25808aa8df00d4426546d87722ff2a35c4530b66504e6a787111bad4aee7d38d371f6a36fc1be871090e715dca2684b30aca01f41fe858d09b20cbc115857f0b0609241df8595056e21cc0468029016e0654216847703b2074c95d81c70b82045ca094873a8d61eee43987bb0a4621e2a35c8791bba51a62438860a8cf148c86954658bb61702a31c49508ed51860fe900ea8bf0d647d2545d80860c02a2dc42d08ed2d5e18a8b56a8b309641318d0ca89b09eca2681970635515e08181c4a89b12cca17c27b280315942b083fd25554d0620e88a6a51b424c1d65277844a40023efc0350fbd494e0cb847aa1a30df42f54c5d8ba63242584c31506012bfe1d88c509587176428748a7a85e1caa3f1c5d5161217a2337c5d517750ee62ea848b083e43442f442338fc608cc1dc88a70fc608cc1dc8c8b0fc608cc1dc866f251a325c6508ab38ba21204a26466f8fc608cc1dc8ca10b9a31e4645841b090e19bc16f8c5d2802325a337c7e304662f0c1dcc3b904661f8c33782df26fe15b455f466f877208cc3f1866f251a2acc2b68b05161a452c2e6944c95674dfc1dc466f877208cc3f183d526fe15b457d8b05161a106c2e6914b280110ee2e1935e877308cc3f18aff04661f8c58b8b770b9215b41dc928d1932120c93b8c8c846708cc21d866f05be0b64559857115852ace2e285e50d0e0bac1128ac28cdf10ec2e28b7b0cde2aca830c1dd21a910ee929823305be2b1421d84a90ad217141129106887708cc2df843b20c22dc2702ce050995377e25d8ddea4ef107c38986d92681433e24593a29613433c225468385d606142d8846684671a0c11992770906173458494538b8a19ba584cb09289b107ca0054478ae216b2a00d3a30bc14f762e2944ca7ab10749d1c71b0da64d069a084668aa312a42b48550a70f032c30b52778ad208cc83cc5c525913ab60c291bc8d0708cc2e6868307aa3ab4588856927113ab62b894469beb49dc38c4683846617141ea8aaf0cdf15c496445ad8b8a0894267c5f708c7) (ReplayFast.packedGroup 6 0x434c52f82cb17b233645a042a58e361acc1528d1194a60b362b983d6854b1c6c33682cb059a0a942b98b3284cb135c0aa828d253609941868093014209341388a3c8f7715cc785427184e2340c9658eec84cb09940aa828d0126027c0518343092a474c050851900fe34443dd916d051a024c95680a306e243b47c38e1c8f770a34134828723d615dc7c387bb0e7e1a9c77e8a9114fa29bc1c18aa09dfb1cf433682cd168134461328155051a024c04f80a3092a474c05084d71a224034124802303520a34a129003087e0c5477e4d1180ee0d0c0aa828d0126027421484d30a32027c05184950142135c03f8d1122da085421384750b860a347e08487090631249f18f0b184534461468cc7050d0b3610e82cb054109960aa828d059a344403b8045085240348b6823709ae134c2298efd05f2170420c8265135e2fca132c51921a61c6c39086c10cbe10cc59a8a55043a0b2c13249af935e3cae2b68c109a23009c68882489dff0c1c680c0fb0b81336610e8d00859b055422984d7051a024c1a380a1004e0a0c8b6828d01264ab41a3802701420a0c19680a3013e43b494d8efd092a33641664efd9f023c241478f669a972d0410e8a5e9a033bfc77e837d1a0105560aa92051a953c7e78f852d1e553c3e7ea92f51fd134be1bd83811a5d3a2622981829a9705548768d4b0b4215dc74483af23ee0ff42ac92ab09b2109411690310b963c3a795c521144d3c3e56b807f0bc21c6c3598f0f0c453c7e58d852514553a762b2858305053a260aa8d4b21da16846ab8d99a55a024a6abc4b30aca43d426c4d51890e188a6a5c1550a322b5c6a2d0d30e421aa469ccac715a62b341c18ac89a57348431142cd9fda3f8c1f182cc88530b842144d25808a5172690cad30af22b5268dc1a920060c54a424d19826e05ea688c0a10125336618a81470bce3c7c7cd8d511eb63f9c0669302998f16348f54271a8e634820aac271055e135c15884d502aa21cc81c916a90e721cc2b04a95891a109458a49758ad64f5a214c2e300510ee61fa841682ab09c4157916d0562135c115808d00ee05541a183b90852109c81d80ad264a186e2c585a0877301dc1b983b9062a116ca158045015a02bc2c58d9887732c541b9929b00ee06ac0a3811d0882186c992841707ee00a405a8249077234e40e3815d1a2225d4a2c8cd8877311d40b1882702ea06141dc8a9519b2179c6634cd9890e3362663ccc71a36098c7994cc784b2331a54ac5e71ebe3e7c6ab8eeb21fe3a221dccf75077234ac66c8a9509ba3f5c7a44a95954246f454a461b828e2c5423a929b00ee06ac2d08bd10c36335ca2c8e85005234e40e3815d0602291c688cf691e7a39b487e8e9c99af25d47df461b97a215dc0a3847506e64a6c0b1882702ea06141dc861b090e335c66cca9114ca14845464cd799b2098c12c8d131a22335c66283e1019a01d407390c499b3331c79584991d61331e12d8d251a46336466384e101ce469230dcbd106e64a6c30d848714ad186e243861b1ea63d2c68c83e1018e0df4843461b807a186c12b8d1f1a8a33946a5807307ce0334855461b807a3e447638d2d1f1e3e541f380cb06fa186a797cce5088a35021dccf751a56188c54b83b9152134ae6958f2f04c6345a695c25904b634aa7bacd531d0e3ba47ce90ff1eb93a1601a87c097a30b1c12449759a6e3ebc7c28f3f0072031403a83e72921055613884d705620abc8b6822b011a47bc829815502460c5422e8b151c4e3ee423a86a598ce5054086897482ab0d1c1969053253601fc0a38453162a11d4352841707ee02d405983db049206a4808815520662f442f382cd9f2e3dd47ed8fd1059a3d5a5e8cf9b1aa23d6c742826317a140ce7cc8fef1eee3f747e982cd1eb11a9622985a10b6615dca4386a4962b123423d8191092a100c1fa85a08d4b188c35287bb8bd2174c60746a58e7a1d0435986e317ce1a9424d83d7081615ac61d46238b9a188a352c7410dc63ffc24d840b079230842e3872a84e301dc03f87bb162a09c41d791fb23ee0cbc8b583c5015e0fec1f8842508ee065401484b709b2146470e90330d4a1c6c8698bfd181e2f641c18be6a0671acc787c487179e47d45ee4271a352167c8d482d320660d0c13887bb25360dcc22d83150b36136425b82491e1d523e212847b038223b28d4cb150f760234159948f26a246a42d0548fa0660d0c13887bb0b320acc927837308b6524c0e0843d08f6523aa49c45b06e6493c476948f862a0d562468f811f623eac79d8f091f463ef47dc83e1019a01d41aa546d8816128a819c271162a0d1c25a84d90b360d1c01382b3249e0a2c058808d03e61174829929b027e0c5481952b1890e321a787cfb11f563cec7d18d331e1e3ef28d4d17d051509c658a87bb011a01dc13882b305a646a41a1811d0b3e166c26c85bb096e11041b992b1262200d4a49543f8a46222a988c029266a4c4420252b186e64ac423f840508ea4cd401a848311094cd601480b703d206340e352b186e64ac47e09364a56300a49589311891a065423d52b1880a3efc05b818d104d46a613882b31f5b0d1c25a931084e32c543dd8271016a0a2c01393510a3216641b9840508fe38767e08bfd17b2303c5f390d106b2102c7e742719c3a047403b929b011a2c5499a834304e2493c15687bb082e))))) (q (q (q (ReplayFast.packedGroup 6 0x26be1a1835500fa26bc9fe8e4f032e0c723efca6323b21c8435484b30fbe136487a8fd70ac215dc311847f211634e23efd1d909ae0d0c3ef84b306aa16342cd91fb0ac2493c4d78ac7087e047418a80691f7a3e8c79d827125952b1e39186e3039a0774564946d158d26be03e828127fa4b32332c47f23cd0a26144866504662b5c6a58f8317e626bc2d88daf05d62d026d7c6871e561792695cf611b5e3bda690cf671f020a446de4cb98ae6102c65c4b8b8fbe438c7424975a3620c62144c9750cca0a245318c1d046647d2144c66504664054690815505121994695428988a63e646eb829905223c741448f7695c702c405990330c35298e78f8a6315c50a4e5c58f631b720a4c7804d9d97de15e45f84b8b97160a3c14c8db2971736741488ef88a9f434c38d86ff26ee179c5c5854f171134ae1198f691a554c7e6958483159d40568fb86650466405428c85391f8211fc23a842b068d43be0e490ef03954b2e2728a269e931c943498f49156d47d68ec87230b9a170c8e1856d16462fea8ebc4531f7534867cf91f50cb20b240aa897522d647bc69081dd21e743cc8ec4d21846607240e680f1020606a423a847f1f82188c60e91211a4215cc8eb52b1832a516a7cfc0b51f3d47d6259859b0b2a136487a8560a3530af41608560a1fb12cc9d3857f2466158280ac5190a72405281cc1e51dc940ce04f9436a02b3e0c80a8ce11f8140569fc8bf327ae3012808cdbd05323e027f6c1d5027d3fa69ff8ec49fcf00d441a4659816219627ebd0f51c9d3e7e05182d6851308141444de1804608b257fcc8715fe324a670c48327c64b025bac02716e9333e6708dff199e05346f04e4f8966500267dc5812555338667d8ce1029e393a67dc149029633ea7cec4b310e53e6e1658a969f2b2efc241947e9f0f34cc7c082571e753e0e2e4931e98bb175462e4f758606058c1854f69890e2b327afcee71a9e3e6474190ff1eb13d6e24192b09e93438c51e46718dae19c41504f33896647ac2b282051d39153e256856d0a9d3c2e77283211f2d20269b18809006a4d949cc887e99af40ec0148417015a186a442c30d02fd209e21681950d6e20369e9847a8d6f11d423b83c1032a40ea132c19108ed06fe2438bdc82ab01dc0aa81bf0686099429c82ad101a08cc87680930afe1ada406d3a7055e0c5a156c5b9258a4ff2132c1bf0686055413282330126027c05182ad077e0d52156c197084a518a132c155289a099440687f484cb0554a26808d037e0d0c03b8827055a08ac15782b104ca1684992841727fa2212132c31705ce09949fe42ad904e0554a26808d037e0d0c26c85bd096e221420b8317055a09cc30d4885a80640ea413c155289a02340df834309ae16342cc859b0566493c13b8273104e3c2c94d80772806335c014482780ee0c5408e8373104e1104a15948f08324d849b18035110221fc44284872029209e08e8827087206140cb9311112b00d444a8881237a2212785d29b00ee0b7c9fe830d19af00d413887c0837f05548fb81bf274e335c15782331ce315fc8f54cd7896214e49d391f722da08cc046822b05620d1c8f787bb065a48542c38317048e4fba571cf1f143d298e2918ae2837f05540df82330ccb47dc1aad1eb0b1a355a0dfc155068e02341aa84b509b20ac41578efd0cca164c1dc831b037e39c42f38f8306423b42332c155068e0d5425a84d905620abc77e8027289a0a342d08bd1062e0d1c19891f724a60cb494d82df08a616cc332945914c6299c5378a6d28422982332cd371f6a3cfc7d38f8519ae095c1be847f0cca29ba77ed20306190d560aa944d09ae16641aa4d1b89ca2a820f4c18f03d204e40ed43558b1a166c1a38331065a006c013808d23ee01dc1598273249e494c2298355061a4ae4246818f283919966ee8a4b0af22932269ca6f081629f20aac1550a7201dc33284d321da3bf41a18093013a027c05180d101a650ac2d080230afe45aca478d1a9dfb1994269815512eb4fac9d344d382aa14e49d3929b00ee023411582b10f76161420b84d3068650ac02392c50b66176441a44d382aa14e49d382b1011a08ac3dd8585082e15dc15784b110e64a6c8fb834723de0cb42d98b1508ea134c6108c3b183625d4618466582aa14e49d38453087e19948768093013e028c06985a10afe45aca12822d004606a454a91d28ccb114c21f834302aa12c49d3808d04560abc15888730f7616148b586649c43176470ec4290b811eee29c85a1082e02d41f985111cea091a332d3a70456023403b85870b0a19949b2933508b5199629c93a7056202342c285870aee08ac03b8a9508b6474c99a803509a7521c3114265a07602b42c5415584ca055414690ed09a60d0c049809f0146034c2d092ad0a8612cc6ab84d9255608b421281f72062199447681c128c519961d7807f0cca2f645a087bb17cd34462438bfc8ccb172c03f85e10e361acc3328d111b3314b45eac52317a9199621f828d0126028c1b880d3017243b494d807f0e4a1a4c38d86b3054a344413782cb21c619946968f951f1e38840a7860306fa00b402c4cd98ae60aa2269c155051a48141328155051a43b42d091f71aae0a346cc42658b36135c2698155051a09941d791fb0126028c8b5828d0a3243b42c6856104d233623ddc5c90f75336694d807f054a) (ReplayFast.packedGroup 6 0x17642138e1c83d73f9c00d8155023a073430d81a903d616142c3910483d7006c0d4827d02aa04740e693a704560a940f587bb059207748798b8c86ab0c54186811d0bb21cdc3af42a584fa06a49d3822b00360d0c29c944d0c360ab44049404840315ac21d41a9854a006c0aa820106aa005c0558d25062a43bc08e81a9084a1d7a1aac27d0036186c0aa834306aa22b421380290236072c0e6819501ee1d7c43980b505a61cec1df82b70b4226bc30e487384920c023afd4770629080600d861b054a20c4100461ba7f60474a04420184fa05541a18355115a00a408d81cb032a186c15b82bb162a26bc10090170b41186e13e834302aa0d5445680290236072c07e8195039a073c21382d505a6167c2ca8d9b0bb60dcc98885c109660f12152c27d054a22b430d82df229e513400d83430ebe501400b809d19ad1d7e00d834304fa0a94456861b05be453ca26815505aa0b4c2cf8595112a21cc05580af006a1d7c18a81f322d621fc7658d8b07963b32456c4b70456136244ac2df229e501a439c11d039607341b98185032e0f142468405112a441230dc27d1fce0c34152801b02aa0d0c30d940910e60ae4115940690e709dca03461b868609f4a26828d02aa06ac0a3811d27f6072c0e685db06e6064c906947503d605fc21c88ad19ae00a42cf9365006a3a14a1f92ba854b09f40aa835483734bac032850e81174d4414540658afe161c145401b80ca14e48fb8e7104fa4e9c1a3832d0456055400d8b1503720ada00dd3a7068e0cb400d80210a7212c48fb91ef20a608ac90a808b03720adc13982470a22164c22994711f7506e62cf85952685022e18685d91bf60bcc289406580ca0c5413e8155054a339c1158b8b03720adc045828b01424cca045c27d02aa019418a82a519ce2e2ca3c81b90e76117414681ab0a8647dc1a38325011506e613e8069051a05540d581b8854b019418a827d02aa06aca2682a510e60adc1398b8b09ae186a5c5c1cd039203c4091461ba8f21cec30d487380d20a340dcc2ab249616548fb845d03710a9615d859b20a6136409185bd063207340c78d9a83733d9c7d58f3b1b7a34cc7de81fd0a96431a032c27d02aa0a9415b82bb040a01940dc84d7162906e613e84d710e5019613e8155054a0adc92781b9028e0a340d5845300ca065c2468f5b1f2e3d5c6ea8f0b199251d46a642a583724d940a3827d051a05540d59053171608ac155902109ae0d1c9b991ef065a167c5ea82a528d52f5692992031f292e2e13e8155171501960d581cb039243bc0328f8729150d562cd93588373051c13e828d02aa06ac0dc8ce70456114c69c8873162a0adc810859f183a47bc22981ab20a60d1c8fb832d28d616cc2e691d90e323ffca4b847508fe17a45ea8354962b48cc14580a1016a0b146954873a3de12cc43991f7246626bc58a84749a73055413e81b909ae339a695c4170b41339e15c936d09b24d442598a628373051c13e828d02aa06aca268453171606e460e82b71f02493c79d84d71f760964a458067255a036c2d04c1d8b3640849258fbb1a66522c12d8f3a837309f40aa8453171651340a390ef032e06e42468c1c9993095c6e14c1d861a0b7c26b8347231e3bf419685cb05f60be415585e10e361b046648c1d0866226c20d8c830a42308a664cfdd1bae3d647cc8fd31fd63a0c03a83e7017e466c2228ce697173eb415d4b75896e2dd20dcd43103712a9608b9138952b3c746a782531eb1298e15c82bb05a60a2a4d7c20123d51f7e24390a48e6f4b142134613a5c633cc9738cc886ab425c52e42a5981e2f64144c52514bd09f6144827d274e14e425890f50526184c152842523a611ec0eb8a951f3e1252152c23306aa301415293f9156a2b9c58e8af523f2102c1d8917286ab08cc2e683550b86470c332c5730ada2f921aacad515924e6455242938afe158213ec27d04660a241498ad727f20d541524613a2d60ff4777454f9f3e16821aacbd916822f9c20583550b920ebc381866523a50a966088be7180a0ec41aa4293851209f411985c305260a948e9847f0c463f0453191210ae64b22152c233263e0a946cc85c314ba296c528856d278d0a967e08ac709062f7a149c27d04664764392869328de0a241a1815503560ebc03e916b078a4f4c05a80a307fa0fc47cf84250d6e0a1c03385a103ee12dc28c84d71a8a153c1498429087e08542e081cd05f207746958323051e184a13ec27d26ca0a244d787371aae47ac79985910b1e0a9456b4737a6ca26bc1d78ad706ab2f645a08be7081617242b98736854b2f6452f8b4117ce102ca13427d82aa0a243ef91d90e4a1a4c1aa827d1aae14645c582a49a43295c2968bce97172b1c599821d14a52b1e2e18ac6854b476438c86c90b860a94563c57325810a965998be317962f749a4848706b24c5213ec07d23b21c94349815505120d54a3787df09662b1c1dd827d09b243d42b085830b2a0a944768d21023a0c52152c43f039a441422d427d958e0ebc8ec84b309ae16342cd856104d2493c13e82a5087e047418a9010854b1c9434981cd03ba0a9414c832284fb09f421f811d062a3c2213ec3bb00fa47640e581cd032206540ee93731e9209f48828b56958f2b1c7274355935e0d540578b8b255607740cb81c8958f4aac05a80b30506008c0d4900328f5)) (q (ReplayFast.packedGroup 6 0x22cc0fa8767199e04340f68435035606f20fac8ed116600d444091d90e361b049a68f1d086606f620c875a825f00d40238045008601047e88f571d02353471e86231df20fb41b280e702961a7c81f812e82cf03b405780ab092a235402380450086010401b84870baa4ba47e88f571d0238f4656874f005a110c0a580e70eee05ec0ee8167118a23b4474849d0dbe1b7436981ff1fea439c19385f321d1059e243849d27361b7a083c197265103b605780ab092a01140218017003203b409281230356051c083848725d23d5c7408fb902ce00d477280c321fe4c0c7cb8f1b045a0a3415887111ba9041e0768103102a22cc9a688d481db02b4076883f008a010c18582df10c103b60768e85015e02ac24a8107015e02ac24a92e9013a010c0fa87771d0205340de41f5815e02ac24a8fb9023a02bc055849502ce138a083c10725d2175408180ab008a010c00b8f571d0207d40d5811f0346051c75091530c6a42149bc82531c4907d60218e810156005c0fa811f0346051c75080eb22a618bc31d818683eb010c74092e9023a07d40a680c30ed20d762ea881883eb02ac04e81bd83e63b92083d2e90baa010c4158e81020e1e0c08e8757029a46da083c1ab03e903b605780ab092a041c0de80ec83eb07d49b841bda5d2109423b80ad00860d7422a87ad23a206f47408777029a3b9222ac1ab1f721154271c5151dc90d7697485d5084a11dc0c28103268e011421284770156010c00b835d23a20684968878886bb010c7408017023e47940de8ee5029a1d72076c0ad084a205423b81850206011402180ed022720fc16c830a820f109405780ab092a11dc0c28103090e041c46a85cd268d041e21284870eb503b6176875b0d0a192c97640ad8ede02b43a885cb01da1dec462841b08924e6c36540ed815a1d443b78773015e02ac24a809d008a4d94076810708a21ddc0f981e51d75041e3b78751015a02bc055849501da211c2ec88fb06ba01140218e5b0ee620ac3a788c51dde051c18092f302de3aec70881e7020e3172076c76f0ea202b441593610ef62314423841b0e9e172c01b85d911f60d6c27284e30bd21f8c39e87410d821c5437191ff01da0b6c24e811324e11dee05687510ede4d943b98451015a1d4405780ab092a02743bb81f303ca0c547684773815e02ac24a85b7013a011c0228ef71fa23d5c4628ecb0e821b8c43987ad23a21ddc0f990388edf02b446a4751815a39c23a1cfbb1f46138479d40ad815a3a14056874303c611fc243876e8e8702b43a187508edf16dc3adc79923ca21823a1c5cb0bc21c9434983230e461b8c25180cd006e0f842db847f0e3619143a18477030a00d430b876f0eb646fc1e793888edf16dc23f91e528d11d6e24387988e8747043a14751815a121c40a40ad8ea202bc055875b0ede12542e585e10ee6128439186e310e6176438c8fff0e361b0401a81470b6a02b404e80190c4615dc40c87c90fd61e8c3c6877b27b21e9c8e588310efd1fae2db91e5109a21549d7856f20aa21b41a2885a8f9302b404e801911ba1f2443293d911c21fac8e588318596087416b822d1e0520662f087230dc61c64364871b0da6107c8de8ff50936112c03883dd21611dce2e585e10e461b8c43985b90b6e1e0c40191e506323ab440c476f815e1d6c05584950b96178439186e310e600d43a885b90b6e20d43c4876f107620c420d91e52746210a250c7250d261c8c37181e709420334191442381ce108c225476f88a247443c4475b907e172c2f087230dc600d43a885b50b6e02bc05585d9119a125444086230af221cc7a4857711a221843cc845123ca22cc2af93e111911d463a8809d015607cc0578043008212543ad830f1cda4b7469a475b8156011400b8b568ea3172c2db80af0156178439186e30eb61d7443985d90ea21dbc3b384950ee647943b447738b9616d42f086230e3615dc2bc86d30ee63fd47acc3af0abd3d2602380451eae3f4477c88cd0bb220fa795c55b0781355602380411a7e13946aa4749823a419a3a1c74323ca1d22076c0ed01ce10d278ec10302223c744594f1f8ade10ea78ec45111d93bf62bb86229df3139498c4ef78836011c0228f571fa23b2c6a3873c9ddf39c405780ab092a231400b87770246115c0868e3c9d97172c2f484e5108e176447d4e85890e120c4644e71890e235270ec487107d1fae470886523961faa6e1cf351b73111479e41498296052467f4db3888a2f526d7c2df238d366602380450086353e2ec81550b7a0c2a6a5d1cb04f649426a1c50917a134e60188d429a5715a4a0b4033817e00ca673c0bd2341335e2e4936882a303bc0a84cc9807a42aa62ec03b2151307601d92be97ab053491e837d207e443c008800323392e2e5c5829d853a491c9344b8b8e0617dc346905f23720c8a4d7c5c527d1225625d904290ff0b0491b487383c61272404ce271a66052c73547bb8ac2403428b46299fd63f441bf8d4c8c2316dc2dc810086ab033c04942a5817e184213ec5bd0b6a0c120f5c5cd18b9073628385c083531c6c314940e82ab1764289401b854a09f40d493a70456006c1a1853902aa186c1aa81eb039a10fca1580351a4a20d20e6c1cb039a51e40e781f30e760b542d0875f80ca0ada0f5c15504fa006c0d48539274e08ac30d8355068612c40f58d250e6f) (q (ReplayFast.packedGroup 6 0x131c4254553a816201a1e6c84b079a131e2638820879b0f343cb8d7d0eca212c2a385530aeb22e429487c48aa7170c9e243cd909601ec3e8829311e214a43e9430f9e3a497478e83cd0aa61d943c387531e861d640ef8df7061e3bbc40345538aea0f3478e884b003a01ec08f88210aa6146c14988248aeb0f3478e801d1d2e047c2a9c81d0f0e204441483b10f2d131e29487b6888f111c45943cd9e3a00743b887650aa606ac08f87970ed6154c084884b003a06ac08f8f1d0f2e35f404d80770eda07844058d5d052e0f3426385750c2a1c148498cc2898f007c26184c7046237ca3b6c1091e9e212a3b5c84b00f61dac3b083b10eea3a5c3b6479780fa01dc03c8d8f1bd63a440d98d828aa73c74425807700f21e5c74b87a1038a1eac3ca856b0b86507c2a98217274e1e923d0cf1d003a497408f47979e3a4974425877d8f4214a43be47719e3a212c03b801d00f2048c0e287531eae4d343cb476d8eda0a4c28d87709eaf01e478e8077003a048c0e2875308ae22ca6f8cdeb1afa3a5c05480a700ee01e42a585471be217dc82f82f1042e4e9c2c54f4f9bd635f42a3880a9bd701f403b80791b1e37aa434c86910b20ec443b4f4d8b864d9a3e8c7d110953d2618a83049e871d9400e81229e3b029404d81f29e370ec42b5935b08c93c46010801d085d3c0e03b807b0571382612d82631c113bee2dc85bd0a193be610b82b487b3020c1ec4ef7883e119a6c0c1e326cd22466c088909db316e476c4eef80f601e48bc4edb80fa01ec2b24ed180fa01e443e84789d9700fc06090ba90fb02a40528494909701ec03c884b22f221f275dc56b0e051ffe23d87ff08e937e62948df89d5b3a8413b941a9d4300a40cf940c9d3712cc012827b05ce472c8b6831d07fa067c1df4e9780f601f48b642ed84f6361c069c2b901a60242082c2dd020a0bb26bcd24f1af21582746c6e9196732cc2d784cc9d0b11c4814475d8ade1d7273bc223132539c62668e6d8b5e0baa72dc20526e539462b490349c4727fc08689ba9c3b17641854e0589721582700c27b050208ba19dc33b08da0f1a6ffc47b1c4611d26fcc2230eb921fe201887e9bdf100c1fd919e9bd3075c18c4d7f885237ea66ec039007600fc66e4d558032506a692c42505be067c9ba4cfd8b9a15c493b48fb89064c3a445c41f24cd0a4e25c8292911323ec444888a995b03c407a8476994315fc8cf48fb8366222a474c5b72911238603980711d3523761f6911891ab02ec02d48d181961882466c8c91e1a3e141288f3e9193232412f82551e4d232677d82591dd916a62418fff0da216a42f448c5918a3d347e284e51fc123164628f4309ba3d3a462c4e109be3f1a448c8911ad122ee92a885e916735bc6f781af1bfd22466fc81af1bd1222e6c581ad1afd22260d88e8c910306cc0d88e9690f32a7451d8225145521b610e821f16ed219612b8daa906300bc418486184c6017a42dcd33029a39aa42ac24d04920be4107484d80560212423c3fb2555210e72084451c6920fe22f81a290770ccc1a4483589e21702418c25d00ad20ae1c3836e90330c9c1f28360902b00ac02c480387e245aa3ffc1d703411fae0ec81428fc700941a447c987c60a6480447c181b6465a3d6c1e5121d1e9e0e881f28f47082c16182468f333db405090928f1b4eec0e881c68f1303dc7f6478387f20cd41bb477fa3660d843bdc00d00261cba3bbc56d0af91dce9f2857c8edf0fbc1f1849a8ed3146c2754767858e09323aed0010b4e38123adc0c52202016a3abc48109391d465758af5144214a42968aef15b20d142718ae88e9f090c116474d8b9e15e42f447478b7611dc23d833d27a51b7625c850e8d730ef423a45f3823a3eca28ac5c52399138e2fd91d8894b010ca0680f70051115627284df1f4d110e65084358ade3192143c1cf0341084e01c911083ff083c12541f589fa46120f6cf1106ee50ec01382f90495059e03d82c3016d04be1f2832706bd044e1c3916881db0a1c14182130abd02be1d380db077102b62598560806f031402d4035815a011402180350ffe0c2c16f8802806b02b4076812f022602bc01b8ffd006a121c311857702cd00de0978113062a00da057c0ed025e044c01b8315006e02bc0558495028e05bc0ba84871dfa00d402280430082121c31181f51cb63aec68b81ed1c2107d6023804309ca355476d8e771c6607b60619145005a1ae20b3c5d1008e01142fd81670f82222c28b84b90962129444888890ad244f20b3c047008a11449da88ba806f3ff438c85d10b8602bc0558495008e011402180371a4a38743a386231cda3e9479e84a107da110c77c81ff2291044e09780ad102a059c0818112837b12e48e54113808a010c089926e82cf02b4076812f102a02bc0558495037a07d40b341bd806a220405780ab092a114445993ad03da06f20fac045008620fc968946883db0114021883f061616fc3ad41bda75e476439186e30e9a00dc74288c90c46128424d91bb07c60f2430b41678ece059c83091d882cf010c67e81e51c02052c728412f815a211c43c804500864b42076c0ed015e02ac24a8047008a010c0b385c30b9a476438c812f090e4ba47e88f571d0238f42218ef901ce052c09581ff22c504be0b391d90e361b0407680af0156125404e8043008220540978e8511da) (ReplayFast.packedGroup 6 0xd8e6b980b1048e04e46ac8363088a35c40e98d5d10be0cd21b1c0b1048e04e46ac8d730492136c0988637207e1a8c302885f195e0dfc02e800706c53e566af826104ba360a1b7cd6f028e0dbc6b98f61873e116a3e6c7cd1ac90dbe6b38d6f0f7e051c058836f1ac23d846ac814185ee05023dfc3ed07c60fa46b48d6d1ad60e3c817436f84b63d846ac81d11aba030c3df837906fe0e046b4836f1ad93d860a68d5d03a63da27abc44506c91f362ce8d6c83db0cd46b98caf018602cc3e68d5f04ba35946b385911aea3d5c6b484fd03d93d5e1f68f57088a35c40eb8d5b243601c462e4f57983a4c74039800d1ac60d9c26d924e8f9b0cd46b987338406485a19accaf018602c405580a5066a35d47c387cd04c2357c6b382031eda492c7b082f905e6136c2808d690b820dfc7ab8d7103ae356c3998637207e1a8c3028cb700b210b4003870706c235b41f2921c8f9b32bc06180b31f2a357c01790b700ae356c2ff81d70c5a35c43e684451bce35a27cac3351aea32bc0618f611ad20dfc7ab805f1ae217fc0eb862d0e66356a7c3c3211ac90cd665780c3066a356c0eb8f698bce35c27b1d09d0f4601cc6b14f618162142491f4f5781860dfc22283eb210d0cd665783351ad20fb47ab4335995e3d5c1f183e91ada35ac19a80b3070e410a7abc0eb00e2428a7a7c25b07e60fe46b68d6b0702031c4124f4391820364849806725f6036478ed09302ee35ba3b5c76b1add0506123802302813a4646e82611abe359c17b907a9c33011417e85c1218603ec213842e9c270c9c1b04d839b063592704c03b1be642f48628657001e09026f9c00900164b826f8c2410c664a8a6f5c28f05a1340607c8d009bcf46ac6b74dd187ba0f7c6e3cd6b0f0635a209ec147029a04f46ac4dbb888a237a6d0cd6d1b1f0e3c6b74d838b2235ca6bec04101b202da681c0732179204e91583df07c235a44098d7087270cd41c94cc384a6359c17b8d60996f430c0144cb59ace27ee17b8d58921f12646b849059ade217c8b348f19ade0de442f806891df12646ae48e581ae48ac65788db04ba00bc46e48df828a356246ec0c700b5236e1be88cb995e23060b98d6e91730b141fe855b0b1513ce2798d61019a1c2485c86db07da00fc30b84db249e49046b148b585ee359a30bc37d0c2e1c1a459c54b00e6198c908489f82c2406219dc3fb06751cbe01e86210e5e1ac400983b6911301cc98448878a0a35c2438c8031ad50ea612c82571ae632bc27983a91ad913ce33a8d7310a232bc6b384f31add219627283ed2172195c1b080130611217e0bb8d6690a3033412b837d11b9212e0e98d709053163c6b947bf89be1efc000800b2111209603a83dd214d208607d8e209027074c1ff84948c2f0c9c6b5800d064a19d46b980cd07be00fc310861f0c2e1c3433488130afa136c2728d610bce35c4423846d2332357c908881da49e358a409c327194a15ac9c246758cea098c3bbccaf0df3359c81286ef8642357233ac67509ba0dec06683df007e3294168881306c21a8485c86f90db614c439487770e561bbc45290bc9027003406683df007e42f4009800d019a19d4168828d09ba0dec1ef803f0cae1bdc11e85311ac2130c89b8d5f051e358c6e8854311de1ca233ac4dd06f60f7c33c867521721aac90783650e520c9419384870a8635ac9e98d709023359c405c1631add201e8c08d6689eb057c6b344f382ee4132276c4f309d90e2e1c584f48fef24ac3f9c57312d11da62b789288d134a3c34487688fa322246f34769894e1da23e6c14d02611f2e06083cb07ba1af404247c58802350c284802706ed1f060738c5c8d7701cc62e44118176495a1dac4110d761ab41da47bf84b6429a3dbc40106ed1ece648852915191af635e84108dbb15fc36e47ab825a30743d2c01106bd1e863d08f0d1e7e094c69b47a18f42096c12a8d028f433bb41308d0c8f3b3c543d182928f37243c4fd810d136d1e5e3cb879b196e096465a479b84b6098c6d047979b76219465e4795a8b252623c3d22d25b233fa3b6c1e50ed91df6752825b19d91dd6130825519dd1dc610b8d868edb078c482476b82ee1f023acd2d30eb2334c12b8e128eb3382412c8cc48ea7036c03542a78ae60a9a340c5c9250918562ea91c88aeb15bc56c455383ca371c24e454782ee01aa263cd4906fe3f2a1e6c11126961a02187c30f28161efa187c84b079a3a5c187852d098e502c43b44c7a816214442c83450ad64f5c9d78812879b212c1e685290f6e212c1e6852924da1ecc28d93dd00f615a42b887f705261fca1e6c3cd1dde21c21e6c7cd003e08c4053809b00ee01ec28c8247061a233415c82d6861f0f3418784c700f2007409280770391131e42587650aa61d941e68103103a227c42585c31d2e23942b584c7042e3862263c76510964e9c46f8345098d0c3e1e6830f0206212c2a3811d1da220749a688b4879b0f34052809b27f607c22a3c0a5013607c21e6c3cd1096151c2a9c8db0a521f2a2a3c3cd1d2e2394425807700f207143ce87971afa151c21d88ca898f148444343cd879a154c4258e9700ee01e40e287650b8615d430a87950ad6131a30ac07700f237c40888889061a3bbc42f457590961d943d593ad1181131e9af879a879b01dc03c81c510961df43b2884b079a131c0888574898f)))) (q (q (ReplayFast.packedGroup 6 0x3ec07c8099121e0f7c1ee8d691ad60ce43c1490f804a03e407d866701ee356c038885f1ac200f43f58099003a005c04b83db016e243c6b88d6d245644c460ecf871ab9243e1f083eb1ad20ce46d092b48fd7005c00e8097017202ac05b83f71ad9199e00b801d012e35d433380b9015602dc6b683f51ed1199e6ba86671ed223c401291711ad2359c487880b0fd5243e42f8d6109ca00f407b8d5b00e2187c84280fb01f2008c17d8e8f04821cb42e08d6303f20ea495c8d5f1aca12cc700923291e30fb41f48dc68ccf35d404b84db11e217640a186671aea179c6b88def11df025c24a466781ee356c42f8d61007a03e401188b51ac607f4333826b04de359c146854b02be35ac65788ef1112094c6f08d5e91e335d407b8d5b10be358401e807101f603e407280250046170425c88b51ac607f4333826f0a9635ac47780992132062c22f902d1ed123be01283db0781199e03880e50cce42d484c861903160fb41f4845f1ad2412c6b548b586320a2a42fc8b510bd142e281850b0b81237e04b81470285232e011824890bf008c123484b82664104097481d86fa23c4657476b85c603dc18c46efa34a3562317c249039b14040e64395892e35c21b1c02706ee1e0c3db837307fe35ac6ba80750dde35841ca82031abe35c40558d730c5e32bc130802f06c518be3178d708ddf0ffc6b883951ae6151c657862f918223ba2a3c4df1e9d0e561ca8d6e8757152c6b140198046025c46f83e30156136c013803b003235841058d6300e6187c36d857d0a86152c9c68d6a803302ac0fb801f0032025c1d5807300ea358c6b582bd040a0fe46af8d7d016e32bc06e82531aba08f40a690950bfe440a1d5c03b07c602ac0fb9148802311142728df0801300ec055814d0a8e18142ff86030d3218b4095800900220eac6ba87c51ad20f7c3838d0309b62072302c0ab218601641bc837d070235a46b984fd06e5151e01d80ab0002001c001802f0256357c31b863124961a8c26d87071ad214246ba83ab87c642f201bc257006d0dbe0a381f2851f0b04866424d86a215dc2ce851083db01cc147907e828330741af4131a10a3a3a04bc0970c5e35a2055c0c7019607b204bc0971ada02ac6ac81d11aba076448740ab812e35b41ef8d6f0262357406580ab088a35c40eb8d5b243601c462e8147029a32bc1d0809f00d502ae04b8d6d026235741ef80cb17aa32bc6b780ab1ac2027c70484e11ae60eac2a38d668263025c6b683df1182073c0e98caf1ab635c406384452239025e04b8caf0ed6359a04bc0971ae609340988d5903a21bba098c0971ae604c41b7858f1ae904c60558d61012e35cc0988257049904c60558d61012e35cc84680c50499025e0558d6104b6025c0618d5d03a2073c6ac8d5b109604c48c88635207e001484286050282136c11f484b812e03146b2836f0b2e35d204bc0970156358412d862f1ad213843bfc37f0efd18be0598de6812f02ac6b0825b012e18bc37ccd7107d61be46b4462f815635840ec81d30c5e356237cc3e71ad6363c817462f9d5235721b1c3811b050cd606480c503db232c6ae414180ae0174063837f1ada12446b4413183a2073c6ac91531ab502ae055885f195d02ae0f680b10156051c0a08d66815702ac0f681d11aba030c01c81d91ae204c402b8603066a1e8c6b183211a0635941f783e11aea165c6b64335916a07b2055c1ed016202ac052802f1abe080c12482470bb20bf409d8cb683db07b47a186f91ac90a5627e824883db07b46ba8d59195e0dbc19a829483db3564098809f016207b41b18d431ad2427c657814d1aba073c0e9921b1ae218bc8ab41ed813e07b46578dd11aba330c4254dd19ab20cd619a8d6e9987080c6af802f0416358c039820d026235740e7831f198616442cb8d731ada0e040638d8387c2084a661cd631abe359415a828f143918be3178637216a1a8c66181f70406082c6af8d6304d60a3414790631ac9330e1248d4309b613dc6b48d7307d60dfc7ab42959aba074c6b88131052a0d8c652c5e71ae90a566ae81cf026202cc05880ab014a329410682030416357c6b1831f123244144c281bb0c9a192c2f28691052a28749ab82b4866b32bc0a68cc31aea0cd41908d82998732bc0a680c30f7e330c000800318b9330e0a681310186330c02b80092499330e1b780390262030c84d4131813e330c6ac8dd1026213d627a90929ba3027c0a38dd11e3b424c6574dd199863564058836f1aea359c7ca82f71ed9330e058885f195e04c41b7814d00aa35d46ae8f95039e074c101923f243635c46a184db1ad2455c22283eb0c6e1a8c1b2485f813e07b2126c59d1ac907b678e8d66826302c4657885f1ae604c491f924f049a357c6b1825d198601cc6b28d590b3a07b46b68d5d1ba2031c0e7921b18b904c642f8d7309ee35d40988d5903b23da2098c85f1ae613dc6ba84fd1ad20fb465781311ae2074c0f68d5c826335a422284db026218dc3518f5706ce014c006801118b9217e65780b110be09841318d711abe359c6b28f6d247e0bdc17982f91ab20cd46ae81cf20c6356c90d82ab22a60a4c317863b254a062c2f38d6b08be50f46ba43638162092427b8d731a8635a412384db1ade0d8c8b38caf06fe217c6b883eb116a35642228f571f2f4104098485f83b2074c6ac83351ab9) (ReplayFast.packedGroup 6 0x356401186550c5e35d43338caf029a357432d8d6b072a0222317c0111ab603fc07e80230c5d195628481131ae2061c01e8d5901ca195465786671aea062c62e46678022356c07f83771ad200f40128017003a008c12382491c4213c46b98f430cea359232ac03d1ab2044c6b8818701ca1954851465b87f63a1232ac1131ae200446ad809700ea36a46b54509822635c40c380111ab600f46ac80e5002e007404b8d6d0e160fd46ae80b701b632bc0a6848f08e235ac03a90a2830f005c00e8097017202ac05b83f51ad9044e0898d610046061c19a8d65057e14241cac4db0491061e1bb8d6901ca00f46ac91570c62044c6b08445007643146818d630586062c6524113872a35941bb8d69030e35d42728113007a356422280e50a1237cc862411386ee35a401e8d5901ca0af46b1811322ad19060a38d9a830f0e546b282c1030e062e0088d5b004a008c03980751ac6062c6b54187872a359416087eb030d0e561ca87768c77051c8b38d6e8c6713941e3c3a900a10e5619a803d1ab20ddc6b484450022356c012802304ae01442728d75030e01cc03a8d631ad60b140c5c3fd0ab60a2c0cf83c6830f00f46ac83771ad2111407290c480a346cc3bd8366802301440088d75007a356403883771ad2039400b801d012e0b043f58187016e35f406e80e1195e35746b6814d07be31720c3c0111aea00f46ac807106ee35a401d83db07fa100c1fb86211ad635c46b686a3064e111440e835e80a301446b2409988061252028c051066a02646b0818706ee35a401e8d59002e007404b83db07be02dc6b680db245632bc87f8d5c80a30cd40088d75013235841bb8d6901ca025c05a82c51ac601440c3818b07d6117c1ca40118022359419a86328023190405a83771ad202646b0803d1ab2039404b82bd1ac607f4008871f1ae2195431d9195031519061bb8d690132358427285090c670ddc6b483ed007a3564038803b0c421a8c30f90850132358427280e518ba1cb412083a9002635941b0837900aa4084657450986ee35a401e8d5901ca005c00e8097017202ac05b8d6d07ea0fc46b891a51ad5026601180990a120cd43e38d648a13061404c85090c660afc0c38d648c670264465450986ee35a401e8017003a008c04b83db07da0fac6ba8d71058e093c05b82e3020210b48224099813235cc28480ab066a1f32284c0991ae613c427b83771ad235d41f6803d1ab201c40728025002e00740118c5d028e35bc2848d6521b63884213839f08b1142604c8d7309ee35d41bb8d6907da061e01e8d5900e2039462e81470076186431d818703560c840f78d5c813306141bb8d69007a005c00e80970a321424163809907b60f7c05b84979ada48ac0708c1c813300f41bb81850a32142416387eb0a0235640388d69007603940128017003a008c04b8099207e455c6b88403092e10b471082468a13184477d850d0b76040227ac0fd01fe142a276c0a320850fbe0a68d5c86ef00946b78377072f0e241b9437786ee00f46ac83db07e635b405580e507f235ac03a8d6f18ba051c1b5845a86ef0094821831f871235ba184c1f51ae509ae11d805a849b095c01b823b800a08ea11ec5090b41044e3198e8e80a31904334863d0cae07f413582cb047500f601280511aea044c661866700a235d41638d61007a0b146b180a105823594840825709ea32ba01ec66700a235d41638d61007a03dc6ad82c51ac607f41608d65066a02d403880e5004a195432b90b50c7642f4137818b07ca150c1cb41138cce01446ba82c71ac20b146b181fd0582359419a80b501ee356c07d80f909b60ce42768d691ae60964444865b0479014633380f71ab601c407d80f90226359415e82bf1ac635841f7865500a2136c8508807195e096c6b9824d207a35a2126cd61007a0fb430c80ab049a35b2028c3ef0caa199c0898d65057e358401e80f71ab60af46b181fd01f20c7c03888f10c320ddc6b484e50612201c6b38caf018601446ae815b12ad0dde33380b5004a0dda1f7c0f71ab6199c0898d65057a358c15f8d6103fa02d40728025216a18ec137818b0a86152c1cbc45f078e35aa089c1131ac20e5c657802301f203ec1f78d6701ee199c16180f9063e0bdc46f880b12310fbe1318d731ace0bdc12584fb10690e5e33380a109e9044e33380a10226095c1d48259195e35a41cb8d7282270cd40898d7107de1cba089c85f07c60fb46b681131ad1217e19a872f8eee03dc6ad80710cce02d4012872f1ad21394396472f86ee410c26d8379214d199e07b8d5b01ca199c48790990e5e100c1fe8d8f1ae11cbe48790990cce1fac07b8d5b10be358403880fb01f20074011809711de136c19c84ed1ad235cc6a188891ac622d424a85430ab635c46b583eb08c21cba444c0e5004a07f444490a103160f9432a845f1ad642d41e3854304dd350e04b825904b635946be8cae91df243c84c86670fd603dc6ad885f1ac2039401288ef1b0636846b58d43205a117c0c54da1804a199c6c187b71ad21fac07b8d5b00e2217c6b0803d11de188435883270b16025c2a19195076d360e33387eb01ee356c42f8d61004a03ec477890f213203946b88d831b1f4a946b54d839a8611dc1e34d43807a150c2ad94611ac523be4778d7107d6330e3db8d68921f199c3f580f71ab6217c6b0803d00e2)) (q (ReplayFast.packedGroup 6 0x25c0448d73061e098c1c080b70156097c6b486751aea07b420183fd049e35c46b58cb5088a212c09780030d46182402540ab9ae6006420382c9015608f46b440ab89b62414657838100320cd404b86751aea100c1fe8d711ad644543518609093221841b78d5c811300644828caf012e02ac6b483df0226136c27b84fb09e235d409881f904ba357c6b384f31eda15f417985430bce17046b880891ad60fec236911283f30cd44828caf0096001c01787071abe1a8426b82030cf644bc1174131920a32bc2ff86990c2d044e0558d69003224146578097247e357c12e824903da4a4a055c4fd051d006600c8d6480bb1e8c83d82b8801300246ae404b86fa237200cc0190b3635ca021c25303f200bc46e82290ca2181a00cc905195e004404b830f0032136c1bb80431ac208fc92583631abe00bc14a8d6909ba0dfc6ba805b07fa100c2ff8d6b1ae21a640978d67088a27ec6dd404380320c3c04b84df09c235d46b482c1222d00664828caf003201146b0825b0f9e00644828caf008a358412d80471ad2010c0988d590a32004404b8d990efe42341ef8147027a35b401dc6771ab900661878905195e004400c825b04c235846af8d6720f6080c17c82f3196d006601d8d75061e025c00c8d610716449405b8d63022601cc85086571ade1efc8cd4019872a00ec6ba830f0a3224146578097223e0f6c00c8d691df602ac6b683f107ea35ac6b8804b20f6357c098836480972414657832700961a8c304807506fe0c3c04b85d9058a17c402e80c3028e366c6ae40ab861e004405583651abe41ec10185d9196d006615f830f0022025c387836d1ada40ec1218018872b0c3c4828caf072a358411f924b1abe0d8c1b282951ad1083e107824886cb2414657837f005e0f6c0088097234e016c6b585ff07f61a646b883651eae0e5e65a8dba872b00ec6ba830f120a32bc04b838b016e044c1ca8d6907da1dfa1cacd6f065a0e241b8438b920a32bc1ed83630efe151c6b44363920a04c4657403b861e2414657809700760b046b680b701560f6c20083fd1ad235ac88a807521720d8c1bb91a7005e357c925919b1ac10dde4828caf04b609846b0924b1abd0d8e04b830f007635b44828caf07fa35ac2008d69222a1a8c30490b900ea100c6b883db070202ac8cd8d610a0e0b1474880591ab2051c6cd83ee858b24146578011000600bc6af907b040632dc17e86ee857b0ff41608d7c83db00fc05583db0406082c6af81ed1ac5097e6b2833508020fe46ba8d6b0492080c1058d5f1ac6097c9144295865a0e5c6b7428f86c60a52135d0471add08fe04b8187223d062e0a68cb4830f3c5406e8d5d01c235b4004cd6705ee0be417980091ab1058e0b1813e82670cb41c54131818635740988d6f02ea359a098c0970186357405c81f2822702ac6b680b9016a35bc028c399082d012e1bf920e807b005c37c403b81c20a3a00bc09707b61252008c3771ad200446ad801707d60f946b891b11ad5005e0088d5b007a35640728017003a025c0898d71009604c40288d750316100c05b803b1ada48ac8a080db1aba3594657814d0ec500ee01d81331ab900ee11f813100a235d40c581131ae2061c02583771ad200f46ac803b1182236c8ac8cae847f01446ba83951ac2044c6b88017003a04cc6ae88c110fe32bc12b8d64826704c40288d750316044c6b8818700960ddc6b4803d1ab203945ea812d0c7632ba028c1131ae204c40c3804b0022356c1bb8d69007a35640728017003a025c0998d65228235b40288d5d17aa32bc6be80d907f6424c6b5814700ea04b2028c0510262044c6b880170022356c0998d65228235b402583951ac20ddc6b484e5003a230491b88db195e0fec7cf921904a635ac3508d5f0db60aac1d5857c80a304c40898d7106ee35a41ca8d6109ca061c025805082670ddc6b483951ac213940898d710262061c02583c68263012c1ca8d6106ee35a401e8d59026209ac11f8d748263012c1ca8d6106ee35a401e8d5901ca0cd46b282c1057a04cc6ba8d630c6a1394098426b809600f46ac80e5058a44b46b1423f89ca3822025c3951ac2044c6b883771ad2025c0258335030e359405a82c1057a123c6ba8d6309ca3a3c71d850880970ddc6b4803d1ab235bc1ca8d61022635c401d80e5047e0ea46ba818b080642f430c8c5d0c06195c0a3865509c20d641ad8d73009609ac317404b828e0e546b0803d1ab200ec07282390bda012c8b38cae8cab00f46ac80e518ba051c01d90bd0cae42e41ca8d6106ee35a400e872d0482350c0098d7306c20154317d04d195d0ea611f83951ac2044c6b880111ab60ddc6b4803d1ab200ec072801709ca18bc85e8c5d0e5a42e432b8147075209046b2801322820d846b6837d209e32ba317c1131ae200446ad8017003a025c03a8d6b07f611c482280b6847f044c6b880111ab6025c05a823f00ea4c2c6b5423f8c5e359405083951ac200f46ac803b01ca42f462e8657028e08fc6ba82c51ac6420412b8f1c847f0ddc6b484e5075208fa317c3951ac20ddc6b4803d1ab200ec16082bd1aea358c272807321063a3a1cac1131ae20e541618d63058e35d403982bf1aca0cd401e8d59007618843588509016a025c24745098022356c1bb8d6908be11c43938d6a872b14240898d710022356c1bb8d69007a) (q (ReplayFast.packedGroup 6 0xc7c24e929911a10856121821488db37d42ee4409822210da0dac11103690fce1f684e50e610fbe256857909d10aa6041900505510ba607c82e8878f15cc38143ab80e643221d4c28104290e961f19338872f3acc72b814d1a190e5620f83c908ca419482a439184460e2e2e486970bca1bb43438e6d09950dde2e4944286df005c287436583b212521b1c23521f608c219ed0c10ac90cd61ef8bd486670b8c170927e863f10242448f8c861313dc3b342c58bae492427541a78342069c0eb847485870cdc82142b98f360ae4085811112790ae64b8810916b90a5629f8eb6851f14fc26c426b855643d2130c03904ae426a12fc0f1034509562b9856f1619093662c8573162508fe11f824d19e2094c758424d84ba0944677423f9d4e33b412b8ea4847b05b43a9423b867a0f12114c56f0ad2315a109c5690a2907e60fc82130efa08a424c8d0684533bd412d8d0a84271dd413082551a2e126468941f983f23abc79084991e3107e60fc821304a63af424c8f5c842733fc24c8d5283f34b1c7a941f599420a4c80e855c837b15fc0de418b8b0645da0c3c07d07f648d209ec487190504c62db85bf060902ae5e88560813b1e241824097a3d620ec2af4089808a002a02dc85b1d9d013616f803a8097107c867403d850249fa01dd1e512ea494a01bc27b0ac900be2e3934080333d6c2f440178b7a16d4181400f87c21b92004c041074250aa001c0c31b65000600b8001102600044828003002e00f407140038002005c0708d6d026235a41f0818a800307d46ac80170172028c4828caf007200246b280e101ba35b46ae814d00023584846825b260635cc0018d5e800307d46ac8905195e005c0048d6501ba3574000907b1abe3d8c4828caf20f6357c0178017030e07d46ac80dd1aba05340708d6d017200e413090db0f4635cc1068d6309f6340c3018604801300044828caf0012097412b80371abe080c6b04009802e02e44828caf007207d46ac8009217a195c37285ff0146003c6b0908d0e5a093400c84db009a012c89a8d68801f00044828caf001e00bc6af8203002e00460508246801f00044828caf0072005c05c80090dca17fc0508011012e426c09e8d5d24563db40078d5e8013005c04e801100e601d46b18d6b0012396c6af4037802e02844828caf04ae091c6b0400980022414657825d0f7100060008d61001200440398d63041601d46b58017013a4dca007c905195e097400b80b90146016c472800e8013002400cc497002d00264828caf0072005c05c86e50bfe028c04e809b0022101c0048d6501c6359c17982f90016357c017825d11ca084c007cd6907020c22005c203196d002600b8905195e0374004400183ea356400b80b901462414657803900024234981825b04ae357c6b98d6501c235b4001c00b0dca42f462e85ff0cae000c007805904820df426d91851ad1002e0398e551ac500060fa8d59002e02e40518905195e35bc0a68d5d245603746b28257235635a41be80ab0002002c8c38036802f02246b4832d011235a400c9043003202246b483f91ad601d41b984db002d0066044831f1ad1005e00b8019007635844828caf04ae0cd439640179ade02246b48047012e1efc6ba80171ae20f841f38d6d1ad60e3c856858723f507d6008809703e902260088097011207d6408813e83db057409f4089811235b400c803b1ac224146578257066a07b426d81f51aea20a43bf813187d604c20fac019007635846ac80891ada0cd404b83ed0c66111444341ed803200ec6b08905195e095c19a81ed1aea13941f683d30e5907b60448d6d003200ec6b08905195e095c41484e106fe0f4c74a91090263005c6b840ab807242f410986570475022601d8d61120a32bc00c825707be0cd41be85eb09c235cc428858d1ae900ee00c8335120a32bc04482c7058635d46b1803b1ada07b46b4837d0cea04c40558d7283db022405a81f501120b1c00c803b1329062e1358d70822700a41a082308077022400c8905195e044c01d82631ae60e946b7403b8586358c1bc8335120a32bc04b818b03da17fc02f8321028e00ea0f6c073066a241465780390dc9062e1638d7507da0e1c6b44131805e097402d86070cf637aa089c0890586358c1638d7500320cd44828caf022635cc13181311abe42cc2a1854b10e104c60898d73008a00441019373040600644828caf04c602241618d63058e35d40538045002235ac2a58029065a0ccc6b4856706fe29b2089c113225235a2089c08905860b1c0898d6b10060cbc0568348822702241618d63058e35d41f68019066a241465780390e6622cc6af40ab8e66357a044c04500320cd44828caf0072025c0448d6d215a35ac03a81131ad202ac1f2832704c609746b98d5f1ace48fc7b682f305f2136c27885c1217a42e41b08379260a35ba089c0891ada011404b83f3016e00841878d7309fa0e448c640ab811235b40228097075e02ac6b883f502ce02dc6b1830f105235d42a5830f1052158c3e940ab811235b400c8905195e02ac1bf88291aea0c9c1f28075066a241465780390022025c85e90b902261c5c1cb836682270cd44828caf007246bc2ff8011012e136c91f8d5f1062051c33b8d5d031604f2055c3e500ea006419a8905195e17c410984db005e48fc6af4089808a00641648905195e) (ReplayFast.packedGroup 6 0x594053924f10a2140471f91450c6e1a8c7e984db00f61c7c350832f0ab6388419d8fea814f0de41c683a101d60594031820305fe48fc26d8851014e413c865814704620d043ea858521fa0f0471f80cb01ce1572053c0a7219515768a2904110bd029e1bc838d074203ac0b282ff247e136c06581dd0252018c020855d2126051c71f80e7228a18dc35180a710bf1c7c7b78fc507ba1aea38fc3df10fd157606782b685ff0e341d080eb02ca032c0ee812900c6010405090931c7e051c05380e71fba3f4c7bb83e50d75059683d83211f3103ae1d0901b1fc9029e101937305c60cbc118817d09aa0be42ae88150b8202b421693cc80c70e8480d885f014e007401280f501d6018c0b2816b1f69059607a82e30406424c05082ff247d03ae1018041028e424c7dd80a1046248fc17c871e80c7029c0b2806310be0e841c68fd301ca032c07882e304060f7c430924f11c23172053c04104064dcc03183a1071a406c1bc88712126051c0898079014e48fc26d80eb1f9a3f641f2888681d701b403c9093028e4554031816507420e3406580eb1f4d221e43f869f207e454c751487f9c263f72075c3df18ba03ac75148718406010404d811290c303d417fd2130461018e42f804110c2018c07782fd05fe026c005486190be0e8410180411cde21841189155247e0be417984b1013651f400548618142018c741485fa036080c42dd07b048e0b1c2d0416582ca0e847734851a2760e3473a484d82be0bdc3cc47d584060104a05941b062e08c401282df0e2e004238fc7d509621c7a41dceeb1dba139475e4835887a40aa418c03707fa472a3b8c2c90ee120a6051809f0929209e7978d52904b0e248fd481d898209e42b04045808a00a41248247085a484a40ac3fd17a24aac21681cc8ed70ff4795455d80fa1e8c92785d90852157497583c50ed6204e0cf8811885a0402405c07b20b5201e12d838110491dde25382230eed1fae3fa91d28fc31f844c9851b131d1f8628f8529142d0046008806688ab3f0c22a8f3e8fa7000470a82911c3d1f3e2dd855e80af00b4061814f00ad1f36039806f1b611efe29f87168f7309ec056479ba3d24bb23bfc5b90b7a143a3bec77d18be15cc58b477d8ae215bc57a477b8ae215bc3a847778a3e13323bad25f24c91d9e2e28e508ec701fc77c475381ae019a247c5270ade123a3a0c53b0fa91cce7848f8104a23cea344c0c10d111cc603f91be8e5f0ff41df472da04e05ea393c56f07211c7ea3e906e8e2f22b493f470d89ae442a152c1b105491b2e82981248d130f2c1ee81528c434e2c0da410b8c42388c085810916c118864b98911022224fa2e7c5cf0d11159e70181491ca515260f1927288230b8c93f43cf83c626d2194ca590ad2297218fc1e713b204445f8424f9fee093c16380ac85df497c177428b83760f3c24f428596762fb44ea93ad181506e62de85b90b7e49140dc42119fb63f8c6ea8d4d07961042023c5bd08a240bc9d58285040e083410882e105ca159c02385bd0b720dcc9db93a70a3240bc82183ff23a60d44145831f17090a2e817904307fe474c337854906520a2a2a4cc81245e3212194d22f170d0c7e2e8841f09021774a228448808f114481793ab06e6410c1ff828504220b842de82070ace4e9c18f8cd717924eac82183ff05b20d44023854901521c7a18fd1d3177d0a1614284510e2d0a2e1b984db2086028c05493ab22ca011c1948c29119e234c241828b063d0ca6817904307fe474c1b984db07b60b641a8841f0ba2170c24084490d961b3c36686d30e2a1d043708ff51fe20ca43ab849b019619ec357857d08161c3444786208e3f4ff45fe4717a08602a41a8804727fa10a438b8b8c8a9319bc2a447178b9a178438c86c91706153620f84810891152620f848108921b2c36987151fea15242a68f7a8e1f15a4a08428b8a4e0a2c64546f9883e402c44542858df2011c2289043015240bc1ff91d3014602d41b993ab22ca1c3c6118c310ba23284617828b185a0a1428c8d8914ce088c5a34285994230bc6188a670a520a12145c5bd0b724e9c00d85390122143c2d0842900ba432a142cddd0b7a16e428785a11fbe152c7bc828b050a4a7416f805c8e1f1144817904307fe011c05486f90e1e10a48e991d90e461b8c95e8ba08e1f474c05493fd18091be60238451208602a481783ff0df11c2e08c80288df3474c214848717651bbe09b8d7e8d6315bc44643ef8ba60fba350c3eb1ead19ee2ea93ca8cef074c0f946758046209a334c2572471199e1f29300857b01f415e41ed83a207b232bc0772245195605d8814874f00ac46a4167808a059a11ec3a70479194606a80908c77081458a463585c63bfa319c5c9283d18be1f190088c2f15bc4c4460d8ba24f02303c5711f11181617093208be3150c3f045ed8a4e2a622f5c487184517a62e185c916e1160e1c3916081a30344693454785fa0bfc19b451585222132284c0bf25e113f605f860c89f7104c2c2836b268513de08d8dde891f170c2fb85df0dd6169c944435d950a14a463c41e7a5fa2da45bd84eb16d2121c0f189b903ca079c5bd835d091e2dba279c345003513c60f18e2e89d743547fe40e380c2023407144cba26a0eb224bc4250e91123e5bd8ffd0e462c8c5af8425167e0134596431fa1a61c8c3718ddd1f1a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd2e93d854706b90cde28c85d916f630b42298459066e3bec1a545479846217a19bc3ff208612542a38337013e074c0338c2f85e60602616c5110a1e0ffc44a4b7b88b22dec5b74bb384620aca5bdc45326f60bcc2ec834a96df176418785190efe143c18581371209116618a845910e230b424692df17662dbc9e78b7a985b0c5422c937a86df17641b744f5a69a04449df925914150a16142852918590ca65b784f5275e0ca42b5852d17ad21c60f78ecf0eda14a42968870985b0ca49bf435da7e20d72611c87f0ad6305a60eca390e052f562e6848320b12ece5f6852717992dee4a7852712a92dbe59885271675113e2c2836b0a2104a68ec87190d923ffc2e6867b090e15dc3bf851106a23874094844e855315cc1544b698b76143a5afc33f0e1511362ec84190b7616fc0aa830b06a204a42264b5d8f120c2a5a3c24302a920460ca8810967f1094302833f0052239425c8674965b04e405b4b1583c62b0e24384ea950b2a1463b4a99884e142a542cb73275a283a535c3bd0abd17ae24185ea94cf1e8c59545898b124abc1fc919e93f70b7c6f449b9a69e0c2a4dac3ff058526562918c32931f109c2204989995a047a4bac101005125c605090228e2306c4388495f9046474a3c6c7890f19255e14c8a1e858f039c163433b8ba2177a01ac0350675044e01a8112901700d440540a7806a029a022c0350089018e01a8062921f00d4837470b806a1c2a3dfc0350f7d1bbe01a86ee8e2f00d438b44f7806a13da19ec035067900f601a803c866700d41994187806a061a482c0351bbd062e01a818a91e300d465b48ef806a3ab2472c0351c41238601a8ea091bf00d48ea48db806a506a46ac0352209234e01a940691a300d49b948cf806a50aa214c0350851232e01a93fc918300d4a0648b5806a37ea459c035227d223e01a927e8d3b00d434e488d806a46b205bc035016d00a601a8028884f00d42134889806a3fe2443c48109d5220623c842b273d15d62b8857490ff15bc2b48c189087210c6f1487183ca257a430c5fb0bb91eee25c87ba90bf079c4f193ad1875216e294851b14d51ac6358931690a309ec9288036909b00d40cb8e8b077a5032083c10724a51ae601a80630d7200a2425c035218120861218ac2902b340409f47d588364d723e5c56f0bed1eae6798d35093234c23ccc51f09911d7e3c381b30f2d1cde22f83be8e3f0f9474a4705887e048a35dc56b28211a8e12e8d148d430a0418e45f584f60c6a28ec51d0bea327c2958c388beb149428f8c368a3b29bc54e851d1541144e2de85b90b7e144ca1c8efa89eb2f2c2938be089db12dc10184d888230f2c38240039f7e3e9c1f58fa71da63ed473780031a6d06be20881b1035e37f2208c001035a36421aacee31ba6468c71c42ef9d0e3ba46ec91a31c810596041800080230e34033832d071a13b2005c00b00ce028c8af80108083102408882ee80230104101800b0022019c04d80a1247e0594280902104620d542ec822d2536463c16f875e86ab0d0c39b433b85fa029c70c41658016019c050923f040600440b2800b00ce028491f8203221905062228f970d4100363d5800d028103ae2af80ea85ff039c35d42c7888a212a0acc5c30a91044e03c804481d74bac15b40a78b82018e216842b005101161b484f50051002e0319093014248fc1018113074601140318799212602840208203061e029c91f85d9071a002c28685c101fe413c3cc9093014248fc8a882030afe4ae40754113896208c2075c2b72195029e171811280c70e8c80d820300c61f1c5e885a080c7029c1d18045061e0e84101804102b244ec1a0927f085203ac7318117058e034403142c7822e17641829025038d03ae1018041074605641c6816522761404075820300820e8c022830f227605641c68165068210a4116831900ca165415b4165840639d411841598406091c163907b07461a8a053c3a3008a0c3c80d82030082216c118813724fd018e101823102fa1354208927f05f203fc2e04045a036029c0228e7f203621347da4045840608c438f82c71eda080c5e8850109b6141c0b2833b06f20e3403180a705fe0f7c020834102b201ec208804501d638646f18e7b1cca390c70980cd0d3642fc2fa8d7b055e0d522fac031036248920acc2030e3e2f4426d816506760de41c68063014e0bfc1ef87cb00f201dc0ac8de31cf639947308e431af6384c0668031052206c4703869a82b3080c5e884db02b221343ea8ec71f22032c2fa47d5819a3ebc2fac06d07be00fc2fa8e128f970d0438f82c71eda080c5e8850102ca0cec1c680a705fe010493f882117a2136c1ef803f06f239ec73280751c2603342fa471f82ca1a8e80d85a08677080c19d86a30f46091c05a82310abb0cbc2ae46a3865e080c428924f049202d4118855d815a0f0219dc32f0082080c9b9807d058e3db4214881482cb080c020924b20f60afc118885106820594053833b20f6018c101823121960a3492588510a020ac41bc80410aba05646f18d7b1cf603ac0188e4303621f2a2aec3791c06365476f80eb006222043e5433ba0f6413c92588510742029c2c284991d063fac09c849485ff39e44268fa6814f0e840538ee7204a3eea0b2c07d07fa0efc208804481d70d0403c927f01fe3882053c06307420e341bc804101d6) (ReplayFast.packedGroup 6 0x2972142c011062a0e3c9bd4045808a11fc77e8011008a11fc2ec830f0a320a141b585890a1a123420285cd0bc21c6c39186e3064a1b0482a835c864b21cc4c5852914050a162ec8011064a11341218045092a074c0eb85190726168432c842f0592173414284b9052609ec28683510a150a1602289fb050910be1878519038e045c482943300510e4e0088325008a1234226849503a6076423f85d90a3210bc25c8ca10a1a257c1c9838f185e1dca217c045089a091424a81d703a6090c4fd92b9050a167c5d990ed0391101625d867512090d96227877f06c90a0e2098415016d05669cd873c808b0c94438844d048609142e685d9061e14640ac8045080a12e42c482930afe143414185a106a20b2434e842f0a17142c93d8547209215bc5f645478836121c707450ba6aa078c4e8440582b21014142435d8b860d743814405808a00442ec830f0a324ac4202858506d6142a202c325008a10bc9588159089a00444388243048a176418788d5047614642d08657080910be09c8a88880b0c3c28c81c9120a044c28640458bb214640fa8044847715dc43f404582b2004443885d90a32076c022828483b716141b5840504761432022c011064a17344388159112a113412192eb176609142ec830f11aa038c09c81db031a10bc2ca830f0a32011477d442fa5d62ecc2178595061e1464285c9050a19056622682430bb20c3c16f81590a8e146425c857f194214342858473063113d607f831883d326d4640415990e20b7c18c80110a3217640fa818505be0c942e685e10e361b4c2268245153207a427a84e30096319c1ae815913ed13d627a8c6713ea0d740ac44f5a4b213d45b14a998fea10141878a992286068a54cc0e3046510162c2836b0809038e46a80b70d3a038a438c011064a17342f087230dc6104c2268245061e105405b81390bb2101c4388a5d1512146414284b90afe3284286838f26f60bcc2e0847319d6076a544c191291929762e68a5d1503121c82c4a5d97aa416499589b58a522a2243fcd51065121c60088413089a09141878415016e101c19285d905be07a443f851903ea0c640c285cd0bc21c6c3699059282a319c27ac4f5275d10be1b4842f0a15113619280110bb20c3c28c844d10e217ae181815f061511362f583250022176428c844d1db23dd41d6444d8a32297422685950efd113619285cd0a32178438c86c9136a17641858137150213fc194844d0b812a0628c830f120a143a52ec01106d2173428c85e10e321b244da85eb061e168427f8329089a2392438c8711db128ce2148e1c936b14642ec82df00220c942f58f4706163dd40af83ad06d20d324bac409146517ae00884150a32113c19285d9061e17ac2888ed90b0e2cb4185463598ce4c3a2f5c38700210c9600885d90a320c94209858506d6113c286845712e90c96192847f00221764187851908ae17ac2de8495013e18d4946887186d210a231ac519070e3bf428645eb88ae18d4192801110e214644ba85d90bd521c631a8245064a00442ec830f082a02dc0ec8f488ee70d44285841910e118d6192849503b22c221b2c5d906ca0c2a192c457062a0c942bf937a864b115c18a8fb90ee63ec41f0801109b60c3c28c8635136a0b7c0dc8f6700e64dec3e283ad1f4645442148dbd064a3b2a4dac5d921860d324bac5030a020eb482785a08c6b115c18a87731f623ee42ec80170c6a1264767830103a22d5a44aca3924f51dce00885d90a321dcc25c857f1129257e16f887f833a0c623b9c5cd0bc21c8c3718457062a3ee4008840706f2176443f877312be165c7c083210945257e28c8895870e14323b9c4db0b7a12ec9cf8fab07ce225497585030a023d9c7d18fbd0a961dcc40c48958bb20c0a43fc5d9013921c6707832994ae14a45fb4011802215dc194845988fe188a194c0110aee0ca44af84590c450db625e889480230ca428c80110b7e0b7c3bf8efb05e640bc65081b906da0ffc224c48d092a075c23d436da3a6116470d8bd70a5a2972008c3290bb214640088c2d04860db422d844907fe2a0242fc1e3139513de611887f1869112628c85d9185a090c18782c30a1a12ec38585bb092a07640eb897486db1464187836d15320ffc44a850c86db0c3c28c831510e20db44da850c86db16ec27b844080230ca42ec851900220db442f8c331502476438c86c90b9a0d44817850b23a6106422c84491a4130ce2ec8f7490bf0db419485d9061e217c121889516f7109c2e04a99861e146444a915f0a1922562dd84bb18bd217e28c85110a1e31dc44a436d86520c3c18a845b10be21c422c92b1084a22d2008c3290bb200446198f7504861464540830f153100462ec8b7b065230cc63b82430a3217642c487eb08b21fd405985cd061e47647dc8fdb0e320bdc36483191d02004428685bb23a21f8c0d14011828e028c1a891610a160db47f1841900221c2c2248d4d243e38f263bc30f0a321444287836d0b7612f462fc70b088130ce18a845b10be21c47be845896f7176428c82c31503143425d834890bf0c5422d8fb8902b04240ef8df68bd70c54182833783b22052194c3370aee188c2bf83288a8f1fd41a544598bd6149c995434b80c611d2194d1d90e361b0423f83290fea0d2c296852715024154545434b88fe17342f590af0695027616f809d0631)) (q (ReplayFast.packedGroup 6 0x178438d86c10cfe085c87a85610aee4dfc6a88895086616c443841cb858e085c0208243002200d41878333071e1efc0128675022e10dc0c9831d21ee072a21bc4ff0b9a10da27fc5cd0bc21c647ff81e7282a4f6459e44378bc21c6c360867f05d616c42198d9d0a8d0e3e2e6823324f6199450e852315a50db62e6937f26f244aa163c041002200d428c830f0666136475b8345068216d41c78675091a0b1c7a4831508ae03bc71386a51f710b1e00880350486010428c83450b9a0e3c26c84b70b6a0c3c199813706da146421b82c70b4110de5e8830a86db178439186e3080e0e641ce8ceb0ee5010601a8011068a0104121845706d90e3e1878b75111d010601a8011068a0102163c7c70615010600880350486146418783330082104c16382170b9a178438d87190d823ffc26a838f0f7e04dc21b855d1062233c0818813097616842bb863489770aac18b44378b9a178439186e3042e263409d852314a90e3e7cf85a10b0212ea163c041016a004401a82430a320c3c19984d916ea16d446f824904fb04dc1854041802200d4121830f066613fc3df813704fa0e3c42a843700823a6c1638137061e146408081990c220c5c34e861d0b410106008838f09aa085c12185190b9a178439186e30082263444a8d51090e15dc24d8561080e48cc2d0498d8bc21c6c360867f0f6641542d882eb166d184620a839d07324aa468c44378b9a178438d86c10a32040c0b7816b086e132c44a8407150101060088035048613fc1c78855042e0c3c19987bf0b9a04dc4678103008218441854041804a0f040c28041033612540d240418b9a010444a937f237a257e639856b187d215691f924f249602849d8438f8a32004401a830f0666090c27f87bf04fa04dc26c85bb0b6a0c2c42a924f057f0afc159427d806a0c3c00884ff0f7e04dc121827d051e085c28c8011115a0e3c081895f0602261e1248bd1250d257e2e688ce871f0e3c18048cf8bc21c6c360843726fe4de40f3856b169912ee2f0871b0cfe17b42d884bb24f5157644d843720aa040c4098b63275a280227fc011048614642e684ff1d6e355c10b90f5075e15742bb88cf0bc21c6c360867f0b861ecc82a85b105d626c45a793a9155913fe2e685e10e361b0493d912b281e102427184ff0a46262a467cd51112b31ac2918a7e90e30bac42dcb4f0ae62ab2020c7b3083a106c5b185b1083a106c0208a008f67477c219427d861e09f409b88de8ee7045c68c46ef8bb2161c122850e8caf0e3400592c28487004401a84fb0a320c3c19985d90962195c45680a725560d1424681f504860d0447284190a8e15dc73a83510832476438d86c119ee319c9bf8fdb0a8a383c6364657802200d41a293a7061e0ccc87a8293242610642f6d1d926fe1c6c6a3940e848700d400883450962176428c830f06660e249618e75048615dc05392130832151e8ec86230e36351c633450b83c651b2281c9970ae6277227fc9a30ae627ba25dc2eb2255113621c85c0806b00d4008801b0b9a17841b787230dc611342918c2702422782226c987024229921b7c5cd0a5a14841b78a81151910be9e987f4880b40cc83943938ca216821c7c249001625c40bc436f8a5a14842058a7886db0c5415cc1ef024e389c76782b90a461db2163c5b7061504862438872806b004418785190bb212c41b2801100364e9c01a845b0bb214648fb834723de414c034832d02424b0c73a92130aee0bcc17e8fa31f5634cc7138e6b0c460dfc1634035896217641878519006a0d961a193b704860c9201ac4b10bb20c3c28c9423068e47bc229832d2586002c9099027006a0bcc0bf435d814602cc0f843298ad60ec49a241e988a22d7c47641db867e233a0adc56f0e0504ee5fc848710e6275a008c32905be00440ad81db0a4604ec6448ffd25be012c64a413b8022056c0ed85230276283a0edc01102b60ca416f81e903b63ff402592df152507a6008815b131a04ee0f1813b09d6076a0adc01106520b7c294851b03d2056c2b491c7153d0ca60088285850a29642918c06850b146c2948a5a8477416409dc13b090e076a09dc487027508be013822e83d310ec09d41db9516148c644415b8a3614a42b88a268277146c3d941298bda216c2f6899514d103b60768562813b05e40be845100cd018647d81e8808b10942e040118022011404e830f0a3201840948585092a07641428d4f0486140421381da825314641b28519061e11442ec813a80c30044022809d061e146411d806102720a146a7833f0486140419240618022011404e823b0b2616142bf85870aee11441878519016e01841d683690f8a13fc14283c10dde0c9421491d3083223a40ad81290a320c3c05b80610b860c5c1028d5103f207a4539925b151d04a628c812906510a161b487c5146508ee0088045013a11442ec830f0a322dbc09dc35d06da143204ec5d902760c5404e823a83b70c3c19f88e482770c5409d85d90a320e3c77d850d060a16ec3c481d927ce123209dc011062a01142ec85190276104c1b585891df60c143c48e3103b504ee2e683150bb2170c187851906de090c14285a1071e3bec2868305097212ec2f0871b183a1a7409d8028871f0c3c00880450a320c541b7835d84860da42818325884e2392142c519062a01142ec8407050a3bec18287891c62) (q (ReplayFast.packedGroup 6 0x17602e81a5068a0232030c45116be110202ec061011a04340d2800500ba0c3c3df863b004a064c460408d8b9a00142f587510ad64e24516852916510186002810d0a320644186805d034a0c3c26d80610f7e13ec45693a7004a19d41e0808d05a60b5434e90db21be512c84984571a663eac79d8fb1018e201a046c1a5021a0c3c3df8519115a13ec002830d00ba16842c38247091a08b4075808d016e022c84981358f2a28f2045c18d026a5232030c08b0b2a0182045c0610b0e16142bb810d00ba06940e6808b10fd073618780b7011a0d8c15d408b800a0c3c28c818f0632144c1b488ca80c3001428c819100ba06940458519021a16840d28005061e1a74030851106d21f1c0c787e080c314642d0810d05a600143d18247041a01820c8c10d032200140d2830f0f7e009420983c1061a073420a8870839b14644568379000a136c258838720360e6428988890b82172c1008597039a1e547d18fab1a663e0438f8f3a8403101c7de85e720b106460c884070b9a08ea0c8c59f021a069402e830f040215dc2c3825f08b2064212fc1a5082a104c187810d00ba08042c380b70aee097c43f818f20a208c212fc005061a043415987a3119208042bb80050cde178438c8fff0c2108061008231004e0d32100c0050a320acc3d1882b0a210176002810d0a32069402e841505aa028c05085a10b1615dc18782010f7e4e9c10b91d90e361c643608fff09fe009428c88ad061e0ab447784a50aba18d2100c0050cde17842a3871a811716141b5844f1df61e8c030c3170f8d0176002810d0a320694030830d01160804048805d0572001408681a506ba0c3418787bf004a02cc12f82ab11b61eca12fc30f0f7e009428c88ad14c623bc46084a504be4bea045c1a5021a0c3c10087bf012214640028061016a017420985a1056e15dc201808b274200142e685e10e323ffc31186110a4604f2100c10d0a3206940308005040201762098585089e1684048805c8573115c15c45478d8217b2030c10d034a0c3c03087bf0a8e21c63d98811804a236c4608273033202da3d9c0050c772e242918a3c8a8f01840d2810d061e1efc0128091000a14642a382ad0f660adc139863b016d1ece34e863b83320c622a3d3a7042e13fa075c4b10a8e161c07588108a8f022c15b44ff8cde47644c687230dc6151a030c201021a0c3c3e380610d3a02dc13993b080c31f1c002866f0bc21c647ff87b309fe15dc03044ff8a3213fc41585a080c34c3c23f863b00c11ece0d287c7000a14642ca84ff10e20da4002830d0fc2075c9bd463b8fea0674994847c8bdb17b431d87b290e31f1c00281a50a320e2427f48558fea11e23f0c30f0a321f843bf83188fc31e8c6aa90da89ff3bec28887a3062d080600282010a46146c5244201950a14a43f08a37275a2a0a09ec4830279043627f85cd26fe0804291810d14f615cc5144831937e15ac4e342018402043463044ff834a13fc1a2883083230a0c0c8888104c9204e288938f102513fe27f883194724dfa030c48700c1204e23a85b716d1204628883870b411f1e0028a3d0a522e1a3d9c005130614a44e24751800a2d4c5d144ffa74e085c27f46a58ada29ea31dc0050c7614a49d68b288c77102451645ed800a51245d645eb800a2f0c2948a4c86df078c87142018ae615ac58c41a586de069410044fd8a5a0014525410d8b861784086871a86df06941b74201800a28fc2918b96834b00140d28b99171e08045c944d589aa2b642b58ae489ab15b42b98c18834b17ac29684fd061e146426a93a7115a0d0c0d282ad000a19bc18780290632067c2f087191ffe17b42bb8611948e4c3a2f6c30f0a32236c15587a30b42459428841a58bd6135428c84fd06864e9c296863b034a4eac002830d0b2a164c15b929b0bf9069600284fd003614644568343061a4e9c31d85ed07260adc02e8511266e0ffc0d2845b26f5069618785190e1606921c9c2b10725069615b805d0a224cdc1ff80b306ba06943e889848bfb34bc698837f1f4117ae2f5801b0a5a00142e18a1b13064e0c52045eda71e4e7c9a144d58a4e13522f5c527000a2afc9d28bc289fb13f40028a430a5a2e4227ec4fd274e085c00285eb0a5a17348ec87b30e3616c433f82eb163d17ae00285cd23b21ecc38d85b10cfe0bac5164547938204845d444ff89fe16c42f644ffa6fe4764660912a89fb135400285270a5228fa26ac005149214b45ca436589620c3c28c8364889b135422642bfa49e0afa182c0fb060910de25892c3065a4eda1c7c5eb1eea132a0e5c34303950bf62fe867a822f04dc08b8810858f0b7c90542bf857e0922121c2f305fa05fa0e5c4b1064904363818ebb0ada1d42055cdd503663b92020d24f015500d612d908c80230c3c4474005806a00441a281cb058e01040d58243002214640868457062a0e3c14688ad289a3e744c3923321ee3cec7c08dbd04b202fc27e82d1000a462c33c438f89660e3a086c24303960b1c10b8041002200d428c830f021a08cc1b6c7bf115a08b601288d2821b0c3c08687bf004a19d421b410d86da4dfc895940f021a199449241cb806a00441a282c70082090c00880350a32072c25984ff289a355c11690f520a215840cb8cfa89ff1464259830f071e1efc7ce923321ee09d4a2582830b421604071438f8b9a) (ReplayFast.packedGroup 6 0x3c2c1908fe88ccf41549d6899d0ae627a214fca25052a17342ee871b0d82184422984b316ea010444a866712e2101483189a50cea177c2b9829f14c1199e51285cd052a177438d86c108a61b2c25980951d6e010c7448a1d02f6164417d855f0b82177c2398419088e10cc333857313cd28760a38a250b9a177438d86c10cfe508c2598041112a18444d29411012a1eec2b9823f043a4f7c17885b105ba0b2c2198ccd1b2d2696333840915b62bdc57e8a2306b2266e6db899b1a091846a0886110ae6260e5a684e3169d18463088aaa92eb51f4092421585c20852451c4d5282122261a088d28edb15e447d40438086003a38fc28111a51a9652b8a5314a20e0c52d404389662884021451d8222498496b85dc88b311644d242b5856a147451442b5878e1a9204ec40323d5010e007876d05da289433780430bba1c6c3608b8120aa2e0a021c71f001e1db402182ed1d6e12cc74b8343084a0c349d388950bb60114444843f13060ad407c80fd1c62208441481d301390ad601482b50b1e2072444cfa317062df41ac8b88856b0bb40148279056a22247d18d331f620df45be4889884a1ffc21f88891146116a15ad29b203e0ad2451c1791ff64a44718471f801e1db417688a3001e0d0c3b68eb70b1a166c8f582bb077e028c0484043851a3adc2618379073e0e6c1d1830d0e3e3c2479d8fb1008634ca3b6d3a70ed91eee3dd905512ea262a3ddca230ae629c23b6c76d001e3adc29f905316ea23446634145830605fc0e881448edb003c74b83430f76232c50e425d9d9e09743b647bb801e12cc74b8a1d0f76109ca324a1d944a28724dcc9b906312886147801a8f773adc38f83a88e97493c18b4097a846025a2fec433281d0a7e2fe829b053e1eec3a591a921e109766998f0904a6097479d8f810b2235e2332c56f0ae22aea31ac56f0ae22882227c44f0cca18d2512c5191d6e017250ecab7158e2dfa50dca250ae629da507c57f052632843d1901d0a21280e13c940088db174423649fb91be029a128ceb91d563b9c12885911d8927e67cd8b1293ef02cc1e049f592fa0ec44b749efa3f64ad42b1499b9b6e343c1288d228ccf27e44cd4015864e00543334443a786110a20ec41d13ea107c4fb4371843e0dc220ec41d083628024f0cb0b010631424e3c24b0e3e13b24e2c1e3142527060ba81770ebd26d605981a09363120480949a383c6276a4cac5c5220d26360f189d488d70ec42354987897e0d224c1cf6111d91d1686187449253062c2b0484b8cee01ec4258a6b005124962b8899891df107463448e18ade179221ad3c30869236e12a8c52919f30ec60d83b1186123260418f5091472e045c184e3171922568fd911b0abd05360f18910829305340a48cd28e971d2c65d48618ae627b2076d1fb01da009c430488986ba43841438e31255522060cd847690ff065c21583bd08f521c6a288c7e90c312fc41a44c7898e0e0497a8d3e8fe31fc42b7857115d115d62ba8c170ae62b82069c0d305651fc657d857318811f9e45187f10fcd1fce2b887f2906f121c64843718b8a4df2076c371256a47ec05a80ec906b3a742af409791a23a7404b4831890e324a408c48d102120869f3847690233d6c7dc474b8e96373a2a5cfdd0a963dda406c08319b1201e771837d1db9159e7b282571e4905360a685668fc333946698cbd234633fa0a6c14f029a378a152cf991d463ddc71f82a51bad1d7e3af87588f8f0fac1f08d3a8f7734a47c9837d1f1505260a48ce48f6715fc6508a6705251d462bf87ba8c57347c6a083eb0c551d2e1be8dc48e3f1e8c18480ac8d471a8c686470f8e1e137c2708fa88e1f3cd426e8f408df33e8c9918d328d473cd41be8f388d3b126466f46778ac2158c03e884a8ceb19d49778d0904ae3c0233acf2d0d463bca2fecd091e2e0df4789458784b63cd47598e571e7a3ce422283348a97152c7f74001805a00ac000454d8bfa34dc7da837d1f4d142660a93b918a90b3e21285ed065e11ea019c5d12721003e0078bb900662e645d285d100ba054e2ee87230dc617aa019c00f00662ebc1a28bc31e3e2e92019c5d100ba2182007c05d001e50442b58b9d26362e7a007c05d001e1424a08400f851a01742a684f32822434c2b588310e361c8c3928839106e2c8432286e30d26078c4398323094611fc1f08a41059e003c3058033021e054c8df81851c6223dc5d04033a1a61c6c322874b006606ea2a6c54d00ba161a2a6c5690a990ab62ee871d0559038e14180e28cbf1efc00d463b8ad62f8231ac56b1591184682a8aac81d738c40a980ea8bdb10944068e308bd7121c95e45878cde177a2aec56d0ad624a2133d0d30e4a1a4c390865f0596438c10e8267029e1d2a27fc71d09fd15362b58ba28a8f0d1422b451d8ad6288228ac05d0e1d14262b6856b157513fe2e185f6894b15b438144598ad62662227c66515a9007600e88108827172475d4129825214721b5c5d50a990da605d8514866b030c19a41e98eca07a21b1c4bd10410cc6198883485a7037c33b42b9804a19d2158c5c917150ab62e285f684c300e484d425f818a098201ec07b0079091ea0588e08477502c252422d8ae2481a106d40b11dd0806a0588da839b0174a0841a580de14220c8c4571f7506362138748821b0ac490240eb830a06da046c4810df1)))) (q (q (ReplayFast.packedGroup 6 0x90412d83f284d73b4c29987a31d6609641358ec08a670fb4769853319e6002c759916f0e1228dc432453389ba0dfc29886f50d561ca211ec57706a239d476984dd098600142998637047a30e41d08ece847b0dec7668ecf203208f40a381611bee3b0c724453389ba001437d852f06f628ca120c4c31da6001426e80130482197437d853319e614bc51bc37906f63b341f880db082d28ce80d8ecc8a67096c1bf85328f4b18b434c844507d61e946bb4891814245f20d7ccb1035e0df4448481593ca258c40a8b4a945b39ac69988091c4e3634073924c8bd72a8455184ad0bd51dce4f28ae707570b2c15442778bb214ec3a086570ee61c5a10ac2770429026604b9483013107f60fe83aa835f06bc74981af1b0a37b21aac3551cfd28a647b906b24c924468e38442860b0c142e045eb952229f454b85eb154517e696f8c0e82cb24b44b78127021617e40b28910944f15e42b69330944b12b4455474f8bb214e49d3874f086d288e2b9840b0fbd1f4e08581270fa5131e2638f0e8083080c0204a1d9242264c83a8a909437088c550415b8b8a056a502c111150d280e5808111134d272e2ec8293201a1b724d4c9a91226088c49149bfa53e0f120acc1590cf526b65ac850b137526a61129440835b06b487349a585be22d21c1c3831941268624b87490b76280c213499da5d60c0a2c5c0b10166162a4c6c42700c10516186814487370e641cd8fba93134ac433349718aee35423fbc02704611cce39988d28f7733f456543718ae20dc2272cdab09ca37223b4c5c50ae208948034751890621ca399c2810401054e47d815325011cc63dd87688d971d44002827d0e661b2c4f685cd21ba2f8416f873115de0b2c53b47518d9609f43998ba28d971b2c3b687510d9610ea3a8c27d0e662ed2365c7f70ae615ac4b8827d0e660b7c36591c70ea22842365c73304fa1b2c58a8b0492e309f4399898d15862fda451c3af04d215923fbc00f0ae61ccc13e87f705da2afa3fbc27d0e662e1a3a8c05d18120b7c39845eb891617aa399c7330eda1d42399c75111460b7c3fb800504fa15a43998a3913e21cc62e690d321ba1c6c164864506320aec0c287308e67228c2b887510fee0014176873303c62b0c57548a38fee27340f18ac317b91cce39989ac90c315bca0847f78ea21fce2b7876d800a50423a8c76d0f7614a4a0886650ea2003a3ddc56f0eda14a4a08476d948215bc21d8a448ed326fc0f18ac3173d169e4d481e315862c92156c5c3055a169c6f2475185da2dfa399ccfd13311b2e43089a0886b130c21a463584ae18d210ac4bd04290d961a283648caf0e8c32b46b98eca2cfa333d2750d7118d61ef8c0080130cfc0044611931223b22f5c41f1e3514262b793ec881337a424a43a98aee352a1c1d02f0ea10d2e31a8a1a857f0eec3fa42b58fee1fcc3b4429f8eca1094472427da74e010a04bc8d10695010e14f8345053e025c78187bf16ea14fc1478043144a16d42de82bf04fa06a618a8190812f0a7c1a2829f012e2894510829516ea16f42da81a905723b444fd41a9a1a606a40e6429f8036025a12ec2df16ba0c620a9c5771eb1025e15a8153144a17342ee87191ffe0e0c04b9411053e448433d4097812e0d0c51285dd0e321b247ff87210de60d1402182df1dde034c13b80290c2209741d4804b0a110ea6624876d18990e0e0a98a250b9a177404b83450752504439086a90ad62f5c14f838318190ea604b8343056a010c0a98a250b9a17741a282df1dde034c13b80290c22504439186e30ad60ea40258a050a1630a21d4ca0b224e21ca12ec25d18310ad65128153012e0d142e685dd0e421bcc38d87250d261c8c37185c31146504415a840907522bcc1b789f0881317ac2044611833e0b3a1d4c56d15d64ee4578425d98c2315c97b8c4e82a7289404b834504ba0bb42e685dd0e461b8c1d4845d0bba1c8c3718153090e21cc4e6445d8242272a1d4c9d117ba142c5e7425d812e289412e9411068a17346a2857314a611744e6425d84ba2894a08425d8086025c1d4825c881315cc56e850b133909761a28eb70812116c03481ef04b9102674b834309661024011813700820c02204c42900520a0418b43a9862a010c25980971d2e0d0c21485cd144a177439186e30e361b4c1a2874b0752109c014870b1a4a04dc0808185081218448738aed14ea11744f546118e421aa438d86d30ae6439c56f8383161d1026204857314e627a422ec2cb21b910264ce914b10e505c661e856b18d9025e2e68a250bba1c8c371871b0b8605c404b85df081211742b5812113cd117609089fc881330f475d8c6c812f05c42e68a250bba1c84354809705da0a545f48bdb17de0e0c5e641718b9a28942ee871b0d82025c0b885df20aa10242b58b4f275a27a2204c1e70a3a28120b8ca2505da41540b8429f97ba15ac5fd425197e215ac5ed417193a2147459b4097812e2894869871b0cfe1b040b89411281e44ac2fe84090b624f7c22c41718f76504204bc09703de3adc14a8069062a117412e409789660a54829809709662dd402082951d6e289422985cd0bba1c6c360861128221eec33382510b36123463386750e6605c47854251944a0a5402184b316ea010416f85cd0bba1c6c360941108a6414c75b829f00ce407c80d80d71052212c51287bb04a2) (ReplayFast.packedGroup 6 0x4bb4281414982ce48cc1978595015a0f040a4822b1f3d05261978167246604e42ca80ad07820f6c05980a3271e043423991b1024601f401486b703e2039465680f7068a40840e7805d02923e7c14687e106aa0bbc00080c703aa01642ff862d0256126472941d5818e0df43e68c5d1cf1073e810924b1f3e0a3452f8bd9098e20dc292883b09320d520e2c1790a9a20520b3c4d9065e3adc1e084b7027211cc8d88eb701461adc123809114c63e7a09cc167027213620b3c4b30e8d04e62ca813882cb2b340ac8aca828b27440ac89ce82730cbc460923300fa04e405680b501460fec167847723ee10b438b82d682730f042598561118248ca091c8031d6e0fc495581e100fa094c20a8229028a048c09c88d10b6e11dc20a84b31d6e066c141818b12524a1c87a4139828a200c1f892ab04a63adc0f084150452048c2db807d09660d141cc839d080e008c1018205045602b449485770b2e0994092813902ce073c0bd8ccf02ca00147af4167900607841298eb707e24aac20a8229028a476c091413985f607540e887d10f2a0ba2091ceb700fa12cc1998415068a0e642e080a7085a11cc10182050456336c05689290b2e04e40e88123038a0a9422380050fa6269a0a2c07d07e2200c75b92ab065e059c1278253073210541a2839d028a45d407790d7016200a438b8125040e080c1ea82d70269051675b84b302890ba64c993f7131505160a288cb05d105162e080fb028a50d2174c20705d1093e12988030732059c75b81e107e24aac20a84b3068a0e7403e824f00c607ec23b424f9d6e093c1018205015a165c44283110f2a202448b424f865e12cc03e947d0052243c0928123040a11cca4689288453024c048822b1311059e129841510063adc1f892ab03c216dc0b383870451059e101824f11a20a4c440816684a7200c75b83f12556078425991f711221cec20b84251c62036c0fd82530406234445980f101ee3db417c8e6684a7200c129859301590c1e22d8610855b051c3ca843f13821d641568f6505fe3992156c005106e14944f2425384a6200c75b83f1255647dc21281e11c620cbc8218ce9082e038406d80d508621cec448935111a222cc12380e501e2116c9188147051a096c131c7870ebe1d643cb80310c4e339a12dca5f000a434c39086a90d49094e401832f07e212cc75b92ab23ee10940f08e3103f6410c114cce90bb5082e10582291a820964687422984c6095c7a5420b9f1e348c12d8f2883f7170481880fd11a107860f0850483eb2d2c4d58b43154e170c9d441e187e24aac238809f03a607642c19033073a0e641a2859f0b2602c475b832f096615849a888c124620abc0e481e1061a39d41248f5f000a297c4d1878683c3060409381911f0234cc1318a2c83bf3c1c6988f391f423edc1298d1a826300fc03a83e52179046e0ef91468137051c0f087ac8133002428c830f00ba001429384b9052615fc04c86dd0a1a082c0fa809b109a2df204dc38903b50266004805d0afe0a4c2e580990236026c42582790ef649ea04dc00900ba14640028a0e8133002402e8519000a283c2db84410afe328414983bb23561e8c28840098626003c2ec8313001e130c004809b02621094026809911d904c62618313001e04c404d926d045207ec10a898d084e1f8c19241fb89860c4c3fb809b045249b446981fb20a1026615c84250c0a49b404b88b5120a234404c90471df6145c2cd92eb176508a618990d30e361ba491094110ade2f920fdc185282215a42b78229237a313a098c2ad062a130c93680090626003c3c681310c0a110422d853d0d720cfc9e6823111a610a447281fb0a020c1a156c3130137130c51c94108013047408d8313001e130c21e8325062a026c302823111a207ec21e8313001e047426183150c0a002421f853d0b320d2419686f909ee0ab20fdc00f09b63c340fd81b9133907ee7e18faf07d23dac73e81fb03ce33f4335409b823a0c5421f858d1f75002608e909300d2026c00443259dde2692189c293064a0a0425c8edb0626176416f8b7a864b0c4c650832f0bb212e476d8325085201141fc43258bb212e476d857f070612e440e832486271244149857f0f661e8c2888a0f092e0c4c283c3891f75124629e84c3104632821fcc53d03ea176450743f38a721eca168d1ed0b7a00da135c3af08d108f6112917e81eb02fc68140c59da60dfc0028eb70966130c0628ec101ea14dc297825b09b6010475940f5847a0b04769837f0092156c75f8eb7061e0cbc21486f50df6425430482411d66492c283921321be362c32a84ed11e203ec07a86128483138474740c5847a156c75f8eb71da60c3c19780050986031413185370dea1bdc84a867921020b44759828d09da3784014423d9d6e150c2618ed31daa02b48f582411d920fb426e826b000a08f4679837f0afa14cc2974241a3d60cbc75b80ad040a12cc769830f048210a41f94241a3d60fe419780ad1daa12cc2618ed3092209043d1933684830e1c1c68cf304821682248c5431fee22542488eb306f20e3476684df19e60f8c2be825b0a6214ce37b8708848347ac1978eb7015a08142598ed3061e48cc46582411d920fe41f9907b226a47ac59583891d9d0fce1fc87830bb2029c9554241a3d602b476a8eb70a86130c769835106fe09ac73a924b1d66)) (q (ReplayFast.packedGroup 6 0x303c1198ca311fe318c2b581a118fa171c39586d1035e327c00d87bf057239a464d41af9946318c0d08c7d0c2e286c5bc41a19946318c2b584f3193e171439586d1035e4b6c1348ca318c606bc60781c50342326a0e2d28b181d06be60783af07623a2c64d41a1a5be2f1a0b3c5c7278905962e48b7882c7061492c415989ae0d3a0a4c9c902222ec20a2c48723fa19ea0a0c24702820dfc1bd8cf882833b5c1c08cf4827f280c55a4139a1ea2882092c879024a21b49868ab4826b151c22d4125953a21b458b41238bca4f442ef40d1a89a0bb2062cb45179e2e4c16f8c2b000a304c06286150bba1c6c2099411185215cc8e38adc818b034461280c50aee15fc6148c2b0b9a017400785dd0e361bfc695826924062f3a068c53901a22b744568122821b17640864123972617644418bcf021b072c16f918e81a32e4c146874e818b03446508293205e031429c8b2b1cea1e8a062c0c501a329946148b4501a230942548569044630ac02e931281a303442ec84b10a724e9c286850f042e20ac11b85a1059230ac02e90e481a3003c61540c594ca30ac61280c515ba352c5e740c58a5233f45a240b7800214fc05b827d17b2000429f80b704fa2d2c2e4801b13ca306c1d780c527522b9a062c32f05da10ba05bc4d7000101fe8d887f480d7278c2b589dc806b140ca08400182460cbc00083c5077e3adc05a80a307fa393c96a85a080030cbc09180010b420ff42ac83c109b215fc020812300021684035832f0ed60ff41e0857f00fe00d410085771c6211fc1a28b7d17122e342908ddc80d7048c00085a1065e1dac1008035068e0c3405b8fbb1e7601ac7c040b7874204d2035c259147900d603f8123000216842ac832f07fa0f042bf876b0aee02dc035807d08520f0401a831511d101ae09180010b4215dc1fe8559065e1dac1e0857f00fe02dc3c182011c620d1441490e10036116c035810c816f136403e832f0f0610a4100821707820ebc05b8e31068a11fc41490e10be6019c04893b1021a10fc06281af0c46276a062c1f50b92188c60d877314dd02de1a380350b6e0e3a01ac4770b8211fc41490e10b9600d40e48f9d012500d67c193b10c4602dc01a8573266101fe1978123000216843b5807f056e0ff41e0857f0ab21364062878323620804068834500360c1c7fd8de103420a1c04f8067021a0494263825b0f2e082c3c383eb017a0c84156410d8b660492068c201056e16842bb80d080ff048c00085a1065e0ff41e0855909b211cc0fd80c50b9646c43b58201042e15dc11480b9019e01fc1a2810d166a2d042718b36821b03447ce814525f22fa46a88bf281a33e0c08680d102c904365fe800d05f903469bf857317b605645ee407f824616842ac84d901a201fc19783fd078215fc3c191b1030a1dac10082170a8615dc00d80951ff60a3466e810d024b217c3c38a50821b131c09289db021a4772092c1390bc21c6c32291be821b0494086413994be078c3c34125800a178438d87210cfe1aa437982eb0d4a16bc16d820b09d218ac1ab81fd0acd043641b80050d1e2fe2062c1230002168419783fd0782156426c847303f616842bf85da80030cbc03e8139236211cc0b380010962239483d80c50afe43f41498b2b274200f2062c3c107fa204a000c167027246c4197807d00024ac40cb923300063e7c1e084b30b2a158205bcb0b02b22c0201acc4702b23142006cad70ae62f9a001c22b005100060a481672496085c09c91b1065e048c03e80010456083416a82ab00524b947fd8595255203f4056938f00060c2c2e5800d00ba177c2ee871b0cfe1b0401a81e70ad6260a01ac2eb0b6210cc128400d93b62d0497c8bf280070c34007800320420712001d2fb021638b2000c1670272000432c8de1034100060a481672496043409c91b1024601f49d0819d024a1fd42f882bf096646a405b8d7d23ee234483180b906f200f40fb80c500020c540a3817b104a000c0e785ff0cc218b484a800d1d8604fc3d28e0d006a38d209fce411c2e38cc1208e10801b003409f849904de397a09fce7f1cba39cc1208e58801b394c7228e470482392a001c003001a338c34e8cd4801b003469f8d491a3a0f7c17f400d8f8e3b0c318800d1a261264677400d801a1f348cd400d888a0032001ccbf19a2334c6628ccb09c20502000d2fb0f56184c1bc8001039e180c89a800303aa07842c3849907c21d548cd8eb2818b23440fb813f028e132c4128163241a1eac00081d503c212640628ec883c33cf47df91931f49075679c8fa123263ed20e7c00100b105260b3810d042e04e423991b1030a0b24197812300fa0ebc0a488cb27424794106819d11be00a41a285c10fea081481089ef23521584831857703aa04fc0f0810302ae073a0f0c3af0882058c2ed854d03ea172410181e31d92031467941d5a3ca07540f084c7040e093c9bf848710b5093e55a89bb135a2d640f186df081632ac1e342078b9617242a6830d040e093c0f189a7140e288c4f9424f800a1264a088f731ba60a5c1aa4247900e33fa103c5c926aa0c8c346868b0d223ffc3718703040e15cc33d8c50840f2bd428589a683c3172c0fa85c90406078c0f0935515cd080e28182fd13bd07869aa83230d1a1724381857318350756081843f039f16cc0fa85c905e21a14343864b0bca) (q (ReplayFast.packedGroup 6 0x4c02386a32536368a009cf3d07ea001c0098416811f3cf48238f350056017c705808f1a1a00b406180590bfe014479b83e5007e01d4372408f800e004c033404780be382c0d98046800f0de40288f37208e3cd419383e5007e017c705802b00260e641d0839f1e72343479f80cb005a016400385ff0c7a1a641b0870f1a063c8c40581d7229a3a62028cf3b00be382c015808f1b46036c79a80511e72011c06081b303623acc74c81731a1a1a8c0e785ff0126395c3d280d4812703dc0f6405180a23cea047c32f1e76017c705802b002602440d5808f1a1a00b4077837907323ce406380590c021894049834d0862114408a80e701d202e2049cf3b01de0e7c0098093115a23440708f3b01de0e7c06d8f3f002602441fd83fd1e7a4ac438785110279038679d80ef073e004c04988ad11a200ac02f8e0b011e3434016837907323ce406380590bfe024419792ab07824ac40ca80e081df004c048832f068e13cc411408f8026023c79d40e18a8606ac74c805f0026071c0c3827522f63c8a06fc8cb0639035632d8f3c808f3cec0238013011f0e8403340479e72017c7058031005634340238655011e17fc1e58f3701b63cd406f8f3d2362211c74c845f01a9037e01584990f4a3acc0678e5681b70e2481740479e7234341bc86a307023cfc83b84f909de0cb4229845b0872011c2e040d580be382c0d880e90bfe18e40c440cf819e057479d40cf83a2004c0f940af9cae017c80c882b02fa3cd40578db88143004c2c183b91b8501461f8801300a1023e32a80bb2305017e02f80cf07323cea02fcf3b019e017c1c48f3480bf02840b48eb302ae395c0b68d0d00723ce406580cf06f20f7c19a84451e7a0e7c0478e9900e242f4003cf3f06a2343401590b90c06195402c805f1b46001c3ca87a10e0e1c3c16090de811f34340678379005646c479b81310c06195402f8da30f2a1e840e0808e8143028422b40578a82167402b40cfa766028621f8f3a805700ac79d40878b1e3d02042c37f009320ac79a402b810a021c7a0802b1e72012475981470bce0b4c79e408780563ce40248eb307ee1cea042c02b07323ce2015c0491d66051c0f7802b00923acc0a380130386382c0428d0d02961e9c72b4085a1f200ae0248eb3010a074c79e802b0b2a179c7a04085805601243208eb280573cec00981472126343420380491d66035472b81d100560de41c086a31e7e0cb40508373028623a481e402b819e06ac6d18013028e424c686802b1e4e02147768271228e43ac46e4085819e06ac6d18013028e424c686802b1e4e03040438f37065e038406d8601217e0da406f8084810f033c0d58da30026051c8498d0d00560f2c1ee808681ab033c0d58da30026051c8498d0d00563c9c060814b1c16035479f87950702237430090bf228e0da40428eed01bf3c8c14690f481ab10fc6d18407073e037c35180d5069d037e68680391e4e01bc099870d1e823bb413887c881ab3c9c6d184d71dda09c415d8956819f051c02481ef1d65021e06086bd010d02e606a8e568093012468681470026424a024c04903ba3cec0a78e0b072e03bc0a387048147126479c40a181f207b202bc4d704e1004e41480131e6a028c8d58f3a8027027c05080a300ae3ce479e84991d6622346d180d71a1a00ac06e8f271e76033c05c8f3700260cbc06f875b0cd209c4070c4d7073e0d2206fcf27051a0a641488eed1e464c1c72640b980ae3ce424c8eb301ba3c9c04f80a1014622346d180d71a1a0f840678327079602e4208860f0c1642e434a812f09020eca05cc0571e720f2c06780b901420a3414c82911dda3c8c8e285430769004e06e8f2701ae3434037803f00ae3ce41f080cf0172028c06f8f23065e4aac1e085430cc60a44197803f04da48440fb80131dda234421680f52172180c1af80db088a46640a88e5681bf0cbc3b540db8cd20e9a06ac7891d31033e79d80cf014646aa067c37900ae3ce405c86a31e6a036406780d7007e0f7c1bd8f271b463acc79f806f0ca6036c1e58f37065e03541a3843f1c15036e69e8e0b02da413206ac3491a72135c776405780ae164c7a040579e7620ac79a83ed01c23c9c06d8d0d007203546d1802b00de037c75980b9013e0e6491186190c0642fc08d815904c2015c0a383970e6a382a0acc66909ae0d24117828d19ce382c21f8158823701bc68680390c3242fc0158f2704e23bb408d8260839313b4a1441af8a7e006a0d0c1970be9059611589fa802b00fc03a80148103303c0d08a17010231f40f18b7903921884a2a8bc6810306bc14681a1142e303c47c8c6303c605940fa8c9f0ade17943268bc7256e0b7c6d78185062e328c8df826901024b6c10986890bce41a20fac16518c607240fa8345187107d620581f48393318c0d78c0f0ad6072465141f58342285c0f1883720d107860ba81ee83ab0ac40e2c1bb0c8e192c9c5905f0d220bc414d8322835f2a8458d81a1142e0dbc58d8b79043a0b2c0d08a170d1a19b44068c6283432de40d781a103aa2c6c0e2826921ea0a5464f876905962a820e2c1d51636071464d84830b9206847278c9f0ae208940f0872b0bca15dc36886870ac60bac1d793f283c317242b882250bca4f4499841d5981e06840e4cdaf178d07162fc8bc6835f006c64f8b79154204a43938c628343) (ReplayFast.packedGroup 6 0x3c4d08f1f174225140f28886852f199421d429596fe15bc14a93af166d0a5678f8b7e85230a44294829514e63ff438d86c10a52415453842958a52170c2b7935f272629fa148c86128a62aec5bf94111642003c39881a121a61c6c148934905b22e7c5598ba0852319bc00785c3098a471c16c8715173e106c5ce428b830a0ebc168428786a61aba03dc07b01bd09d68e0878484df078c4f942318462032601384c104f209b2061c0c3019234b2136c5610e5e1592135c1e31325042e0858df6829b07940a64265861e01f44348fae84b7129c28f837084af11bc9b5844084a70f043ff424f80ba170c670423d8ade056c34685e706462854834422983c62642105c6871cd906b60d6875683b7017c0ed405992a6256c127823d0e461b8c02c848704521a3c4ac857723d6254400092bd0a7e082a02cc955049e016411e424f92b600144a04247800247aa11ed0d312b508de2d580050bb908be02f845a845308bc2b58951046e08bc2b58569045219fc2a1805d0aba1b2c4b487611216085c115805721a64eb4175871912ca251416c8fff084e484c4b5857927b223ec23f87eb12cd08de117856b0ad2150c02e823d046625a43b0801b09e61efc11b896521a60b9c4b3824189064f5211ec22f0ad6254211bc2b928121efa117c8bd045317342a1805d25fd082e4a18963000a080c11481670416258400d85cd1212253c86e82cb045d08a64b1823d046e08a402b423d8a52080a11bd0d30e361ba433f8e7100ad08be6d789268453088c101420b92c6170c2a1805d21a61c6c75d895c840f1ba41118cb2840724848ec871b00ae24649bf8917123615cc20989131b5e247a0fec5d10bba1c8c37191f30d1e121c2bd9387093507de36386c50d82193438986df051507d62128e8b23ca065c19793d30bea5092043ce97010d072618481c88183030491341f38ae208f20f6c2e3154907761fd82be83a33b6c49441cf8ae641720e3c4bd168d01ee03d871e838705bc4e041c18966261a0d9c5d906c906c64c486b6812f49d404b41898ae60f620c3ca310312085c530818714da15ac537805d02450626530818714de003c13e87f302cd061e5308a6f030e085c13e81670ade170c51f90d902d1061e5188a6f14c2061c51f81230ae6287c6d78a50830f061c53741238b86048a0c3c005147d05ce0b38173173605f626b827c82e7059c51f8b9b00360c342e6800f137a3adc3d981e3172e3bc4291800721ba3b4c12b87531a6d05a600290d282cf2e5461b80050b9a059c2ba85de82cf2e545e982df238e30dc27b876c806f12cc01b8e9b11a105766508539000105662b5926282af175c292932e82a34ef445193a8829f09ac8f54087810e03420a1c4e51bb504ce4f08a0681eb2dc407a8b6a825f088c54b40f581ea2d6206ac5430b9225f406a841f1361017e228805f068a25fc097856f12dd04be228805f068a25fc02b811b025b088c490411b8b92133a04cc4a91329017e02f8345000a114408d89490a3602644a5411b80be0d1400284510e62252202fc34508a2017c4bb811b21a604b44aa92df05be012c4bd412da1a61c8c371890d23e5046e02f8451068a252202fc45100be17344a2856f2712015a02fc05f21a6114408d80990e36056c4b6896b0ad2193a08dd0d30e361ba436582171dc2056c4b6405fa1a6114402c84c308a236bc15a937e80b31c6c0ad895080af016449a805f00ae0d1449d405f80ae24ec00d893f126617348f1850b120d016649b893f09c624e202bc05f00b2015a08ac763237d017e49f851503cd015e491893f0b9a017c08a85190a36015c49e4115927e173449185710bbd03d644581e681df2ad4580813f02cd038621291ee81b704440b340d593ea2602067c8bb0f2102fe16f89b881770524597408596b202145b840b98ae617da028c99300a2266a057c70f08a9028e0408a9106b229ba050cf8f1e9639e476e90ff1a81011e4d4804681271754243841b0b8e4e543ea87df0e264cc406586cf07c61f04225408f817a02fc7634087896600dc1158e9b077a00a2042c32903cd017e0f38551122901664978daf1261015e650800100b2015c11a4059862a24549d3893b0a523c344d48057837a24c2028ca0706b22792024c05d0675011e495893b043a247201cc5c90a9100b647292a68057003c5c640139eaa13847e740079e76004c1c480068027001c196904327563d0400383ff0bce3cf2003c0071d66033c72b80131e723cd40038eb30072368c0168f3b0176017c70580e700a23cdc1f2807500560e64050812c8073004c79c80071d66194479d83990e760fdc2cc85111e7e006c0944013800e3acc00980c7005b34340b98f3a8027101c02f8e0b00a23cdc79a83e5007e001c759807500563cec0b98d0d0d4600b483e8058800f001c051801306f2014479b800707ce01d402f8e0b0056406c686802d0186021479f882b00723cd419382610262120485c836709b6015a01cc00710563cd424380511e6e0c9c009901b1a1a021479f80c30072001c1f380750262186485c86ad06ce0edc2bc808680273cec0098047113e3432023c0511e6e001c02f8e0b005600e401680c300b248ec2ff4013800e017c705802b1cae004c686802d018601642ff87a50091004e79d839903ba02bc06240079e763cf48238007011e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ab485f903f01820b7c0dc8d031ed503061a2853b09621764909812b111e1d1403b845f1b7e0ecc2088083018104ae07280fb28fa39bc715814b025500b629d84b102aa002c69b8245038e0de42ec8e970b120d04199802d111e029c07d80ff28fa0efc1368e6f1d3e38ac6ab90f702960a343888dbe82c314ec28341578a76141c73a414f8a122f2a0a6c0d70f2904b602d8057000a3eea08fc5710715036657c945318e102f64e993ad17d500c602680bd0062122413040d780d23eec03380d71da6036494d8dbf02c205b47378e2b23463e146df828d053249e487a8f0c811f281451d40738e72378412940599f060d1466b405792de01cc4be80591302015c2e4856b07621c4c36c8ff512f1016602c807312de015c2e4808f052632842bf81bd04d2407449685730bca19cc08f897f045a248208fd0172685023e02c896f0102023c2b9892d1b5e2532047c05900ae17242fb905f0dd6023c02b8203023e25fc093c51f2401047e0688056811f015c2e4807312fa1794339896f0bee417c2a1892d023e080ca27821d27be0b2c04783ab05ba0b6c31f82a2823f24b402b85c90bee1bac0f9897e8217179438986870db21a0c18c40d5862a030a039c05900ae17243bc896f00e6035449685730bca1a4c06f814d21c6248206fc197046621fc259813901bd035602c80730ef2021c1568087062a253406192b70fd608bc12b407380b225bc02b85c912fe15bc06a892d00e61c0c2fb86df08c6088c50e407380ae068403940d592fe25bc02b82250ade172423180b88187049c0f7814d0215023e2e9872b144e4cc436889810aee053a03ad29502b101ce4b7897f130201d4039897280eb25fc4c08569130225e411780d511da0b3c078811f032e0162039c12d0c2d01c65ac8b5b137501be061808f1b2901b6244857b1bb901360e7804d0e3605a40e7804d0e3601b2026c04d039e05a402681cf00db0b042f0404d809a01b403886450fb2073ca29827509e6207a026c06f00da1b4c322804d039e09d40d088170516206a037c80500db01d40e780710e321b2439086f30cfe01b442b806f0fba01cc17585af0b620b6441980050eba218c437827d04561ef4213921307a60d1442790710bce055a039c075039e085c13e886f04461ef2037c66d039e01bc0398607054e21bc10b827c80eb0adc0e780710d6619b403a806f00e60a6c13e82bf0c0e1f942b783d6857f1acc03a806f0fde0b34450429b8cfe19b4026806d042e0bac16c82d305a20d0c16b829b0e66025214dc1cf000a135c1a28343009a01d403782bf1b9a375c6df902f1cea0a6c17c844c85af20e415387da85a7073c33f82eb0b5e19b4374806f00e6181c26680050fb50b463f782a711410ade026867f039e0adc0d082b10d950ade02691c70b7a50ba068c0d10563085c17582a185b2471a038c2b111320ac4150807500e21b4c8da8645009a01bc44e880f239e215c0d0879285430b4415b87e5042e19b4037807305420b2c3e142d1914219b403780730fca181c93e87b4856f09f40e742b1839e170c16882d305620adc13e83c70fdd0ade03a80710da646d4336864500de085c15387ed0fb2473c3ed87dd25be1e02158c07500e21b4c16991b5056e085c15842b7809a073c13e86cb11b2068443742b18c8a01341588801056e2114a26883285630ac40268daf10090ac60e782d300ea01c436991b50cfe1914026806f279e473c17582d90562236443781a10f3d0ac6026806d045636bc02c82b10f1e045c447801a85a719b402681cf116e09f410b82a70fd220f46d7885c854f01bc03982a685a3073c2b784fe809b0b4416988a9039e003c02e86b1117e434c38d86450da647047f887a9084a013443a42d385a2073c02e870111490b460e7800f05a201c40b4871b10ea1b4c322807523c2470447192df0f510b460e7805d0e02073c00782d107a6170c16988a102d215ac86c42d3839e003c2ec805d00ea01bc03984b1274e14e437782d705be0b4c4df8f711b9a0abc8e242d7839e017403a8073212200047b842d3896214e49d381cf001e176402e806d00ea01cc16f90c3014e10bc1028f7085a301d403985568583073c2e88840857f01d403780731b9a1dac6da42b18da601c403a82b110b90ade038806f0f16473c41e42b1a36a219a152c5c511c1073e15887af00e2470432186d1039e0afc47541cf85621ebc8e086490dfa193403a8073115e0adc47a81cf120615ac15241cf915e21ec32486b505621ebc03a8087039e1fea15bc2b10f5e4704457864b0b8a15bc38942b190f60ac448182b70ff636bc42442b1905a0ac447585c905821b64389856b115d0b0603882bfa1ce235a15bc82d056223ac038807500de01cc3eb91e10596087433842b190f64b7c42442ad8572197a152c5550b46179214dc3d300de01cc14d82a51b3e369445c84dd1b590a6e1e9829b00de01cc6da88b902850a9603784df09c2372c2ad87cc853701d40378dc11b4d0a5e0f288f68523130c007829105360a943f1915b052e123c5be42a58536514c148848f15710a6ea298abb0522003c26187e322b62dfc14bc8d110a10a565998aa903422d42145d1bd05163fd2148c00f0e62514c14882950c360a5c5cf8abd0ade26844a381e5164a3d343b88632852f1cc40078291052a213430d82970e62) (ReplayFast.packedGroup 6 0x12ec2d04007861a001c00784db0a2215dc25d806b149e1e5412c875320363dfa035c00701ae3e147d387951a6e18d40a28a90803b014400a8065003241dc00e800f00d60d0c18684530e860202035d40b0032136446088cb000603fca32401d85be3bbc00c801520ee014403284d9115a0a3495b831700360aac157801d269e02fc18085cb00d6000c07880e5062a051c00e90530862263c0f0817704c602340c3805d0bba0284177871b282a04f41ac8a7308262a3a035c02515c6068a032c019115a019412582df0e95019600c80650f460c5c100832d0a25019600c88ad1dde0b7c2ec921309ea23c200ac341002a502c46082010f7e232c07f924f24261e8a00ac019115a005400ed3a1012d0056032801900a2005427d8345003a01ac2ec80be80d7003c1868810803b46ac1d0851102aa1654007830d0f2a00744c940658032502c1b64015803222b400a940b11110056028801906821364456940b11820804106823b0f7e232c13982ab01fe06642e082830bb6168418092ad002901462da84b500a212c42dd85bd062e09cc032820f00d60c648a787bf033e02fc078834501023d6c1868f83010a0524714406580a216f418b8273096212d42da85bb041e0194035c00f041a02fa032c019115a02041b9823b041a0c2c7ad830d1776517c5cd40518b7a0c648a781648093114c3964033818a2f647fe80490e4601ac3718120806300c422e80c4806300c44e6812117b900c695e850b090e274200cc4d7003100761358a87152e023c51440198a7e14e42cc858d0b360acc00d82bb249e4a6c13e90770102014400c801d04e207840f1823e803b134c13580a303be078476b40198cea080a00ac57704560a34935858d00620b7c00a84310686109c246800324260c540728137023200745e887b7028e0d141ed858106ba0fdc033809104c6061c2f58141098e00141148321027a01bc0198e6501f63cc200ac03124d608ac9d88daf002a007430e87bf02190056018858d062a36bc04885930456085c14680b30b0a0d745e880150032068c95b4019880610042c28577026e414c00c92f9282a01940b781c305de00142f54065875a05ac032801983d60062032d2f9282a02ac71b4019883a10cc35f86c51ffe1c8c0b4801880631634935822b051a0c540a380bd08620d141a18427091a4eac033842900061c2c9d8809101ca04dc080859300ca493c9548263030e0504263826b027a00140188a56817b15dc09181690e323ffc0bf88fb017905fe0028ddd09062ce2091cb4113b630145f9821702221dd4178410582463224040827d042e2d9c2e48c4d020a05fc5fc8daf191e15ac2fb41719d3609ec8b6871723ed048e091808102d21c6c33f8b67020a2a346fc82230ad20bac5fc82a1191d048e1488080820b2d9c0828c89160e02042b881ce820b2c1c0408b67189a09f42b98217176e00140914015802a1c6c0b482df020905960c9865e820b471c18b82691f06311c0408c7f10e215ac5124015a56e094c0b88197033e480c134821505be471c777821702ca172c1168169000a1c8439186f30dc6005462289fd0f7e142c60f401588be1bfc33f86bb169a29c462189e726f212b41f782390af2155c082810f002a139a129c27d05be471c116417185be471c11681690b861c0c0b8804b12bd08b65b085c9188e3aec63f4215845a2d8416f9213042a12c42ec86ff0cfe3bbc053918f0e8a1d0407f82171cda0b7c8e3822d063a09a46238c7f02b231d208fc225023d09161ac85ce846f017429280808063209c421835900623722101c0a309a63f22046ca9715462a4453e80a3011907ce0f9823525be1b2a0f9c0cf0962176416f85c103e6080c7778215084d07ce0f9874f045b033c25885d905be170420c81f302d21c6c36080051dde0854053853908a612342198c671fd508561158214819f08b4067411397b614744e640cfa67a080c9d3822b0962072c0f9811302d21c6c33f85d90d82001417582f10b620b6406780a70a72114c2468feb086652020e5c1f30e9e072c0028e9710ee1aec42c41cb84fa08ac0e5422d83e6006a101c74f03e712c40f9811304fa08ac1a281690e3619fc10b82eb05b216c42ec86c10b861c0c0ae843302e2094477780a7219e257a0fecbdb09c62f720f9c1f304fa43d414941f3868a044c0b4871b0cfe09f410b82eb0b5616c436085fd2711044e08983450962044c13e85d9000a14e41a18437053e50542468feb1f7e0bcc22641138a72044c0008ca08227001425885390dde17640f381f31aa215dc0008e7506c6143c8ae811307124ae42a541f3800a1aec5a741ef85be3bbc1068027014d073e6fc8a8c837306e45f641c7846a1b2a0dcc7bb166905fe82f871d046e0baa026c04d03f9024e026809282db01349504161809a097a0abc04d0749052e026908e8257013431740fb809a3322063c04d18b90306026861e811301342f7402d809a41fa008c5d9005a0c3c29d808909620d0421481c7060a0042044c02d061e1764258800507121d0432b83410852484c0638089060500b6258828f073612c429d816102aa002c0168fa7038e055c06083ac805b058429d802d1d6d031e07d947d101205fc02b40c18a76002c69b83991f6a03047d783fd22d5030606383df0a7600fc1bc84db10320c9c34d869f2172)) (q (ReplayFast.packedGroup 6 0x142c8f98c48812327ac4cf8a231401023e02885cd010a023c4f593890ae6267c6d789c2811f4eb45d5876d1b5e364a028c08500a2023c003800f02d21c6c2f4809116220f1c62b40918986003c0b4871b0bd2129403a408f801e05a438d8c0308262f7a028c00f02d21c6c2f4870300ba023c2b48a0b03c6449c028408f801e05a439186e31412078c9b740858bd22ce4047800f03ce05a438d8703010a15a40038b6c811f26cc0f18b39164e05a43928693064636bc55782cb146902363988bbc81170c5c18d82d9030a0454175408583ce15b4557407b8ad20b1a03ac54300ba50442b58aed17be001c6294073924a27b2037c8db04aa15c457640678f463812032c07524b100e6212803a806b00e401a80650b86019c0b4871b09aa1c0a033c039006a003a032c03900ca059c01a85c3002a001c0b4871b0e06019c2b58bca80cf001c5eb4065807200d400781690e36130c2e184f70e0500d601a816700720a4401c803502d21c7438d800502ce170c03285f70ade2d0c6d7814e80cb15d4a0840358072019400281690e4a1a4c033828d0036061c1b7803480cf01940338aa71b5e2cc2033c01b0072019c4cb8b150189019e00d8039018a019c032803902d21c6c33f80d080cf217c5614065898605ca01ccb9b169617245ec82df007230c4449806513ca078c033806f02ce120c8e38c3b0ad24adc2f287130e5641a40c286930db216a48f083230762055a037cbd9173601ae16f91c7000d019e5738065169617240c3821d0ee6306a032c03918622e6c5a585c917b20b7c0328ae70036120c0b38571044a042a032cb4b17b201940de944d0252059c0c387271835019601c8c31169617245ec8c3b000e059c2b484830e261b64467803918623fcc0624037803222b401b801480732d2c01c889700ca2f640cb823310fe01ea032c03915ce061c10e89e50b920eac60d403996962f640328067032e00e442a40679876306c2b585c913ca17dc36183cd18421fac01cc03905be2e6a032cc1b010e059c2b781bd010247e43768127030d00e660d847f238e0f5461d89e50ad600e45a5402d819a00b202dc2e50d4101660bb80d680a73f747f584611d45014682b849c8093109439c8de100e626d42f640338272393a015c0011e6500762e1800f02d21c742fb800b000e00540b487230dc61c647ff85c3003a072c09d802b17f604844ec402b8ad606fc3a6400b800e00ac003800b168217245fe90d105f900ae608856b17cd00760b4827d0e36085c33f8703003a079c2b58b32803b0174178831f0ad6044a005c0150026001c00c88ad09624e9c06785d9042e00ac18a800b02aa143c21b838d071216141a2916b006602f400e85bf066601e423e403386f2051c00c84b10dde0a340d5803300ee0c3ca09403391aa09da005c019115a001c009801500560c542ec84b10dde4e9c00582f300660de427d834522d601240289275055901462e087451e22022c0714049828e001c00a80cf00264e9c10b801909621764456828d003a3d6c05e8e75072620ac8d58210806700ac17b82f3274e002c18a81470962085c2ec80cf003600747ad8bd9006606cc229897502f618a41ae82c2806717041988e871aa6390452f80e700a6031c1ed915f07863f541f28fde803b029c022801c8057176406793a7002210dc00d800b00563efc7ad8bd90bce3f0c3e2854d1006474c8eb402b80221764258830f0366030c22989750486029c4084015800e00aa009c48d000e00644568013016207640eb8015001e033c1248cdb000211ea00ac48d002602940038019115a005401984b1014e17645c64033802602cc052803306ea45c401287be80670064009858b0166020445680b1049212340ec81d7015e0c3466d916b08f5004e00a8007003222b4246887d092a141405a83ff08064d0c1568249002616ec2da88211ff60c2c01540138032141424a84030b4222b400380b507fe4d0c124848d10fa0ab41fd80511052005414684d9014e085c86f80630b96176c4108dff030a3fec019834500b2012404088c500b6004c0328be68027004c26f84dd1e8901961e483cb0bca19348df89da80b70d5441d8143079609ba024c05d282201240f3856b03f9012602e941126f207f42b5831e8067019c019803182d21c8c371803080672f640a08a5f04de08dc2058354803b20bc46392f90f61005643e882900a20054849801d062a001c00c8135025a016c4a0401d8b7a16e419b401580a212344148019000e005400e8067009207648b48505055a1534019404983023c140bc401d8f7e03cc07c92fa802b0054199830c802b019c156830d05ea10a41a18048800f007400c800710fa12340288065002a01ac037840908060ab418a80af0102017476981911f76026c117406f800e123400e8019115a21f42de82df05ce136400788d10006041c1a180d4803b001c00e805183a620a4246887d055a07c200ec007091a007443e87bf05ce10b40cf8de910410076003801d01520142035ced90a22100c2044051800e123441483b90032038400e81dd0806494c2d0847b2042067c46f819f003213640018343204e01242298183241a0bec0f7401d891a03848b58448802b00641ff8495081202942dc82e70f7e10dc83b40078032014426c801500ca007421b85b90bb2001c19693ab22ca) (q (ReplayFast.packedGroup 6 0x153a04ec7191ffe1c6c36980a30149012e0258009013a284402e90d30e461b8c0908c8a8147122c7f985452791028639186e3001204845fb409d813a017486987230dc61c6c09080090b863aec625409d80964efc9bf407b80122b441338b3a8097003c03d816905be028c38e800900964fd462583b1191501ee00781690e36170c38180090c763022026c04d00f602740508087810e001a050c04d013a01ec003805109063bf43dc409d809a09f462d807a80ff1d44028404d801229dc03d8a49000a50441a5856b009901ee0048a5900f601fc00a8169130a1c8c37180350a16294a03fc07b068a28bc4c293ad14a901ee13e821709e628bc03d90d30e3619fc3608eb514a901ee0028a3c809b36bc54d4043806608ca004c29102d21c6c0ad80431666010c050809d17ba434c39186e3090e21cc4e6800917c601b4429871b0dd2128406090850eee3a3471282450099010e02180a1013a003c03f82df21a61c8c371871b0dfe1b4c37492b7062e061413480a71dc201ec69582170bce1b2c0048197020a3bdc02840a7989e439c243805110e63a2c4f8407f80fe4ada021c0431b5e0a42050c0050521027614880a7014202ac0538217000a05a438d86e9013a3b8402180b11d1a0b7c8e381e681632ccc057c005022502ae00281690e361ba410b809d01563a3459940ab808600140b4871b0dd20274770828d05be02ac0f38241052902ae16f81690e3619fc17585b125be014424193a28153068402840a7800a504402186cb014e15a42b7845f051a02ac054829503cd02ae53d81a114a502a60b4871b000a081a053c1690e3a170c028876d0f96029c2e181690e3a1f2c38d80051666081c52940a78ad2010c0b482df1b5e120c9ea8c44814305a438d800502b62d341038a7080e7439c0284043a8a6010c039815b159101ce26180a10522514c83c80a70ade05a439186e300e60ad483a8aea814f41e405084c3056a029c028829102d21c8c3718296814f4b7c14840a58e321b247ff871b0da64f24245841f06d641c41438ff28143028426181c68143029405084c3052200143f89410814b04740fa829102d21c7402882df28a6170c2fb856f00962baa050c0a10e620014a2986b113324eb455440a185220284051d2df00a1028614882df048205a204ec56f09a1025e04e834500be170c2fb80970569027606481da812f014439f86d523a210642dd81528067037c01940919cee26ea033cc0b00ce27145e282df191a2ddc04e8091012e1df204ec5c9272902460338a130122244458b40979426044463d810f0212040c14681e3012e19f434286d10c961b8c04e8051035a323204ec97f11e623b42288c8d093a128c01a847f090a102c20780ea812f302c22182b105d9024614e81c480cf302c5e282df25be0c64028818519ae323487386d90e261df46058067088502362e4872a80cf36bc5e240438e3605a41484015811605f4045801507e6003a00ac08b002a010c00790f51c9e0c3403140158116005400c830d1d6e0fcc01b89c7000245b41558a3d00ce0532045c29100eb00d45da8ffd0e461b8c24392bd174501be5da800f1aa20ea45c34067806a019c290828880cf00d427e80808023014400880638966018c000855e80c7019c75b8e970b0200048b6820500c6223c23d847503361252033c067115a00046ab406781c2019c468866700de1122033c0e10966019c23a8eb708ee07ec2ed80e100ce11dc03a80f7060101d675b84b3008101be1dd809c80cf03840008e9723d611ec0cd88290315004602880110966019c1a1829f0f65019e8fb8ca0802300441a080511d6e3a5c0338ce9052608140318029048e156c19c80fd08f5019e0e4806680a301d4028808d00de003c045828d00662ef2045c07500de2ef4045808d00de003c028944d1709022e03a808d00de003c0288033161901d6046829100df01bc03a856d012d01d6037808d012e15a403a406f811601bc567808d011601bc02880910066514c5ff4091980601be045805104660144037808b011a05a4391803301b20244a298b23190102460288033161a130c04684e30121025e3b6808c80df022c02884f3011a01bc9bf408b812e02340b4871b011602846d78c570a12079a050cb390a122f7a045c08b192d025e04681690e36014400d827d068a085c0478b390d8219fc9a9843317d502365b8808d193204bc04b409b8ade265410582a4812f2efc6028097193a023464c84a918b215bc4ca40979b5e2dc462c808d193215bc2d68b12811b02340288c05011f5134003408d80a230141198033896600ca045cdaf17fd021628c839080a302140288c0501162efc6d7824c811728340f185e9272a321a042c08b00a2283460285e9193a001c589856d0109022e2f48051141a023464c8c9d0ad236041648c0513f217a4506856916e21c0c36f85e50d0e193425481e311ce0a34045826911564b6c5df85e7256e127c0c2879b237e043c344408d80a23264602808d162636bc5df408d80a228342f48571010b3e6c6c0405180a20214047808d012e2824a298daf133d025e0b487230dc6078c6d791f301233204a298b02811f02340b487230dc6274c0f1808e810b02144e981e323b21c8c371808fa3e62fd2042c051010a17a40478345006a476438d87230cfe1b8c068809103c6) (ReplayFast.packedGroup 6 0x1a60018b1c80c7000c3fe405d8006304202cc00317cd014e0018ad6809b000c5c6404b80062fca024c0031589011e00189da808b000c52f4041800629f201ec003161500ee0018a908057000c55a4025800628aa010c0031375007e0018a3a803b000c503401780062a1a00ac00313fd004e00188c2801f000c5514009a5620142002c42500a1000e004801d09e6002400e80050006005c00d8379016e2fa44b891ea800b00540b4871b0d820014001801f001212cc007801d04fa010474b804d003606bc19987bf1f3a0aac44d801300a2045c18a4015802a01340108523001e000c00f80090966007413e8041061a3e7415581af00250086007801717110026007804d0012008400285231781008600f802100a249b486987230dc6173400b80090bbe120c00f801d00062f8414b92bd12aa00d44d08bed23760f245ea4021802e00245f08021090e2fda010c04d002e003c0048c0728ce1c8c37187190d921c6c33f87210b9a0a142ef801f000601b459d92bd1bba00d42bb881d00420bac2d882dd17ee13ac23684a103ca031a010c017001221ac0078c07009a088410c8bf709d600840f2934d12aa07a45f64021884641641e4840d02961084257835b0655007e010801f002e00245c340218056007e00e8003003e12cc0d781390002159200fc009003e001400b81b917ee17ec0b4401f803a13cc0b487230dc61c742e1801f00a200842fb87e7004a0a5c15a4025800600740a380968043007c001801d09e6001400b800f001200d42a080ed004212342e6932b1fd63f5482c805925e9007e001801d09e6005c00f81c10fc6456c46888348043003c2a08035046a013418a80691e1a34dc02a8046803f0074279801702d21c6c002804d0b86125c381807b0569005e0018017003a513474b8032802f008400f8017001e01340128235061a00f4927803a807b0084012801f00060c3411a800f009a0c5c2df85b90b7a07fc2b0858d119900ee13883a311990096001940b003e008432c802504fe3e7c6be90f50f3a0134186859b0f41009600f80210cb23e7c001879d003a013418b831b046a16f40cb85610aca074424985910b2e0af406e81f880430074001827b00420b5418b85bd03a2063c18d40219b0e0684118401f803a0b7c1ea80090006003c00e801702d21c6c369801f24060a049278eef05be0c640c2818f004206345ab401f8006007477780250e65005e001801f011636bc00f808b05be003c2a0804d006a14b411a803b0b6a1d2c00b830b04ba3dd40af8a9480770074001801f011605a438d86d305be002401d855f075e0f5418c805126564e0201dc01d003e022c16f804d006a14b4004857707aa4cac6ee401f80360076001801d0076007c018cdaf006d007e00f80310029007e01d801d0d96085c0018e97003e01341bc8019068a05c401e94670e3619fc36082eb016e16c48f584330aee35445f4403d800600ec74b8345003a00640b8800f003e2e2400289d70a3a2fba01dc03b007a05a400480a113a900f6001803b1b5e007201dc00900de007200fc009003e2d9400f85a702d21c8c3718009079e47ca00fc003003a169c6d78003003a006400f8577048d007e6a88b36803b071c13e85cd003a000c00f90f5015a15dc6a8885b0bbd00ae00180450029007e001801d001e013400485c30a462dcc55889b704fa12cc10b815116a900760e3801d009a007c10e8003001e170c365802b068a00d400a90f502d202b438d871d0aee19fc17585af01722f8c3068bdc80571b2c00e801f0b8600ac0b4871d017202ba015c003002a14fc015401d80761b2c39c801f009a087401e81690e3619fc17881030006007421290f523320004104401d8d961ce400e8002807b0c34001800f002a1b2c29f8de1007a018c727401f801e013400f80050a462b0200fc6cb003e00ee01d8003008b0de429f80b71aad00ee9f586ca803f085c00190d30e3619fc17881031bc21ce474b8fd7084a466487a80010679007625990f504d9003e00f800f046a003c004801d00ea000c36582930afe0fe429e87a30dba1dfc2db803b170d0086028932b08ce3bdc477401f800606f40078009170e00760018ca1003a0b8c17088d0803b007c00780030bb212e42e0841902d20074010853d03e60e0a010c1f31395007e001800f003e008400184b90bb2170420c81690e361b040078009090e10cc63440218006003c0b484b90bb2170420c801d09b6150c650847323da1c8c371849d0936032c38c86c91ffe00242e6930f0ede15f45fb86db02da112a00ec71b0da6002400e401f897217642e0841902d21c6c3698009008a00760288ca1075e4cac23240139f760e843ca400f82ba000e02581cd0026000c00e844e8007004c0e6804b000e000c895934d022211642b6857313e1000e007804b000e004c0e68169281e0d1401a80030e461b8c1278051257a21cc04e89e88027012c00980070465004e02581cd002613cc1284013839a113c02581cd002610c40d7801b001e05a438d86d30d82017415687bf00a233dc0d4816303d9004e0d7800f02d21c6c360805d00f2007c010807700fa1f9c67b801303625024028826524ca014c0ba94568007012c13e8049003a1d9415c83430005012602584f3009609f4024873909ae17b40ce8425085e1fac22485050806)))) (q (q (ReplayFast.packedGroup 6 0x1c254887303c64acc23f80130fea06d40c280c68027078c2f2864d000e0a34009806f05be4adc0508317030a043c13481b70d1247c2045c0670ad217149cb403980d21f7a001c08b05be0c5c1348039030a00dc033806b001e15a42e2802f011a17dc36180070006019493280b4811b15a4235408b8072061401b806700d6003c2b485c5005e001c03f80bb0bca120c34392cf114d01fe0358002807301ac007803700ce4adc18d8269007101ae01b802f04f621446a5831b0b0201fc03580ff012d01ae6a5940b00d6062a03fc27b283101ae13d831705ce0c6c428809f107e022c465403780d600da032c0b50222029202dc099001d010e07881a713ee23f2019c0d9014d00a606e9036804f00bca0580430011008e9ca80b6801300bc119940b001200cc0118027098200a2019c067006600bca05823311a612fca238067006600bc00489af0e7a15c42e287130db208cc05584830aee157c1d78ff3016d00a601482810cee15941fe8736806700bc03182330066019c015802f0986032406e811a801301fca05802f0466002405e80d7019e100c3e74009805e08cc032805b119600a4204800880cb019404580ce8073023496d402f811e019c01c800f095200bc03f85c501a20c642df80cf075e4a5a01cc0a9005f00bc2fa802f011e019c00780d1256e00e4046c3b1016500e625485c5252d00be0c2808f00ce0234241810101a200e401780b48203120c0de88511a9602041d785770ba616948f0408d811e019c2b78101001e352c00385770b520232080c08f00ce15bc08086d1011a001a080c3b123c1035e03f80d680c3181403040ff8fee1cda03bc69701fe1ad41e8807681ff171434b811b0d6a02bc0158189004103f60338223000e0372053c041004a007c34080a681f71724010807103c6329a07cc10301ef001422040f5815e047c05840f3875e328404040ef86f20d7a03ac37900e900d61c2803481db0dec01a404f809e00d202ac055006903ae295803481cb0d6401a405188ee014206bc47900a1033e23d8050818f11f402840bd8776014204bc19d00a1022e1de805080ff065c028406588560142018c42d00a1001e0188577013a352c00340318062335c03e932700ca4cc2018c09d0062001a03ec07d00fe00ac03281e310e61b8c34890e3003d01fe03f80971b5e027203fc00f0ada00ac003809c80fb01fc03e800e80ff15ac057407d80fa019c2b780ae80fb008405785730056513404e4065890e02da003c00f000e019c66b856900ca008438186df00fe01940038067001e022c13482130aee335c2b486970dda008403e81e32442146411e406580ca022e18b82df012d01961348097017a041c02880030116003c003806709524adc0c28065015d02f63fa91b1256e025a055c67b016d0286a2a879a812304449214087815e029407381d480fb02bc05980e700fa02c40568487093a1b9c3498085a1c6010203ec07d010e019a03ec2df098602142e485f700fa118a042c0d5238e032203ec223008101ee0f180a280f30a4c0404077815e08940584069881600d202ec56f00cd000e0058cd7001e019c2b4803900d2000c02e803480d311fc3f580ce8007003c0058cd700ce15a401c86970dfa1bb42f2864d095201dc001806880ef50b402f4003801e23b408182cf23120614976800280e7039c9ca80ac80d3003c38986d900a2033c0728069015a05641349203017901a6028800f0e261b6444580690165017638986e324e64af4073404d832a014201cc039009a00e405980390016335c5a480bd001e014406791328073003c0058067095215a466b805d007201cc0058067013a016428c8727008901ce039809d00e60164007800b00ce335c2b484a900ba01cc38985f701d61b6417e888b0aee08f402881e500ae118c24b822301b24292039c00b19ae003c03385690952017401cc2df00720144067806900a2003c07280af0dae0ec437e92090aa901a604686d128aa439a02ec00f015a02dc34b808d0dfa1b4405c82df0072014406780c702b24f6c234400f80ba0244007405d8156019c0f3805d00d2028403b856f011a1b4403d92b725be061403940698b8a15bc38186df054a1a4c03b800f051a01e406b81e305fa127c1918577080e04ac16480850b41003e07680a100d201f400780c503c6079c2e481d524e6040c476933a801f03b405081e300d201f405580ef006a017c06b800f0aa503be65c85c903cd01f603e80c50122035403e400f8596003a076c23300b901f60f3807d06ee024c03b4091800e0172001c0030121019e00180668017000c0054071800601c2075c0031a2102ee00180ba80af000c02b40e7800609ba072c00301e9038e001813281c3000c07740df800604fa006c00300190206001808081bb000c09240d98006134a06bc00310610356001844281a3000c21a40cf80063d6a064c0030ef9031e0018afe818b000c9fc40c3800622c2060c0030ff102fe0018c6e817b000c5dd40b980062ff205bc00316d502d60018c468167000c5d340b180062bd2057c00316b102b60018c508157000c63240a78006264a052c00313e5028e00189a68143000c50c409d80062d0204bc003165d022e0018b6080fb000c63f407b80062f2203cc003120101de0018c9280eb000c29a406f80062ec2036c0031601) (ReplayFast.packedGroup 5 0x14013874900ae0084001802980ce17140f29395017100860068005004e019c2e280210e92015c0148015285900a60068005004e00843a480570012019c2e285e50d26079487180448043019c2e286970dda1c0c36f85e50d26003400280270042030401e80630146005403d804905fa41d4834832300ae04ac03087990101008603385c50e061b7c2f2864d288e00340138021016e01c483a933f00be03e2013c027005a002401580670b8a01ca013c027005a00240144027804e019c0758003008900b602c80b90056019c2e280388057009c03380eb0ade0102013c067001a009c03f800901ea00a603380c90b8a01a400f4027804e03240148066804f001c02280670e4e0162012c5d5265a048200dc5f70d9a0daa007c00f00120094033801b001e002402c80250136019a012c00f00120272007c00f0023001c00180670b8a01642b785f7008a03f4231400f8192019c00785c50bca1a4c015811b002201ec19140118056088c058803f0b8a0044941807707ca0692008c03f07be00b2007c0c900ce171400785f700420894231400f8192019c2e2800f0bca1a4c0738084801f032401f80670b8a009434b8011250a4ea437683df01960c9c19088c904d2340c85c86f7004e1d9c2648079001d009e1ef80ed01de01d426e82fc804b03240338083007e17142f2928527521a4c32683df064e06dc0dd80e9004a089c10d80890646033409840258b8a1a5c3769285277a0aa44ca9189019a12ac8074023807a0484051401f8fbe038c941401d8fbe02b200bc01f004a00ec02080d90b9215cc3ef4015890e00f2006c015001a009c04e400d9f06003401081e3004500560068015004e00bc0254015806e3e0c00680e1003a005c00a401d86ee036c00e4037801a00dc001802f86ee00ba01bc003009500be04980b8802f1c0c34681e321c6005a00dc2230089004610f825b275203cc02d400d802200342b9806d0bc6006c05180df007a47fc243807b03ed006e0138052801b004400d80270019006e03e80110162019404340118022002c06a40118006014400d8059002200da00dc0c31d2e0172008c56f00ce006400d802f00221c5c18a830d009a07b2028c00300b2120c02580b9072a41b201bc047000602e402581e3006d010e36f8120806f024403e4013800a114407b833f0086004a018c1a7019d00be018871723dd004e06793d300a1000e03f803700ce01ac0078569005e001c00185bf0632061403780670ad217142f2864d01164e7405f4003806e01ac001807f005e019c0078569000e004c037c01506ee0076049801c8027019c00785690b8a1c4c37185e50c9a)) (q (ReplayFast.packedGroup 3 0x20400080e50af614641628035002e013c02a81608037007c00e4011801e006c0098010803701a405840138012003c2b980ad01ce029409086e70d26438c01940118b92002438186df004600242e485e50d26003c01990e300d2039a007c00d068a0012004c00509e60032002c0050012004c00780670b8a006a004c011001202e2008c00500ce171400980110e561b24007836a8023004403385c500261794339803d01c649f401d40138026019a002c067000a004e2b780c900060162002c0670056008400380030b8a1794343800d000a009c014805700be004c07b810302320bc4018821711a209e4069402b801a) (q (ReplayFast.packedGroup 2 0x341a2800100060014006801909e6002c75b815d042e02040238001000602e4000800701ca010c33f82eb090e16c401240018012003c04a800100fa02dc057807100d200e407d840519510006004800f000a1724008801b018a004c259803d01460054011814500921b8427885770e9e1a9c36686f10abe) (ReplayFast.packedGroup 0 0xa)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34469 : (runProg 6 (evenMask 217) (s34469,get4 s34469 0) p34469).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2795 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4052 := (m.poolC true [13, 19] [4] 0 1 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4066 := (m.poolC true [13, 28] [2] 1 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4136 := (m.poolC true [19, 28] [4] 0 1 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4160 := (m.poolC true [19, 44] [4] 0 1 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4222 := (m.poolC true [21, 44] [2] 1 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4325 := (m.poolC true [26, 37] [2] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [2] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4497 := (m.poolC true [35, 52] [2] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4537 := (m.poolC true [37, 52] [2] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4605 := (m.poolC true [42, 52] [2] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 39] [57] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 39] [57] 0 0 (by decide))
  have Z6689 := (m.poolC false [43, 46] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 20, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h31 h32 h44 h46 h48 h63 h64 h66 h84 h90 h98 h102 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u95 := (R u31 Z1553 31)
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have u15 := (R u63 (R u32 (R u31 Z1563 31) 32) 63)
  have u96 := (R u32 Z1606 32)
  have u34 := (R u98 Z1712 98)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34469 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z4255 u27 27) u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u1 Z827 1),(R Z5021 u107 107),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u71 Z2022 71),(R Z5561 u29 29),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3352,Z7079,Z3352,Z3352⟩⟩,⟨⟨Z265,(R Z4478 u107 107),Z265,Z265⟩,⟨Z1067,(R Z5151 u84 84),Z1067,Z1067⟩,⟨(R u48 Z2402 48),(R Z5790 u107 107),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3566,(R Z7287 u44 44),Z3566,Z3566⟩⟩,⟨⟨Z436,(R Z4713 u124 124),Z436,Z436⟩,⟨(R Z1388 u95 95),(R Z5275 u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2652,Z6795,Z2652,Z2652⟩,⟨Z3805,(R Z7518 u44 44),Z3805,Z3805⟩⟩,⟨⟨Z597,(R Z4899 u124 124),Z597,Z597⟩,⟨Z1837,(R (R Z5421 u27 27) u29 29),Z1837,Z1837⟩,⟨(R u120 Z2854 120),Z6925,(R u120 Z2854 120),(R u120 Z2854 120)⟩,⟨Z4055,(R (R Z7693 u28 28) u44 44),Z4055,Z4055⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4292 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z878,(R (R Z5062 u84 84) u102 102),Z878,Z878⟩,⟨(R u57 Z2097 57),(R Z5670 u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3390,Z7126,Z3390,Z3390⟩⟩,⟨⟨(R u71 Z321 71),(R Z4531 u102 102),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1097 u30 30),(R (R Z5185 u84 84) u124 124),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R (R u48 (R Z2479 u44 44) 48) u64 64),(R Z5858 u124 124),(R (R u48 (R Z2479 u44 44) 48) u64 64),(R (R u48 (R Z2479 u44 44) 48) u64 64)⟩,⟨Z3649,(R Z7392 u44 44),Z3649,Z3649⟩⟩,⟨⟨(R Z488 u66 66),(R (R Z4766 u84 84) u124 124),(R Z488 u66 66),(R Z488 u66 66)⟩,⟨(R u32 (R u31 Z1614 31) 32),(R (R (R Z5316 u27 27) u90 90) u102 102),(R u32 (R u31 Z1614 31) 32),(R u32 (R u31 Z1614 31) 32)⟩,⟨Z2674,(R Z6829 u28 28),Z2674,Z2674⟩,⟨Z3862,Z7564,Z3862,Z3862⟩⟩,⟨⟨Z646,Z4931,Z646,Z646⟩,⟨(R u98 Z1859 98),(R (R Z5456 u27 27) u102 102),(R u98 Z1859 98),(R u98 Z1859 98)⟩,⟨(R u120 (R Z2927 u118 118) 120),Z6960,(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩,⟨Z4100,(R Z7749 u28 28),Z4100,Z4100⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4335 u27 27) u107 107),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z943 u23 23) u27 27),(R (R (R Z5091 u27 27) u84 84) u102 102),(R (R Z943 u23 23) u27 27),(R (R Z943 u23 23) u27 27)⟩,⟨(R (R Z2185 u110 110) u122 122),(R Z5711 u102 102),(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨Z3447,Z7170,Z3447,Z3447⟩⟩,⟨⟨(R u7 Z338 7),Z4576,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),(R Z5217 u27 27),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2551 121),Z6732,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3708,(R Z7434 u28 28),Z3708,Z3708⟩⟩,⟨⟨(R Z543 u107 107),(R (R Z4799 u27 27) u29 29),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u98 Z1741 98),(R (R (R Z5338 u29 29) u90 90) u124 124),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨(R (R Z2716 u84 84) u124 124),Z6867,(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩,⟨Z3885,(R Z7596 u28 28),Z3885,Z3885⟩⟩,⟨⟨Z683,(R Z4956 u27 27),Z683,Z683⟩,⟨(R Z1920 u102 102),(R Z5494 u27 27),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7016,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,⟨(R Z4142 u84 84),(R Z7767 u28 28),(R Z4142 u84 84),(R Z4142 u84 84)⟩⟩⟩,⟨⟨⟨Z185,(R (R Z4386 u29 29) u107 107),Z185,Z185⟩,⟨Z986,(R (R Z5127 u84 84) u102 102),Z986,Z986⟩,⟨Z2310,(R Z5743 u102 102),Z2310,Z2310⟩,⟨Z3517,Z7236,Z3517,Z3517⟩⟩,⟨⟨(R u71 Z370 71),Z4634,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u121 Z1276 121),Z5252,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2623,(R Z6760 u44 44),Z2623,Z2623⟩,⟨Z3760,(R Z7479 u44 44),Z3760,Z3760⟩⟩,⟨⟨Z581,Z4845,Z581,Z581⟩,⟨Z1788,(R (R Z5380 u90 90) u124 124),Z1788,Z1788⟩,⟨(R (R Z2767 u118 118) u125 125),Z6888,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩,⟨(R Z4008 u102 102),(R Z7633 u28 28),(R Z4008 u102 102),(R Z4008 u102 102)⟩⟩,⟨⟨(R u48 Z771 48),Z4997,(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u7 Z1986 7),(R (R Z5536 u29 29) u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z3094 u28 28) u44 44) u64 64),(R Z7049 u44 44),(R (R (R Z3094 u28 28) u44 44) u64 64),(R (R (R Z3094 u28 28) u44 44) u64 64)⟩,⟨(R Z4209 u102 102),Z7842,(R Z4209 u102 102),(R Z4209 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4266 u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u65 Z847 65),Z5030,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u48 Z2035 48),(R Z5573 u29 29),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3359,Z7096,Z3359,Z3359⟩⟩,⟨⟨Z270,Z4490,Z270,Z270⟩,⟨Z1074,(R (R Z5157 u84 84) u107 107),Z1074,Z1074⟩,⟨(R u63 (R u48 Z2409 48) 63),(R Z5802 u107 107),(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,⟨Z3613,Z7292,Z3613,Z3613⟩⟩,⟨⟨Z452,Z4739,Z452,Z452⟩,⟨(R Z1392 u95 95),(R Z5281 u107 107),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2658,(R Z6802 u44 44),Z2658,Z2658⟩,⟨Z3821,(R (R Z7527 u28 28) u44 44),Z3821,Z3821⟩⟩,⟨⟨(R Z621 u15 15),(R Z4911 u84 84),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨(R u98 Z1846 98),(R (R Z5426 u27 27) u29 29),(R u98 Z1846 98),(R u98 Z1846 98)⟩,⟨Z2863,Z6934,Z2863,Z2863⟩,⟨(R Z4062 u27 27),Z7713,(R Z4062 u27 27),(R Z4062 u27 27)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R Z4300 u90 90),(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,⟨Z887,(R Z5069 u84 84),Z887,Z887⟩,⟨(R u121 Z2119 121),(R Z5676 u107 107),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3417,(R Z7134 u28 28),Z3417,Z3417⟩⟩,⟨⟨(R u71 Z326 71),(R Z4539 u102 102),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R Z1102 u30 30),(R (R Z5197 u90 90) u102 102),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R u57 Z2512 57),Z6081,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3656,Z7406,Z3656,Z3656⟩⟩,⟨⟨Z493,(R Z4773 u102 102),Z493,Z493⟩,⟨(R u1 Z1678 1),(R (R Z5321 u27 27) u90 90),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2681,(R Z6835 u44 44),Z2681,Z2681⟩,⟨Z3868,Z7581,Z3868,Z3868⟩⟩,⟨⟨Z651,(R (R Z4937 u27 27) u90 90),Z651,Z651⟩,⟨Z1863,(R (R Z5464 u27 27) u107 107),Z1863,Z1863⟩,⟨(R u57 Z2940 57),Z6966,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4107,(R Z7753 u28 28),Z4107,Z4107⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4363 u27 27) u124 124),Z141,Z141⟩,⟨(R Z966 u84 84),(R (R Z5096 u27 27) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z2210 u44 44),(R (R Z5717 u102 102) u107 107),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3455,(R Z7192 u28 28),Z3455,Z3455⟩⟩,⟨⟨(R u7 Z342 7),(R Z4590 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z5224 u29 29) u102 102),Z1182,Z1182⟩,⟨(R Z2581 u34 34),(R Z6738 u28 28),(R Z2581 u34 34),(R Z2581 u34 34)⟩,⟨Z3716,(R Z7446 u28 28),Z3716,Z3716⟩⟩,⟨⟨Z547,(R Z4807 u27 27),Z547,Z547⟩,⟨(R (R u98 (R Z1761 u66 66) 98) u102 102),(R Z5359 u90 90),(R (R u98 (R Z1761 u66 66) 98) u102 102),(R (R u98 (R Z1761 u66 66) 98) u102 102)⟩,⟨Z2731,Z6875,Z2731,Z2731⟩,⟨(R Z3919 u29 29),Z7615,(R Z3919 u29 29),(R Z3919 u29 29)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R (R Z4964 u27 27) u124 124),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1927,(R (R Z5504 u27 27) u124 124),Z1927,Z1927⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7020,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,⟨(R Z4158 u84 84),(R Z7823 u44 44),(R Z4158 u84 84),(R Z4158 u84 84)⟩⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4392 u29 29),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,⟨Z1023,(R Z5132 u84 84),Z1023,Z1023⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5755 u107 107),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3524,(R Z7252 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R u1 Z392 1),(R Z4642 u124 124),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1282 u90 90),(R Z5258 u102 102),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2635,Z6774,Z2635,Z2635⟩,⟨Z3776,Z7486,Z3776,Z3776⟩⟩,⟨⟨Z585,(R Z4853 u102 102),Z585,Z585⟩,⟨Z1794,(R (R Z5386 u90 90) u107 107),Z1794,Z1794⟩,⟨(R u62 Z2777 62),Z6894,(R u62 Z2777 62),(R u62 Z2777 62)⟩,⟨Z4018,(R Z7649 u28 28),Z4018,Z4018⟩⟩,⟨⟨Z785,(R (R Z5003 u102 102) u107 107),Z785,Z785⟩,⟨(R u7 Z1993 7),(R (R Z5542 u29 29) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7061,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩,⟨Z4215,Z7846,Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4272 u90 90) u102 102),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z854 65),Z5043,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2053 u56 56),(R (R Z5582 u29 29) u124 124),(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3376,Z7104,Z3376,Z3376⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4498,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1079,(R (R (R Z5163 u84 84) u107 107) u124 124),Z1079,Z1079⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R Z5809 u107 107) u124 124),(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,⟨Z3618,Z7301,Z3618,Z3618⟩⟩,⟨⟨Z459,(R Z4749 u124 124),Z459,Z459⟩,⟨(R (R (R Z1444 u84 84) u90 90) u124 124),Z5288,(R (R (R Z1444 u84 84) u90 90) u124 124),(R (R (R Z1444 u84 84) u90 90) u124 124)⟩,⟨Z2662,Z6812,Z2662,Z2662⟩,⟨Z3830,Z7547,Z3830,Z3830⟩⟩,⟨⟨Z629,(R Z4917 u84 84),Z629,Z629⟩,⟨Z1850,(R Z5444 u27 27),Z1850,Z1850⟩,⟨(R u120 Z2911 120),Z6941,(R u120 Z2911 120),(R u120 Z2911 120)⟩,⟨(R Z4068 u29 29),Z7721,(R Z4068 u29 29),(R Z4068 u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4314 u27 27) u29 29),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z5076 u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,⟨Z2136,(R Z5685 u124 124),Z2136,Z2136⟩,⟨Z3425,(R Z7154 u44 44),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4548 u102 102) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1114,(R Z5203 u90 90),Z1114,Z1114⟩,⟨(R u121 Z2535 121),Z6715,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3670,Z7412,Z3670,Z3670⟩⟩,⟨⟨(R (R Z518 u15 15) u27 27),(R (R Z4785 u29 29) u90 90),(R (R Z518 u15 15) u27 27),(R (R Z518 u15 15) u27 27)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R (R Z5328 u29 29) u90 90),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨(R Z2689 u56 56),(R Z6843 u28 28),(R Z2689 u56 56),(R Z2689 u56 56)⟩,⟨Z3876,Z7586,Z3876,Z3876⟩⟩,⟨⟨Z657,(R (R Z4943 u90 90) u107 107),Z657,Z657⟩,⟨Z1879,(R (R Z5471 u27 27) u124 124),Z1879,Z1879⟩,⟨(R u57 Z2947 57),Z6975,(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4116 u124 124),(R (R Z7759 u28 28) u44 44),(R Z4116 u124 124),(R Z4116 u124 124)⟩⟩⟩,⟨⟨⟨Z158,(R Z4376 u29 29),Z158,Z158⟩,⟨Z971,(R (R Z5103 u29 29) u84 84),Z971,Z971⟩,⟨Z2283,(R (R (R Z5723 u102 102) u107 107) u124 124),Z2283,Z2283⟩,⟨Z3495,Z7199,Z3495,Z3495⟩⟩,⟨⟨(R u71 Z362 71),(R Z4606 u107 107),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R Z1205 u23 23) u56 56),(R Z5229 u29 29),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R Z2586 u34 34),Z6745,(R Z2586 u34 34),(R Z2586 u34 34)⟩,⟨Z3733,(R Z7450 u28 28),Z3733,Z3733⟩⟩,⟨⟨Z573,(R (R Z4815 u29 29) u102 102),Z573,Z573⟩,⟨Z1765,(R (R Z5365 u90 90) u102 102),Z1765,Z1765⟩,⟨(R Z2741 u61 61),(R Z6880 u44 44),(R Z2741 u61 61),(R Z2741 u61 61)⟩,⟨Z3974,(R Z7623 u44 44),Z3974,Z3974⟩⟩,⟨⟨(R u71 Z736 71),(R (R Z4970 u29 29) u107 107),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1945 u34 34) u46 46),(R Z5524 u29 29),(R (R Z1945 u34 34) u46 46),(R (R Z1945 u34 34) u46 46)⟩,⟨(R u57 Z3021 57),Z7028,(R u57 Z3021 57),(R u57 Z3021 57)⟩,⟨(R Z4172 u84 84),(R Z7827 u44 44),(R Z4172 u84 84),(R Z4172 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4400 u29 29),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1050,(R (R Z5138 u84 84) u102 102),Z1050,Z1050⟩,⟨Z2336,Z5762,Z2336,Z2336⟩,⟨Z3531,(R Z7256 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z418 65),Z4680,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5263 u102 102),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2643,Z6782,Z2643,Z2643⟩,⟨Z3787,Z7496,Z3787,Z3787⟩⟩,⟨⟨Z589,Z4863,Z589,Z589⟩,⟨Z1814,(R (R Z5395 u90 90) u124 124),Z1814,Z1814⟩,⟨(R u62 Z2790 62),Z6898,(R u62 Z2790 62),(R u62 Z2790 62)⟩,⟨Z4032,Z7676,Z4032,Z4032⟩⟩,⟨⟨(R (R Z808 u96 96) u112 112),(R Z5008 u102 102),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u71 Z2007 71),(R Z5547 u29 29),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3322,Z7067,Z3322,Z3322⟩,⟨Z4232,Z7852,Z4232,Z4232⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4282 u90 90),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z866,(R Z5052 u124 124),Z866,Z866⟩,⟨Z2083,(R Z5659 u102 102),Z2083,Z2083⟩,⟨Z3384,(R Z7118 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R (R (R u7 Z317 7) u15 15) u23 23),(R Z4515 u102 102),(R (R (R u7 Z317 7) u15 15) u23 23),(R (R (R u7 Z317 7) u15 15) u23 23)⟩,⟨Z1088,(R Z5178 u84 84),Z1088,Z1088⟩,⟨(R u48 Z2463 48),(R Z5826 u124 124),(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3642,(R Z7322 u28 28),Z3642,Z3642⟩⟩,⟨⟨Z470,(R (R Z4754 u29 29) u84 84),Z470,Z470⟩,⟨(R (R (R Z1496 u94 94) u95 95) u125 125),Z5303,(R (R (R Z1496 u94 94) u95 95) u125 125),(R (R (R Z1496 u94 94) u95 95) u125 125)⟩,⟨Z2666,Z6816,Z2666,Z2666⟩,⟨Z3858,Z7559,Z3858,Z3858⟩⟩,⟨⟨Z637,(R Z4926 u102 102),Z637,Z637⟩,⟨(R u98 Z1855 98),(R Z5450 u27 27),(R u98 Z1855 98),(R u98 Z1855 98)⟩,⟨(R u128 (R u120 Z2921 120) 128),(R Z6949 u28 28),(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩,⟨(R Z4086 u107 107),(R Z7728 u44 44),(R Z4086 u107 107),(R Z4086 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4327 u27 27) u102 102),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,(R (R Z5084 u84 84) u90 90),Z921,Z921⟩,⟨(R u98 Z2164 98),(R Z5700 u124 124),(R u98 Z2164 98),(R u98 Z2164 98)⟩,⟨Z3441,Z7165,Z3441,Z3441⟩⟩,⟨⟨Z334,Z4568,Z334,Z334⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5210 u27 27),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u121 Z2544 121),Z6726,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3689,(R Z7419 u44 44),Z3689,Z3689⟩⟩,⟨⟨Z525,(R (R Z4790 u90 90) u107 107),Z525,Z525⟩,⟨(R u65 Z1701 65),(R (R Z5332 u29 29) u90 90),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u120 Z2693 120),(R Z6847 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3880,(R Z7592 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4948 u90 90),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1908,(R (R Z5477 u27 27) u107 107),Z1908,Z1908⟩,⟨(R u121 Z2957 121),(R Z6988 u44 44),(R u121 Z2957 121),(R u121 Z2957 121)⟩,⟨(R (R Z4131 u27 27) u84 84),(R (R Z7763 u28 28) u44 44),(R (R Z4131 u27 27) u84 84),(R (R Z4131 u27 27) u84 84)⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4380 u29 29) u102 102),Z163,Z163⟩,⟨Z977,(R (R Z5109 u29 29) u84 84),Z977,Z977⟩,⟨(R (R Z2292 u107 107) u124 124),(R (R Z5730 u102 102) u124 124),(R (R Z2292 u107 107) u124 124),(R (R Z2292 u107 107) u124 124)⟩,⟨Z3503,Z7222,Z3503,Z3503⟩⟩,⟨⟨(R u71 Z366 71),Z4627,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1235,(R Z5247 u102 102),Z1235,Z1235⟩,⟨(R (R Z2608 u118 118) u122 122),Z6753,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3739,(R Z7470 u44 44),Z3739,Z3739⟩⟩,⟨⟨Z577,(R Z4822 u29 29),Z577,Z577⟩,⟨Z1773,(R (R (R Z5371 u90 90) u102 102) u124 124),Z1773,Z1773⟩,⟨Z2757,Z6884,Z2757,Z2757⟩,⟨(R Z3988 u90 90),(R Z7628 u44 44),(R Z3988 u90 90),(R Z3988 u90 90)⟩⟩,⟨⟨(R u71 Z749 71),(R Z4975 u29 29),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R Z1950 u34 34) u46 46),(R (R Z5530 u29 29) u124 124),(R (R Z1950 u34 34) u46 46),(R (R Z1950 u34 34) u46 46)⟩,⟨(R u121 Z3059 121),Z7034,(R u121 Z3059 121),(R u121 Z3059 121)⟩,⟨(R Z4191 u90 90),Z7835,(R Z4191 u90 90),(R Z4191 u90 90)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4414 u29 29) u124 124),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1056,(R (R Z5143 u84 84) u102 102),Z1056,Z1056⟩,⟨(R (R Z2345 u110 110) u125 125),Z5775,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3547,Z7276,Z3547,Z3547⟩⟩,⟨⟨(R u65 Z427 65),(R Z4701 u124 124),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1376,Z5269,Z1376,Z1376⟩,⟨Z2647,Z6788,Z2647,Z2647⟩,⟨Z3799,(R Z7508 u44 44),Z3799,Z3799⟩⟩,⟨⟨Z593,(R (R Z4874 u107 107) u124 124),Z593,Z593⟩,⟨Z1818,(R (R Z5410 u90 90) u124 124),Z1818,Z1818⟩,⟨(R u63 Z2836 63),Z6912,(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨(R Z4044 u124 124),Z7685,(R Z4044 u124 124),(R Z4044 u124 124)⟩⟩,⟨⟨(R u1 Z814 1),Z5015,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u71 Z2016 71),(R (R Z5554 u29 29) u107 107),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3328,Z7075,Z3328,Z3328⟩,(R Z4245 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4258 u29 29) u90 90),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z840 65),(R Z5023 u107 107),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u71 Z2023 71),(R Z5562 u29 29),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3353,Z7080,Z3353,Z3353⟩⟩,⟨⟨Z267,(R Z4480 u107 107),Z267,Z267⟩,⟨Z1070,(R Z5152 u84 84),Z1070,Z1070⟩,⟨(R u63 (R u48 Z2404 48) 63),(R Z5791 u107 107),(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,⟨Z3568,(R Z7288 u44 44),Z3568,Z3568⟩⟩,⟨⟨Z440,(R Z4715 u124 124),Z440,Z440⟩,⟨(R Z1389 u95 95),(R Z5277 u107 107),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2655,(R Z6796 u28 28),Z2655,Z2655⟩,⟨Z3806,Z7519,Z3806,Z3806⟩⟩,⟨⟨Z598,(R (R Z4906 u27 27) u84 84),Z598,Z598⟩,⟨(R (R Z1839 u34 34) u44 44),(R (R (R Z5422 u27 27) u29 29) u107 107),(R (R Z1839 u34 34) u44 44),(R (R Z1839 u34 34) u44 44)⟩,⟨(R u120 Z2855 120),Z6926,(R u120 Z2855 120),(R u120 Z2855 120)⟩,⟨(R Z4058 u90 90),(R Z7694 u28 28),(R Z4058 u90 90),(R Z4058 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4295 u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z879,(R Z5063 u84 84),Z879,Z879⟩,⟨(R u57 Z2099 57),(R Z5672 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3412,(R Z7130 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R u71 Z322 71),(R Z4532 u102 102),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1098 u30 30),(R (R Z5188 u84 84) u124 124),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R Z5864 u124 124),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2480 u44 44) u46 46) 48) u64 64)⟩,⟨Z3651,(R Z7393 u44 44),Z3651,Z3651⟩⟩,⟨⟨(R (R Z490 u66 66) u90 90),(R Z4768 u90 90),(R (R Z490 u66 66) u90 90),(R (R Z490 u66 66) u90 90)⟩,⟨(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R Z5317 u27 27) u90 90),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64),(R (R u32 (R (R Z1632 u28 28) u30 30) 32) u64 64)⟩,⟨Z2675,Z6832,Z2675,Z2675⟩,⟨Z3863,(R Z7568 u28 28),Z3863,Z3863⟩⟩,⟨⟨Z647,Z4932,Z647,Z647⟩,⟨(R u98 Z1860 98),(R (R Z5458 u27 27) u102 102),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u57 Z2935 57),(R Z6961 u28 28),(R u57 Z2935 57),(R u57 Z2935 57)⟩,⟨Z4102,(R (R Z7750 u28 28) u44 44),Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4338 u27 27),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z958,(R (R Z5092 u27 27) u84 84),Z958,Z958⟩,⟨Z2204,(R Z5712 u102 102),Z2204,Z2204⟩,⟨Z3451,Z7186,Z3451,Z3451⟩⟩,⟨⟨(R u7 Z339 7),(R Z4581 u124 124),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),(R Z5218 u27 27),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2560,Z6733,Z2560,Z2560⟩,⟨Z3710,Z7437,Z3710,Z3710⟩⟩,⟨⟨(R Z544 u107 107),(R Z4801 u27 27),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R u98 Z1746 98),(R (R Z5352 u90 90) u102 102),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2719,Z6869,Z2719,Z2719⟩,⟨Z3899,Z7612,Z3899,Z3899⟩⟩,⟨⟨Z689,(R Z4958 u27 27),Z689,Z689⟩,⟨(R Z1921 u102 102),(R Z5495 u27 27),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7017,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,⟨(R (R Z4147 u84 84) u102 102),(R Z7768 u28 28),(R (R Z4147 u84 84) u102 102),(R (R Z4147 u84 84) u102 102)⟩⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R (R Z4387 u29 29) u107 107),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,⟨Z989,(R Z5128 u84 84),Z989,Z989⟩,⟨Z2313,(R (R Z5745 u102 102) u124 124),Z2313,Z2313⟩,⟨Z3519,Z7243,Z3519,Z3519⟩⟩,⟨⟨Z386,Z4635,Z386,Z386⟩,⟨(R u121 Z1277 121),Z5253,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2629,Z6761,Z2629,Z2629⟩,⟨Z3762,Z7481,Z3762,Z3762⟩⟩,⟨⟨Z582,(R Z4847 u124 124),Z582,Z582⟩,⟨Z1789,(R (R Z5382 u90 90) u107 107),Z1789,Z1789⟩,⟨(R (R Z2769 u118 118) u125 125),Z6889,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,⟨Z4010,(R Z7639 u44 44),Z4010,Z4010⟩⟩,⟨⟨(R u48 (R u32 Z774 32) 48),Z4998,(R u48 (R u32 Z774 32) 48),(R u48 (R u32 Z774 32) 48)⟩,⟨(R u7 Z1987 7),(R (R Z5537 u29 29) u102 102),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u62 Z3188 62),Z7051,(R u62 Z3188 62),(R u62 Z3188 62)⟩,⟨(R Z4210 u102 102),(R Z7843 u44 44),(R Z4210 u102 102),(R Z4210 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4269 u90 90) u102 102),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u65 Z849 65),Z5032,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u48 Z2041 48),(R (R Z5575 u29 29) u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3372,(R Z7097 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z271,Z4494,Z271,Z271⟩,⟨Z1075,(R (R Z5159 u84 84) u107 107),Z1075,Z1075⟩,⟨(R u63 Z2413 63),(R Z5803 u107 107),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3614,Z7295,Z3614,Z3614⟩⟩,⟨⟨Z453,(R Z4740 u102 102),Z453,Z453⟩,⟨(R Z1393 u95 95),(R (R Z5283 u107 107) u124 124),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2659,Z6803,Z2659,Z2659⟩,⟨Z3823,(R Z7528 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R (R Z625 u15 15) u29 29),(R (R Z4912 u84 84) u107 107),(R (R Z625 u15 15) u29 29),(R (R Z625 u15 15) u29 29)⟩,⟨(R u98 Z1847 98),(R (R Z5427 u27 27) u29 29),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R Z2877 u127 127),(R Z6936 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨(R Z4063 u27 27),(R Z7714 u44 44),(R Z4063 u27 27),(R Z4063 u27 27)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4306 u90 90) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z897,(R (R Z5071 u84 84) u124 124),Z897,Z897⟩,⟨(R u121 Z2126 121),(R (R Z5678 u107 107) u124 124),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3418,(R Z7135 u28 28),Z3418,Z3418⟩⟩,⟨⟨(R u71 Z327 71),(R Z4540 u102 102),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1103,(R Z5198 u90 90),Z1103,Z1103⟩,⟨(R u57 Z2516 57),Z6329,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3661,(R Z7407 u44 44),Z3661,Z3661⟩⟩,⟨⟨(R (R Z514 u15 15) u27 27),Z4778,(R (R Z514 u15 15) u27 27),(R (R Z514 u15 15) u27 27)⟩,⟨(R Z1680 u34 34),(R (R Z5322 u27 27) u90 90),(R Z1680 u34 34),(R Z1680 u34 34)⟩,⟨Z2682,Z6836,Z2682,Z2682⟩,⟨Z3873,Z7583,Z3873,Z3873⟩⟩,⟨⟨Z652,(R Z4940 u90 90),Z652,Z652⟩,⟨Z1864,(R Z5465 u27 27),Z1864,Z1864⟩,⟨(R u57 Z2941 57),Z6969,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4108,(R (R Z7755 u28 28) u44 44),Z4108,Z4108⟩⟩⟩,⟨⟨⟨Z155,(R (R Z4364 u27 27) u124 124),Z155,Z155⟩,⟨(R Z967 u84 84),(R (R Z5097 u27 27) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2212 u44 44),(R (R Z5719 u102 102) u107 107),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3456,Z7195,Z3456,Z3456⟩⟩,⟨⟨(R u7 Z343 7),(R Z4592 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u32 Z1193 32),(R Z5225 u29 29),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨Z2582,Z6741,Z2582,Z2582⟩,⟨Z3718,(R Z7447 u28 28),Z3718,Z3718⟩⟩,⟨⟨Z548,(R Z4808 u27 27),Z548,Z548⟩,⟨(R u98 (R Z1762 u66 66) 98),(R (R Z5361 u90 90) u124 124),(R u98 (R Z1762 u66 66) 98),(R u98 (R Z1762 u66 66) 98)⟩,⟨Z2735,Z6876,Z2735,Z2735⟩,⟨(R Z3931 u102 102),Z7616,(R Z3931 u102 102),(R Z3931 u102 102)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4967 u29 29),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1928,(R (R Z5521 u29 29) u102 102),Z1928,Z1928⟩,⟨Z3018,Z7021,Z3018,Z3018⟩,⟨(R Z4160 u84 84),Z7824,(R Z4160 u84 84),(R Z4160 u84 84)⟩⟩⟩,⟨⟨⟨(R Z192 u84 84),(R Z4397 u29 29),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R (R Z1044 u23 23) u29 29),(R Z5133 u84 84),(R (R Z1044 u23 23) u29 29),(R (R Z1044 u23 23) u29 29)⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5756 u107 107),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3525,(R (R Z7253 u28 28) u44 44),Z3525,Z3525⟩⟩,⟨⟨(R u1 Z398 1),(R Z4643 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1310 u28 28) u30 30),(R (R Z5259 u102 102) u107 107),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2637,(R Z6775 u44 44),Z2637,Z2637⟩,⟨Z3778,Z7488,Z3778,Z3778⟩⟩,⟨⟨Z586,(R Z4854 u102 102),Z586,Z586⟩,⟨Z1797,(R (R (R Z5388 u90 90) u107 107) u124 124),Z1797,Z1797⟩,⟨(R u62 Z2780 62),Z6895,(R u62 Z2780 62),(R u62 Z2780 62)⟩,⟨Z4020,(R Z7650 u28 28),Z4020,Z4020⟩⟩,⟨⟨Z795,(R Z5004 u102 102),Z795,Z795⟩,⟨(R u7 Z1995 7),(R Z5543 u29 29),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3318,Z7062,Z3318,Z3318⟩,⟨Z4222,(R Z7849 u44 44),Z4222,Z4222⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4276 u90 90),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z856 65),(R Z5045 u124 124),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u120 Z2062 120),(R (R Z5654 u102 102) u107 107),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3378,Z7105,Z3378,Z3378⟩⟩,⟨⟨(R (R Z296 u66 66) u102 102),(R Z4505 u124 124),(R (R Z296 u66 66) u102 102),(R (R Z296 u66 66) u102 102)⟩,⟨Z1082,(R Z5166 u84 84),Z1082,Z1082⟩,⟨(R (R Z2451 u112 112) u127 127),(R (R Z5812 u107 107) u124 124),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,⟨Z3619,Z7302,Z3619,Z3619⟩⟩,⟨⟨Z460,(R Z4751 u84 84),Z460,Z460⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),(R Z5290 u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨Z2663,Z6813,Z2663,Z2663⟩,⟨Z3833,(R Z7548 u44 44),Z3833,Z3833⟩⟩,⟨⟨Z631,(R (R Z4919 u84 84) u124 124),Z631,Z631⟩,⟨Z1851,(R (R Z5445 u27 27) u107 107),Z1851,Z1851⟩,⟨(R u128 (R u120 Z2912 120) 128),(R Z6942 u44 44),(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩,⟨(R Z4079 u102 102),(R Z7723 u44 44),(R Z4079 u102 102),(R Z4079 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4315 u27 27) u29 29),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z915 u66 66) u90 90),(R (R (R Z5079 u84 84) u90 90) u107 107),(R (R Z915 u66 66) u90 90),(R (R Z915 u66 66) u90 90)⟩,⟨(R (R (R Z2157 u34 34) u44 44) u46 46),Z5693,(R (R (R Z2157 u34 34) u44 44) u46 46),(R (R (R Z2157 u34 34) u44 44) u46 46)⟩,⟨Z3427,Z7155,Z3427,Z3427⟩⟩,⟨⟨(R u71 Z331 71),(R Z4554 u107 107),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5204 u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u121 Z2538 121),Z6716,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3672,(R Z7413 u28 28),Z3672,Z3672⟩⟩,⟨⟨(R (R Z519 u15 15) u27 27),(R Z4787 u90 90),(R (R Z519 u15 15) u27 27),(R (R Z519 u15 15) u27 27)⟩,⟨(R u98 (R u65 Z1695 65) 98),(R (R (R Z5329 u29 29) u90 90) u102 102),(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2690,(R (R Z6844 u28 28) u44 44),Z2690,Z2690⟩,⟨Z3877,Z7587,Z3877,Z3877⟩⟩,⟨⟨Z663,(R Z4944 u90 90),Z663,Z663⟩,⟨Z1893,(R (R Z5473 u27 27) u107 107),Z1893,Z1893⟩,⟨(R (R u57 Z2948 57) u61 61),(R Z6978 u44 44),(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,⟨(R Z4124 u84 84),(R Z7760 u28 28),(R Z4124 u84 84),(R Z4124 u84 84)⟩⟩⟩,⟨⟨⟨Z160,(R (R Z4377 u29 29) u102 102),Z160,Z160⟩,⟨Z973,(R (R (R Z5104 u29 29) u84 84) u102 102),Z973,Z973⟩,⟨(R (R (R Z2289 u107 107) u112 112) u124 124),(R Z5726 u102 102),(R (R (R Z2289 u107 107) u112 112) u124 124),(R (R (R Z2289 u107 107) u112 112) u124 124)⟩,⟨Z3498,Z7200,Z3498,Z3498⟩⟩,⟨⟨(R u71 Z363 71),(R Z4607 u107 107),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u120 Z1212 120),(R Z5230 u29 29),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u98 Z2589 98),Z6746,(R u98 Z2589 98),(R u98 Z2589 98)⟩,⟨Z3735,(R Z7451 u28 28),Z3735,Z3735⟩⟩,⟨⟨Z574,(R (R Z4817 u29 29) u107 107),Z574,Z574⟩,⟨Z1767,(R (R Z5367 u90 90) u102 102),Z1767,Z1767⟩,⟨(R Z2743 u61 61),Z6881,(R Z2743 u61 61),(R Z2743 u61 61)⟩,⟨Z3976,Z7625,Z3976,Z3976⟩⟩,⟨⟨(R u71 Z740 71),(R Z4971 u29 29),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1946 u34 34) u46 46),(R Z5526 u29 29),(R (R Z1946 u34 34) u46 46),(R (R Z1946 u34 34) u46 46)⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7029,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩,⟨(R Z4176 u84 84),(R Z7828 u44 44),(R Z4176 u84 84),(R Z4176 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4402 u29 29),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1051,(R (R (R Z5139 u84 84) u102 102) u107 107),Z1051,Z1051⟩,⟨Z2339,Z5764,Z2339,Z2339⟩,⟨Z3534,Z7273,Z3534,Z3534⟩⟩,⟨⟨(R u65 Z421 65),(R Z4685 u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1369,(R Z5264 u102 102),Z1369,Z1369⟩,⟨Z2644,(R Z6783 u28 28),Z2644,Z2644⟩,⟨Z3789,(R Z7497 u44 44),Z3789,Z3789⟩⟩,⟨⟨Z590,(R Z4866 u124 124),Z590,Z590⟩,⟨(R Z1815 u107 107),(R Z5403 u90 90),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u62 Z2792 62),Z6899,(R u62 Z2792 62),(R u62 Z2792 62)⟩,⟨Z4034,Z7680,Z4034,Z4034⟩⟩,⟨⟨(R (R Z809 u96 96) u112 112),(R (R Z5010 u102 102) u124 124),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u71 Z2010 71),(R (R Z5549 u29 29) u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z3323,Z7068,Z3323,Z3323⟩,Z4236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4283 u90 90),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z871,(R (R Z5058 u27 27) u84 84),Z871,Z871⟩,⟨(R u57 Z2086 57),(R (R Z5661 u102 102) u124 124),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3385,Z7121,Z3385,Z3385⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4518 u102 102) u107 107),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1089,(R Z5179 u84 84),Z1089,Z1089⟩,⟨(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R Z5830 u124 124),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2475 u44 44) u46 46) 48) u64 64)⟩,⟨Z3644,Z7341,Z3644,Z3644⟩⟩,⟨⟨Z473,(R (R Z4757 u84 84) u102 102),Z473,Z473⟩,⟨(R (R (R Z1497 u94 94) u95 95) u125 125),(R Z5305 u124 124),(R (R (R Z1497 u94 94) u95 95) u125 125),(R (R (R Z1497 u94 94) u95 95) u125 125)⟩,⟨Z2668,Z6817,Z2668,Z2668⟩,⟨Z3859,(R Z7561 u44 44),Z3859,Z3859⟩⟩,⟨⟨Z638,Z4927,Z638,Z638⟩,⟨(R u98 Z1856 98),(R (R Z5452 u27 27) u124 124),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u128 (R u120 Z2922 120) 128),Z6954,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩,⟨(R Z4088 u107 107),(R Z7729 u44 44),(R Z4088 u107 107),(R Z4088 u107 107)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4330 u27 27),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z938 u23 23) u27 27),(R (R (R Z5086 u84 84) u90 90) u124 124),(R (R Z938 u23 23) u27 27),(R (R Z938 u23 23) u27 27)⟩,⟨Z2166,(R Z5703 u124 124),Z2166,Z2166⟩,⟨Z3443,Z7166,Z3443,Z3443⟩⟩,⟨⟨(R u7 Z335 7),Z4570,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5211 u27 27) u102 102),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u121 Z2547 121),(R Z6727 u44 44),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3690,Z7420,Z3690,Z3690⟩⟩,⟨⟨Z531,(R Z4793 u90 90),Z531,Z531⟩,⟨(R u65 Z1703 65),(R (R Z5334 u29 29) u90 90),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2695,Z6864,Z2695,Z2695⟩,⟨Z3881,(R (R Z7593 u28 28) u44 44),Z3881,Z3881⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R (R Z4950 u90 90) u124 124),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1911,(R (R (R Z5479 u27 27) u107 107) u124 124),Z1911,Z1911⟩,⟨(R u121 Z2961 121),Z6990,(R u121 Z2961 121),(R u121 Z2961 121)⟩,⟨(R (R Z4134 u29 29) u84 84),(R (R Z7764 u28 28) u44 44),(R (R Z4134 u29 29) u84 84),(R (R Z4134 u29 29) u84 84)⟩⟩⟩,⟨⟨⟨Z164,(R Z4382 u29 29),Z164,Z164⟩,⟨Z980,(R (R Z5110 u29 29) u84 84),Z980,Z980⟩,⟨(R (R (R Z2293 u107 107) u112 112) u124 124),(R Z5738 u102 102),(R (R (R Z2293 u107 107) u112 112) u124 124),(R (R (R Z2293 u107 107) u112 112) u124 124)⟩,⟨Z3505,Z7224,Z3505,Z3505⟩⟩,⟨⟨(R u71 Z367 71),Z4628,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u57 Z1244 57),Z5248,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2613,(R Z6754 u28 28),Z2613,Z2613⟩,⟨Z3756,Z7471,Z3756,Z3756⟩⟩,⟨⟨Z578,(R (R Z4824 u29 29) u124 124),Z578,Z578⟩,⟨Z1779,(R Z5376 u90 90),Z1779,Z1779⟩,⟨Z2761,Z6885,Z2761,Z2761⟩,⟨(R Z3990 u27 27),(R Z7629 u44 44),(R Z3990 u27 27),(R Z3990 u27 27)⟩⟩,⟨⟨(R Z754 u95 95),(R (R Z4977 u29 29) u124 124),(R Z754 u95 95),(R Z754 u95 95)⟩,⟨Z1977,(R (R Z5532 u29 29) u102 102),Z1977,Z1977⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),Z7036,(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩,⟨(R Z4195 u27 27),(R Z7837 u44 44),(R Z4195 u27 27),(R Z4195 u27 27)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4415 u29 29) u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1058,(R (R Z5144 u84 84) u102 102),Z1058,Z1058⟩,⟨(R (R Z2346 u110 110) u125 125),(R Z5777 u124 124),(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3550,Z7281,Z3550,Z3550⟩⟩,⟨⟨(R u65 Z428 65),(R Z4702 u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1377,Z5271,Z1377,Z1377⟩,⟨Z2648,(R Z6789 u44 44),Z2648,Z2648⟩,⟨Z3800,(R Z7512 u28 28),Z3800,Z3800⟩⟩,⟨⟨Z594,Z4877,Z594,Z594⟩,⟨Z1824,(R (R Z5413 u90 90) u124 124),Z1824,Z1824⟩,⟨(R u63 Z2842 63),Z6915,(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨(R Z4050 u84 84),Z7686,(R Z4050 u84 84),(R Z4050 u84 84)⟩⟩,⟨⟨(R u1 Z817 1),Z5016,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u71 Z2018 71),(R (R Z5555 u29 29) u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3337,Z7076,Z3337,Z3337⟩,(R Z4247 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4259 u29 29) u90 90),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z843 65),(R Z5025 u107 107),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2024,(R (R Z5564 u29 29) u124 124),Z2024,Z2024⟩,⟨Z3355,Z7081,Z3355,Z3355⟩⟩,⟨⟨Z268,Z4482,Z268,Z268⟩,⟨Z1072,(R Z5153 u84 84),Z1072,Z1072⟩,⟨(R u48 Z2406 48),(R Z5792 u107 107),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3569,(R Z7289 u44 44),Z3569,Z3569⟩⟩,⟨⟨Z446,(R Z4733 u84 84),Z446,Z446⟩,⟨(R Z1390 u95 95),(R Z5279 u107 107),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2656,Z6799,Z2656,Z2656⟩,⟨Z3817,(R Z7524 u28 28),Z3817,Z3817⟩⟩,⟨⟨Z599,(R (R Z4907 u29 29) u84 84),Z599,Z599⟩,⟨(R Z1843 u44 44),(R (R Z5423 u27 27) u29 29),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨(R u120 Z2857 120),Z6927,(R u120 Z2857 120),(R u120 Z2857 120)⟩,⟨(R Z4059 u90 90),(R Z7695 u28 28),(R Z4059 u90 90),(R Z4059 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4296 u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z882,(R Z5067 u84 84),Z882,Z882⟩,⟨(R u121 Z2115 121),(R Z5674 u107 107),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3413,(R Z7132 u28 28),Z3413,Z3413⟩⟩,⟨⟨(R u71 Z324 71),(R Z4535 u102 102),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1100 u30 30),(R (R Z5194 u29 29) u90 90),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2507,Z6029,Z2507,Z2507⟩,⟨Z3653,Z7398,Z3653,Z3653⟩⟩,⟨⟨(R (R Z491 u66 66) u90 90),(R Z4770 u29 29),(R (R Z491 u66 66) u90 90),(R (R Z491 u66 66) u90 90)⟩,⟨Z1659,(R (R (R Z5318 u27 27) u90 90) u107 107),Z1659,Z1659⟩,⟨Z2676,Z6833,Z2676,Z2676⟩,⟨Z3864,Z7576,Z3864,Z3864⟩⟩,⟨⟨Z649,Z4933,Z649,Z649⟩,⟨Z1861,(R (R Z5460 u27 27) u102 102),Z1861,Z1861⟩,⟨(R u57 Z2936 57),Z6964,(R u57 Z2936 57),(R u57 Z2936 57)⟩,⟨Z4104,(R Z7751 u28 28),Z4104,Z4104⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4347 u27 27),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z961,(R (R (R Z5093 u27 27) u84 84) u107 107),Z961,Z961⟩,⟨Z2207,(R Z5713 u102 102),Z2207,Z2207⟩,⟨Z3452,Z7189,Z3452,Z3452⟩⟩,⟨⟨(R u7 Z340 7),(R Z4582 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1171 71),(R (R Z5220 u27 27) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2567,Z6735,Z2567,Z2567⟩,⟨Z3713,(R Z7440 u44 44),Z3713,Z3713⟩⟩,⟨⟨(R Z545 u107 107),(R (R Z4802 u27 27) u102 102),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R u98 Z1752 98),(R (R Z5354 u90 90) u107 107),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2722,Z6872,Z2722,Z2722⟩,⟨(R Z3903 u84 84),Z7613,(R Z3903 u84 84),(R Z3903 u84 84)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4960 u27 27),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R Z1922 u102 102),(R (R Z5497 u27 27) u124 124),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u62 (R u57 Z2970 57) 62),(R Z7018 u44 44),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,⟨(R Z4152 u84 84),Z7821,(R Z4152 u84 84),(R Z4152 u84 84)⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),(R Z4390 u29 29),(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R Z992 u28 28),(R (R Z5129 u84 84) u107 107),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),(R (R Z5748 u102 102) u124 124),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,Z7246,Z3521,Z3521⟩⟩,⟨⟨Z387,Z4636,Z387,Z387⟩,⟨(R u121 Z1279 121),Z5254,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2632,Z6762,Z2632,Z2632⟩,⟨Z3763,(R Z7483 u44 44),Z3763,Z3763⟩⟩,⟨⟨Z583,(R Z4849 u102 102),Z583,Z583⟩,⟨Z1790,(R (R Z5384 u90 90) u107 107),Z1790,Z1790⟩,⟨(R (R Z2770 u118 118) u125 125),Z6890,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩,⟨Z4012,Z7641,Z4012,Z4012⟩⟩,⟨⟨(R u48 (R u32 Z777 32) 48),(R Z5000 u124 124),(R u48 (R u32 Z777 32) 48),(R u48 (R u32 Z777 32) 48)⟩,⟨(R u7 Z1990 7),(R (R Z5538 u29 29) u102 102),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),Z7056,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64),(R (R u62 (R (R (R Z3194 u30 30) u46 46) u61 61) 62) u64 64)⟩,⟨(R Z4211 u102 102),(R Z7844 u44 44),(R Z4211 u102 102),(R Z4211 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4270 u90 90) u102 102),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R Z5034 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u48 Z2045 48),(R Z5577 u29 29),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3373,Z7100,Z3373,Z3373⟩⟩,⟨⟨Z287,Z4495,Z287,Z287⟩,⟨Z1076,(R (R Z5160 u84 84) u107 107),Z1076,Z1076⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R Z5805 u107 107) u124 124),(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,⟨Z3615,(R Z7297 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z456,Z4745,Z456,Z456⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z5286,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2660,(R Z6808 u28 28),Z2660,Z2660⟩,⟨Z3824,(R Z7529 u28 28),Z3824,Z3824⟩⟩,⟨⟨Z626,(R Z4915 u84 84),Z626,Z626⟩,⟨(R u98 Z1848 98),(R (R (R Z5429 u27 27) u29 29) u124 124),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u128 (R u120 Z2909 120) 128),Z6939,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩,⟨(R Z4066 u29 29),Z7715,(R Z4066 u29 29),(R Z4066 u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4307 u90 90) u124 124),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z5073 u27 27) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,⟨(R u121 Z2128 121),Z5681,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3422,(R Z7136 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4546 u102 102) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1105,(R (R Z5199 u90 90) u107 107),Z1105,Z1105⟩,⟨(R u57 Z2518 57),(R Z6689 u44 44),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3663,Z7408,Z3663,Z3663⟩⟩,⟨⟨(R Z515 u15 15),(R Z4782 u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R (R Z5323 u27 27) u90 90),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2686,Z6837,Z2686,Z2686⟩,⟨Z3874,(R Z7584 u44 44),Z3874,Z3874⟩⟩,⟨⟨Z653,(R (R Z4941 u90 90) u102 102),Z653,Z653⟩,⟨Z1869,(R Z5467 u27 27),Z1869,Z1869⟩,⟨(R u57 Z2945 57),Z6970,(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨(R Z4114 u124 124),(R Z7756 u28 28),(R Z4114 u124 124),(R Z4114 u124 124)⟩⟩⟩,⟨⟨⟨Z156,(R Z4374 u29 29),Z156,Z156⟩,⟨(R Z968 u84 84),(R (R Z5098 u27 27) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z2213 u44 44),(R (R Z5720 u102 102) u107 107),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3458,Z7197,Z3458,Z3458⟩⟩,⟨⟨(R u7 Z344 7),(R Z4602 u107 107),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1194,(R (R Z5226 u29 29) u107 107),Z1194,Z1194⟩,⟨(R Z2584 u34 34),Z6743,(R Z2584 u34 34),(R Z2584 u34 34)⟩,⟨Z3719,(R Z7448 u28 28),Z3719,Z3719⟩⟩,⟨⟨Z551,(R (R Z4811 u27 27) u124 124),Z551,Z551⟩,⟨(R (R u98 (R Z1763 u66 66) 98) u102 102),(R (R Z5363 u90 90) u102 102),(R (R u98 (R Z1763 u66 66) 98) u102 102),(R (R u98 (R Z1763 u66 66) 98) u102 102)⟩,⟨Z2738,(R Z6878 u44 44),Z2738,Z2738⟩,⟨(R Z3939 u107 107),Z7621,(R Z3939 u107 107),(R Z3939 u107 107)⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R Z4968 u29 29) u102 102),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1934,(R Z5522 u29 29),Z1934,Z1934⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7025,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩,⟨(R Z4168 u84 84),Z7825,(R Z4168 u84 84),(R Z4168 u84 84)⟩⟩⟩,⟨⟨⟨Z194,(R Z4398 u29 29),Z194,Z194⟩,⟨(R Z1046 u23 23),(R Z5134 u84 84),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2332,(R Z5757 u107 107),Z2332,Z2332⟩,⟨Z3528,(R Z7254 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u1 Z402 1),Z4675,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5260 u102 102),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2640,Z6779,Z2640,Z2640⟩,⟨Z3780,(R Z7491 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z587,(R Z4855 u102 102),Z587,Z587⟩,⟨Z1803,(R Z5391 u90 90),Z1803,Z1803⟩,⟨(R u62 Z2781 62),Z6896,(R u62 Z2781 62),(R u62 Z2781 62)⟩,⟨Z4028,Z7668,Z4028,Z4028⟩⟩,⟨⟨(R Z806 u112 112),(R Z5006 u102 102),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u7 Z1996 7),(R Z5545 u29 29),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3319,Z7063,Z3319,Z3319⟩,⟨Z4223,(R Z7850 u44 44),Z4223,Z4223⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4278 u90 90) u107 107),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z859,Z5047,Z859,Z859⟩,⟨(R u120 Z2075 120),(R Z5655 u102 102),(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3380,(R Z7114 u44 44),Z3380,Z3380⟩⟩,⟨⟨(R (R Z298 u66 66) u102 102),(R Z4506 u124 124),(R (R Z298 u66 66) u102 102),(R (R Z298 u66 66) u102 102)⟩,⟨Z1083,(R Z5167 u84 84),Z1083,Z1083⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z5823,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,⟨Z3620,(R Z7303 u44 44),Z3620,Z3620⟩⟩,⟨⟨Z462,(R (R Z4752 u84 84) u90 90),Z462,Z462⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),Z5299,(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨Z2664,(R Z6814 u44 44),Z2664,Z2664⟩,⟨Z3835,Z7549,Z3835,Z3835⟩⟩,⟨⟨Z632,(R Z4921 u90 90),Z632,Z632⟩,⟨Z1852,(R Z5448 u27 27),Z1852,Z1852⟩,⟨(R u128 (R u120 Z2913 120) 128),Z6944,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩,⟨(R Z4080 u102 102),Z7725,(R Z4080 u102 102),(R Z4080 u102 102)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4322 u27 27),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z5080 u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,⟨(R (R Z2159 u44 44) u46 46),Z5694,(R (R Z2159 u44 44) u46 46),(R (R Z2159 u44 44) u46 46)⟩,⟨Z3428,Z7156,Z3428,Z3428⟩⟩,⟨⟨(R u71 Z332 71),Z4560,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1125 u118 118),(R (R Z5206 u90 90) u124 124),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u121 Z2541 121),Z6718,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3675,Z7416,Z3675,Z3675⟩⟩,⟨⟨Z520,(R (R Z4788 u90 90) u102 102),Z520,Z520⟩,⟨(R u65 Z1698 65),(R (R Z5330 u29 29) u90 90),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2691 u56 56),(R Z6845 u28 28),(R Z2691 u56 56),(R Z2691 u56 56)⟩,⟨Z3878,(R Z7590 u28 28),Z3878,Z3878⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z4946 u90 90),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1894,(R (R Z5475 u27 27) u107 107),Z1894,Z1894⟩,⟨(R u121 Z2955 121),Z6980,(R u121 Z2955 121),(R u121 Z2955 121)⟩,⟨(R (R Z4127 u84 84) u90 90),(R Z7761 u28 28),(R (R Z4127 u84 84) u90 90),(R (R Z4127 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z4378 u29 29) u102 102),Z161,Z161⟩,⟨Z974,(R (R Z5105 u29 29) u84 84),Z974,Z974⟩,⟨(R (R Z2290 u107 107) u112 112),(R Z5727 u102 102),(R (R Z2290 u107 107) u112 112),(R (R Z2290 u107 107) u112 112)⟩,⟨Z3500,Z7210,Z3500,Z3500⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4614 u107 107) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u120 Z1224 120),(R Z5231 u29 29),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u98 Z2596 98),Z6749,(R u98 Z2596 98),(R u98 Z2596 98)⟩,⟨Z3737,(R Z7452 u28 28),Z3737,Z3737⟩⟩,⟨⟨Z575,(R Z4820 u29 29),Z575,Z575⟩,⟨Z1770,(R (R Z5368 u90 90) u102 102),Z1770,Z1770⟩,⟨(R Z2744 u61 61),Z6882,(R Z2744 u61 61),(R Z2744 u61 61)⟩,⟨(R Z3979 u84 84),Z7626,(R Z3979 u84 84),(R Z3979 u84 84)⟩⟩,⟨⟨(R u71 Z742 71),(R Z4973 u29 29),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1948 u46 46),(R Z5527 u29 29),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7031 u44 44),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩,⟨(R (R Z4182 u84 84) u124 124),Z7830,(R (R Z4182 u84 84) u124 124),(R (R Z4182 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4407 u29 29),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1053,(R (R Z5140 u84 84) u102 102),Z1053,Z1053⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5766 u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3545,(R Z7274 u44 44),Z3545,Z3545⟩⟩,⟨⟨(R u65 Z422 65),(R Z4687 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1370,(R (R Z5266 u102 102) u124 124),Z1370,Z1370⟩,⟨Z2645,Z6786,Z2645,Z2645⟩,⟨Z3793,Z7498,Z3793,Z3793⟩⟩,⟨⟨Z591,(R Z4868 u107 107),Z591,Z591⟩,⟨(R Z1816 u107 107),(R Z5404 u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R Z2795 u56 56),Z6900,(R Z2795 u56 56),(R Z2795 u56 56)⟩,⟨Z4036,(R Z7682 u44 44),Z4036,Z4036⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z5012 u107 107),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u71 Z2012 71),(R (R Z5551 u29 29) u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3326,Z7070,Z3326,Z3326⟩,Z4237⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4284 u90 90),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z875,(R (R Z5059 u29 29) u84 84),Z875,Z875⟩,⟨(R u57 Z2089 57),Z5667,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3386,Z7123,Z3386,Z3386⟩⟩,⟨⟨(R u71 Z319 71),(R Z4523 u102 102),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1092,(R (R Z5181 u84 84) u124 124),Z1092,Z1092⟩,⟨(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R Z5833 u124 124),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64),(R (R u48 (R (R Z2477 u44 44) u46 46) 48) u64 64)⟩,⟨Z3645,(R Z7359 u28 28),Z3645,Z3645⟩⟩,⟨⟨Z479,(R Z4762 u84 84),Z479,Z479⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5308 u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2669,Z6826,Z2669,Z2669⟩,⟨Z3860,(R Z7562 u44 44),Z3860,Z3860⟩⟩,⟨⟨Z641,(R Z4928 u107 107),Z641,Z641⟩,⟨(R u98 Z1857 98),(R (R Z5454 u27 27) u102 102),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u120 Z2923 120),(R Z6955 u44 44),(R u120 Z2923 120),(R u120 Z2923 120)⟩,⟨Z4092,Z7730,Z4092,Z4092⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4331 u27 27),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z940 u23 23),(R (R (R Z5088 u27 27) u29 29) u84 84),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u98 Z2171 98),(R (R Z5708 u102 102) u107 107),(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3445,(R Z7167 u44 44),Z3445,Z3445⟩⟩,⟨⟨(R u7 Z336 7),Z4571,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1158 71),(R (R Z5213 u27 27) u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2548 121),Z6729,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3696,Z7421,Z3696,Z3696⟩⟩,⟨⟨Z540,(R Z4794 u90 90),Z540,Z540⟩,⟨(R u65 Z1704 65),(R (R Z5335 u29 29) u90 90),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u120 Z2698 120),(R Z6865 u44 44),(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3882,(R Z7594 u28 28),Z3882,Z3882⟩⟩,⟨⟨Z679,(R Z4954 u27 27),Z679,Z679⟩,⟨Z1914,(R Z5482 u27 27),Z1914,Z1914⟩,⟨(R u121 Z2962 121),(R (R Z6997 u28 28) u44 44),(R u121 Z2962 121),(R u121 Z2962 121)⟩,⟨(R (R Z4135 u29 29) u84 84),(R (R Z7765 u28 28) u44 44),(R (R Z4135 u29 29) u84 84),(R (R Z4135 u29 29) u84 84)⟩⟩⟩,⟨⟨⟨Z165,(R Z4383 u29 29),Z165,Z165⟩,⟨Z982,(R (R Z5111 u29 29) u84 84),Z982,Z982⟩,⟨(R (R Z2294 u112 112) u124 124),(R Z5739 u102 102),(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨Z3506,Z7233,Z3506,Z3506⟩⟩,⟨⟨(R u71 Z368 71),Z4630,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u57 Z1245 57),(R Z5249 u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2619,Z6757,Z2619,Z2619⟩,⟨Z3758,Z7472,Z3758,Z3758⟩⟩,⟨⟨Z579,(R Z4838 u102 102),Z579,Z579⟩,⟨Z1782,(R Z5377 u90 90),Z1782,Z1782⟩,⟨Z2764,Z6886,Z2764,Z2764⟩,⟨(R Z3994 u29 29),Z7630,(R Z3994 u29 29),(R Z3994 u29 29)⟩⟩,⟨⟨Z758,(R Z4991 u102 102),Z758,Z758⟩,⟨(R u7 Z1981 7),(R (R (R Z5533 u29 29) u102 102) u107 107),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R Z3092 u44 44) u64 64),(R Z7043 u28 28),(R (R Z3092 u44 44) u64 64),(R (R Z3092 u44 44) u64 64)⟩,⟨(R Z4199 u29 29),(R Z7838 u44 44),(R Z4199 u29 29),(R Z4199 u29 29)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4416 u29 29) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1062,(R (R (R Z5146 u84 84) u102 102) u124 124),Z1062,Z1062⟩,⟨(R Z2347 u125 125),(R Z5781 u124 124),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3563,(R Z7283 u44 44),Z3563,Z3563⟩⟩,⟨⟨(R u65 Z430 65),(R Z4703 u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1381,Z5272,Z1381,Z1381⟩,⟨Z2649,Z6790,Z2649,Z2649⟩,⟨Z3801,Z7515,Z3801,Z3801⟩⟩,⟨⟨Z595,(R Z4881 u124 124),Z595,Z595⟩,⟨Z1825,(R (R Z5419 u27 27) u29 29),Z1825,Z1825⟩,⟨(R (R Z2848 u23 23) u56 56),Z6920,(R (R Z2848 u23 23) u56 56),(R (R Z2848 u23 23) u56 56)⟩,⟨(R Z4052 u84 84),(R Z7690 u28 28),(R Z4052 u84 84),(R Z4052 u84 84)⟩⟩,⟨⟨(R u1 Z823 1),Z5017,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u71 Z2019 71),(R (R (R Z5557 u29 29) u107 107) u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3341,Z7077,Z3341,Z3341⟩,(R Z4248 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4260 u29 29) u90 90),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u65 Z845 65),(R (R Z5027 u107 107) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z2030,(R Z5572 u29 29),Z2030,Z2030⟩,⟨Z3357,Z7090,Z3357,Z3357⟩⟩,⟨⟨Z269,Z4484,Z269,Z269⟩,⟨Z1073,(R (R Z5155 u84 84) u124 124),Z1073,Z1073⟩,⟨(R u63 (R u48 Z2407 48) 63),(R (R Z5794 u107 107) u124 124),(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,⟨Z3570,Z7290,Z3570,Z3570⟩⟩,⟨⟨Z450,(R Z4735 u90 90),Z450,Z450⟩,⟨Z1391,(R Z5280 u107 107),Z1391,Z1391⟩,⟨Z2657,Z6801,Z2657,Z2657⟩,⟨Z3818,(R Z7526 u28 28),Z3818,Z3818⟩⟩,⟨⟨(R (R Z620 u15 15) u29 29),(R Z4909 u84 84),(R (R Z620 u15 15) u29 29),(R (R Z620 u15 15) u29 29)⟩,⟨(R u98 Z1845 98),(R (R Z5425 u27 27) u29 29),(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u120 Z2858 120),(R Z6928 u44 44),(R u120 Z2858 120),(R u120 Z2858 120)⟩,⟨(R Z4060 u90 90),(R Z7696 u28 28),(R Z4060 u90 90),(R Z4060 u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4298 u90 90),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z883,(R Z5068 u84 84),Z883,Z883⟩,⟨(R u121 Z2117 121),(R Z5675 u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3415,(R (R Z7133 u28 28) u44 44),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z325 71),(R Z4537 u102 102),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R Z1101 u30 30),(R Z5196 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u57 Z2509 57),Z6041,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3654,Z7400,Z3654,Z3654⟩⟩,⟨⟨(R (R Z492 u66 66) u90 90),Z4772,(R (R Z492 u66 66) u90 90),(R (R Z492 u66 66) u90 90)⟩,⟨(R u1 Z1672 1),(R (R Z5319 u27 27) u90 90),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2680,Z6834,Z2680,Z2680⟩,⟨Z3866,(R Z7578 u28 28),Z3866,Z3866⟩⟩,⟨⟨Z650,(R Z4935 u124 124),Z650,Z650⟩,⟨Z1862,(R (R (R Z5462 u27 27) u102 102) u124 124),Z1862,Z1862⟩,⟨(R u57 Z2939 57),Z6965,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4106,(R Z7752 u28 28),Z4106,Z4106⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4362 u27 27) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z964 u84 84),(R (R Z5094 u27 27) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2209,(R (R Z5715 u102 102) u124 124),Z2209,Z2209⟩,⟨Z3454,Z7190,Z3454,Z3454⟩⟩,⟨⟨(R u7 Z341 7),(R Z4584 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1174 71),(R Z5223 u29 29),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2573,Z6737,Z2573,Z2573⟩,⟨Z3715,Z7442,Z3715,Z3715⟩⟩,⟨⟨Z546,(R (R Z4804 u27 27) u107 107),Z546,Z546⟩,⟨(R (R u98 (R Z1760 u66 66) 98) u102 102),(R Z5355 u90 90),(R (R u98 (R Z1760 u66 66) 98) u102 102),(R (R u98 (R Z1760 u66 66) 98) u102 102)⟩,⟨Z2729,(R Z6874 u44 44),Z2729,Z2729⟩,⟨(R Z3915 u27 27),(R Z7614 u44 44),(R Z3915 u27 27),(R Z3915 u27 27)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4962 u27 27),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1923,(R (R Z5501 u27 27) u124 124),Z1923,Z1923⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7019,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩,⟨(R (R Z4154 u84 84) u107 107),Z7822,(R (R Z4154 u84 84) u107 107),(R (R Z4154 u84 84) u107 107)⟩⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4391 u29 29),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,⟨(R Z996 u28 28),(R Z5130 u84 84),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5753 u107 107),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3522,(R Z7250 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z389 1),(R Z4641 u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1280 121),(R Z5256 u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2634,Z6764,Z2634,Z2634⟩,⟨Z3764,(R Z7484 u44 44),Z3764,Z3764⟩⟩,⟨⟨Z584,(R Z4851 u102 102),Z584,Z584⟩,⟨Z1791,(R (R Z5385 u90 90) u107 107),Z1791,Z1791⟩,⟨(R Z2771 u125 125),(R Z6891 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩,⟨(R Z4014 u107 107),(R (R Z7648 u28 28) u44 44),(R Z4014 u107 107),(R Z4014 u107 107)⟩⟩,⟨⟨(R u48 (R u32 Z778 32) 48),(R Z5002 u102 102),(R u48 (R u32 Z778 32) 48),(R u48 (R u32 Z778 32) 48)⟩,⟨(R u7 Z1992 7),(R (R (R Z5540 u29 29) u102 102) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 (R u31 Z3231 31) 63),(R Z7058 u28 28),(R u63 (R u31 Z3231 31) 63),(R u63 (R u31 Z3231 31) 63)⟩,⟨(R Z4212 u102 102),(R Z7845 u44 44),(R Z4212 u102 102),(R Z4212 u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4271 u90 90) u102 102),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z853 65),Z5042,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u48 Z2048 48),(R (R Z5579 u29 29) u124 124),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z3375,Z7102,Z3375,Z3375⟩⟩,⟨⟨(R Z294 u66 66),Z4497,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨Z1077,(R (R Z5161 u84 84) u107 107),Z1077,Z1077⟩,⟨(R (R Z2449 u107 107) u112 112),(R Z5807 u107 107),(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,⟨Z3616,Z7300,Z3616,Z3616⟩⟩,⟨⟨Z457,Z4746,Z457,Z457⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),Z5287,(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨Z2661,Z6811,Z2661,Z2661⟩,⟨Z3825,(R Z7530 u28 28),Z3825,Z3825⟩⟩,⟨⟨Z628,(R Z4916 u84 84),Z628,Z628⟩,⟨Z1849,(R (R Z5443 u27 27) u102 102),Z1849,Z1849⟩,⟨(R u120 Z2910 120),Z6940,(R u120 Z2910 120),(R u120 Z2910 120)⟩,⟨(R Z4067 u29 29),Z7716,(R Z4067 u29 29),(R Z4067 u29 29)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4308 u90 90) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z913 u66 66) u84 84),(R (R (R Z5074 u29 29) u84 84) u90 90),(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨(R Z2131 u107 107),Z5683,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3424,Z7153,Z3424,Z3424⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4547 u102 102) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1108,(R Z5200 u90 90),Z1108,Z1108⟩,⟨(R u57 Z2521 57),Z6713,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3668,Z7409,Z3668,Z3668⟩⟩,⟨⟨(R Z517 u27 27),(R (R Z4784 u27 27) u90 90),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u98 (R u65 Z1692 65) 98),(R (R (R Z5325 u27 27) u90 90) u124 124),(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R Z2687 u56 56),(R Z6841 u28 28),(R Z2687 u56 56),(R Z2687 u56 56)⟩,⟨Z3875,Z7585,Z3875,Z3875⟩⟩,⟨⟨Z654,(R Z4942 u90 90),Z654,Z654⟩,⟨Z1871,(R Z5469 u27 27),Z1871,Z1871⟩,⟨(R u57 Z2946 57),(R Z6972 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨(R Z4115 u124 124),(R Z7757 u28 28),(R Z4115 u124 124),(R Z4115 u124 124)⟩⟩⟩,⟨⟨⟨Z157,(R Z4375 u29 29),Z157,Z157⟩,⟨Z969,(R (R (R Z5100 u27 27) u84 84) u124 124),Z969,Z969⟩,⟨(R Z2214 u44 44),(R (R Z5721 u102 102) u107 107),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3489,(R Z7198 u44 44),Z3489,Z3489⟩⟩,⟨⟨(R u71 Z361 71),(R Z4605 u107 107),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u32 Z1199 32),(R Z5227 u29 29),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨(R Z2585 u34 34),(R Z6744 u44 44),(R Z2585 u34 34),(R Z2585 u34 34)⟩,⟨Z3722,(R (R Z7449 u28 28) u44 44),Z3722,Z3722⟩⟩,⟨⟨Z557,(R Z4814 u29 29),Z557,Z557⟩,⟨(R (R u98 (R Z1764 u66 66) 98) u102 102),(R (R (R Z5364 u90 90) u102 102) u107 107),(R (R u98 (R Z1764 u66 66) 98) u102 102),(R (R u98 (R Z1764 u66 66) 98) u102 102)⟩,⟨(R Z2740 u61 61),(R Z6879 u44 44),(R Z2740 u61 61),(R Z2740 u61 61)⟩,⟨(R Z3967 u124 124),Z7622,(R Z3967 u124 124),(R Z3967 u124 124)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4969 u29 29),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1940,(R (R Z5523 u29 29) u107 107),Z1940,Z1940⟩,⟨(R u57 Z3020 57),(R Z7027 u44 44),(R u57 Z3020 57),(R u57 Z3020 57)⟩,⟨(R Z4170 u84 84),Z7826,(R Z4170 u84 84),(R Z4170 u84 84)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4399 u29 29),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1049 u23 23) u29 29),(R (R Z5136 u84 84) u124 124),(R (R Z1049 u23 23) u29 29),(R (R Z1049 u23 23) u29 29)⟩,⟨Z2334,(R (R Z5759 u107 107) u124 124),Z2334,Z2334⟩,⟨Z3530,(R Z7255 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u65 Z415 65),Z4676,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1312 u28 28),(R Z5262 u102 102),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2642,Z6780,Z2642,Z2642⟩,⟨Z3784,Z7494,Z3784,Z3784⟩⟩,⟨⟨Z588,(R (R Z4857 u102 102) u124 124),Z588,Z588⟩,⟨(R Z1813 u107 107),(R Z5393 u90 90),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u62 Z2789 62),(R Z6897 u44 44),(R u62 Z2789 62),(R u62 Z2789 62)⟩,⟨Z4030,Z7671,Z4030,Z4030⟩⟩,⟨⟨(R (R Z807 u96 96) u112 112),(R Z5007 u102 102),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u7 Z1997 7),(R Z5546 u29 29),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3321,(R Z7064 u44 44),Z3321,Z3321⟩,⟨Z4231,(R Z7851 u44 44),Z4231,Z4231⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4279 u90 90) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z864,(R Z5049 u124 124),Z864,Z864⟩,⟨(R (R Z2078 u102 102) u112 112),(R Z5657 u102 102),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3382,Z7115,Z3382,Z3382⟩⟩,⟨⟨(R u7 Z306 7),(R Z4508 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1086,(R (R Z5170 u84 84) u124 124),Z1086,Z1086⟩,⟨(R (R Z2453 u107 107) u127 127),Z5824,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,⟨Z3627,Z7305,Z3627,Z3627⟩⟩,⟨⟨Z467,(R (R Z4753 u27 27) u84 84),Z467,Z467⟩,⟨(R (R (R Z1495 u94 94) u95 95) u125 125),(R Z5301 u124 124),(R (R (R Z1495 u94 94) u95 95) u125 125),(R (R (R Z1495 u94 94) u95 95) u125 125)⟩,⟨Z2665,Z6815,Z2665,Z2665⟩,⟨Z3854,(R Z7557 u44 44),Z3854,Z3854⟩⟩,⟨⟨Z635,Z4925,Z635,Z635⟩,⟨Z1854,(R Z5449 u27 27),Z1854,Z1854⟩,⟨(R u120 Z2914 120),Z6948,(R u120 Z2914 120),(R u120 Z2914 120)⟩,⟨Z4084,(R Z7727 u44 44),Z4084,Z4084⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4325 u27 27) u102 102),Z88,Z88⟩,⟨Z917,(R (R Z5083 u84 84) u90 90),Z917,Z917⟩,⟨(R (R (R Z2162 u34 34) u44 44) u46 46),(R Z5696 u124 124),(R (R (R Z2162 u34 34) u44 44) u46 46),(R (R (R Z2162 u34 34) u44 44) u46 46)⟩,⟨Z3430,(R Z7163 u44 44),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z333 71),Z4567,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5208 u27 27) u29 29),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u121 Z2542 121),Z6720,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3677,Z7418,Z3677,Z3677⟩⟩,⟨⟨Z522,(R Z4789 u90 90),Z522,Z522⟩,⟨(R u65 Z1700 65),(R (R (R Z5331 u29 29) u90 90) u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2692 u56 56),(R Z6846 u28 28),(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3879,(R Z7591 u28 28),Z3879,Z3879⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4947 u90 90),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1897,(R (R Z5476 u27 27) u107 107),Z1897,Z1897⟩,⟨(R u121 Z2956 121),Z6985,(R u121 Z2956 121),(R u121 Z2956 121)⟩,⟨(R (R Z4128 u84 84) u90 90),(R Z7762 u28 28),(R (R Z4128 u84 84) u90 90),(R (R Z4128 u84 84) u90 90)⟩⟩⟩,⟨⟨⟨Z162,(R (R Z4379 u29 29) u102 102),Z162,Z162⟩,⟨Z976,(R (R (R Z5106 u29 29) u84 84) u107 107),Z976,Z976⟩,⟨(R (R (R Z2291 u107 107) u112 112) u124 124),(R Z5728 u102 102),(R (R (R Z2291 u107 107) u112 112) u124 124),(R (R (R Z2291 u107 107) u112 112) u124 124)⟩,⟨Z3501,(R Z7217 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4615 u107 107) u124 124),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R (R Z1229 u84 84) u96 96),(R (R Z5233 u29 29) u124 124),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u98 Z2602 98),Z6751,(R u98 Z2602 98),(R u98 Z2602 98)⟩,⟨Z3738,Z7469,Z3738,Z3738⟩⟩,⟨⟨Z576,(R Z4821 u29 29),Z576,Z576⟩,⟨Z1771,(R (R Z5369 u90 90) u102 102),Z1771,Z1771⟩,⟨(R Z2745 u61 61),Z6883,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨(R Z3986 u90 90),(R Z7627 u44 44),(R Z3986 u90 90),(R Z3986 u90 90)⟩⟩,⟨⟨(R u71 Z746 71),(R Z4974 u29 29),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R Z1949 u34 34) u46 46),(R Z5528 u29 29),(R (R Z1949 u34 34) u46 46),(R (R Z1949 u34 34) u46 46)⟩,⟨(R u57 Z3032 57),(R Z7032 u44 44),(R u57 Z3032 57),(R u57 Z3032 57)⟩,⟨(R (R Z4183 u84 84) u124 124),Z7831,(R (R Z4183 u84 84) u124 124),(R (R Z4183 u84 84) u124 124)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4408 u29 29),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1054,(R (R Z5142 u84 84) u102 102),Z1054,Z1054⟩,⟨(R (R Z2344 u110 110) u125 125),Z5774,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3546,Z7275,Z3546,Z3546⟩⟩,⟨⟨(R u65 Z424 65),Z4695,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1375,(R Z5268 u107 107),Z1375,Z1375⟩,⟨Z2646,Z6787,Z2646,Z2646⟩,⟨Z3795,(R Z7502 u28 28),Z3795,Z3795⟩⟩,⟨⟨Z592,(R Z4870 u107 107),Z592,Z592⟩,⟨(R Z1817 u107 107),(R (R Z5406 u90 90) u124 124),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2825,Z6910,Z2825,Z2825⟩,⟨(R Z4042 u124 124),(R Z7683 u44 44),(R Z4042 u124 124),(R Z4042 u124 124)⟩⟩,⟨⟨Z811,Z5013,Z811,Z811⟩,⟨(R u71 Z2013 71),(R (R Z5553 u29 29) u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3327,(R Z7072 u28 28),Z3327,Z3327⟩,Z4240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4291 u90 90),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z877,(R Z5061 u84 84),Z877,Z877⟩,⟨(R u57 Z2095 57),Z5668,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3388,(R Z7124 u44 44),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z320 71),(R Z4524 u102 102),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1095,(R Z5183 u84 84),Z1095,Z1095⟩,⟨(R (R u48 (R Z2478 u46 46) 48) u64 64),(R Z5855 u124 124),(R (R u48 (R Z2478 u46 46) 48) u64 64),(R (R u48 (R Z2478 u46 46) 48) u64 64)⟩,⟨Z3647,(R Z7360 u28 28),Z3647,Z3647⟩⟩,⟨⟨(R (R Z487 u66 66) u90 90),(R Z4764 u84 84),(R (R Z487 u66 66) u90 90),(R (R Z487 u66 66) u90 90)⟩,⟨(R (R Z1499 u95 95) u125 125),(R (R Z5315 u27 27) u90 90),(R (R Z1499 u95 95) u125 125),(R (R Z1499 u95 95) u125 125)⟩,⟨Z2670,Z6827,Z2670,Z2670⟩,⟨Z3861,(R Z7563 u44 44),Z3861,Z3861⟩⟩,⟨⟨Z644,Z4929,Z644,Z644⟩,⟨(R u98 Z1858 98),(R (R (R Z5455 u27 27) u102 102) u107 107),(R u98 Z1858 98),(R u98 Z1858 98)⟩,⟨(R u128 (R u120 Z2924 120) 128),Z6959,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩,⟨Z4099,Z7732,Z4099,Z4099⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4334 u27 27) u107 107),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z942 u23 23) u27 27),(R (R Z5090 u27 27) u84 84),(R (R Z942 u23 23) u27 27),(R (R Z942 u23 23) u27 27)⟩,⟨(R u98 Z2177 98),(R Z5709 u102 102),(R u98 Z2177 98),(R u98 Z2177 98)⟩,⟨Z3446,(R Z7168 u44 44),Z3446,Z3446⟩⟩,⟨⟨(R u7 Z337 7),Z4575,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1161 71),(R Z5216 u27 27),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 Z2550 121),Z6731,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3707,(R Z7424 u28 28),Z3707,Z3707⟩⟩,⟨⟨(R Z541 u107 107),(R (R Z4797 u90 90) u124 124),(R Z541 u107 107),(R Z541 u107 107)⟩,⟨(R u98 Z1740 98),(R (R Z5336 u29 29) u90 90),(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R u120 Z2704 120),Z6866,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3883,(R Z7595 u28 28),Z3883,Z3883⟩⟩,⟨⟨Z680,(R (R Z4955 u27 27) u102 102),Z680,Z680⟩,⟨(R Z1919 u102 102),(R (R Z5486 u27 27) u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z2963 121),(R Z6999 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩,⟨(R (R Z4136 u29 29) u84 84),(R Z7766 u28 28),(R (R Z4136 u29 29) u84 84),(R (R Z4136 u29 29) u84 84)⟩⟩⟩,⟨⟨⟨Z166,(R Z4384 u29 29),Z166,Z166⟩,⟨Z983,(R (R (R Z5113 u29 29) u84 84) u124 124),Z983,Z983⟩,⟨Z2295,(R (R Z5741 u102 102) u124 124),Z2295,Z2295⟩,⟨Z3512,Z7235,Z3512,Z3512⟩⟩,⟨⟨(R u71 Z369 71),Z4632,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u121 Z1274 121),Z5250,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2620,Z6759,Z2620,Z2620⟩,⟨Z3759,Z7477,Z3759,Z3759⟩⟩,⟨⟨Z580,Z4843,Z580,Z580⟩,⟨Z1787,(R Z5378 u90 90),Z1787,Z1787⟩,⟨(R (R Z2766 u118 118) u125 125),Z6887,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩,⟨Z4002,Z7632,Z4002,Z4002⟩⟩,⟨⟨(R u32 Z770 32),(R Z4993 u107 107),(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u7 Z1984 7),(R (R Z5534 u29 29) u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7048,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,⟨Z4206,Z7840,Z4206,Z4206⟩⟩⟩,⟨⟨⟨Z247,(R Z4470 u102 102),Z247,Z247⟩,⟨Z1064,(R (R Z5148 u84 84) u107 107),Z1064,Z1064⟩,⟨Z2401,(R Z5784 u124 124),Z2401,Z2401⟩,⟨Z3564,Z7285,Z3564,Z3564⟩⟩,⟨⟨(R u65 Z431 65),(R Z4704 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1387,Z5273,Z1387,Z1387⟩,⟨Z2651,Z6791,Z2651,Z2651⟩,⟨Z3803,Z7517,Z3803,Z3803⟩⟩,⟨⟨Z596,(R Z4892 u124 124),Z596,Z596⟩,⟨Z1828,(R (R (R Z5420 u27 27) u29 29) u102 102),Z1828,Z1828⟩,⟨(R u120 Z2852 120),(R Z6922 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩,⟨Z4054,(R Z7692 u28 28),Z4054,Z4054⟩⟩,⟨⟨(R u1 Z825 1),(R Z5019 u124 124),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u71 Z2021 71),(R Z5560 u29 29),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3351,(R Z7078 u44 44),Z3351,Z3351⟩,(R (R Z4254 u27 27) u90 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34469 ok34469)
