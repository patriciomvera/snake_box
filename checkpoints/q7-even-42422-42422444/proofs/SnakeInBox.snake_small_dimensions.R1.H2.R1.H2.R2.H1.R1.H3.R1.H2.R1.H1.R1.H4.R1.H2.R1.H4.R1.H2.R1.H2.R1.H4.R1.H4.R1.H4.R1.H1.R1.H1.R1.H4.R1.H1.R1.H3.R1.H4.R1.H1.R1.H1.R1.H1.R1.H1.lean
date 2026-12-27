import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s36035 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 819754091852234763) (lf 999876089398820876) (lf 90117)) (node (lf 87046200935750735069642768) (lf 1026906485403975708) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 99739700883462732043010058) (lf 1117019159478976570) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2007219) (lf 16442245152) (lf 2007219) (lf 2007219))) (node (node (lf 9740205143287027277830) (lf 123154362876000) (lf 972859988789952534) (lf 9740205143287027277830)) (node (lf 58827026571307) (lf 9150593961442522431532) (lf 58827026571307) (lf 58827026571307)) (node (lf 1531272257522401300) (lf 116555346772040) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3211529) (lf 134703730999344) (lf 3211529) (lf 3211529))) (node (node (lf 12013723795) (lf 7822284261949826400280) (lf 127558247759904) (lf 12013723795)) (node (lf 12282405043) (lf 8486457135990288580660) (lf 12282405043) (lf 12282405043)) (node (lf 14832804045) (lf 1103458883646619656) (lf 14832804045) (lf 14832804045)) (node (lf 3162439) (lf 7969624018563054534664) (lf 3162439) (lf 3162439))) (node (node (lf 14563877013) (lf 819740898920677404) (lf 127556502732868) (lf 14563877013)) (node (lf 69823216705591) (lf 954863185017077814) (lf 69823216705591) (lf 69823216705591)) (node (lf 135805726941351) (lf 137998641659924) (lf 135805726941351) (lf 135805726941351)) (node (lf 3424633) (lf 882780298319101960) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1597573) (lf 1026920777309929483) (lf 8191029990041315360788) (lf 1597573)) (node (lf 15235113123) (lf 8264952087519248678956) (lf 15235113123) (lf 15235113123)) (node (lf 14832738507) (lf 1116998268757803072) (lf 14832738507) (lf 14832738507)) (node (lf 2023543) (lf 1130507971080994852) (lf 2023543) (lf 2023543))) (node (node (lf 81000834017446539126980612) (lf 6641530511643681980440) (lf 7969876227838769135638) (lf 81000834017446539126980612)) (node (lf 26941055131661) (lf 819754095341912116) (lf 26941055131661) (lf 26941055131661)) (node (lf 135254830153938) (lf 1117018059967332424) (lf 135254830153938) (lf 135254830153938)) (node (lf 3178773) (lf 134705745215550) (lf 3178773) (lf 3178773))) (node (node (lf 117108525670547) (lf 7822338305145354944536) (lf 7231979452087373643814) (lf 117108525670547)) (node (lf 11437512784544503578662) (lf 8855464075059188760628) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1843297) (lf 137997836484616) (lf 1843297) (lf 1843297)) (node (lf 3391821) (lf 8781316786604770230280) (lf 3391821) (lf 3391821))) (node (node (lf 8043492070650799079562) (lf 1080949679992553500) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1581246) (lf 954868679756480570) (lf 1581246) (lf 1581246)) (node (lf 61030076604459) (lf 134705744871444) (lf 61030076604459) (lf 61030076604459)) (node (lf 116557292929035) (lf 909801896486158344) (lf 116557292929035) (lf 116557292929035)))) (node (node (node (lf 4630585349) (lf 8456192011) (lf 8191093040436098662420) (lf 4630585349)) (node (lf 12148056197) (lf 981879282807029804) (lf 12148056197) (lf 12148056197)) (node (lf 7449731147) (lf 8265123235300205346880) (lf 7449731147) (lf 7449731147)) (node (lf 25233924184) (lf 1103486373450989606) (lf 25233924184) (lf 25233924184))) (node (node (lf 81605370723245044590002182) (lf 774702703623634968) (lf 127553683980314) (lf 81605370723245044590002182)) (node (lf 3288719403) (lf 864790089333997620) (lf 3288719403) (lf 3288719403)) (node (lf 66526426767385) (lf 1026937271729553492) (lf 66526426767385) (lf 66526426767385)) (node (lf 3178785) (lf 134704670638150) (lf 3178785) (lf 3178785))) (node (node (lf 7822230220957885309060) (lf 9150611964845915668504) (lf 1044939578563608618) (lf 7822230220957885309060)) (node (lf 1581237) (lf 954863182198292534) (lf 1581237) (lf 1581237)) (node (lf 15369789603) (lf 1130534357481406472) (lf 15369789603) (lf 15369789603)) (node (lf 3342687) (lf 738665108095631368) (lf 3342687) (lf 3342687))) (node (node (lf 121506572181645) (lf 1008892084880998428) (lf 121506572181645) (lf 121506572181645)) (node (lf 55530236715013) (lf 131948912115770) (lf 55530236715013) (lf 55530236715013)) (node (lf 62129856929839) (lf 1103492969447112726) (lf 62129856929839) (lf 62129856929839)) (node (lf 1035911486239457304) (lf 6124985642184786214924) (lf 1035911486239457304) (lf 1035911486239457304)))) (node (node (node (lf 13221798021) (lf 119852807815179) (lf 1044942875622146068) (lf 13221798021)) (node (lf 12282355879) (lf 864785694911365164) (lf 12282355879) (lf 12282355879)) (node (lf 14698586323) (lf 1035933475868033088) (lf 14698586323) (lf 14698586323)) (node (lf 3187075) (lf 1130507971483648042) (lf 3187075) (lf 3187075))) (node (node (lf 3288473609) (lf 819738698957897752) (lf 4698013728) (lf 3288473609)) (node (lf 1071961176664260774) (lf 1035926877187407924) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1558297154224275482) (lf 1026943868799320160) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3309867) (lf 134705745428568) (lf 3309867) (lf 3309867))) (node (node (lf 18143619768329) (lf 6715425576528734748700) (lf 118753161953328) (lf 18143619768329)) (node (lf 532539) (lf 864791191127326774) (lf 532539) (lf 532539)) (node (lf 9003074085041039229092) (lf 1130507969470382092) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3506539) (lf 7453223270889304653832) (lf 3506539) (lf 3506539))) (node (node (lf 6375858207) (lf 8486457122796149047324) (lf 6375858207) (lf 6375858207)) (node (lf 56630151028807) (lf 1035947767908483130) (lf 56630151028807) (lf 56630151028807)) (node (lf 24696987758) (lf 1103492969715548186) (lf 24696987758) (lf 24696987758)) (node (lf 1035913683047514123) (lf 693631313126834188) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 548871) (lf 864790088797028363) (lf 7969876222341210996748) (lf 548871)) (node (lf 2617548835) (lf 1035913684658733084) (lf 2617548835) (lf 2617548835)) (node (lf 981896882577490058) (lf 8456585274) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2023603) (lf 134704670638112) (lf 2023603) (lf 2023603))) (node (node (lf 106507) (lf 1117018060974129252) (lf 7969732112650693017622) (lf 106507)) (node (lf 90067113590792198824411146) (lf 1080958476085968940) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 119311307415701) (lf 1008926169741606984) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326217) (lf 138003608223792) (lf 3326217) (lf 3326217))) (node (node (lf 7748434236364146507923) (lf 864774698452910104) (lf 7969849213937586257956) (lf 7748434236364146507923)) (node (lf 12282388627) (lf 954862085505450036) (lf 12282388627) (lf 12282388627)) (node (lf 69825498701915) (lf 1103464381204840456) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293511) (lf 5534689829625983565832) (lf 3293511) (lf 3293511))) (node (node (lf 32437673631771) (lf 819740901202378780) (lf 1044953873959813188) (lf 32437673631771)) (node (lf 106115691372719) (lf 1008906380545622070) (lf 106115691372719) (lf 106115691372719)) (node (lf 1108016365720846502) (lf 1130494775867523092) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3539321) (lf 999873890375565320) (lf 3539321) (lf 3539321)))) (node (node (node (lf 1597575) (lf 112155286781963) (lf 7231817312605183361044) (lf 1597575)) (node (lf 10773132750418740527108) (lf 8855247897879028072492) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 112713566560397) (lf 8265060184905422045248) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523800679) (lf 137999715713060) (lf 8523800679) (lf 8523800679))) (node (node (lf 112711552835717) (lf 702645109585575960) (lf 972859988790263830) (lf 112711552835717)) (node (lf 26941055082509) (lf 864790088797077556) (lf 26941055082509) (lf 26941055082509)) (node (lf 135254830153878) (lf 9150539935839179931724) (lf 135254830153878) (lf 135254830153878)) (node (lf 3211543) (lf 138001863196740) (lf 3211543) (lf 3211543))) (node (node (lf 99516071190661) (lf 8412670144302153367576) (lf 7969876236634862157862) (lf 99516071190661)) (node (lf 12819292327) (lf 8855473082258443518004) (lf 12819292327) (lf 12819292327)) (node (lf 193520556769312) (lf 1130511267736879112) (lf 193520556769312) (lf 193520556769312)) (node (lf 3375445) (lf 6124994647185017716744) (lf 3375445) (lf 3375445))) (node (node (lf 1286173) (lf 7527136358968959959068) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1035933474257109050) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 137998775877654) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 702645113813434392) (lf 7969903241739952013320) (lf 702645113813434392) (lf 702645113813434392)))) (node (node (node (lf 2483200005) (lf 105557948629003) (lf 8781397857995132813332) (lf 2483200005)) (node (lf 125906229502117) (lf 94565114003500) (lf 125906229502117) (lf 125906229502117)) (node (lf 16175079629) (lf 8412724209487914467392) (lf 16175079629) (lf 16175079629)) (node (lf 2056411) (lf 134701315047462) (lf 2056411) (lf 2056411))) (node (node (lf 1433745) (lf 6715425574329711493144) (lf 90163174998048) (lf 1433745)) (node (lf 3154468903) (lf 8265006135112823734324) (lf 3154468903) (lf 3154468903)) (node (lf 16711950553) (lf 1080980466318524500) (lf 16711950553) (lf 16711950553)) (node (lf 3178789) (lf 16443572294) (lf 3178789) (lf 3178789))) (node (node (lf 84022336846697872777953286) (lf 9150666008041444212760) (lf 909820588183830570) (lf 84022336846697872777953286)) (node (lf 2039989) (lf 1035927976698921014) (lf 2039989) (lf 2039989)) (node (lf 1876069) (lf 1130485979237498892) (lf 1876069) (lf 1876069)) (node (lf 3490145) (lf 882780298318970888) (lf 3490145) (lf 3490145))) (node (node (lf 990878240020267148) (lf 1080949679992668188) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 125908377182403) (lf 1035940071326974010) (lf 125908377182403) (lf 125908377182403)) (node (lf 69826438324327) (lf 134705744887830) (lf 69826438324327) (lf 69826438324327)) (node (lf 774704906874748956) (lf 7231790286609372577804) (lf 774704906874748956) (lf 774704906874748956)))) (node (node (node (lf 319495) (lf 954875280248963148) (lf 999880487445512212) (lf 319495)) (node (lf 1368229) (lf 1008900880974020652) (lf 1368229) (lf 1368229)) (node (lf 1728707) (lf 9150666030031676768320) (lf 1728707) (lf 1728707)) (node (lf 3252619) (lf 1130514568553513002) (lf 3252619) (lf 3252619))) (node (node (lf 1187977) (lf 8412535036313332006936) (lf 127556100014112) (lf 1187977)) (node (lf 62125695672337) (lf 98964502806580) (lf 62125695672337) (lf 62125695672337)) (node (lf 122610245066907) (lf 1080989262411546724) (lf 122610245066907) (lf 122610245066907)) (node (lf 3260721) (lf 138004280361054) (lf 3260721) (lf 3260721))) (node (node (lf 48930482233365) (lf 7527082315773431414812) (lf 7969876249829001691198) (lf 48930482233365)) (node (lf 532533) (lf 918834384642572342) (lf 532533) (lf 532533)) (node (lf 1892455) (lf 137998105100300) (lf 1892455) (lf 1892455)) (node (lf 3309935) (lf 747672308155727880) (lf 3309935) (lf 3309935))) (node (node (lf 12819095703) (lf 8412697168098940895260) (lf 12819095703) (lf 12819095703)) (node (lf 12027736546106405347334) (lf 119855223881786) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 16175177961) (lf 138004279803930) (lf 16175177961) (lf 16175177961)) (node (lf 810742494416699403) (lf 855760899175350284) (lf 810742494416699403) (lf 810742494416699403))))) (node (node (node (node (lf 286739) (lf 1035926877187244043) (lf 127552744636428) (lf 286739)) (node (lf 6644097059) (lf 1080949680932519964) (lf 6644097059) (lf 6644097059)) (node (lf 119860392116362) (lf 918839882200711232) (lf 119860392116362) (lf 119860392116362)) (node (lf 1859795) (lf 16846225440) (lf 1859795) (lf 1859795))) (node (node (lf 1155211) (lf 1117019160485757030) (lf 882787994900496406) (lf 1155211)) (node (lf 783720904639398026) (lf 7084369478396991160372) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9002984002601856041108) (lf 1026943867054456904) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3260685) (lf 138004682096688) (lf 3260685) (lf 3260685))) (node (node (lf 46732801155093) (lf 954846689523990552) (lf 8191237164420267802660) (lf 46732801155093)) (node (lf 3557072917) (lf 8855419039062914973748) (lf 3557072917) (lf 3557072917)) (node (lf 12913153249393756454942) (lf 134699301470216) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3490121) (lf 6124985639985762959368) (lf 3490121) (lf 3490121))) (node (node (lf 50031738707987) (lf 85766739279900) (lf 127556905418822) (lf 50031738707987)) (node (lf 105565935485086) (lf 1035927976967716918) (lf 105565935485086) (lf 105565935485086)) (node (lf 136905372803303) (lf 1103486372243030036) (lf 136905372803303) (lf 136905372803303)) (node (lf 3359103) (lf 7969849198544423469064) (lf 3359103) (lf 3359103)))) (node (node (node (lf 1335443) (lf 125351036928011) (lf 747678904554356756) (lf 1335443)) (node (lf 12148056227) (lf 7084369473998944649260) (lf 12148056227) (lf 12148056227)) (node (lf 13758931085) (lf 918839885556187200) (lf 13758931085) (lf 13758931085)) (node (lf 2040055) (lf 1103503965503078436) (lf 2040055) (lf 2040055))) (node (node (lf 7527046280383705464964) (lf 8486204919017992585240) (lf 1044953870872805398) (lf 7527046280383705464964)) (node (lf 130303739125901) (lf 981883680853540916) (lf 130303739125901) (lf 130303739125901)) (node (lf 66526963769429) (lf 9150611993433217990732) (lf 66526963769429) (lf 66526963769429)) (node (lf 3326231) (lf 1103503967650562116) (lf 3326231) (lf 3326231))) (node (node (lf 117108525670533) (lf 9150539907251877609496) (lf 972868784883286054) (lf 117108525670533)) (node (lf 105015642742935) (lf 1116991671688314932) (lf 105015642742935) (lf 105015642742935)) (node (lf 123709958095064) (lf 1130514566271811592) (lf 123709958095064) (lf 123709958095064)) (node (lf 3490133) (lf 7453160220494521352200) (lf 3490133) (lf 3490133))) (node (node (lf 15944730714125) (lf 8412580074508629049372) (lf 15944730714125) (lf 15944730714125)) (node (lf 15235326147) (lf 105561572507706) (lf 15235326147) (lf 15235326147)) (node (lf 15906676941) (lf 1130496975025029142) (lf 15906676941) (lf 15906676941)) (node (lf 864774700399067160) (lf 1044953869933281288) (lf 864774700399067160) (lf 864774700399067160)))) (node (node (node (lf 10000343173) (lf 1026926274868150283) (lf 81368558469140) (lf 10000343173)) (node (lf 30239724199971) (lf 864785691287486508) (lf 30239724199971) (lf 30239724199971)) (node (lf 16107962572) (lf 8486529200181396406336) (lf 16107962572) (lf 16107962572)) (node (lf 2007261) (lf 1130522264866586662) (lf 2007261) (lf 2007261))) (node (node (lf 1433735) (lf 7822230218754297856024) (lf 91262686642208) (lf 1433735)) (node (lf 7449468967) (lf 8855301945472603127860) (lf 7449468967) (lf 7449468967)) (node (lf 123709622493337) (lf 1035947768177016922) (lf 123709622493337) (lf 123709622493337)) (node (lf 3211559) (lf 1103500669518282826) (lf 3211559) (lf 3211559))) (node (node (lf 12282175639) (lf 774704901707366428) (lf 882809985133166640) (lf 12282175639)) (node (lf 2039961) (lf 100064014319670) (lf 2039961) (lf 2039961)) (node (lf 1603336999258325028) (lf 1103472078054785036) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3391845) (lf 999873890375434248) (lf 3391845) (lf 3391845))) (node (node (lf 2214846487) (lf 8043699236229295472668) (lf 2214846487) (lf 2214846487)) (node (lf 125908377182341) (lf 112158642372666) (lf 125908377182341) (lf 125908377182341)) (node (lf 110620845065368920025317422) (lf 1130493676758532122) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 85765799510027) (lf 8191020978444014092300) (lf 85765799510027) (lf 85765799510027)))) (node (node (node (lf 1368199) (lf 1026937272333533268) (lf 1044946174157078548) (lf 1368199)) (node (lf 1908903) (lf 1116987273641525292) (lf 1908903) (lf 1908903)) (node (lf 1744981) (lf 112157300195400) (lf 1744981) (lf 1744981)) (node (lf 3318163) (lf 138004279935018) (lf 3318163) (lf 3318163))) (node (node (lf 1812127763) (lf 954846689523875864) (lf 999906875724562464) (lf 1812127763)) (node (lf 11216124826914795126800) (lf 8412634130898297126964) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 9224362949183415074970) (lf 1117019159479009382) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3522869) (lf 5534653800828964536328) (lf 3522869) (lf 3522869))) (node (node (lf 84122774184073) (lf 8412526031313100505116) (lf 7969903271426765963326) (lf 84122774184073)) (node (lf 434205) (lf 1026920777310076982) (lf 434205) (lf 434205)) (node (lf 65428391780391) (lf 1130522263121756172) (lf 65428391780391) (lf 65428391780391)) (node (lf 3457393) (lf 7969741112153366380552) (lf 3457393) (lf 3457393))) (node (node (lf 35736342732825) (lf 981870489130188828) (lf 35736342732825) (lf 35736342732825)) (node (lf 48933166964745) (lf 1117015860944044090) (lf 48933166964745) (lf 48933166964745)) (node (lf 811091) (lf 134701314785312) (lf 811091) (lf 811091)) (node (lf 954857688062918700) (lf 999876089398689804) (lf 954857688062918700) (lf 954857688062918700))))) (node (node (node (node (lf 1106053) (lf 1116991671687872523) (lf 1044953870201716748) (lf 1106053)) (node (lf 11476983971) (lf 810742495758942252) (lf 11476983971) (lf 11476983971)) (node (lf 182524098199564) (lf 1026926274868215872) (lf 182524098199564) (lf 182524098199564)) (node (lf 2040053) (lf 1130496975964553252) (lf 2040053) (lf 2040053))) (node (node (lf 1155085) (lf 1117024658312331376) (lf 7969849206241004863510) (lf 1155085)) (node (lf 95668988559498) (lf 8043600170231632674868) (lf 95668988559498) (lf 95668988559498)) (node (lf 14967054487) (lf 1117015860944044104) (lf 14967054487) (lf 14967054487)) (node (lf 3244303) (lf 138001460543550) (lf 3244303) (lf 3244303))) (node (node (lf 86321931657363) (lf 83569997840408) (lf 7969903257133114802212) (lf 86321931657363)) (node (lf 12148056213) (lf 1008905279691817012) (lf 12148056213) (lf 12148056213)) (node (lf 15101321435) (lf 1103473177297993736) (lf 15101321435) (lf 15101321435)) (node (lf 3260747) (lf 7453151213295266594824) (lf 3260747) (lf 3260747))) (node (node (lf 85232590957989897410068490) (lf 1008892084880883740) (lf 127558247759942) (lf 85232590957989897410068490)) (node (lf 4362592305) (lf 1080963974583681078) (lf 4362592305) (lf 4362592305)) (node (lf 16175145189) (lf 137998641971220) (lf 16175145189) (lf 16175145189)) (node (lf 3473791) (lf 7969876220142187741192) (lf 3473791) (lf 3473791)))) (node (node (node (lf 1089541) (lf 9329000506) (lf 972858889278324756) (lf 1089541)) (node (lf 125906229436579) (lf 864785690750566444) (lf 125906229436579) (lf 125906229436579)) (node (lf 130305886822541) (lf 954868681233039424) (lf 130305886822541) (lf 130305886822541)) (node (lf 2039929) (lf 1130534359360454692) (lf 2039929) (lf 2039929))) (node (node (lf 253963) (lf 702645113209454616) (lf 747682203089240090) (lf 253963)) (node (lf 129753983303820) (lf 98963160514612) (lf 129753983303820) (lf 129753983303820)) (node (lf 66526426865689) (lf 1008922871877861460) (lf 66526426865689) (lf 66526426865689)) (node (lf 3195163) (lf 1103512763743715396) (lf 3195163) (lf 3195163))) (node (node (lf 7822122132367603810436) (lf 8412724187497681911832) (lf 1044953871946547238) (lf 7822122132367603810436)) (node (lf 1581239) (lf 1116991672091082804) (lf 1581239) (lf 1581239)) (node (lf 7181492323) (lf 1130525561388253192) (lf 7181492323) (lf 7181492323)) (node (lf 3473755) (lf 693629111553441800) (lf 3473755) (lf 3473755))) (node (node (lf 1946329101) (lf 864776898818342940) (lf 1946329101) (lf 1946329101)) (node (lf 46734143692867) (lf 123151745351738) (lf 46734143692867) (lf 46734143692867)) (node (lf 1957999) (lf 1103489670912180246) (lf 1957999) (lf 1957999)) (node (lf 981868290710913048) (lf 5534689831825006821388) (lf 981868290710913048) (lf 981868290710913048)))) (node (node (node (lf 11074117765) (lf 1116998269764829248) (lf 882786895523250196) (lf 11074117765)) (node (lf 10847144912193109417990) (lf 8486367059599694495788) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1728595) (lf 1026926276613275712) (lf 1728595) (lf 1728595)) (node (lf 1720444884563640414) (lf 138004279902246) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1140957193) (lf 810731502924365848) (lf 127554489204768) (lf 1140957193)) (node (lf 16040452267) (lf 954862082686779444) (lf 16040452267) (lf 16040452267)) (node (lf 52232909905995) (lf 1117012562409242714) (lf 52232909905995) (lf 52232909905995)) (node (lf 3326247) (lf 138004280197194) (lf 3326247) (lf 3326247))) (node (node (lf 1253401) (lf 7822194192156302082076) (lf 972885277557686320) (lf 1253401)) (node (lf 3959775259) (lf 8043645207327418089526) (lf 3959775259) (lf 3959775259)) (node (lf 125909316706469) (lf 1103475376589717516) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359083) (lf 6272631650169745866760) (lf 3359083) (lf 3359083))) (node (node (lf 4228112411) (lf 9150503880653881835548) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276495052932) (lf 1080980466318344250) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16108085422) (lf 1130507970409906202) (lf 16108085422) (lf 16108085422)) (node (lf 954848891969896476) (lf 675616914617319436) (lf 954848891969896476) (lf 954848891969896476)))) (node (node (node (lf 9739988966106397196292) (lf 119853881704455) (lf 7231817313704694988822) (lf 9739988966106397196292)) (node (lf 1908873) (lf 8486484153190006341676) (lf 1908873) (lf 1908873)) (node (lf 1531272257522516036) (lf 981901273039798344) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3514795) (lf 134703328297008) (lf 3514795) (lf 3514795))) (node (node (lf 10403094675) (lf 1116976278525132824) (lf 122052099489824) (lf 10403094675)) (node (lf 1466419) (lf 9150503893848021368884) (lf 1466419) (lf 1466419)) (node (lf 14832853149) (lf 1117019159881777254) (lf 14832853149) (lf 14832853149)) (node (lf 3244351) (lf 630578717843881992) (lf 3244351) (lf 3244351))) (node (node (lf 119307280507017) (lf 9150395794262824747036) (lf 1071984267414585406) (lf 119307280507017)) (node (lf 35738356244527) (lf 918834386655871030) (lf 35738356244527) (lf 35738356244527)) (node (lf 128108608643239) (lf 1130534357749841932) (lf 128108608643239) (lf 128108608643239)) (node (lf 3506547) (lf 765686706665242632) (lf 3506547) (lf 3506547))) (node (node (lf 35736342700049) (lf 9150593952646429409308) (lf 35736342700049) (lf 35736342700049)) (node (lf 1663051) (lf 1117018059967332410) (lf 1663051) (lf 1663051)) (node (lf 2023669) (lf 16844718112) (lf 2023669) (lf 2023669)) (node (lf 94567328989228) (lf 7231871351402665394188) (lf 94567328989228) (lf 94567328989228)))))) (node (node (node (node (node (lf 155653) (lf 819754097556504628) (lf 127552744456204) (lf 155653)) (node (lf 87046201075363972919820304) (lf 1035913683316555804) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 99740291179273090748661770) (lf 126452293746746) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056439) (lf 16844898336) (lf 2056439) (lf 2056439))) (node (node (lf 10268778629) (lf 1117015861950873696) (lf 127553415413782) (lf 10268778629)) (node (lf 58827831877675) (lf 1035922479409578028) (lf 58827831877675) (lf 58827831877675)) (node (lf 117112149942421) (lf 1080980466318344264) (lf 117112149942421) (lf 117112149942421)) (node (lf 3227913) (lf 138002265882672) (lf 3227913) (lf 3227913))) (node (node (lf 14161207443) (lf 8043645190834743672856) (lf 747687702794911780) (lf 14161207443)) (node (lf 12148170915) (lf 954862084163272756) (lf 12148170915) (lf 12148170915)) (node (lf 14832803997) (lf 1130480481410842632) (lf 14832803997) (lf 14832803997)) (node (lf 3211591) (lf 8190984947447971807240) (lf 3211591) (lf 3211591))) (node (node (lf 14563877001) (lf 7822239228152575868956) (lf 1071964470836248644) (lf 14563877001)) (node (lf 96111964126363120197550110) (lf 981884782781349942) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1108016365787996386) (lf 1103472078591655956) (lf 1108016365787996386) (lf 1108016365787996386)) (node (lf 3449251) (lf 74771488702472) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1138823) (lf 105557411708935) (lf 1044917586854330388) (lf 1138823)) (node (lf 8338730055520019054755) (lf 8412526040109193527340) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 15906480331) (lf 105561572573248) (lf 15906480331) (lf 15906480331)) (node (lf 8523817079) (lf 1103489671851704356) (lf 8523817079) (lf 8523817079))) (node (node (lf 95118293082253) (lf 6715317487938654404632) (lf 8191237156723686408214) (lf 95118293082253)) (node (lf 3020251173) (lf 8855256909476329340980) (lf 3020251173) (lf 3020251173)) (node (lf 122060287918230) (lf 125352782102600) (lf 122060287918230) (lf 122060287918230)) (node (lf 3195157) (lf 138004280098878) (lf 3195157) (lf 3195157))) (node (node (lf 117110136283283) (lf 8412634115505134338072) (lf 7969849215037097885734) (lf 117110136283283)) (node (lf 11437512784544503578646) (lf 9150611980239078457396) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 193520556818520) (lf 1103486371437723656) (lf 193520556818520) (lf 193520556818520)) (node (lf 3440973) (lf 5682272789415183171592) (lf 3440973) (lf 3440973))) (node (node (lf 981871590655615114) (lf 1116978477548388380) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1597507) (lf 981890277923356730) (lf 1597507) (lf 1597507)) (node (lf 1630363545429098570) (lf 138004279754772) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 125353386082315) (lf 972852292208869384) (lf 125353386082315) (lf 125353386082315)))) (node (node (node (lf 1409392645) (lf 9329164346) (lf 7231871355800711905300) (lf 1409392645)) (node (lf 15369412773) (lf 1008900880973905964) (lf 15369412773) (lf 15369412773)) (node (lf 6375989319) (lf 8486484164185122619456) (lf 6375989319) (lf 6375989319)) (node (lf 16712130777) (lf 1130507971215212582) (lf 16712130777) (lf 16712130777))) (node (node (lf 1187979) (lf 7822194189957278826520) (lf 882790194058133530) (lf 1187979)) (node (lf 3288719399) (lf 7527136372163099492404) (lf 3288719399) (lf 3288719399)) (node (lf 15101272277) (lf 1035944469642133588) (lf 15101272277) (lf 15101272277)) (node (lf 3211553) (lf 138003205521478) (lf 3211553) (lf 3211553))) (node (node (lf 1237015) (lf 1026904286380720152) (lf 8781505956480817807402) (lf 1237015)) (node (lf 12953493657) (lf 981884780365168694) (lf 12953493657) (lf 12953493657)) (node (lf 15504007363) (lf 1103463281961631756) (lf 15504007363) (lf 15504007363)) (node (lf 3375457) (lf 747672307484590088) (lf 3375457) (lf 3375457))) (node (node (lf 86321998758028) (lf 1026906483658915868) (lf 86321998758028) (lf 86321998758028)) (node (lf 55531042086981) (lf 136347495497786) (lf 55531042086981) (lf 55531042086981)) (node (lf 69826572574823) (lf 1130514567211335702) (lf 69826572574823) (lf 69826572574823)) (node (lf 1035911484024225803) (lf 6272559594774731063308) (lf 1035911484024225803) (lf 1035911484024225803)))) (node (node (node (lf 1105927) (lf 123154631229512) (lf 8781532965983954173972) (lf 1105927)) (node (lf 15503581351) (lf 918828887084433452) (lf 15503581351) (lf 15503581351)) (node (lf 14295916739) (lf 1080969471202246720) (lf 14295916739) (lf 14295916739)) (node (lf 3195139) (lf 1130511270018580522) (lf 3195139) (lf 3195139))) (node (node (lf 3288604689) (lf 7084369463003828371480) (lf 15569649696) (lf 3288604689)) (node (lf 35737416622125) (lf 98963160629300) (lf 35737416622125) (lf 35737416622125)) (node (lf 1558297154224209946) (lf 9150666047623862812768) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3178801) (lf 138004280311896) (lf 3178801) (lf 3178801))) (node (node (lf 48930482233367) (lf 810733698726395932) (lf 15569829936) (lf 48930482233367)) (node (lf 483381) (lf 8855301946572114755638) (lf 483381) (lf 483381)) (node (lf 9003056068993060733092) (lf 1103489670241091596) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3162479) (lf 7969732104954111623176) (lf 3162479) (lf 3162479))) (node (node (lf 10671579287) (lf 8855392004271011168284) (lf 10671579287) (lf 10671579287)) (node (lf 12027628456416746422278) (lf 119853881704506) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 202317723713584) (lf 1130514567479771162) (lf 202317723713584) (lf 202317723713584)) (node (lf 85769020735495) (lf 738667307118886924) (lf 85769020735495) (lf 85769020735495))))) (node (node (node (node (lf 155659) (lf 98965106786356) (lf 8191237151226128269324) (lf 155659)) (node (lf 2885984291) (lf 1080949679992946716) (lf 2885984291) (lf 2885984291)) (node (lf 112163810721930) (lf 1117024657037197370) (lf 112163810721930) (lf 112163810721930)) (node (lf 2056419) (lf 138003205521440) (lf 2056419) (lf 2056419))) (node (node (lf 221195) (lf 125352782102539) (lf 7231871356900223533078) (lf 221195)) (node (lf 90068884478223274941366282) (lf 94566456573996) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 121510330671253) (lf 1026940568519524424) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178765) (lf 16443572272) (lf 3178765) (lf 3178765))) (node (node (lf 1220629) (lf 9150449835259330035736) (lf 1044939578160955428) (lf 1220629)) (node (lf 819754100241744018) (lf 8412697181293080428596) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 69825498701903) (lf 1130485978969063432) (lf 69825498701903) (lf 69825498701903)) (node (lf 3342663) (lf 5682263782215928414216) (lf 3342663) (lf 3342663))) (node (node (lf 32437539397651) (lf 8855256896282189807644) (lf 8781623064364780814404) (lf 32437539397651)) (node (lf 864796144030826654) (lf 8486529194683838267446) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 132506789404901) (lf 1130496974890811412) (lf 132506789404901) (lf 132506789404901)) (node (lf 3187075) (lf 127552476020744) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1204363) (lf 119855827861562) (lf 693635711173345300) (lf 1204363)) (node (lf 10773348927599370608674) (lf 9150395803058917769260) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 130305886871693) (lf 8412634137495366893632) (lf 130305886871693) (lf 130305886871693)) (node (lf 8523800631) (lf 1103492970386636836) (lf 8523800631) (lf 8523800631))) (node (node (lf 112711552966797) (lf 7822122132363240767512) (lf 999881586957139990) (lf 112711552966797)) (node (lf 3288702989) (lf 98960878813236) (lf 3288702989) (lf 3288702989)) (node (lf 135254830104726) (lf 981896876067078220) (lf 135254830104726) (lf 135254830104726)) (node (lf 3227927) (lf 1103492972534120516) (lf 3227927) (lf 3227927))) (node (node (lf 117108257235077) (lf 8486457120597125791768) (lf 8191237165519779430438) (lf 117108257235077)) (node (lf 12819292311) (lf 9150620987438333214772) (lf 12819292311) (lf 12819292311)) (node (lf 15101321437) (lf 134699301781512) (lf 15101321437) (lf 15101321437)) (node (lf 3391829) (lf 675614714117668872) (lf 3391829) (lf 3391829))) (node (node (lf 18143888236565) (lf 7822284264148849655836) (lf 18143888236565) (lf 18143888236565)) (node (lf 5570617411) (lf 105560230330426) (lf 5570617411) (lf 5570617411)) (node (lf 16175177957) (lf 1103472078725873686) (lf 16175177957) (lf 16175177957)) (node (lf 774702707851493400) (lf 8191264170624869285896) (lf 774702707851493400) (lf 774702707851493400)))) (node (node (node (lf 4630683653) (lf 954868683447631936) (lf 7231889370199221420052) (lf 4630683653)) (node (lf 125905692565637) (lf 1080958476085575724) (lf 125905692565637) (lf 125905692565637)) (node (lf 15101173905) (lf 8486511185782886891584) (lf 15101173905) (lf 15101173905)) (node (lf 2056429) (lf 137999849930790) (lf 2056429) (lf 2056429))) (node (node (lf 1302667) (lf 810731499703140376) (lf 855774093314916384) (lf 1302667)) (node (lf 4228243499) (lf 8412580087702768582708) (lf 4228243499) (lf 4228243499)) (node (lf 15101272217) (lf 116556689129556) (lf 15101272217) (lf 15101272217)) (node (lf 3195173) (lf 16846225478) (lf 3195173) (lf 3195173))) (node (node (lf 10256524826167014998022) (lf 1116976278928293912) (lf 972870983906541610) (lf 10256524826167014998022)) (node (lf 1581209) (lf 100062672142390) (lf 1581209) (lf 1581209)) (node (lf 55531981545509) (lf 1130488178260787212) (lf 55531981545509) (lf 55531981545509)) (node (lf 3514795) (lf 74771488571400) (lf 3514795) (lf 3514795))) (node (node (lf 120956816359564) (lf 1116978477548503068) (lf 120956816359564) (lf 120956816359564)) (node (lf 125908377247941) (lf 112157300195386) (lf 125908377247941) (lf 125908377247941)) (node (lf 61030076833871) (lf 138004279771158) (lf 61030076833871) (lf 61030076833871)) (node (lf 774704907143184412) (lf 666609715362562060) (lf 774704907143184412) (lf 774704907143184412)))) (node (node (node (lf 581639) (lf 1026932874287022156) (lf 127553281507348) (lf 581639)) (node (lf 11208532105) (lf 1026915279751938092) (lf 11208532105) (lf 11208532105)) (node (lf 1728659) (lf 1080969472141819968) (lf 1728659) (lf 1728659)) (node (lf 3260675) (lf 1130522265135022122) (lf 3260675) (lf 3260675))) (node (node (lf 1204243) (lf 819738703521300504) (lf 107756837699616) (lf 1204243)) (node (lf 62126769446929) (lf 7822338320538517733428) (lf 62126769446929) (lf 62126769446929)) (node (lf 122610245001371) (lf 125352782151780) (lf 122610245001371) (lf 122610245001371)) (node (lf 3309873) (lf 1130534363252768862) (lf 3309873) (lf 3309873))) (node (node (lf 48929945329673) (lf 7822230220953321111580) (lf 1044942878440718398) (lf 48929945329673)) (node (lf 532525) (lf 954863182198407222) (lf 532525) (lf 532525)) (node (lf 61029808365639) (lf 1103492968776024076) (lf 61029808365639) (lf 61029808365639)) (node (lf 3375473) (lf 7231871349203642138632) (lf 3375473) (lf 3375473))) (node (node (lf 14966579351) (lf 8486484144393913319452) (lf 14966579351) (lf 14966579351)) (node (lf 12027736546106338197510) (lf 1026943867054456890) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 132507124990184) (lf 1130534358689366042) (lf 132507124990184) (lf 132507124990184)) (node (lf 810742500255236140) (lf 882782497342226444) (lf 810742500255236140) (lf 810742500255236140))))) (node (node (node (node (lf 548883) (lf 98965107064884) (lf 7969903243938975268876) (lf 548883)) (node (lf 11476967587) (lf 6715425585324827770924) (lf 11476967587) (lf 11476967587)) (node (lf 1679437) (lf 954868679756546112) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 138004682096672) (lf 1859763) (lf 1859763))) (node (node (lf 1269899) (lf 1117019159478976523) (lf 82468070096918) (lf 1269899)) (node (lf 783720904639398026) (lf 819754093060210740) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 9003002017000365523092) (lf 1035951066443415624) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293453) (lf 1103489673596534846) (lf 3293453) (lf 3293453))) (node (node (lf 46732801187861) (lf 981868287690866712) (lf 909817289648947236) (lf 46732801187861)) (node (lf 1387137825643986964) (lf 9150566944242804670516) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 105785658228184424664121374) (lf 137997836353544) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162443) (lf 666607514862911496) (lf 3162443) (lf 3162443))) (node (node (lf 85231410240267290920763402) (lf 918820090991296540) (lf 999917870841004102) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 1035927978309894198) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 16175145191) (lf 1130507970007253012) (lf 16175145191) (lf 16175145191)) (node (lf 3383707) (lf 1044939576281907208) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597587) (lf 126450682773515) (lf 855765297221861396) (lf 1597587)) (node (lf 15369281699) (lf 819749695013699628) (lf 15369281699) (lf 15369281699)) (node (lf 14832738445) (lf 8265096213702441074752) (lf 14832738445) (lf 14832738445)) (node (lf 2023655) (lf 1130525563267301412) (lf 2023655) (lf 2023655))) (node (node (lf 7527046286980976582794) (lf 702645111867277336) (lf 8781623039076013375510) (lf 7527046286980976582794)) (node (lf 130303739076749) (lf 1008905279020417076) (lf 130303739076749) (lf 130303739076749)) (node (lf 53332287332377) (lf 1026932873683042380) (lf 53332287332377) (lf 53332287332377)) (node (lf 3424537) (lf 1130525565414785092) (lf 3424537) (lf 3424537))) (node (node (lf 117110136348821) (lf 954846692342661144) (lf 127554489466918) (lf 117110136348821)) (node (lf 9076653868811560468630) (lf 98964503085108) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1859683) (lf 1103500665089097736) (lf 1859683) (lf 1859683)) (node (lf 3359067) (lf 7969669054559328321544) (lf 3359067) (lf 3359067))) (node (node (lf 1946378261) (lf 864776897476165660) (lf 1946378261) (lf 1946378261)) (node (lf 15235375299) (lf 112155286896698) (lf 15235375299) (lf 15235375299)) (node (lf 15906676909) (lf 134700241125398) (lf 15906676909) (lf 15906676909)) (node (lf 83572212432920) (lf 8781623031379431981064) (lf 83572212432920) (lf 83572212432920)))) (node (node (node (lf 11074084997) (lf 1026926277485690944) (lf 7231979442191768993812) (lf 11074084997)) (node (lf 56628540137507) (lf 7527136367765052981292) (lf 56628540137507) (lf 56628540137507)) (node (lf 15034056848) (lf 1026926275271098432) (lf 15034056848) (lf 15034056848)) (node (lf 1941725) (lf 1103503965637296166) (lf 1941725) (lf 1941725))) (node (node (lf 1433759) (lf 8264952076524132401176) (lf 882796790993436704) (lf 1433759)) (node (lf 7449600047) (lf 9150449850652492824628) (lf 7449600047) (lf 7449600047)) (node (lf 136904298930329) (lf 8855473103149164445786) (lf 136904298930329) (lf 136904298930329)) (node (lf 3227943) (lf 1130522267282505802) (lf 3227943) (lf 3227943))) (node (node (lf 12282159251) (lf 7084324429206577840156) (lf 972881979022753840) (lf 12282159251)) (node (lf 1116998272919437464) (lf 864791188845625398) (lf 1116998272919437464) (lf 1116998272919437464)) (node (lf 195719848296484) (lf 1130493675819008012) (lf 195719848296484) (lf 195719848296484)) (node (lf 3424613) (lf 127552475889672) (lf 3424613) (lf 3424613))) (node (node (lf 4228128799) (lf 8412634117704157593628) (lf 4228128799) (lf 4228128799)) (node (lf 1026937276964839618) (lf 1008922871206674490) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 110621361578709332299202606) (lf 1130494776270176282) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (node (lf 85771235573788) (lf 1044916486805815308) (lf 85771235573788) (lf 85771235573788)))) (node (node (node (lf 1122313) (lf 1035944469373550603) (lf 8191327227616722354196) (lf 1122313)) (node (lf 1351817) (lf 94566456295468) (lf 1351817) (lf 1351817)) (node (lf 48933972369429) (lf 1080976068271767624) (lf 48933972369429) (lf 48933972369429)) (node (lf 3350935) (lf 1130534359763107882) (lf 3350935) (lf 3350935))) (node (node (lf 3422740499) (lf 1026904284635545624) (lf 127556502716448) (lf 3422740499)) (node (lf 91882494649641645491191824) (lf 8486421107193269551156) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 15101305051) (lf 126452293779558) (lf 15101305051) (lf 15101305051)) (node (lf 3359031) (lf 5682227753418909384712) (lf 3359031) (lf 3359031))) (node (node (lf 10268893333) (lf 8486313007608072929308) (lf 1044946176975650878) (lf 10268893333)) (node (lf 368669) (lf 1035927976699035702) (lf 368669) (lf 368669)) (node (lf 61029808136231) (lf 1130525561656688652) (lf 61029808136231) (lf 61029808136231)) (node (lf 3482023) (lf 8191102041038283653128) (lf 3482023) (lf 3482023))) (node (node (lf 53328528777241) (lf 8412724189696705167388) (lf 53328528777241) (lf 53328528777241)) (node (lf 48933166948361) (lf 1035953265466703930) (lf 48933166948361) (lf 48933166948361)) (node (lf 811059) (lf 137999849668640) (lf 811059) (lf 811059)) (node (lf 1026915282100977708) (lf 127552744325132) (lf 1026915282100977708) (lf 1026915282100977708))))) (node (node (node (node (lf 1138821) (lf 1116991672963498036) (lf 7231799298206673846292) (lf 1138821)) (node (lf 12013854883) (lf 7527082324569524437036) (lf 12013854883) (lf 12013854883)) (node (lf 1495237412451287052) (lf 1035933474257174592) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007269) (lf 134701180649508) (lf 2007269) (lf 2007269))) (node (node (lf 42334217805837) (lf 136348502573176) (lf 1044939577221431318) (lf 42334217805837)) (node (lf 1417261) (lf 8264961099116549947444) (lf 1417261) (lf 1417261)) (node (lf 16577667223) (lf 1035953265466703944) (lf 16577667223) (lf 16577667223)) (node (lf 3260687) (lf 1130514569895690302) (lf 3260687) (lf 3260687))) (node (node (lf 99516071190675) (lf 1080947480969412632) (lf 8191327236412815376420) (lf 99516071190675)) (node (lf 1098977826827436180) (lf 9150593965840568942644) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 15101321375) (lf 1130494775062216712) (lf 15101321375) (lf 15101321375)) (node (lf 3293515) (lf 7969660047360073564168) (lf 3293515) (lf 3293515))) (node (node (lf 120407194837147) (lf 1026906483658801180) (lf 8191327257303536304202) (lf 120407194837147)) (node (lf 4362592289) (lf 1116992771602710582) (lf 4362592289) (lf 4362592289)) (node (lf 16712016101) (lf 1130514567077117972) (lf 16712016101) (lf 16712016101)) (node (lf 3506559) (lf 8191237149027105013768) (lf 3506559) (lf 3506559)))) (node (node (node (lf 872488965) (lf 136347495383051) (lf 999880487445200916) (lf 872488965)) (node (lf 12148121765) (lf 94562832302124) (lf 12148121765) (lf 12148121765)) (node (lf 8707854107422429315212) (lf 8855392024062220468288) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 206716307161176) (lf 1130496976098770982) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 385055) (lf 6641602569237720039448) (lf 855768595756744730) (lf 385055)) (node (lf 1062944631225090188) (lf 1080962874132086836) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 66526963769417) (lf 8855446078252865290324) (lf 66526963769417) (lf 66526963769417)) (node (lf 3244315) (lf 1130534361507938372) (lf 3244315) (lf 3244315))) (node (node (lf 7822230220957885309074) (lf 9150593950447406153752) (lf 8781623047872106397734) (lf 7822230220957885309074)) (node (lf 12953510041) (lf 864791188308705334) (lf 12953510041) (lf 12953510041)) (node (lf 6913024035) (lf 134705744773128) (lf 6913024035) (lf 6913024035)) (node (lf 3490139) (lf 7231817306008113594376) (lf 3490139) (lf 3490139))) (node (node (lf 10477894764999764770828) (lf 918820090991411228) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 46734412161093) (lf 125351037042746) (lf 46734412161093) (lf 46734412161093)) (node (lf 62129856929895) (lf 1130511268676403222) (lf 62129856929895) (lf 62129856929895)) (node (lf 1008889888475185176) (lf 5682263784414951669772) (lf 1008889888475185176) (lf 1008889888475185176)))) (node (node (node (lf 13221601413) (lf 105561572507655) (lf 7453367392674450538516) (lf 13221601413)) (node (lf 88859811120685952352403462) (lf 864785693569187884) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6107603027) (lf 1035933474525855808) (lf 6107603027) (lf 6107603027)) (node (lf 1720444884563640382) (lf 1130534359494672422) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 2214731789) (lf 8855247886883911794712) (lf 93463186325536) (lf 2214731789)) (node (lf 12819226791) (lf 981883680853655604) (lf 12819226791) (lf 12819226791)) (node (lf 52232909840411) (lf 119855224012890) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162411) (lf 1103512764146368586) (lf 3162411) (lf 3162411))) (node (node (lf 18143619768341) (lf 8486276978811053899804) (lf 999906875724562480) (lf 18143619768341)) (node (lf 34638576050203) (lf 8265006136212335362102) (lf 34638576050203) (lf 34638576050203)) (node (lf 130307766132933) (lf 1130496974353940492) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391851) (lf 738665108900970504) (lf 3391851) (lf 3391851))) (node (node (lf 6375596059) (lf 918820094346887196) (lf 6375596059) (lf 6375596059)) (node (lf 8412670172895966150788) (lf 1117009263874179130) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 131957436235950) (lf 1130511268944838682) (lf 131957436235950) (lf 131957436235950)) (node (lf 1008892087498440732) (lf 7969669056758351577100) (lf 1008892087498440732) (lf 1008892087498440732)))) (node (node (node (lf 79791760533807327459983364) (lf 1026943869403299936) (lf 693636810684973078) (lf 79791760533807327459983364)) (node (lf 127554490237064) (lf 981879283881033772) (lf 127554490237064) (lf 127554490237064)) (node (lf 1531272257522515988) (lf 1008922871206674504) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3547567) (lf 138001863180336) (lf 3547567) (lf 3547567))) (node (node (lf 12013707411) (lf 83571339903000) (lf 15569829920) (lf 12013707411)) (node (lf 3691421747) (lf 918833288486420532) (lf 3691421747) (lf 3691421747)) (node (lf 15101305045) (lf 1117024657037197418) (lf 15101305045) (lf 15101305045)) (node (lf 3277119) (lf 7231754255613330292744) (lf 3277119) (lf 3277119))) (node (node (lf 14563877015) (lf 810733703289798684) (lf 909834881834991684) (lf 14563877015)) (node (lf 69823350956091) (lf 918834387998048310) (lf 69823350956091) (lf 69823350956091)) (node (lf 135805726957799) (lf 1103464382010146836) (lf 135805726957799) (lf 135805726957799)) (node (lf 3252619) (lf 765686708141637640) (lf 3252619) (lf 3252619))) (node (node (lf 53328528744465) (lf 8486529180390187106332) (lf 53328528744465) (lf 53328528744465)) (node (lf 58829979623499) (lf 125352782102586) (lf 58829979623499) (lf 58829979623499)) (node (lf 2056437) (lf 138001460477984) (lf 2056437) (lf 2056437)) (node (lf 1116987274648551468) (lf 747674508655378444) (lf 1116987274648551468) (lf 1116987274648551468)))))) (node (node (node (node (node (lf 286725) (lf 98959939239947) (lf 7969849200743446724620) (lf 286725)) (node (lf 87046201075363972919787536) (lf 8855473069064303984668) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 99740291233317385788735498) (lf 131948912394298) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2023651) (lf 134703730999328) (lf 2023651) (lf 2023651))) (node (node (lf 10268844169) (lf 123154363039840) (lf 7231862349700968775702) (lf 10268844169)) (node (lf 32438747488291) (lf 8855473077860397006892) (lf 32438747488291) (lf 32438747488291)) (node (lf 121510599237829) (lf 1117009263874179144) (lf 121510599237829) (lf 121510599237829)) (node (lf 3260681) (lf 134704670638128) (lf 3260681) (lf 3260681))) (node (node (lf 12013756563) (lf 8265006119719660945432) (lf 765702101304426532) (lf 12013756563)) (node (lf 12148170899) (lf 8855392017465150701620) (lf 12148170899) (lf 12148170899)) (node (lf 14832738461) (lf 1103463281693196296) (lf 14832738461) (lf 14832738461)) (node (lf 3227975) (lf 1044912088490803208) (lf 3227975) (lf 3227975))) (node (node (lf 972861642219094152) (lf 8412535038512355262492) (lf 7969903274725300846660) (lf 972861642219094152)) (node (lf 96114251527134608856825886) (lf 8412724203990356328502) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 9076870068535266394278) (lf 1130493676355878932) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3473785) (lf 909801896485978120) (lf 3473785) (lf 3473785)))) (node (node (node (lf 1204359) (lf 105557411708939) (lf 6125012668180596998164) (lf 1204359)) (node (lf 1351717) (lf 8486313016404165951532) (lf 1351717) (lf 1351717)) (node (lf 13758980237) (lf 7822338327135587500096) (lf 13758980237) (lf 13758980237)) (node (lf 8121147495) (lf 1130511269615927332) (lf 8121147495) (lf 8121147495))) (node (node (lf 95118293049477) (lf 702645108646051864) (lf 1044942875756363798) (lf 95118293049477)) (node (lf 24741897609229) (lf 9150404814656219037748) (lf 24741897609229) (lf 24741897609229)) (node (lf 1108007568621060246) (lf 8265096220299510841420) (lf 1108007568621060246) (lf 1108007568621060246)) (node (lf 3227925) (lf 1130534361105285182) (lf 3227925) (lf 3227925))) (node (node (lf 99516339658901) (lf 9150503878454858579992) (lf 8781505954281794551846) (lf 99516339658901)) (node (lf 11437512780695877238806) (lf 1026919679543509044) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1585320401457315872) (lf 1130507969201946632) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3457357) (lf 675614713043927048) (lf 3457357) (lf 3457357))) (node (node (lf 981870491076804746) (lf 85770363158556) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4765294659) (lf 1008911876090232890) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098538) (lf 1130534358286712852) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 9060565003) (lf 999873890375745544) (lf 9060565003) (lf 9060565003)))) (node (node (node (lf 2483134469) (lf 105557948628999) (lf 747678906701889556) (lf 2483134469)) (node (lf 15369281669) (lf 1026915279751823404) (lf 15369281669) (lf 15369281669)) (node (lf 7449731143) (lf 8855419045659984740416) (lf 7449731143) (lf 7449731143)) (node (lf 16712016089) (lf 1103489671985922086) (lf 16712016089) (lf 16712016089))) (node (node (lf 1187975) (lf 8264916047727113371672) (lf 7969876230037792391194) (lf 1187975)) (node (lf 4228259887) (lf 7822284277342989189172) (lf 4228259887) (lf 4228259887)) (node (lf 16711885013) (lf 8855473099850629562452) (lf 16711885013) (lf 16711885013)) (node (lf 3244321) (lf 134705073340486) (lf 3244321) (lf 3244321))) (node (node (lf 30238247673875) (lf 9150620972045170425880) (lf 882798990151155754) (lf 30238247673875)) (node (lf 16711688373) (lf 1008906378532044854) (lf 16711688373) (lf 16711688373)) (node (lf 15504007331) (lf 1130484879725854732) (lf 15504007331) (lf 15504007331)) (node (lf 3408225) (lf 74770012176392) (lf 3408225) (lf 3408225))) (node (node (lf 120956816408724) (lf 1035913683047874588) (lf 120956816408724) (lf 120956816408724)) (node (lf 117111747289283) (lf 8456306746) (lf 117111747289283) (lf 117111747289283)) (node (lf 69826572574799) (lf 1103500666028621846) (lf 69826572574799) (lf 69826572574799)) (node (lf 1116976279532273688) (lf 666609713886167052) (lf 1116976279532273688) (lf 1116976279532273688)))) (node (node (node (lf 73735) (lf 125353386082376) (lf 909808493555925012) (lf 73735)) (node (lf 15503646887) (lf 954857684640268332) (lf 15503646887) (lf 15503646887)) (node (lf 14295916691) (lf 1116998268758081600) (lf 14295916691) (lf 14295916691)) (node (lf 3219847) (lf 134701583482922) (lf 3219847) (lf 3219847))) (node (node (lf 9731940489) (lf 819738699897421848) (lf 882809985133166624) (lf 9731940489)) (node (lf 35737416605713) (lf 1080962874132201524) (lf 35737416605713) (lf 35737416605713)) (node (lf 1558295504352788506) (lf 8855473108646722584676) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211569) (lf 1103512765085892696) (lf 3211569) (lf 3211569))) (node (node (lf 48929945346057) (lf 7084360458003596869660) (lf 999917870841004080) (lf 48929945346057)) (node (lf 483373) (lf 9150449851752004452406) (lf 483373) (lf 483373)) (node (lf 9003074083391570215076) (lf 1130511268005314572) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3244399) (lf 8781388844198808289288) (lf 3244399) (lf 3244399))) (node (node (lf 12819095707) (lf 9150539909450900865052) (lf 12819095707) (lf 12819095707)) (node (lf 98531217785703672605851654) (lf 1080983764853276730) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 24696987696) (lf 1130522264061280282) (lf 24696987696) (lf 24696987696)) (node (lf 1116978478555529244) (lf 747674506507845644) (lf 1116978478555529244) (lf 1116978478555529244))))) (node (node (node (node (lf 286731) (lf 1008905281637974068) (lf 909804095509413900) (lf 286731)) (node (lf 2886000675) (lf 1116978477548781596) (lf 2886000675) (lf 2886000675)) (node (lf 119860459298954) (lf 131949851967546) (lf 119860459298954) (lf 119860459298954)) (node (lf 2056403) (lf 138003608223776) (lf 2056403) (lf 2056403))) (node (node (lf 352267) (lf 126450951569419) (lf 747680006213517334) (lf 352267)) (node (lf 90068884532267570048622602) (lf 1080958477025542188) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 9003002018649834406084) (lf 119853881704520) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195149) (lf 16846225456) (lf 3195149) (lf 3195149))) (node (node (lf 29139004497941) (lf 864774699795087384) (lf 8781505953182282924068) (lf 29139004497941)) (node (lf 1482805) (lf 8486484157588052852788) (lf 1482805) (lf 1482805)) (node (lf 69825498701855) (lf 1103466580228128776) (lf 69825498701855) (lf 69825498701855)) (node (lf 3408201) (lf 666607513789169672) (lf 3408201) (lf 3408201))) (node (node (lf 50031738724379) (lf 819740902544556060) (lf 1044957172494745668) (lf 50031738724379)) (node (lf 105565935550638) (lf 1026920777712959542) (lf 105565935550638) (lf 105565935550638)) (node (lf 136904835916005) (lf 134700106907668) (lf 136904835916005) (lf 136904835916005)) (node (lf 3219847) (lf 7231979435594699227144) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1335435) (lf 119856096297018) (lf 7969687075554907602964) (lf 1335435)) (node (lf 10773348927599370608644) (lf 810742499382820908) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 14832738501) (lf 918839884214009920) (lf 14832738501) (lf 14832738501)) (node (lf 7986798647) (lf 1130514568150859812) (lf 7986798647) (lf 7986798647))) (node (node (lf 6346382602072256233604) (lf 8264843990133075312664) (lf 127553415725078) (lf 6346382602072256233604)) (node (lf 95119232770189) (lf 918833285130829876) (lf 95119232770189) (lf 95119232770189)) (node (lf 1777753) (lf 8412724216084984234060) (lf 1777753) (lf 1777753)) (node (lf 3277079) (lf 1103500669115629636) (lf 3277079) (lf 3277079))) (node (node (lf 117110136316053) (lf 954846691000483864) (lf 1044942876830105638) (lf 117110136316053)) (node (lf 12282290327) (lf 1035926878798266420) (lf 12282290327) (lf 12282290327)) (node (lf 15101321433) (lf 137997836664840) (lf 15101321433) (lf 15101321433)) (node (lf 3424597) (lf 7231799291609604079624) (lf 3424597) (lf 3424597))) (node (node (lf 18143888236557) (lf 8043645193033766928412) (lf 18143888236557) (lf 18143888236557)) (node (lf 13624713411) (lf 1080969471201902650) (lf 13624713411) (lf 13624713411)) (node (lf 16175177933) (lf 1130493676490096662) (lf 16175177933) (lf 16175177933)) (node (lf 810731504870522904) (lf 1044946173351772168) (lf 810731504870522904) (lf 810731504870522904)))) (node (node (node (lf 4630814725) (lf 981890277923356679) (lf 765693305211404308) (lf 4630814725)) (node (lf 125906229436549) (lf 1116987273641410604) (lf 125906229436549) (lf 125906229436549)) (node (lf 16174915729) (lf 1008911876761583680) (lf 16174915729) (lf 16174915729)) (node (lf 2056413) (lf 1130514568285077542) (lf 2056413) (lf 2056413))) (node (node (lf 1433739) (lf 7084360455804573614104) (lf 882795691481792544) (lf 1433739)) (node (lf 7449468971) (lf 8486367063997741006900) (lf 7449468971) (lf 7449468971)) (node (lf 16711884953) (lf 1080980467258097748) (lf 16711884953) (lf 16711884953)) (node (lf 3227941) (lf 134706147213382) (lf 3227941) (lf 3227941))) (node (node (lf 10256632915856673923078) (lf 6641602571436743295004) (lf 127554757902378) (lf 10256632915856673923078)) (node (lf 2040001) (lf 1080963973643714614) (lf 2040001) (lf 2040001)) (node (lf 195719848542276) (lf 134699569905676) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539297) (lf 909801896485847048) (lf 3539297) (lf 3539297))) (node (node (lf 1302559) (lf 85770363273244) (lf 1302559) (lf 1302559)) (node (lf 117111747289221) (lf 1080976068271767610) (lf 117111747289221) (lf 117111747289221)) (node (lf 69826438324303) (lf 1130534358420930582) (lf 69826438324303) (lf 69826438324303)) (node (lf 810733704162213916) (lf 7453151215494289850380) (lf 810733704162213916) (lf 810733704162213916)))) (node (node (node (lf 1122439) (lf 1035940071326973963) (lf 1071938082557181972) (lf 1122439)) (node (lf 15637733541) (lf 94565114118188) (lf 15637733541) (lf 15637733541)) (node (lf 14698569923) (lf 1116998269160849472) (lf 14698569923) (lf 14698569923)) (node (lf 3285391) (lf 1130525563669954602) (lf 3285391) (lf 3285391))) (node (node (lf 1543675923) (lf 864774695634288664) (lf 909834881834975264) (lf 1543675923)) (node (lf 11215908654132681342992) (lf 8043699249423435006004) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 9224371956933029675210) (lf 1080989263351119972) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3375413) (lf 134706148212846) (lf 3375413) (lf 3375413))) (node (node (lf 48930482233353) (lf 8043591149838238384156) (lf 972881979022819390) (lf 48930482233353)) (node (lf 532509) (lf 981884780365283382) (lf 532509) (lf 532509)) (node (lf 61029808365607) (lf 1130514566540247052) (lf 61029808365607) (lf 61029808365607)) (node (lf 3408241) (lf 747672309632122888) (lf 3408241) (lf 3408241))) (node (node (lf 14966841503) (lf 8855419025868775440412) (lf 14966841503) (lf 14966841503)) (node (lf 48933166964805) (lf 123152416636986) (lf 48933166964805) (lf 48933166964805)) (node (lf 974947) (lf 134701180551200) (lf 974947) (lf 974947)) (node (lf 94561892663307) (lf 76970511826956) (lf 94561892663307) (lf 94561892663307))))) (node (node (node (node (lf 548899) (lf 98965375500340) (lf 1044946173620207628) (lf 548899)) (node (lf 12013838499) (lf 810742494819418156) (lf 12013838499) (lf 12013838499)) (node (lf 182524098199620) (lf 981890277923422272) (lf 182524098199620) (lf 182524098199620)) (node (lf 1728691) (lf 1130494776941264932) (lf 1728691) (lf 1728691))) (node (node (lf 1400971) (lf 126452293746699) (lf 972859988790083606) (lf 1400971)) (node (lf 95669055742090) (lf 7527091336166825705524) (lf 95669055742090) (lf 95669055742090)) (node (lf 9003002018649834291348) (lf 123152416637000) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3162383) (lf 1130511271360757822) (lf 3162383) (lf 3162383))) (node (node (lf 83417800140907063963435012) (lf 1008889885857742872) (lf 972867685371658276) (lf 83417800140907063963435012)) (node (lf 12148170901) (lf 981883683269722164) (lf 12148170901) (lf 12148170901)) (node (lf 12913288357932668928030) (lf 1103472077786349576) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3195211) (lf 7231790284410349322248) (lf 3195211) (lf 3195211))) (node (node (lf 85232590831888008332066826) (lf 954848888547131420) (lf 127557845057606) (lf 85232590831888008332066826)) (node (lf 105015575691422) (lf 1080963973644107830) (lf 105015575691422) (lf 105015575691422)) (node (lf 16712016103) (lf 1103489670777962516) (lf 16712016103) (lf 16712016103)) (node (lf 3408255) (lf 882780298453483528) (lf 3408255) (lf 3408255)))) (node (node (node (lf 1597603) (lf 7114014727) (lf 882786895388737556) (lf 1597603)) (node (lf 99517413499043) (lf 819749697295401004) (lf 99517413499043) (lf 99517413499043)) (node (lf 15906480269) (lf 8412670166292385923136) (lf 15906480269) (lf 15906480269)) (node (lf 16577781943) (lf 134705745002532) (lf 16577781943) (lf 16577781943))) (node (node (lf 253969) (lf 8855139800492854706200) (lf 1044957169407737878) (lf 253969)) (node (lf 95119165653132) (lf 1026919677798334516) (lf 95119165653132) (lf 95119165653132)) (node (lf 66526426865737) (lf 1035940072937799756) (lf 66526426865737) (lf 66526426865737)) (node (lf 3522841) (lf 134705745264708) (lf 3522841) (lf 3522841))) (node (node (lf 117110136283269) (lf 9150566928849641881624) (lf 1044946175365038118) (lf 117110136283269)) (node (lf 12953510069) (lf 9150666023434607001652) (lf 12953510069) (lf 12953510069)) (node (lf 6913040483) (lf 1130522262853320712) (lf 6913040483) (lf 6913040483)) (node (lf 3391835) (lf 8191029983444245594120) (lf 3391835) (lf 3391835))) (node (node (lf 18143888187405) (lf 8855301932278463594524) (lf 18143888187405) (lf 18143888187405)) (node (lf 1017928978064244931) (lf 116553870278714) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 15906480301) (lf 137998776008726) (lf 15906480301) (lf 15906480301)) (node (lf 918817895927611416) (lf 1044957168468213768) (lf 918817895927611416) (lf 918817895927611416)))) (node (node (node (lf 13221568645) (lf 1035933474257109003) (lf 7969849205141493235732) (lf 13221568645)) (node (lf 10846928735012479320070) (lf 7822284272944942678060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16107798672) (lf 8855464081656258527296) (lf 16107798672) (lf 16107798672)) (node (lf 137455329968348) (lf 1130525563401519142) (lf 137455329968348) (lf 137455329968348))) (node (node (lf 783713206245867654) (lf 8412526029114077249560) (lf 91264163037216) (lf 783713206245867654)) (node (lf 11745452199) (lf 864790092957876276) (lf 11745452199) (lf 11745452199)) (node (lf 1117015867454554264) (lf 1035947769519194202) (lf 1117015867454554264) (lf 1117015867454554264)) (node (lf 3260711) (lf 1130525565817438282) (lf 3260711) (lf 3260711))) (node (node (lf 12282224791) (lf 774704902646890524) (lf 1071961172301299760) (lf 12282224791)) (node (lf 4228341803) (lf 7527136373262611120182) (lf 4228341803) (lf 4228341803)) (node (lf 128108474425541) (lf 1103473177566429196) (lf 128108474425541) (lf 128108474425541)) (node (lf 3457381) (lf 1071931485487104008) (lf 3457381) (lf 3457381))) (node (node (lf 6375612447) (lf 8486421093999130017820) (lf 6375612447) (lf 6375612447)) (node (lf 954875284410613892) (lf 1026937269984591930) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 16108085478) (lf 1130496975293464602) (lf 16108085478) (lf 16108085478)) (node (lf 864776894657298439) (lf 8781316788803793485836) (lf 864776894657298439) (lf 864776894657298439)))) (node (node (node (lf 40133852209157) (lf 1117009264881107028) (lf 1044953870738587668) (lf 40133852209157)) (node (lf 1908901) (lf 8265096202707324796972) (lf 1908901) (lf 1908901)) (node (lf 46734814781461) (lf 1117004865827602504) (lf 46734814781461) (lf 46734814781461)) (node (lf 3449251) (lf 134702925594672) (lf 3449251) (lf 3449251))) (node (node (lf 5570224147) (lf 83569997725720) (lf 111055641034784) (lf 5570224147)) (node (lf 11216124835161333678096) (lf 918833287144243252) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14832853205) (lf 9150666050922397696102) (lf 14832853205) (lf 14832853205)) (node (lf 3522871) (lf 630578716770140168) (lf 3522871) (lf 3522871))) (node (node (lf 119307280507029) (lf 810733701947621404) (lf 1044953873557159998) (lf 119307280507029)) (node (lf 1564735) (lf 1116992771199664182) (lf 1564735) (lf 1564735)) (node (lf 65427854647335) (lf 134705744805900) (lf 65427854647335) (lf 65427854647335)) (node (lf 3359091) (lf 1044926382142177288) (lf 3359091) (lf 3359091))) (node (node (lf 35736342732817) (lf 8486511165991677591580) (lf 35736342732817) (lf 35736342732817)) (node (lf 1477229061188665412) (lf 125351439925306) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 679987) (lf 138000118136864) (lf 679987) (lf 679987)) (node (lf 1035922479140667403) (lf 738667309400621068) (lf 1035922479140667403) (lf 1035922479140667403))))) (node (node (node (node (lf 1204357) (lf 98964502642699) (lf 675621312663830548) (lf 1204357)) (node (lf 15235080355) (lf 7822230229749414133804) (lf 15235080355) (lf 15235080355)) (node (lf 182524098150412) (lf 105560230395968) (lf 182524098150412) (lf 182524098150412)) (node (lf 2007253) (lf 137999715532836) (lf 2007253) (lf 2007253))) (node (node (lf 80999653353768227677749252) (lf 136348771008632) (lf 882787995034877974) (lf 80999653353768227677749252)) (node (lf 26941055131685) (lf 8412535051706494795828) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967005335) (lf 125351439925320) (lf 14967005335) (lf 14967005335)) (node (lf 3293455) (lf 1130522266477199422) (lf 3293455) (lf 3293455))) (node (node (lf 117108257235091) (lf 1116976278525247512) (lf 882796790993518630) (lf 117108257235091)) (node (lf 1499191) (lf 8486529193584326639668) (lf 1499191) (lf 1499191)) (node (lf 14967070879) (lf 1130496974085505032) (lf 14967070879) (lf 14967070879)) (node (lf 3342667) (lf 8191020976244990836744) (lf 3342667) (lf 3342667))) (node (node (lf 120407060603027) (lf 1035913683047759900) (lf 1044953874362466378) (lf 120407060603027)) (node (lf 35738356162593) (lf 105557948629050) (lf 35738356162593) (lf 35738356162593)) (node (lf 16712081641) (lf 1103500665894404116) (lf 16712081641) (lf 16712081641)) (node (lf 83571943604235) (lf 1044942874816839688) (lf 83571943604235) (lf 83571943604235)))) (node (node (node (lf 1409359877) (lf 136348770959418) (lf 127553281196052) (lf 1409359877)) (node (lf 11611185285) (lf 918828887084318764) (lf 11611185285) (lf 11611185285)) (node (lf 5302214727) (lf 9150539929242110165056) (lf 5302214727) (lf 5302214727)) (node (lf 25233924214) (lf 134701314867238) (lf 25233924214) (lf 25233924214))) (node (node (lf 647199) (lf 774702702684110872) (lf 84667093221402) (lf 647199)) (node (lf 129753983254668) (lf 1116991671687921716) (lf 129753983254668) (lf 129753983254668)) (node (lf 53332287234073) (lf 9150593983432754987092) (lf 53332287234073) (lf 53332287234073)) (node (lf 3277083) (lf 134703730999366) (lf 3277083) (lf 3277083))) (node (node (lf 7822230218758660702340) (lf 1026904285038542872) (lf 93463186374698) (lf 7822230218758660702340)) (node (lf 1499289) (lf 100060390441014) (lf 1499289) (lf 1499289)) (node (lf 15504023779) (lf 138004279656456) (lf 15504023779) (lf 15504023779)) (node (lf 3277151) (lf 693629114103578632) (lf 3277151) (lf 3277151))) (node (node (lf 86322065875085) (lf 954848888547246108) (lf 86322065875085) (lf 86322065875085)) (node (lf 55530505183301) (lf 126450682888250) (lf 55530505183301) (lf 55530505183301)) (node (lf 69826572574827) (lf 134700241305622) (lf 69826572574827) (lf 69826572574827)) (node (lf 1008889888743620632) (lf 666609712812425228) (lf 1008889888743620632) (lf 1008889888743620632)))) (node (node (node (lf 11074183301) (lf 105561572507659) (lf 7969876226739257507860) (lf 11074183301)) (node (lf 12282290339) (lf 8855301941074556616748) (lf 12282290339) (lf 12282290339)) (node (lf 5704933395) (lf 8855473088855513284672) (lf 5704933395) (lf 5704933395)) (node (lf 1720444884563509310) (lf 134701583302698) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 3288473613) (lf 9150395792063801491480) (lf 127554757672992) (lf 3288473613)) (node (lf 16040452263) (lf 1008905279020531764) (lf 16040452263) (lf 16040452263)) (node (lf 50033349713947) (lf 1080983765792981082) (lf 50033349713947) (lf 50033349713947)) (node (lf 3195179) (lf 1130534361910591562) (lf 3195179) (lf 3195179))) (node (node (lf 13745439023113) (lf 8855211860285916020764) (lf 127556502716464) (lf 13745439023113)) (node (lf 32439015923739) (lf 8412580088802280210486) (lf 32439015923739) (lf 32439015923739)) (node (lf 128108474179749) (lf 134699570036748) (lf 128108474179749) (lf 128108474179749)) (node (lf 3441003) (lf 7231862342004387381256) (lf 3441003) (lf 3441003))) (node (node (lf 4228112407) (lf 8265096193911231774748) (lf 4228112407) (lf 4228112407)) (node (lf 1026937276964839556) (lf 116556688949306) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 16040902830) (lf 134700509741082) (lf 16040902830) (lf 16040902830)) (node (lf 1026906486007955484) (lf 6125012663782550487052) (lf 1026906486007955484) (lf 1026906486007955484)))) (node (node (node (lf 9740205138888510980100) (lf 1035951068658057312) (lf 882787994900365334) (lf 9740205138888510980100)) (node (lf 1400875) (lf 981879285223211052) (lf 1400875) (lf 1400875)) (node (lf 12544182333624451366932) (lf 1026937269984591944) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3383707) (lf 16442245168) (lf 3383707) (lf 3383707))) (node (node (lf 14161191059) (lf 864774696171208728) (lf 127556905418784) (lf 14161191059)) (node (lf 3959873587) (lf 8265096207105371308084) (lf 3959873587) (lf 3959873587)) (node (lf 15101305037) (lf 136347898544234) (lf 15101305037) (lf 15101305037)) (node (lf 3350935) (lf 630578719320277000) (lf 3350935) (lf 3350935))) (node (node (lf 10268876937) (lf 819740897981153308) (lf 972885277557702724) (lf 10268876937)) (node (lf 69823350956087) (lf 8486457137089800208438) (lf 69823350956087) (lf 69823350956087)) (node (lf 131407277777063) (lf 1130485979774369812) (lf 131407277777063) (lf 131407277777063)) (node (lf 3375481) (lf 7453250292487068925960) (lf 3375481) (lf 3375481))) (node (node (lf 53330676293657) (lf 1026906484061798428) (lf 53330676293657) (lf 53330676293657)) (node (lf 58829979639883) (lf 126450951569466) (lf 58829979639883) (lf 58829979639883)) (node (lf 2007267) (lf 134703328296992) (lf 2007267) (lf 2007267)) (node (lf 1116987274916986924) (lf 1044926382410612748) (lf 1116987274916986924) (lf 1116987274916986924)))))) (node (node (node (node (node (lf 548869) (lf 98965375107124) (lf 882782497476739084) (lf 548869)) (node (lf 1335331) (lf 9150620974244193681436) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 136347495776314) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023635) (lf 138002265882656) (lf 2023635) (lf 2023635))) (node (node (lf 684626317392527492) (lf 1035953265466703883) (lf 738672806958759958) (lf 684626317392527492)) (node (lf 58827831861283) (lf 1035922480751755308) (lf 58827831861283) (lf 58827831861283)) (node (lf 121510599237781) (lf 116556688949320) (lf 121510599237781) (lf 121510599237781)) (node (lf 3293449) (lf 138003205521456) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 8412580072309605793816) (lf 7231979450987862016036) (lf 14161240211)) (node (lf 12282388643) (lf 9150539922645040398388) (lf 12282388643) (lf 12282388643)) (node (lf 1826911) (lf 1130484879457419272) (lf 1826911) (lf 1826911)) (node (lf 3260743) (lf 8781280757807751200776) (lf 3260743) (lf 3260743))) (node (node (lf 1269787) (lf 8486322014807327686684) (lf 8191327254005001420868) (lf 1269787)) (node (lf 96114251522628260181950494) (lf 1008906379203444790) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1108013067185963174) (lf 1103473178103300116) (lf 1108013067185963174) (lf 1108013067185963174)) (node (lf 3506553) (lf 972852292208689160) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1335431) (lf 9060286522) (lf 7010456383720266088468) (lf 1335431)) (node (lf 55528894341157) (lf 810742498040643628) (lf 55528894341157) (lf 55528894341157)) (node (lf 130305886871749) (lf 8043699256020504772672) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121147447) (lf 134701180829732) (lf 8121147447) (lf 8121147447))) (node (node (lf 112710479093893) (lf 7084252369413516525592) (lf 8781532967083465801750) (lf 112710479093893)) (node (lf 3288703013) (lf 819754096684089396) (lf 3288703013) (lf 3288703013)) (node (lf 135254427451542) (lf 954875278302806092) (lf 135254427451542) (lf 135254427451542)) (node (lf 3162391) (lf 134703328313412) (lf 3162391) (lf 3162391))) (node (node (lf 117108525703317) (lf 8265096191712208519192) (lf 882796791127900198) (lf 117108525703317)) (node (lf 12282388631) (lf 1035926877456089140) (lf 12282388631) (lf 12282388631)) (node (lf 1585320401457315872) (lf 1103489669972656136) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3490125) (lf 6051207670890045292552) (lf 3490125) (lf 3490125))) (node (node (lf 981871590588432522) (lf 864776895194464284) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 5033730115) (lf 1026926274868150330) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545428901930) (lf 1130488178931875862) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 136348502523915) (lf 127552476200968) (lf 136348502523915) (lf 136348502523915)))) (node (node (node (lf 4630618117) (lf 105562176553024) (lf 8191102047635353419796) (lf 4630618117)) (node (lf 99517413499013) (lf 1035922479140782124) (lf 99517413499013) (lf 99517413499013)) (node (lf 7449862223) (lf 981890280339488832) (lf 7449862223) (lf 7449862223)) (node (lf 1121531563521933528) (lf 1130511269750145062) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 1302673) (lf 9150359763266782461976) (lf 747687700647411744) (lf 1302673)) (node (lf 7449485359) (lf 8043645206227906461748) (lf 7449485359) (lf 7449485359)) (node (lf 14564368537) (lf 1035944470984310868) (lf 14564368537) (lf 14564368537)) (node (lf 3277089) (lf 138003608223814) (lf 3277089) (lf 3277089))) (node (node (lf 30238650343447) (lf 1116976278525526040) (lf 7969876238833885413418) (lf 30238650343447)) (node (lf 1482905) (lf 1026920777309962294) (lf 1482905) (lf 1482905)) (node (lf 1035953273856082082) (lf 1103464381473275916) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3440993) (lf 855758700152094728) (lf 3440993) (lf 3440993))) (node (node (lf 120956816408716) (lf 85769021095964) (lf 120956816408716) (lf 120956816408716)) (node (lf 125907840311491) (lf 954875276826345530) (lf 125907840311491) (lf 125907840311491)) (node (lf 69826572574767) (lf 1130525562327777302) (lf 69826572574767) (lf 69826572574767)) (node (lf 83571944439832) (lf 7010429357724455305228) (lf 83571944439832) (lf 83571944439832)))) (node (node (node (lf 188423) (lf 126450682888203) (lf 972858889278636052) (lf 188423)) (node (lf 8486322024707295297670) (lf 981879282807144492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1794259) (lf 105561572851776) (lf 1794259) (lf 1794259)) (node (lf 3227907) (lf 138000118366250) (lf 3227907) (lf 3227907))) (node (node (lf 1187981) (lf 7822239225953552613400) (lf 972881979022753824) (lf 1187981)) (node (lf 62126769446957) (lf 1116991671688036404) (lf 62126769446957) (lf 62126769446957)) (node (lf 121510733373595) (lf 1035953267077333092) (lf 121510733373595) (lf 121510733373595)) (node (lf 3244337) (lf 1130534362850115672) (lf 3244337) (lf 3244337))) (node (node (lf 18143619751945) (lf 810733699665920028) (lf 882809985267433534) (lf 18143619751945)) (node (lf 483357) (lf 864791192469504054) (lf 483357) (lf 483357)) (node (lf 9003074085041038983332) (lf 134699570216972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3285391) (lf 6272640657369000624136) (lf 3285391) (lf 3285391))) (node (node (lf 14966579355) (lf 954848891365916700) (lf 14966579355) (lf 14966579355)) (node (lf 12027736542807803314182) (lf 1117012562409111610) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 16175194345) (lf 1130525562596212762) (lf 16175194345) (lf 16175194345)) (node (lf 810742499986800684) (lf 76969035431948) (lf 810742499986800684) (lf 810742499986800684))))) (node (node (node (node (lf 548875) (lf 1026919680415924276) (lf 972854491232124940) (lf 548875)) (node (lf 3422871587) (lf 85770363551772) (lf 3422871587) (lf 3422871587)) (node (lf 981896882577490058) (lf 136347898544186) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056371) (lf 16443572256) (lf 2056371) (lf 2056371))) (node (node (lf 614411) (lf 1080990361923141643) (lf 7969741119849947774998) (lf 614411)) (node (lf 90068884532267569981440010) (lf 819754092120686644) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 9003002018649834406036) (lf 119855223881800) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3244301) (lf 134706147213360) (lf 3244301) (lf 3244301))) (node (node (lf 46731190542357) (lf 918817891968155672) (lf 7969876235535350530084) (lf 46731190542357)) (node (lf 3557187621) (lf 981883681927544884) (lf 3557187621) (lf 3557187621)) (node (lf 69825364451407) (lf 1130488177992351752) (lf 69825364451407) (lf 69825364451407)) (node (lf 3457353) (lf 6051198663690790535176) (lf 3457353) (lf 3457353))) (node (node (lf 50031738740763) (lf 864776894657544220) (lf 972888576092618822) (lf 50031738740763)) (node (lf 105565935550622) (lf 1026920779055136822) (lf 105565935550622) (lf 105565935550622)) (node (lf 15638257893) (lf 137998641790996) (lf 15638257893) (lf 15638257893)) (node (lf 3416479) (lf 855758700689211400) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597579) (lf 123154631229498) (lf 8191048004439824875540) (lf 1597579)) (node (lf 11611185315) (lf 819749694074175532) (lf 11611185315) (lf 11611185315)) (node (lf 15906480325) (lf 8855355995265201438784) (lf 15906480325) (lf 15906480325)) (node (lf 16712130791) (lf 1103500666968145956) (lf 16712130791) (lf 16712130791))) (node (node (lf 7526974222789667537028) (lf 8412417942723020161048) (lf 1044946174291296278) (lf 7526974222789667537028)) (node (lf 130303739125925) (lf 954862082686664756) (lf 130303739125925) (lf 130303739125925)) (node (lf 53332287332425) (lf 8486529206778466173004) (lf 53332287332425) (lf 53332287332425)) (node (lf 3293463) (lf 1130522266879852612) (lf 3293463) (lf 3293463))) (node (node (lf 99516339626117) (lf 8855392002071987912728) (lf 8781532975879558823974) (lf 99516339626117)) (node (lf 100617327796375) (lf 1080962874132480052) (lf 100617327796375) (lf 100617327796375)) (node (lf 15101305049) (lf 1103492968507588616) (lf 15101305049) (lf 15101305049)) (node (lf 3473749) (lf 675614715594063880) (lf 3473749) (lf 3473749))) (node (node (lf 2214830107) (lf 8265006121918684200988) (lf 2214830107) (lf 2214830107)) (node (lf 14161584323) (lf 1116998268757737530) (lf 14161584323) (lf 14161584323)) (node (lf 16175177901) (lf 1130494776001740822) (lf 16175177901) (lf 16175177901)) (node (lf 83572212318232) (lf 8191327221019652587528) (lf 83572212318232) (lf 83572212318232)))) (node (node (node (lf 9463472261) (lf 1026926274868150279) (lf 882786895388868628) (lf 9463472261)) (node (lf 8412526040113556504708) (lf 94566456180780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 16175079569) (lf 9150593972437638709312) (lf 16175079569) (lf 16175079569)) (node (lf 2007277) (lf 1103500667102363686) (lf 2007277) (lf 2007277))) (node (node (lf 1302663) (lf 810731500642664472) (lf 90164651393056) (lf 1302663)) (node (lf 4228243495) (lf 864790091615698996) (lf 4228243495) (lf 4228243495)) (node (lf 136904298930389) (lf 1026940568922259546) (lf 136904298930389) (lf 136904298930389)) (node (lf 3162407) (lf 138004682096710) (lf 3162407) (lf 3162407))) (node (node (lf 10256632915856606773254) (lf 6715389547731715719196) (lf 7969903260431649685546) (lf 10256632915856606773254)) (node (lf 16711688345) (lf 1116992771199549494) (lf 16711688345) (lf 16711688345)) (node (lf 195719848542244) (lf 137998104789004) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375461) (lf 972852292208558088) (lf 3375461) (lf 3375461))) (node (node (lf 2214846491) (lf 7822338307344378200092) (lf 2214846491) (lf 2214846491)) (node (lf 125907840311429) (lf 1117004865827602490) (lf 125907840311429) (lf 125907840311429)) (node (lf 69826438291535) (lf 137999044313114) (lf 69826438291535) (lf 69826438291535)) (node (lf 85765799510023) (lf 7969660049559096819724) (lf 85765799510023) (lf 85765799510023)))) (node (node (node (lf 1237127) (lf 1008922873824018516) (lf 8191264177221939052564) (lf 1237127)) (node (lf 1368201) (lf 1080958476085690412) (lf 1368201) (lf 1368201)) (node (lf 14698569875) (lf 981896874993221704) (lf 14698569875) (lf 14698569875)) (node (lf 3293443) (lf 134705745051690) (lf 3293443) (lf 3293443))) (node (node (lf 1812111379) (lf 83567716024344) (lf 972885277557686304) (lf 1812111379)) (node (lf 11216124835161333678124) (lf 8265060178308352278580) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 9224371956933029675162) (lf 1080990361923174502) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391797) (lf 5460866824533992112136) (lf 3391797) (lf 3391797))) (node (node (lf 10330573015638421438472) (lf 8264952078723155656732) (lf 127556100079678) (lf 10330573015638421438472)) (node (lf 434221) (lf 1008906378532159542) (lf 434221) (lf 434221)) (node (lf 56631493189671) (lf 1103500665357533196) (lf 56631493189671) (lf 56631493189671)) (node (lf 3441009) (lf 7453232278088559411208) (lf 3441009) (lf 3441009))) (node (node (lf 53328528793629) (lf 9150566931048665137180) (lf 53328528793629) (lf 53328528793629)) (node (lf 40136939708425) (lf 1080987063388209210) (lf 40136939708425) (lf 40136939708425)) (node (lf 974931) (lf 137999715434528) (lf 974931) (lf 974931)) (node (lf 94567328596012) (lf 909804095509102604) (lf 94567328596012) (lf 94567328596012))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116991672695062580) (lf 8191327223218675843084) (lf 77978150488493595035746308)) (node (lf 15235063971) (lf 7084360466799689891884) (lf 15235063971) (lf 15235063971)) (node (lf 1495237412451287052) (lf 1008911876090298432) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 9224480056518695862450) (lf 1103475378200330276) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1663115) (lf 136348770959466) (lf 7231979443291280621590) (lf 1663115)) (node (lf 94569476931722) (lf 7822239241346715402292) (lf 94569476931722) (lf 94569476931722)) (node (lf 14564352151) (lf 1080987063388209224) (lf 14564352151) (lf 14564352151)) (node (lf 3211535) (lf 134702925660222) (lf 3211535) (lf 3211535))) (node (node (lf 83418980732527781374738436) (lf 1026904284635660312) (lf 127554355249188) (lf 83418980732527781374738436)) (node (lf 99517816152213) (lf 8412724202890844700724) (lf 99517816152213) (lf 99517816152213)) (node (lf 12913288357382577569822) (lf 1130493675550572552) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3244363) (lf 666607516339306504) (lf 3244363) (lf 3244363))) (node (node (lf 85232590957989897477251082) (lf 981870486714007580) (lf 1071975465952673862) (lf 85232590957989897477251082)) (node (lf 1581121) (lf 100064014712886) (lf 1581121) (lf 1581121)) (node (lf 136905372803301) (lf 134700107087892) (lf 136905372803301) (lf 136905372803301)) (node (lf 3441023) (lf 7453367386077380771848) (lf 3441023) (lf 3441023)))) (node (node (node (lf 7158066364012550996100) (lf 7114014731) (lf 81368558338068) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 819749698637578284) (lf 125905692565667) (lf 125905692565667)) (node (lf 121509793800333) (lf 8486457142587358347328) (lf 121509793800333) (lf 121509793800333)) (node (lf 2023607) (lf 138004279885860) (lf 2023607) (lf 2023607))) (node (node (lf 647185) (lf 9150287705672744402968) (lf 738675003700281370) (lf 647185)) (node (lf 129753983303844) (lf 1035926877187293236) (lf 129753983303844) (lf 129753983303844)) (node (lf 48933972287513) (lf 8412724220483030745172) (lf 48933972287513) (lf 48933972287513)) (node (lf 3162395) (lf 138004280148036) (lf 3162395) (lf 3162395))) (node (node (lf 6641530511650192507012) (lf 981868290106933272) (lf 8191327237512327004198) (lf 6641530511650192507012)) (node (lf 1499317) (lf 1080962875072053300) (lf 1499317) (lf 1499317)) (node (lf 7181475939) (lf 1103503963624030216) (lf 7181475939) (lf 7181475939)) (node (lf 3440987) (lf 1044917586049024008) (lf 3440987) (lf 3440987))) (node (node (lf 2214830101) (lf 9150449837458353291292) (lf 2214830101) (lf 2214830101)) (node (lf 1613893) (lf 119852807815226) (lf 1613893) (lf 1613893)) (node (lf 1080994217999302828) (lf 1130507970141470742) (lf 1080994217999302828) (lf 1080994217999302828)) (node (lf 954846692946640920) (lf 1071984263790706696) (lf 954846692946640920) (lf 954846692946640920)))) (node (node (node (lf 10000375941) (lf 105560230330379) (lf 1044939577087213588) (lf 10000375941)) (node (lf 10847144907794593103878) (lf 8412580083304722071596) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 16107962512) (lf 9150611986836148224064) (lf 16107962512) (lf 16107962512)) (node (lf 69826438225983) (lf 134705745018918) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1187857) (lf 8486313005409049673752) (lf 972868784883023904) (lf 1187857)) (node (lf 12819226795) (lf 918833285130944564) (lf 12819226795) (lf 12819226795)) (node (lf 1794139) (lf 1080983764853407834) (lf 1794139) (lf 1794139)) (node (lf 3309863) (lf 134705745313866) (lf 3309863) (lf 3309863))) (node (node (lf 6715326495144419672198) (lf 7527046286976412385308) (lf 107756837699632) (lf 6715326495144419672198)) (node (lf 4228341787) (lf 7822284278442500816950) (lf 4228341787) (lf 4228341787)) (node (lf 128108474425509) (lf 1130494775330652172) (lf 128108474425509) (lf 128108474425509)) (node (lf 3506533) (lf 6125057697579801018376) (lf 3506533) (lf 3506533))) (node (node (lf 2080595991) (lf 8855355975473992138780) (lf 2080595991) (lf 2080595991)) (node (lf 1026932878448541828) (lf 116555346772026) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131957436235950) (lf 137999044444186) (lf 131957436235950) (lf 131957436235950)) (node (lf 864776899690758172) (lf 7231799293808627335180) (lf 864776899690758172) (lf 864776899690758172)))) (node (node (node (lf 40133852274697) (lf 1035947767908483083) (lf 1044957169273520148) (lf 40133852274697)) (node (lf 15637717129) (lf 9150539918246993887276) (lf 15637717129) (lf 15637717129)) (node (lf 48933972254741) (lf 112158642372680) (lf 48933972254741) (lf 48933972254741)) (node (lf 3482023) (lf 138001460478000) (lf 3482023) (lf 3482023))) (node (node (lf 10134659219) (lf 1080947480969297944) (lf 118753161953312) (lf 10134659219)) (node (lf 11216124835161333661712) (lf 8855355988668131672116) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 14832853197) (lf 1080990362862747750) (lf 14832853197) (lf 14832853197)) (node (lf 3391803) (lf 6124949611188743929864) (lf 3391803) (lf 3391803))) (node (node (lf 10268893321) (lf 8855247889082935050268) (lf 8781623061066245931070) (lf 10268893321)) (node (lf 35738356244535) (lf 100064014434358) (lf 35738356244535) (lf 35738356244535)) (node (lf 131407277777123) (lf 138004279689228) (lf 131407277777123) (lf 131407277777123)) (node (lf 3391859) (lf 8781397851398063046664) (lf 3391859) (lf 3391859))) (node (node (lf 53330676293661) (lf 1008892085552283676) (lf 53330676293661) (lf 53330676293661)) (node (lf 1477229061188648968) (lf 1080989262411497530) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 1666396739890462770) (lf 16442064928) (lf 1666396739890462770) (lf 1666396739890462770)) (node (lf 1035922481624170540) (lf 7969732107153134878732) (lf 1035922481624170540) (lf 1035922481624170540))))) (node (node (node (node (lf 1335429) (lf 100064886734902) (lf 7969669061156398088212) (lf 1335429)) (node (lf 12013887651) (lf 8043591158634331406380) (lf 12013887651) (lf 12013887651)) (node (lf 13758980293) (lf 1080969471201968192) (lf 13758980293) (lf 13758980293)) (node (lf 2007221) (lf 1103486373316771876) (lf 2007221) (lf 2007221))) (node (node (lf 81000833945388945089052676) (lf 6346382606463792283672) (lf 7453367393773962166294) (lf 81000833945388945089052676)) (node (lf 3288703019) (lf 8486322028001467220020) (lf 3288703019) (lf 3288703019)) (node (lf 16577716375) (lf 1080989262411497544) (lf 16577716375) (lf 16577716375)) (node (lf 3326223) (lf 1130525565012131902) (lf 3326223) (lf 3326223))) (node (node (lf 99516339626131) (lf 83571340017688) (lf 91264163119142) (lf 99516339626131)) (node (lf 34638307581975) (lf 1026919678201331764) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160269373598) (lf 134699301601288) (lf 123160269373598) (lf 123160269373598)) (node (lf 3375437) (lf 1044916486537379848) (lf 3375437) (lf 3375437))) (node (node (lf 711654513434574986) (lf 85769020981276) (lf 1044957173836922968) (lf 711654513434574986)) (node (lf 4362477601) (lf 918839882200645690) (lf 4362477601) (lf 4362477601)) (node (lf 1117024664621465828) (lf 1130522263658627092) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 112159246352395) (lf 8781532959386884407304) (lf 112159246352395) (lf 112159246352395)))) (node (node (node (lf 2483101701) (lf 9060728890) (lf 738671707447132180) (lf 2483101701)) (node (lf 15369347237) (lf 954857684640153644) (lf 15369347237) (lf 15369347237)) (node (lf 6375989323) (lf 954868682575216704) (lf 6375989323) (lf 6375989323)) (node (lf 206716307161176) (lf 137999849750566) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 647215) (lf 7084324427007554584600) (lf 127553683849242) (lf 647215)) (node (lf 1433647) (lf 98964502691892) (lf 1433647) (lf 1433647)) (node (lf 66526963769369) (lf 9150611997831264501844) (lf 66526963769369) (lf 66526963769369)) (node (lf 3522845) (lf 138002265882694) (lf 3522845) (lf 3522845))) (node (node (lf 7822230220957683957892) (lf 8855464059666025971736) (lf 999892582073237546) (lf 7822230220957683957892)) (node (lf 2039991) (lf 918834384642457654) (lf 2039991) (lf 2039991)) (node (lf 15369789635) (lf 1103512759717183496) (lf 15369789635) (lf 15369789635)) (node (lf 3318163) (lf 1044919785072312328) (lf 3318163) (lf 3318163))) (node (node (lf 121506572230797) (lf 981870486714122268) (lf 121506572230797) (lf 121506572230797)) (node (lf 55531042054213) (lf 7114129466) (lf 55531042054213) (lf 55531042054213)) (node (lf 62129856929871) (lf 137998776188950) (lf 62129856929871) (lf 62129856929871)) (node (lf 1026904286984699928) (lf 6051198665889813790732) (lf 1026904286984699928) (lf 1026904286984699928)))) (node (node (node (lf 13221666949) (lf 112159246352456) (lf 8191237155624174780436) (lf 13221666949)) (node (lf 15503515811) (lf 9150449846254446313516) (lf 15503515811) (lf 15503515811)) (node (lf 1745107) (lf 9150620994035402981440) (lf 1745107) (lf 1745107)) (node (lf 3162371) (lf 138000118186026) (lf 3162371) (lf 3162371))) (node (node (lf 2214731785) (lf 810731504266543128) (lf 107756703318048) (lf 2214731785)) (node (lf 16040583343) (lf 1026919677798449204) (lf 16040583343) (lf 16040583343)) (node (lf 1558297154224275530) (lf 9150612004428334268512) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3244331) (lf 1103503968992739416) (lf 3244331) (lf 3244331))) (node (node (lf 48929945346069) (lf 9150359765465805717532) (lf 111055641034800) (lf 48929945346069)) (node (lf 11584834533905444192282) (lf 8486367065097252634678) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 9003074085041039229124) (lf 137998104920076) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3457387) (lf 738665110377365512) (lf 3457387) (lf 3457387))) (node (node (lf 6375596055) (lf 8412670146501176623132) (lf 6375596055) (lf 6375596055)) (node (lf 56629748359235) (lf 1026940568519524410) (lf 56629748359235) (lf 56629748359235)) (node (lf 1974385) (lf 137999044624410) (lf 1974385) (lf 1974385)) (node (lf 1035913685262712860) (lf 7010456379322219577356) (lf 1035913685262712860) (lf 1035913685262712860)))) (node (node (node (lf 9740205143286557491204) (lf 1035951066443415563) (lf 82468069965846) (lf 9740205143286557491204)) (node (lf 32438747504683) (lf 8486511174787770613804) (lf 32438747504683) (lf 32438747504683)) (node (lf 1531270608053633044) (lf 1035944469373550664) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3178761) (lf 16844898352) (lf 3178761) (lf 3178761))) (node (node (lf 10403111059) (lf 7527136356769936703512) (lf 127557845057568) (lf 10403111059)) (node (lf 3959840803) (lf 8412670159695316156468) (lf 3959840803) (lf 3959840803)) (node (lf 15101304989) (lf 1117024657439916144) (lf 15101304989) (lf 15101304989)) (node (lf 3547567) (lf 7453115184498247565320) (lf 3547567) (lf 3547567))) (node (node (lf 119307280490633) (lf 7084369465202851627036) (lf 999906875724578884) (lf 119307280490633)) (node (lf 34638576148527) (lf 954863183674900534) (lf 34638576148527) (lf 34638576148527)) (node (lf 131407143526567) (lf 1130488178797658132) (lf 131407143526567) (lf 131407143526567)) (node (lf 3408249) (lf 8191120055436793167880) (lf 3408249) (lf 3408249))) (node (node (lf 87045020344130017658339344) (lf 8855464061865049227292) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 58829979607107) (lf 1080990361923141690) (lf 58829979607107) (lf 58829979607107)) (node (lf 2007251) (lf 138001863180320) (lf 2007251) (lf 2007251)) (node (lf 94567329153068) (lf 882782497342357516) (lf 94567329153068) (lf 94567329153068)))))))
set_option maxRecDepth 524288 in
private def p36035 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x9fe220827f053a38da13fcdf91bae3484744816101be09fa004c0091b6138967128d1707de38a2902c2cd011a3a0c7168e071daa0a740718447243900266fa8e5f1baa39b473480e3058e022c078844709b600220c5c64b240a49ac048818b24c60b6c15b927184320a62931c18b1c72396c1048069240a0a6c3259263016a02ec0e68e91056e0b5c1ca8391063a0e5c9385277a39a0bb2931ce91031638e472d820924d60244902829b0c960adc16b8299006249546f5808b24c649cc0718e12a4c70b5c93580910532009c931920f01aa07b47755273858601a4060921d0d320e5c334838d0da60c7412a418ba4d6481414d82ad1ce63a4404682c1031607340f681e91dd63734709920f00ce038c06086990cd21b4c9398e5b243a49d69118397063a0e32939c18b039a49ac90282ad1ce6023474882c103da3bac90781e91b9a019c70980e301821a5433086e305360bb4929c39724970ca41c6418b83160b6c910c3290729062e709926b240a3a441398d4101c20ab47398e5b041a01a492581a9249237ac02c9263012202bc160808d053648841c6839705da1b8c3308431084a197c36d8ebb1dba0a2402083a70316005a916d22d0d9d49460eb8148a497384c929926b240a0ab4739926d05b6396c10680d11d220b040469221071a0e5c9285221a4d6481474882ad1ce60834160831d24964882938c2ed239a0952937c78b0d9d49b61ca8339072149ae9339204a4d31e3435c52678c960ae415e9265812a0b5c92c5263a40a192c06180c901ce0ae4930c2bd24b3084c14c47198f161c02336c6b905031e3434b4009832a1ae435e86650cda1a5c38c80c10012100213fc0f100ce02343249259018209fc1408c0903262f8c35b85090cc2497e3608200a4b303c40339258a49f038c0ff924d8182485c36052498c92489e04981a2a427484c0d680911af1481690a8e73240a008c012806d018a033c06892031a8237ac7099213249e3a42902ce91242a39cc902829d1c720a846bc805901220b0492686491c26489c1398d41249e06a405680c7241a068c18e832b065237ac6e68e5b01e20834924524f80ca038c91382c1011a493c0f681e903ca3bac6e68deb241e058492ec0f124b7030492cc69924af19a4355814aa49f0b04046839507220cac19483971b9a396c0b0820d249d49560f29202a49b481490a8e73011a032406680d3057e0b6c72d8e91041a0a741508e391af2016405681a9249a0e341cb8e1324a2494e1398d40a4a3493c0ac816702c236946e680f702ad493e071922700d207fc36086c50cc219a434a86cf0d06030412b808107c23b3a926d2151ce64814748829d1c720b6c72d820d057e0c741958dcd04e63504709924b80d2095436786610cfe0384913924902c2000c03c524980d205840a4924784aa491635687670da9490e0a48079246b1a9c916c78b0cfd1a8e3c686a2a4571e4c3ba5205a42a4814739522981c6487290ac095245548169168397240a48d4914808d2482032406682bf05b6396c7488069242949061958394a4771094206522da45a481691a92291b9a49041c882d71ce648ec07580f1240949066e68067246a48a41cb92410192033415f82d71d2239cc0469214a48348d491e523f812e104291ec3390729485690a8e12a477019c1c68391063a0afc16d814f1cb648e6357820d04aa48de33886d6a46b183430181ed03d212aa919c7950eb71e3c3ad52318dae48be06086710d3948b6195838ca43f192490f522b85ae0a52914ce13244f073432481cf03a237ac6e692258126487a911c20d04a948861958dcca43f03fc0d3521d85da486e06092198dc6485e3c58694a42b192407182ed0dc61ba4330866d0d2a1b1c060920f1dd6147c29082030352484c0d18deaa42706a40d581ad1b4a35e4908c0570159483e2218ecea41b031c3b8c0c9072919de33b8770a41718a43b5c76b0cb519d63c086750ede1782904c0e5010d19f6311867d0cb5481e2848522a40b37ac901c649235f024c0d3438f8c4646ba1c6c38f01a60e32900c2df0bb947fe2ee85ea8deb12ec8ea467b8cf61bd210ec21b043a185a8fec47b23f71cc431f86798cf21e1a8fcd1e90cfb19f43c851f78c4a18ea8fac6230cb91bbe3c786ee8cfb19f43be863ea3e7295c1b08a44a3e31e4433e87430a45477e30c91dea3df188c31f51ed842a00da8f5c72d08f547a6315865c8de71e4c37951e78a464796395878f0e89478e30e845f098e140c093848ea3c313dc32a472d8f061cb2399c7930e65477e2c88646a3bb00c40198546a3b7088416c8292a3b3182c2fe91bc85230b5c14851d78cb21dae2f087910f261daa8eac63b23a7148c8e8c7810f061d1a18bc01d00660f5207dc31701f604da8e7c2f1239b1b3c3c586e2842f1d9c3564215842a085c30b51cb8c62191a303c5b50ca9102604b8408895312a430384a2a39314ac32a51c79a62136c69c51c58c3e090c2b351c1812e0eb48e051c380da03a404351c1883e10228dfc627097e18fa8dec5050ca946ee16c8294a373086414851b78c7a153c8dac77f0ea31e3c3a851b389fa19528d8c6230b1216e48d7c63d0cb646b63be91ab8f261e42083c107034146a6313863ea34f469c1b0836d1341469e4da8367175946962318465006d468e2df85c10181468610c82d504cd) (ReplayFast.packedGroup 6 0x241ba835d151a49e42d085711c9615ac9508e590b421104163864b09ba0a7c1ac82771492302433082b70476170c3718ab906d20bba26ec64b0c921374112829d056e29ea2b8c441058e076c26d8e4b0c9221e41d484050e2a199434b80c10adb038c6f942778d2a1b6c145828d0416063c70a80c104ee038468d435d83164a440f48a8d24f20624544829f06b91376325864919b6170c66b85eb0b3a166466c8ccf0a9e47d48d5874e86bb15b42b8820d00d21684163864b0c920a2c36d86dd0cc2199437186d124460c741c6839705de170c5458cdb18120adc11f84dd06ba0894675854f0bee48ac3a752a986b22f8a948c1890316002471d92838ae6399a8e7c0e700b202b2543d2b7141129fe0468069041a4a6c53cc28b0da21e3436e495ba5061b4a0f7c069253506265448189053e07ba143d29119dd07be0f78189011a002495081e9151a062c54482c7050e374c106929b0da2199436e828b0b4248ec6f147f78b7a3352143c64b031209f414382b703de023400492a10c06182c2c481e9151a062c54482c701ce48ec93e895b14f23934106929b0da2199436e828b051229fc95c92b70fed29fe32485bd1db2335413b818f1a6203849394a798b420d645fe495b8c9609f415b82c70bbe17ac13b87f70b422ff42e887630cc21b8c1b082ee8fef3934698929b01c2473a143c1ef0312023400486030c1616240f48a8d1512062c3248a79148e2a0c54382870b42173491d8e4d1bc6063c93980e31c0d07be0c4808d00124a84301860b0b1207a4546818b15120b1c326864924ce071c95492c10542037453c8a471506256c143818d0fee374c6e78a7f03de49ca960c08d1aae352c6a7929b01c6073c91847f78c921fdc53c8a4715062a144ad85a1089206342068de2a5531924223844524fa35a47638097081a0a8428f8449150b2a14541418980124a84301860b0b1207a4546818b15120b1c3248189255638ec7338d1d088a03849548d5b00764acc1f78e63238239a46ad8dd524f2193432481c71bea06b495f8a0307f627aa95fc1cf035a030404f92b18d2a1e2c34552a9a55206249558d1d1cce024495883ef1cc6039c218805b01614aa60c492ab1a3a399c0f48a8d0c9a192c93382b7047e0244958805907e20fbc7358e6301ce10c41ee80af091207120c4c1e92552002495086030c1616240f48a8d03162a24163864b24f238ec6ea8e67088a03a495b8189257217ac13b82b71c32082412b86cf0cc21b8c5048d5b257b037415482f09413024402780ac83130b1c32586491ce209dc15b8e190412095c36986690d324aec0c48a0305d316f450441898312063406082e914f14aee60185bd17f94ae63248cd317fe063450252b780de193495a808702e2071295ac64d009e01440e452b3807619c403e82570cfe0054330870107c92a1654385bd150949f622084451d7d19ce38580c10ce61a7a338c6cf0dae1984338867f0e1249f2958c00925564a840c58a89058e38ec7338d1d088a038491d8e6907520f9438087090cc219c433f86d700fa001412b52af8cd24ab634c80c0a55707a4954c2d724814a9e06086950d321984334867f0e0a49f693e807ca54b1dec38252a38dae1cfc38452a180d201ac725529f84ae4a761038298a537083412b5299a4f601a491d8e83252f39fc94ac573243d48ee048864924752a2654492951a42037c6fc529584f23a32948c28317fd487e1d483ea9513062c93d80091c7e0b4454481cd03d207946eb808b25223a32544ca890122002471f818b252a4a5c72f820d05a201a494c927b05a201a436986690d32487c060529785ae49b294ac08b011a375c72f920305ae00c414c529184ea09e494b4a89831649ec0048e3f05a201a49338d5f242a022472f8a8925224a6c94a80c1072a033490fcdf9039e07446eb921f1b694a6e10682d100d21a6433486d32533095c2b98e7ea5234a446af4a89801238fc93392151cbe08346af818b24f60b44034831d04aa1b4c334869915124a5604481cd25292a2671f9267242a397c10682d100d20c7412a86d30cd21a646af808924f62a2494ac0c12523036c6fc527b888a39fa544ca89151a375c0e78df8951b024c90f4a899b6a07446fc400985b600240e6926c8fff2a145468a888013062c948800924f51fde3ff87f90b921fda546c5c9151949ee166808d05b609a4194826f071a0e541cb81ed03d24a5494b927b1a9e35246a992051a054a5e6fc8e1d1a4248146da527b811a0a8406e927aa52b111c949c4451d8d4a460049267242a09fa947c07900060522179c2f301814a3604e82ed25171a34944c78d0dc900261348008a5034a0406052878ef61aaa942cc6b18c6172462e52838ef61a62940c69b042e0522179c69d05e649fe33886eaa4fb001c1f2527b858e4874033806b1b7d49e6045808d1ba949ae6ea81d71b61498e3c586a6a4bb02440d481ab015a015c6c2521780ce4972902c067007e037c0b086bd80f2030490b867e80130b6c00480710c16180c194826704e2160a13fc2711ce109763b386bc801300c492a8035003e192c16d809124e20adc0c5864904ba097c1c6920d072a0e5c05880ad039a07b40f484130352104413782710bd6002413f8db51b5a369c6e18dc7053a168426d8a7a84ff019c90285a104fe2a2c54485c31505)) (q (ReplayFast.packedGroup 6 0x62416f921124da07340f281ed0bba176493c85df0b2649ac137826524360e341cb82f70dce1dec34192731b62342c6d48dc70582019466c8570a4e7486c03392731bea383470182c1088615c2939c0671ce20b042b88ee919b3110c21f8d2d19b23afa935c60b0c06161a920c4431c9548460f492409cb303e492a4e37818e032c9084d7f9c6e35fc6a281ab1a9535fe0da81ad1afd38de6c08dcf0362353a712c0e31a9d36166c2815b1b59372e1ca833b072136ee30586031acb17742ec85930b0d33de03781e90656055a66dc0c105021b7236dc6db19b6356a677c52d094d33661ae8dbf0076058403c4ccf8c9210341ae8413151300ec04f4a85841a15cc12d487980d2488c94182588fff03044ad92228ecb1dec369474f82ba052236dc2a905423862330c6c50ad71dec34144dd80d23362175c5a11c990a1e0b081fe84ef019c960418984ee00246678e4d03162a240c484dd1c76023472584451b5e0b1c3a78df284ef09dc667818903162a24004864b0c16180c17582750bd6161476c827304ea15ac143887915090a1e2b584dd058e0a1c95d82831ce115ae2b98eca850f33dc44782870b9a34746d892b91be90bae13b8ccf151200240c5864b0c16180c17585eb0b0a38dc3258ed909ba0adc2b585bb1ce20a74542456b8ffe0a7473844dd812e192496442eb84f2333c0c58a89058e0bac7168e290cca11142b98d171c5201a4324923b2382354c71292b285d7062c5448189199e0bac03482c70012082426e8d3105de038401f82570d9e198433f807902c2381a26ec20903162a240c48ccf05d6002413b8649012e13742b9835d0822022415480330ad649541ac44dd95121994104806903160b1c12b86cf0cc219fc26e8d2d007e01e40b08e028ccb038406e923b1a0513760c584450d9e1984345809715121924332923b2382340c2068d2901120aa402384dc8ccb1b3c330868b007e19c41f780970c9248ec8e08d65081a022415484dd88260282175c069058e19246e18dad1a1636fc10480e1088a15cc12b867107de47046dd4277999e06240c58a89058e002436d82eb04ee36bc6e582751b7e36b42b9829d14fd09de0048a890312333c36d82eb04fa0234301838d063a062c32586490c16019c3b280970b12137472c8275056e385414e8411150600cc13b92551ba5137600486030c16062c5448ccf0db60e3418e818905d6019c2c4808d058e083491186d10cca1b7414584dd0c9617ac94282e71d9615cc6774765811a0b1c726820d24461b4433286dd051619a614e8e2d04ea3b62175c18b24ea0bac7348e4d012a0b5c14a829907220a6c1038e07039a07b40f280e31daa378c223808b24e50bae033838d063a062c16386490c16180c04b858925560b5c2088e3b1cce00cc222857324aa316c446825924d61b4c33486990eca030417585d0a557183430192ab072149d632492c28db7333c0c486490db649d4961cdc31b62025c96452758db6333c0c48a890012062c3249275012e4b0c71d92c985ae4b1e14c803508214b0e324809700ce0b1c19c92c305ae10447338df500660e8c222857301c6074492a83eb0e0a49e495752c38c1a180c1ca92ab83da12aa93ace691c9a025416b829505320a6c01882071c0e495419c80e303a2378c1ca808b03da49cc2238ed48db702340c48a890012062c26e8e591b9638440e880e32586111476544dd811a06240c58a89058e002436d8daf1be61374915c4451c951b6e5448279243609d4046818903160b1c36d829d1b5a49d40e88e29088a4b0a90dc0e301c2344a667ca892556062c91585a12436333c220808f15120b1c96181d10db60a7493a528598b64a142e18c66a4eb384413a8dee8db70834034828b0db61b7433086650dc61b4493a82eca58b0d2c19e838ca587083414f9272a457486c0c58441011e2a24163922b242a37d495c8d1d04f239c295cc1d1240a4ae470c52c181821a6433486ab029d48ae325922b056e4ae613a8e70a457499c048829b2436333c0c58441011e2a2416b82990062081c92a922b24e64aae07180e11a264a4613c8e10a45707440eb8dcea437333c0c58441011e0624544921b1b62025416b829505320a6c01882071b5249540718da7039e49ca90dc08f058e192c13e85a1041a372c13c82751a1636b415b80e1053a29fc1458a8b0b861b74675d28905e1336e14e8d5299b300f403c4ccf801237cc0c58009151206246d78441011e0b1c3a7ce5909bb074413c82751a36481470a4189a5560622177ce4d0ae63afa0c4c18903d22a340c58a89058e0024324927925220bbc1ac84dd1c9a025c3a782770b7648ec8e08d57081a391c150804708260bc453ed28b014129ee3c6868c8ae3486c178427780122a243a7818b1cb215c413b474f81ba48ec6ab4277831600243248e4b088a4a8454482c70e9e0bc4371866104ee29ec43cd23b24cd1d3e14e82751c2915c62e1923b24ce355c1508a8a89bb062c00481e9151a06241778359252249e40c58573041a01a454482c71d7e13742b5828b0db61b7433086650dc61b44911831d071a0e5c17680dd06b915ae0c58573151219242e585c92476499c6b48a7d149e03740c7927289bb062c2b98a8905420d7691d8d6885df07a454681890012062c17783599ba615cc6ef42ef83164a440f481891512) (q (ReplayFast.packedGroup 6 0x4c8e21880aea6434c5418e838d063e3764078816101be073403281a92642080492bd2570d894c863269315038e0c741c6831f1bb203c40b081cd018e0194290814b0d4e1e2c33f93211d320fbc22984311d294c860b080df263b01940404379872e065418e838d02c24c540e680651ba6390c04580f106ee0df447d837903524c5e0c992570d750de698a8dd3018e032c4d281ab035a36246ab8057030202bc72884311c8e0fcc5e2419582c2037c98a81cd00ca06541bc8dd301164b5c35386ad0f161d9c33f869b262e030498e8e15263f00fc03c531d81be031c065806500f200e401d8d57015a38fc1568cd8a62f490472a81ed262e390a98dc16101be0b0c92153198ad217720cac19506f301940b081cd06f24b5c353878b0cfe058406f81cd01a60194921807905860b2401f925886f3058406f9315039a490c1618dd6832b193498a81c70352058406f8143039a01946e9808b01e24b5c35686ab0ece1dec34d86bb032606541bc923b1c990de604581cd0c1e180c26d8e5503da0ccc72185fb06f20ff40605317873a38fa98ac1e726272a3497dc6030c1a12aa039c07325f54c4603286bca61f0b2c1608e76a61b353c9418d80a61700ec01e8d5725063622984c2d31ce54c1e96f85df1cce39fc7018e9905960384982c39d05e94c0e1348e38a6030fbc1f252ff873a36d297ec0d30afa177294ec0d30196488c12a929d1b614bee06f921b1bf14be606980cb24460954947d29d1be9490e032928f0e7e1b5c12a8011000a490a947c0650d0e1abc94752f7888e483a4adc95b04b12e0e3248b8306f62d0a97ac4431b7d4bce1618e76a5e339dc18f8db4a5df03c40eb808d06b60c7c0c992d7250e1aea976c5fb17550a0600b80c10502198a370c73f0dc1496670e8e5f012a4962975ce6b093239b2974cdeb06b639ca973c21305714b9607b8cf68e171bf438552b1a5620302971c697018119b61ad80c10cda064a970ce5f06b639da96fc09519d54b7633081fea5b7019406c809d00f64b662b5868ea5af03c40a452d586b60a22969c08d05114b461b492cd86c22ae2965c837018149c690180f9039549361b1836917551bde3c786f6a3ff019406f81d103fe052494386c48d271cfc3494ceb84320b5414c4a8b8e7e19ba42bd24d040520de3b3869a8ff3116c25c91fc8cf319e439847818c4618f239ac78f0e691cae3c187808b9f1a7406042e39bb22a346db42618f1e1caa0d1c64905c647fc3fc85cf151a098473b8db700ce37ec0e881a301a6079c74f88571cc20a6493880350426390c2088e2105863a6c047843f106d215e071808d0582215c75285d90bbe15c453fc4431d31215e2238cea834709846fd87f90c9a19240d381a30062009407c81cb10ae29fc5454d4b88223a6a675c2c1011a038c06086970f1a3a8c36e8271051608347214a8b81ce035253fce771cc20b0404680e315160b747218a7f041a15a414585d50dba177c6754a8b85c229e61388ea290af2a346db81d10c924ae414c82ad01560afc16c8e21081a3a9474d808f088220de9028d2504f23a8a372c2991cc1098654686e5106e1fe430786030c960ccc130927104d20ce415b88388dcb1fe430786030c960e5c41c85fb066609846a545cfa3fe37642e788570bf70e5c37285fb1811215e8ff8dd90b9e20de1d092c08b9f173c6eb91ff1bb20b14171831d04c2374c0348339106e0b646f58dcf03a60e740718857243a11146ef483994922a2c1bd8a5a906f01a46ea9279041a29e491145cfa3fe0b8c41b83a10b9d20de6ec87f924e220dc41c8a4915160dec19c8a5a9073192c41c48379bb2192c41c8836a5831b945d54837906e29223fcc64b012a024415c87f8a567035c06a45cf9b9e47fc6e980691bae376416282e303a60e740718bab10ae319c176921d07021b9c3bd86d304b236ec2e78deaa3ff0b8c9658dd723fe062493a8dbaa3ff0bdc933809124ea192c6a5d271107309a415b483795160e0451a46e58dca0ddc1c08c668dcb2e5c1bd8b608bf70df45a542e386ca30242fd860f0c16180c32592b30dca2a341718e7707422eac1be8b4b06660cdc1348271157238742b0822717e90b8e1718bab06820dbc55c42e3951a302430786030c960b9c60282e306fa2d2c199827104ca09848ff42e385ca0b8c14d92b9151a20dc41a8db71cc24b2414e82a11c8638846b0820d04e64a0c1478d251b261b7c955815d0ef61a0c03c46e59bae0d949598dd91072302414d8649259a032406986e51ba20a741548dd51a960a5c16c801f1bd602c432b8de70a3e112460282e707422eaa372c3652566375c9668839053609a41398d0f01c24b046e98dd91bae0b1441b883518123754170820d051e1b7c36e877b0f1a1b4c372922325360df42b492cf85ea177c2ea52cd86ca20e414d82951baa0a74962cdd104ea37a2959c29b242a49d49658dd5258a484495988f51b9e369c0b08d0ea59749d40f2926ca59309a4710829d1ced4b0e1ae8e9aa573024c95c52c184260a5a95dc1e507294ae614b82950062034c90152b384e6375c14e8dd0951b078c54652838126192494152ab8126192401d803d1ac2364c941c0f9037a069293ac2df031147d616f85e70bb11e463c9879123e949ce6ea85a11bc5471e8e38d0ea4d703c413b4cd985820b0c71d42f7a42a) (ReplayFast.packedGroup 6 0x177c92c81951ba637cc7218e552482022c06f80c10d2a1e2c37193051c7d0656069885d0706032c03281952346383406f8e89073a4c84103820d053239b28d1d25901a621742ee8569262a073406580650c92468c6e780df25264bfc14c8035040e1044918808f1bc54bfe93c8dd5041a48c2949c4431bbd468e92c80d310ba17742b481cd00ca022c94992a9234648c42218e02a553034c0658207041a4cb2949c0df0116065492c80d310ba17642ef81cd00ca4aa494992f381820e7490cd21905e94aa606980cb088639fc1ce9321040e083414c8e66a527034c42e86e58bb2179c7464195a4b2034c42e85dd0ad2172c0f48383032a073403282e31bf61b9474f808b01be29fc91852598b9607a492c82cf25e549662e581e91c860b1471f485d8b9607a442e8da79b4e0b441698e429b4f396c1678ea490bb01cc2e581e907064c540e680d301960194324885d1cb637ac7098ea51dd6483c04580c10d321dec3698da71ce60a6401a820708223b7426d8255063a484e5c183a116b1369e98a8deb01160734032920f01821a5c3c686dd0d72031c065864906b60834144829b2426064c0cb800309b63b742068413257e333e91d8d7890bb01cc2e581e907064c5442e8e551d3e379c6678e6d06b64a4c6678e6d041a4c546f3808b039a032c032864901821a5c34c878d0ef61b74382828f0b423b542088ec707460eb42b993011d65333e98a8de70116073406980cb00ca192414c8035040e104476a8441246215cc763485d80e6172c0f481cd00ca192422383a1199e217404580c10d321dec3828da724b237cc7218e4d1c7e195c97f5259a55207a41d080d30196192410382090dca0a6492c86571bea39a497fc39d09b6311a954c447039a019404580c10d361d9c39e86990ef61b4c34a878b0dc607a41d0923104aa0c7498f865725524bfc70384db17054c7e22381cd01a6032c74d8e611cee136c14a829b05e2170c28b52a98cae4bfc1ce92a917054bfe04584470c92311c99592a989b63a0a42ec5cb03d20e842239315039a034c0658dd31bb2373c6eb8dd50cae0e7414c885d040e4caa667c5cb03d20e842239315039a02346678dd31bb2373c6eb820d073a4caa6d3c0d3019601943248411006a0e8c1d682991cc638ec94e8e66999f111c03981cd00ca022c060869b0ece1bec34c877b0da61c1434a878b0d16172c0f480cb0c92369c206841108260e8c1d6923b25524c7c97f8d69035a333a98fc08b1c8e355c02081ad013d4bfe03292f58ae64a6a954c0651be6380c6ff929d8ae64c026d3c1cd0c92369c94e92a91d354a7632b835b07360e126d3c6491b4e37ea8d1c0e11bf1369e703835b0b42136c5f145cb8706065498a81cd00ca369c6d78dc70116468c97a85cb1b9a0b4494e85731b7d172e0ca93151b4e0e0c6e380d31b5e4bd48d1808b039a01942ee85690b9648c41618db4a46348c412b529d84ae1b5c39f869d25394aa626d85a125514a7606085cb81be36a21c1c19503d607b46db8da925fe06540f58daf234607b46db82cf0c1e180c19980650706095c6da91a3262a369c0458da901be36dc0e6806507424b049908dcd0b964caa8d1c0d30196081c10682991b610e0e032819503d607b46db93151b4e36bc6d480df0706022c167860f0c060ccc0e680d30dae1b3c39f878b0d3a1b8c97883a105ea4b042ef91a30bb237321c1c2cf039a034c065929d0d9e1b4c3c5877b0dc61be41c1835b1b620a5414d82ed1b694a3e2228e02832b065498f9325251d4cbe14d8294a39b034c2ee85d90ad2177c8e68258a51f4a3c0ca8dfaa6570b4403280e101821a5434c878b0ef61b8c36982f504ae177c2dd856925094c8616180d30bba17642b485df04ae47368e682f4a51f0654990931f2656034c06580651bf203849948e130bba17642b485df05ea1b9c3bd86d304ae4a6c947532d853237d2994c5b903114c860ca93151b9e06549948397264237ea3bbc78f0eee17da990d31f032a0e3418e932126570b0c6fc5329a63e0654992d315264a373a993c21305791a4e34986d6a64b0c7c167932181e20734032814f0d5a1d9c36a92f8a63f06546f94b838c922e0c1bb837d17d12d663248b59188e0e045d14195832a07b40a192fa86f3019498f4195839a0de40ca931b1cee07341bc819502c2037c1679242832b0de498a819502c2037c0e680651ba6390c07892d7264247fc3558d57035206ac3bd8d890df238dc9928e3b05960dfe1ad838286f34c540ca83791ba6390c0d7837ea64b0a6c03282ad1c7e3854162803f05da01e4991c56b0dcd0dfe98a8dd3032a058406f81cd01a6032c03281ff262e1b1c1bf835b0ece38ec374829505360bb471f5321a62a374c045819502c2037c0e680d3019601940d681ff262e1b1c1ad87671c761a4414a829b0076027298bc0f101164c5a1bcd31502c2037c0e68065063e3764078837924af06a492b81fe86f30c7c9914195872e065418e838d06f20c7c990932395124c546ec80f102c2037c0e68065264601ec33f878b0d4e052a991c0c7019600e401d80411ac24c8c74a46e581a6032c103820d0dc92a265448e9507de3a62544d3151bb203c4045816101be0734063806502961a9c3c5868b0d824c94100852108a6104c2188a891ac14c9606380cb035606b46c98d6100ae)))) (q (q (ReplayFast.packedGroup 6 0x76c045819500ca4b242ec85df0322496474d8e691d060e4407082c1072e0bd4375873f0d3a03042218ebea4b3192492c52fd978a14245dc52c989b6008c0ca86490bb2179c0c88e712422496604b841100520a12908c1950322354c90880d500e236ea908ce830c9648420c8c0950532009c0c85211812235b415c82a10fdd354e7418e6906ea192c0738e07074229fe6b682b90d1b0a848d142858c92025c981840c8323192c04a92fc831f004c1f14023831a0644142818f0046034416f868d1d3d008e6e3819500463a7c1ca8391063a0e5c42e8e0c80470d6c3468e6d004e008c14c418f831a063c04580651aa6484415f82df05b2492c7308a7f1cee036401d82a125620272908c1950c9217649088097081a1044226802901a948466a984db050a06440c6819524b23a6c1ca8391063a0e5c42e8e0685ef0a7417b4d5389b619241ad92c9004e008c01480d10532354a142c06f050a1a3474f82df24211a360ca864b06b64c04736428580de0654964828523ea3a62142c06f2592136c0c8818d031e022c0ca80650c92110c98491f524963a6c06c803b012e103420884130746027c347868d0ef61e343338697002e0a1406051f58c16180c16f91f5072a17741988586a61301bc0ca8649254e39a47308097081a0b7c2ec9303889a0352964c1950c960d6c9648e672603025416c92fd852a0a6410980d525d7039c15e52e9812a0b6414c80350c92104296dc56924614b261ad844309b6022c0328649254e39a46fa927d012e103406f803b08264afc961c2c51cbd4a9e3058603012a33ac16c8d64a52703847445285a47635ca925ce9f1ac2136c925527d9cda356c26d923b1cd106560398194a4e7373475280f106b6066292ece030d0606b41ae469f8d3e0302146c35b0b420a3292ccdc709b6370a28bc6570a2d494e06086950f1619fc03e5241882610328ffc15d02953a36032816102950a361b9828c9c43068c9398dea9c33168420249f18c92195c26d89f09c230b2c9844dd18d2a1e2c33f80651b6f01041f7807c9aa710447344c6b835a2642544c5a1051e0a340088373032509fe165835b002600540cc83ff051d065613f8e8d04e206522e5c065254d09fe2e5819525fa09fc70845cb84fe06540048dfb1512065496f8009243209fc98a9279039a0194709928f01821a646e78df507421dec1ad8bb117561c142d085ca9513065413f8009073237ea2e5d28f0196019432485c91c0e104470183a3075a0f941f78dfe87070c7413b427f832a034c1c185d9001209fc1ce8a7884ff0e0c0ca80d30bb200241d085cb04fe4b7c90c931524f2073403286490c9631ac5448deb1ce64ba48d18ba317560ae490e83fd24763b72544d315032a4b7c93c81cd00ca2a22635d315032a4b7c93c81cd00ca3a94544d21d107316fc2e28c6684ff065496f827f1cc20a74751826d1c4109fe17380d30bb2065496f931504fe2eac96092e904ca4a1213fc2e701a617640ca92df04fe2ec42de8e73053a4c0a13fc19525be0a0c13f45cb832a034c1c185d900120e8496f93150c92172c41c8c6b188a2eb463182831ce637547308657032206341c08e6d03d636c442ec16123fd20e696f839d259239822e5c19525be034c1c185d9001248641d09315039a0194326864b10720e742e58dd9013206b40e382b912b920e693c82f318d62eb463185cd25d23a922e5c39d1d4a172c22084452585172e98a819525be49e40e680650ae10e0e0ca92df0c9621741c180090bd60e8490c85cb04da0ada341d27d1d9e10f476e45cb8bbe4c540ca92df24f20734032868302c205b45448d5310720a742e54d53a5d636c2544ce9f03d636da341c5df262a065496f9279039a019432686832482354c0f580990076071c6e882a1107237646db8a89035a4b6a41cc39d234620e41798a610b9a37aa6e8c64d262a02640e381eb032a4b7c0e680651baa39846d881ad073a03c498b91ff070226e2341c065007e01e4341877b0dce0bc4982829d1cc1354e0ca92df262a07340638065248207ac9298dad1c4237446a9925d1c320d6c98b525384da0652920c26d1c65483e34a80c08b97065492081eb04d238ca1c1d20f0b960a840ca92fd0bbe4c5496f9279039a019476583831aee10f491d8ed8a49748ec74d524182c209a46d645cb832a4bf42e5520f8c96065442e85df262a4b7c93c81cd00ca490415c923b241e39b47338e6903da10f490c8570a41f192c0ca92df24820ae491d885d0bbe4c5493c81cd00ca0b0492981ed241e492c1ce8ddf1bc610f41795253832a4c5496f9279039a01947638ed5087a15c2925c2c10c96065497e92df24820ae491d85df262a49e40e680650c920e84907839d06b60bcc5d18bab07fa3b62920c19501a6177417b83a1241e0e7451c8a6107020994518520f832a4bf475151a3873a0d6c51c485d832a21742238443241e4bf4765485d8bbe4c540ca92df24f20734032864b10ba00242f5921925be09b48d1485da62a065496f9279039a019442e921904d2468a90cd30f058a39828d1c0c10ae21a543c586e3260a398414e8e2090bb065497e931525be49e40e6806524960e5c42e82c12432030242ec1950b974b7c7384383a5be39c416080c10d2a1e2c371930505ea494c7514195a62a073406980650706172c0f4885d0bb2) (ReplayFast.packedGroup 6 0x172e011850f1dba1a0c739809519d60dd46d381d90116019406086990ef61c1476781950c920ea42e583f11dce3b2e296851e8b9701941f1450f83b2022c03285cb25be399c752850f0e0a1dec34c92c30181172e6db8ea50b953ace18f92429d4b3a549538e669d2b10f41664db7858a0b3c71f45cb83b2022c03280c10d321dec38286d30a1e399c2e582d92631210e16c81908b9701947258e67012a0b6494f450f8c92065428f8065059a0ea41f583e30ad20fc42ee82d9066314b473542cda54e39a2146c0f103b70c7c13b40238046076c1468ec70662172c1c38e9f059a073c70642cd9dd6143c166844501160194106857324610e1e2e5808b03b20e1a2e5c0d925090e1e77582cd0c923b1c222809700ca030434a878b0d163a2491d883f1ae50cc601181db1dd60a347638445012e022c7368ceb1caa0b442b985cb06623a7c0ec83868b97076c9494387870e172c76343878c923b1c1f791c11d650a360ed929303b63b5414683871d3d143e0048e54870f008c0c44331832a019404a8ceb05ae485472a8299072a0e4414d82d1040e0c741cb82550d9e1e2c37182ed1d110a3601181db1dd61104045806503b20b4c06086970f1a1ae436e833125be39b42d0835b051a0a3c00881928663008c0ed8eeb0882022c0ec806505a6030434b878d0dba39541988e6d0b420d6c106828e8663076c72a80231dd6110404581d900ca0b4c060869b0ece1bec74483310bbe0e14064845508260d5c421844101821a5c3c687150b7a170c201801524610e160ca819086630b4c06086950f161b8c1cc82f483b7008c2878331070e0e140ed80d90012492a0edc3310046143c1c3838503160b3404b92f703b6022c032864901821a543c5868b001239dc41f924a870b076c045835b1b6e025c3248411075a0e8c165827d25ee019432580c11d2a1a6434d869d0cae1dec3b3873f0e0a1bec3b4838524760ae45278ecb0ba63a941738e7e9d97192c60485bb181a09c42f54ea580ca174c1f282e707de39ea74ad2f70596019406086950f161a2c74880970c92333c41fc2a124823ada1c3c50f1b6e008c2878331070e20fc04b864908220eb41d182bf25ee076c045806501821a643bd87050312008c0c580651d32390c94e8e94907f09f41ba82e0881f0fbc1f143878a1e36dc1988023070e103c97b808b03b6062c166806501821a643bd86d325ea0624721440f83123a621c3c0230c06143c30585890662076c045819506b60e1c32b8c03181216ec92c8c0c870f0e1c06c8cce870f396c10682cb0c92025c97b806501821a5434b878b0f1a19fc36e82891d22354c15083ad1af210a42074331832a180c3068387107e4b7c73082db072a0cc4255483f80460e1c0c5850f012e4bdc0ed808b0c9220fc75282bf05ae104474c8e431cee0eb42b980e126023a52752c83f0a1e19246e8c097258d062e0c58ea4907f008c7398e3b05a2143c04b864908220eb476c43878a1e20fc15f80d1070e36de91d9308870f008c30186490a1e025c20883ad00664bdc0ed808b030e0654032864d0c1a030434a869b0f161d9c33f86fb1aa6195c91d8357070e0c7425584a102ae05d40e38d7f1349354e0328ecf1b6e3aea41fc50f00464bdc0ed808b00ca19246a9883f25be399c70880c1238237447314d53812e065406b80d924fa0a6401380d4907f008c1ba8da70c92143c04b92f703b6022c03280c10d2a1e2c345883f258e354a75bc03b0141354e32b80230c06182c2c48e671c7615cc1ab8c02907f025c04586491ce60a5414c829b006a084c2078e390826109401f80a11af1143e26d850f1d96136c41f8e690a1e0afc0118edd25ee076c045806506b6195c74180e101821a6c3b386fb10870e641c2483f8a1e0afc01184db1dba4bdc0ed808b00ca0b5c74d8e830cae0384060869b0ece1bec41f8385073a381a41fc50f09b60b5c1ab8e9a8a1f008c26d8edd25ee076c045819500ca3adc73482cd107e3a6c77480c10d2e1a6434d878d0ef61d9c36e86d30df60024287483f9cd20d6c32b8843107e354c06a4eb78046136c76e92f703b6022c75b8ee981c23a0a765d2751d35143e16681951c9a3b2c74d8395063a143a765ce4d041a0b340ed808b06b6195c144836b07093ade032809519d60a64726820705a20bbc918450f80ca488a011c08b032a019432480230a1e3adc04b92e908223b1c73683ad1d6601041f7923b1ae6036414282bf05ba3a2472a82a1041a0a2403e856b0dbd0a1604b8649082200a414285d89d6f143c04580651daa3b2c15f82dd05be0b647448e551d3e39b4070820d03b23b1c21e92310ad23adc2ea4ecb8a1e176475bc5e71dd1143e045864903b6136c96480cd057e0b7416f82d90a1e398474c8e9b1cee103420f841101c20e8c9578ea30df315a42f385d48a1f4b2416c82dd057e033426d81db0046022c32486f9081a48ec20f841107463b64984850f0bce112497e8ecb07de3ada287c0650baa15a49578e4b0a1e39fa957c06508864abc981530981c203646af530380ca1c1436983e507de4a6c7234ed983b6022c032927d1cce398c06c803b08864c0a37cc2d905ba0afc0328e691d063934070850f0bce3b62287c20d0baa15a412b92310da6143c3bd8c0d0dbe1be414482e707094c0e1f79252a6030fbc2e552c989b6)) (q (ReplayFast.packedGroup 6 0x9fe0c780090116019432492a71aca39840ec80c119ae1a5c1f7878d1ce2398c35c87150bce470413f85d9059a0324372c4010cd3104c22a4387840e0a6c92e418f831e0624011818f9cfe39dc0ec808b00ca19a474882d301821a643bd87050d2e1e3438a8009032a192437292df1cbe063c76183f1070e3b2c74346e59d220bbc66e46698cd20b7437246699cee0764004808b032a01946db8e3f01821a5c3c686b90dba210c72f92e10cd14a4e1bd82f4a4bb022c03280c10d321dec3698009243a095418e8b82a423065442147f78fee334266ec6030c1616243248e771c7e3a4474486570ae633520c7c08b00ca4c3c06086990ef61c1434b878d0d7209f400492e1031d335e045806501821a643bd86d30d2e1e3435c86950f161b8c33f80091c763984142807d0ad2000c00285d5033209542ef837705e9334e3248cdd19ae17246694ec39cee3b0c74851f580fa19fc3c5870107c53b0e324835b0cae2fa21c3c00901163bac73683871daa38661d48e1892b7256c0604ea98592488a74ec649032a147c00481870c9a1a0c91d91c10a5a071c754925d1d860fcc4df4e51835a27c2334c20d0cd2065a2e5c7030f1a1c52206c0970819063e0c78198850b019406086950f1619fc03e8005246109fe0ec80090116004c1d4819906b60b32004c07304fe4ca4004427f84fe00240c5802385be0654936400984fe3a640118649032a147c13f808b00ca0a142e5818b0012111473b8e511bf60b1c1f881cf02da2a2606086950d321e2c3bd867f0e0a01ec00383e28b97192401181950a3e09fc301860d05ba17742be852d094e47d4751428584fe008c0458065050a062c22282ef24221c143bd86990182073c0c48dfa850b192401181950a3e09fc6b285cb087a3a741f88a891ca20b7c1424e9d9aca172c21e827f030e19343258dbb05be0b6473b8e9b1cc248ec6b082b9038e37ec0d682a112a935963058603057e35922e5c0230c92065428f827f0c16180c2e583f11ca20b7c6b24e518a5a3a722e5c08b00ca394406086950d321e2c3bd867f0e0a172c1f14e5184fe073c6dd82df1bf50bbe2228649032a147c0328e5107460ea492582ef15120fa2925c649247d39462228649032a147c03283e307d60fc42b98e50a4230b1c1688e3e84ff01cc13f43858b422d2a198c6b90dba0e1213fc33106b609fc908827d030e19343258e7f06ba026415082b91c06071c0d68950a423008c13f8c6b06613ba616e828498d7025c3248411075a065428f840d06b609f41ba864b247614b422482b9074231ac75d8bc114760b9c5ce4ebb87e20fbc7574c6b8c9a061c0e38e7b1abe37e41f78c6a84ff008c13f8ccf1d7e008c198827f199e0d6c1fe83751cfe380c1d08e47873a2eaa667c649032a147c29081d900ca10f4544852d1c0e3b4c0b68e83073a0204330820484ff0cc416581d90116019406086970f1a1ae436e827f199e0e1475f4ccf84fe0cc4165808b03b2019406086950f161b8c1ba8ecf1c8e333c75f4e4785ba4c1c2ec4ccf8c92008c0ca851f06620b2c04581d900ca030434c877b0da61a5c3c686dd06b60dd4725820d051e0fec7678a7d0baa11241d08bd1173e0df49114a7d80ca4b6a146c1d901160a3213fc3310596022c0ec806501821a643bd87050d2e1e3436e86b906b6008c0ca864904fe0e1428f8a8914fa0f8a544c3f10a5a3b4a53ec6dd0d72022c0098015032619a61b982888b97001c03e438586b60b2c0ec808b151109fe198835b070a09fc76e82dd242109fe19882cb0116076403280c10d321dec38286970f1a1b7435c8023032a192413f8a7d05ba172c28f438586620b2c04581d900ca030434b878d0dba0d6c1c28e4d1d0608343348288870b0cc4165808b03b2019406086990ef61c1434b878d0dba1ae413e837500460654324827f070a147c17083e307d60fc42b485d50a5a179c7714a7d86620b2c04581d900ca030434c877b0e0a1a5c3c686dd0d72008c13f83848b970f8c29683f11dcd0e160ca80650c92147c1f183eb07e215a42ee852d1dcd0cc60ec8023011619241c28097081a10442098035075a0cc428792e9052e0a6c2e58ecf1cfe3aa4020835d14fa4a4a2e5c4451d76333c6a9804125b20282287c0970c9210441d68375030e19347338e6307de48ec6ad81c71bea0e840d68e5f073a269a198c649012e10441d683a300520dd4032833119d64ba46d380c10d2a1a643c5877b0cfe1c146a9850f1c52392a287c06507c60fac1f785731c8d0cc63248195012e10441d180651cce0cc4382877b0d32030415f82851c210e16011850f0d06172c16981d90046022c03280c10d321dec382838525be39a473392df07520cc60ca80650c92147c1f183f106610e162e580231dd2492c0ec808b1c960b4c03280c1070a0344714c0950d321dec36986950f161b8c33f82d3032a019473f929305360a5c018820704260954714831d063e0de46df815902ad4a4e16982ed250b0e74701525984520da4176524b85a6022c0ec806501821a643bd86d30e0a492c72682ef04ae00541f5524b8116019406086990ef61c140ca86490752492c28f83e307e239462968e50a4970ea403280c10d321dec76cc7051db1490610392309dd30b4c04581d900ca030434c877b0e0a39a471d8e6700ca4a5276cc57307d5) (q (ReplayFast.packedGroup 6 0x3ac54686830012068c0328a7d011e030434c877b0d56143c5ac85a123fe36925acc06523fe362a287c50f1b9929f60328e691b86366c046815d24b51c067418e5f0b423a42356c0811b4e1ab432481950c062a34306870119de147a380c0811b4e4c4c356c683001237ac6f18dd30e0215cc04780091bae0384032923104124b12040c009032a192404086ad00e20b746ef80932492069c06a80f914f91ab6040857d151a20fc040857d01262a340ca924900e619240d3802501f22d6416c80eb1b6e01945f48e3b1b5e3624726808d02ba052c35687670d362f840604be98c920654040857d01262a3403981a701f236dc4814be18c1e180c199800903460ff49094b59832a29f406a49039b7e240c6cc4a7d8c9a29f22bec0091bbd02060ca864d0c9202040499249034e009407c857d05ba035453ec0e7039515f60408a8d107e01cc3248093032a069c07c8db71b760b642be89bf9c9a370c6cd8903863e0574921483f83ba074c6d4457d875210f40478db70c92024c0ca81a701f203ac546806501821a5434b86990f161e343bd867f0cc61aac369857d107e36bc8ff8d88907f19240498195034e03e40758a8d00ca083400b803d1afa0c7c911457d8c92024c0ca81a701f22a346c58db1107e38ea040c0091bc6020416e85dd0afa37a2380c1d31b9d02061d4843d0012375c07081950c92240c28f80810a5a3792040c00900ca0fc41f187010f1619fc040816d1b9d240e0048dd31b760b646ea820d087a023c16280e100ca064491886f98df237a243cd30f2432397a41fc15d09b920b62088ddf0066069a415c0651b9a39cc72d81dd063e48e437247f78c92024c0ca81a701f203ac54680090346019404784410b4238ec6c58db102ba0c7c0a486ad0ece1a6c06080df1be91d3e0048e208e2b023413b46e580ca37346d283871cb5145e0ee8dcd1b86143e2d08db0870f0c7c3a7435d807a0bbe0ae8078859b1c6433f419183ba07846e38a8d1bcd002603980090312008c004418f873a2e8a004c18f1d32063c1668191001219241ad83a1250a2e8a0c7c2cd0322063c0048187032a1934324843d08860bbc74f8e9b0a3e37ec91d91c10a5a071c6b08ebb035a26fa177c18f088610f4004835b05de31ac66742ef84fa19243258ed524760ae46b982a114810b3673b8191059a39fa175cb8316b10b360c7843d08863a0c6358e888323063c004819125ee065c0c584451d3a3b1a13fc39d16b1062e0ca864903163bac28f852d0742384c773839d02da2d6419e8902832f49ec7484191831e06544218e611cce143c74a418f831e0624011818f831e00240458065059a064496f921901821a5c3c686b90dba09fc17583871d324864166808b0c920d6c5f1882d0332065c00880ef03520a2414d82a1053a0d7417785a11d7d0e1e175827f059a022c032818f03224b7c90c80c10d2e1e3438a86950f161a2c0048649070e062c70c8e9b012e48ec41f8d60870f0bac13f82cd011601940c7819125be486406086990ef61c1434b878d0dba1ae4004864906b62f8c5f4882d0332065c009801101de06a4144829b05420a7417785c907d50bbe6d28d791c72017417742eb83224b7c73082cd031e4864004921325be022c18e832d24d636c213fc2cd011601940c7819125be486406086970f1a1b7435c82dd04fe0bac2ee857d1d450bae16e80710012022c0ca864906b620b40cc801105120a842ee80d50afa039c6bb427f85ba4b7c2ee857d1ce10646166818f0116019413f8da701821a5434b86990f161e343bd867f0dc61ae436e86d303220e1c74c80091b4e0b34045864906b62f8c0cc801105120a841ae851705d6396a28bc2cd011600241ad8199000603ac324882b17d206540329223253601e418e86e502b2055c939438783223a640c88e4b03220b34045806504fe369c0608517070e03447148ece8dcb19242e485c325262f8a28bc1911ccd0e1e04a8387031d0646166808b00ca09fc6d380c10d321dec36986970f1a1b7435c86950f1619fc0c781910a2e0d6c72192f50315145e301860b0b120024045864917c62fa44168199032e2f8400880ef035217241448da51aa60a6c150805f1af20bbe07380ac8323180c13f860b0b12369c166818f0012022c03286490322390c730818b012a15cc668923119aa081c2de8297053615c20c8c00904fe0b3404580651b4e030434d87670e7a1a643bd87050322396c17785171ca90646004827f0c06182c2c482cd011601946d380c10d321dec36986950f161b8c0c7819510f202540c880c90dca177c2b882f505362e0c14b831d040e0952372c6030c16162400486490dca15cc3fb8cd28dcb0024045806501821a5c3c687150d2a1e2c33f86491aa6470476e83a90dc921e63248e7310f215cc5f0838119a90e1e14c8387052909fe166827f19ba4c3c74c808b00ca030434b878d0dba1ae40c780090c920d6c5f4882d0332065c00881a905120a6c150829d19ae019406086990ef61b4c34a878b0dc6488c53e837d259d3376166827f2422399a166c1d9039e37ea13fc27f261e063c004808b00ca192406086970f1a1ae436e82cd1c860d6c4168199032e00440d4828905360a8414e8cd79aae473c70a42cd8d321dec36986950f161b8c032922325360c742b485d50bbe179c17a8b831d45) (ReplayFast.packedGroup 6 0x8340348e831c0e0e740719320831f07d406985d90bbe17742b480c7019e36dc0ec808b0c1e180c1d0802303d60ccc1758195031e0d6c171804f010e056420782891be615b46d7839d260a019c5d586eb07fa48ba144c35b03b2022c034820d25361b5c369873f0ef61a7436f828f05120ff414d80c11412038c0d492ef1b51103e6db81d91c7e36d497880692536491496b42e38012346c6908d131a160e7418f8b3a831f07ac0c741958742183c30181f501a6177401181eb06660bac2b48db703b2022c326864b0572071c0c7835b032a0b8c172cdf30d1a355a171c0692536083403486d70da61cfc3bd869d0dbe0a3c14483fd0542389406041958c1e180c1998e3f1bf24bc40ca8d5e831f36dc72f8e3b1bea36c4034839d01c60c7c8e640238742063c17180231caa136c20741f583ea0b921c2c06d010d0b96734835b1c9a01a40048d3100da3a0c2dc8db703b219241d08e07073a038c5d8828d01ca013c17285070a3e14840438159040a1b14363877b0ece1b4c374929b260a0d6631491d6850b01b414242e58c922e8c5d880091a6201b43268ed50a122e941428530851b39a4741864b14fd07d66db81d90116002432483a103ea346c71d8e3f1be601b4074835b073a038c4118bab17460ff426d80c11caa1a5428f878b0a421b041018205035606b40ac8d891aae015c04341f5874236dc0ec808b0c92192c03480230a3e1484296817101ce0d641ad820d03ea145c1c2857d1c161044146868305ca0a2436f877b0da609541be8a4f04e60ada341cbab07f62e7c2188dff173a0fb47014411887a380a146c20d06b601a40ec808b01820a3434b84111b5115f6034839d01c62eac1fd83fd173e112496d85d48a2f14b400486491a2634d41ce8bab17460fec5cf84311a522e741f68d2c83eb01a40118db70742192428f852102e20d641ad80e70a5a00246908df91d0e01b402783850afa145c34181f903ea4bbc1778db48d072eac1fd8b9f086239ec5ce83ed1cfd15f621e8e7e8a2f0024690820d06b601a40ec808b01820a3434b8db508231e3436e828905362a1a1acc6490a3e14b429083a11b6e002468e8e5f1bea39ac1ce80e3070a0d645d583fb173e10c47338e6307da2e721c2c04f07090d660ec808b031a080c36387670d363a94060417180d20764045864d0c960ae40e3841106b6083428b835902e2353c15080dd14920a241fe8cda82e315f41ad83590c9a071c1ce80e323462eac4c782a10db60ff46bf8053051a35240b891c28afb0024689868d1a05145e1ad80091a4237e46af81ad12a20a941398e1c8823076404586491cbe356c6fa81ad01ba0e741c3c203136626b436383fd25950d7634d80c0804701a41d08db703b2022c0c782e306ba0d6c1c3840f09b638341ce80e317560ff406086970f1a1ae436e8023053a09cc719440f809e0e841c2c60f0c060e121c3c04f0c1e180c74484db070b0bac199817723850d76027809901d201b41d0860f0c06397c6fa927d04fe0ccc177c177010d0b8e326864b0572071c171835b05de0d6426d8e0d0d1a35ca1acc649174629041ce82a11a9d0bbe3248df91abe3a240d684db132d0b8e3248e5f1ab637d473681ad073a136c4d6418f8012192468e8d211a26471c1ad818e850b132c0434195835a25f20c8ce511a05062e1ad8384816b26344be837b12fd020695880a080e725f41be898e80470a24008820d0332393426d8e54801300240c48023001300240ca86490102376404981a70066352c004808105c637643248093032a069c07c8d9302ba01cc955808f016a390c96f88790322062c9884191887a3a6205ac00901020b8c05a818b83a237ea05ac08100120b8c6ec8649012606540d380f91b26057403984dd0cfe1e2c35380eb00ca052a040c009032a020405a92df10f23ba40c581d3107e2a346e7418b8c92025c0048195105a192404b8195050a00240328dd724f237ac070844501821a643bd870524960e8c1d6840f1bb502d6040800900ca062c05a80bd0322492c41f83a3075a2a3424c8ddb1bbe3aec02091f4831736dc3248081012e00240ca818b1cfe377c72580e1151a069c07c8902831702043248097032a062c142c1a7006610420c5cdb7031600240328deb1bae374c1ac844501c2492c1d68ddb07de0a14338800d04ad062e004819500ca4ba49258033075a480c6ed8dd71bbe374c6ea804107de038403e867f0f161b3c37c929a810300240d1808103164b7c3a78a8d0a2e1ab475f808103164b7c3a78649012606540d380f900e62a347088065011e0bbc34180c085df00240d192df0a1e019434a878b0cfe0bbc2d0835d1b150bbe34a878b0cfe01941ae8da483171ab42be8a8d107e02043568da70afa19240498195034e03e40398a8d137e02046d386ad0afa2a343078603066600240d187f705de065c21f844107fa062a177d2b9011e19240498195034e03e40758073151a019406086950d321e2c3bd867f0d561b941c3882b261636bc1778d889057023c03280c10d321dec36986950f161b8c345829b0012068c178921d0b762e0c918825907f60014104831f014236b41568d48870f01946da8d8f070e38fa3fbc649012606540d380f901d62a343fb882a8d5b020400481a30d5a4b7c3a78a8d00e6145c708874f0c92024c0ca81a701f2))))) (q (q (q (ReplayFast.packedGroup 6 0x1240048d3104de39341398e2d04123a6c6db8a8d1b86019c18f82550d9e1e2c371860f0c060ccc741818703460e8470380e3073a2cec176828305364ae47344049840e09bc13c82731d460e8454680870c1e180c1998207011e061c0d18db705d60ff41ff83fb04d6077402480d3018e063c6fc8df31bde0c7c95492f90dae1cfc34e866f0182037498680ed032d063e0ee8db7151a021c0c7928304fe038c1ce80c1243a1a5414d878b2572282436081a90509063e0c78195034e0e7436d921c834f357c70e8e5f054a01140404049951a021c6db826b012619240d380eb01f20a246f98def1b020c7c104804904aa005c54586d68513192404981a701f249240d481dd1b6e2a34043827f01c60e74060921d0d2a0a6c3c592b90d820a160ff815b1b0a0a746c5427f810e38fc6c78e1d25e2082492381f884d72a346d48db51b5a074c071839d243a0a6c14e92b91b61081e047818703462a3404980090c1e180c6928d211a160b1403381dd0742486c6898207073a4ae4675829b066648741fe827e840f023c54680091a42486c6858d1300ce07741ce82071a0e03b40ad826b03ce34e421f925a84d700245468d0b00ce495c924420780123474690864b2506340c15c82a106aa28e20fcc0ed02b605220cbc049002d05c6019801d07b1021e03380691b5d008e0048023010e09bc6874087810e29e401140878742008c96f800902e234c4703828d009e4b7c038864b010e064613582b682e3008c1d0826f02e1063e07180db1abd021e074808701d21934301860d1412071495b817f094d05c696f80091a420a3c16e85d90bce34f2011c0231ba601a46f1808f1bb236dc6eb81a31b9e074c1ce80e302e238846f580950882030434a878b0dc64874982829b0b76490414b41719bb2374c0b8843d1bbd05c607181d3011e063c2ef8170831f038c0e9806925e5062e04a91ba82e301a42ec85d505b215a497f40b580aa470a011c0231d46002413c8d248047063c6db81d90116183c30183a10046032c06980b51c9a3a0c76e8e0700d20e7407181f91daa07ac1998dc325820c7c59d8b6706b617342de8e69265e0bca05ac02301a6032c1d0818f0012183c301864b02e207ac19982eb03160a540ca81911be6344c7098da9063e0e1c2fd83fb016a09e45a885eb0b7a2d320c8c29b0c1e180c19982eb1b6e07640458191073a038c96083fd040e065c6d7806705e616f41ab8bb0840f396c0cbc069243906463078603066638fc978839b070d02d6175818d06f602d40558b7a8317183c3018333074236dc0c881971be637d47098da9063e062a0cbc2eb03b2022c1ce80e325820ff4287806701821a6c3b386fb032e16842078e3a832f076472d8e73063e0dfa0c8c70125c24bb20b8c3a1031e00240c88d211c7e37e40cb8e911d1201a40b840238742063c6db81d90116002432480231a6239347418edd1c0e01a41ce80e303f23b54103851f05ca1b1c3b3869b0dd2030441c9304840f3a0c70380e3011619343248d6d038e06b44dc89b30a3e1734290885683f30024698806d1c0e3b740ec808b0c9a192497b86570182311c5d88695031a1e2c4dc86c1256a071c0ff80e50511008e1d0818f0c92008c0fc8191040e0cc428f80091a260394027828500da180c30682ef094d103e18f838786ae2cea198cdb703b2022c0048649073a038c1988e5b1a3648ac28f82e50d8e1d9c34d92a101810cc6071839d03b2022c32480690662110406086950f161b041c382e50a3d0e1e0ec808b01c601a422080c10d321dec3828009252a34b2198c06901c60e740ec808b001219246a0851f05ca1b1c3b3869b018210f476742e58a420394027806d040a0a260ac8086840f36dc0ec808b0c9a19240e3851f0a42081c6f98e13251e353c03480dd01821a643bd8705252a380a103c1d901160e7407182891aae06b43ea8206851307640458069040e06b46bc844101821a646b4877b07523b62103c649070d06461d0818f0c9206441039291073a0a2472d922b1caa136c42681708513039402783a10512076404580e300d236dc22080c10d2a1e2c37186c1073a01b40438159040a4c1429085df08ad0a2607180691b6e07640458eeb25ee136c060827f0d320c743bd86d304e609541048e38840f00243248d411a26471c69c839d0cae311a0c8c3a10c9a071c0c882e5073a0a24103806910b6195c72a42e58c9a071c0c883a10c1e180c7098e0d09b627c41758d7f066601440be82e181ee0cdc09b4289873a081c22081711ae606b41ab898e840f19247758d7909b606b44d641918012350468981911a7107e66db8e3f1bf2065c74881f9040e39fc2b992992546095a103c095040e082414b82ad1c39095e034825683f301a40ec808b1abe036c06086990ef61c1494b4195812a192c930829482e336dc0ec808b0c92183c30184db0cae0bac623833302ee24dc0fe81f90a26030441b873c80470e840c782e105120a3c036802301220652011c18f07420a24326864b0572071c19882e500460e846db86490a3e14840b843318c960ae46fa8d5b073a06b44a982e386ca263a147c0091a82347468985a106b6391a144cdb70e0238fc72f92e11d2220d46048bab06fa0cc43c686d1150a39fa0c7c18f05b236ea0fac39d2439065607280d4831f07d40c78e4d1cd2) (ReplayFast.packedGroup 6 0x12ec31f4d858c6e12aa6bec45f092120ce44a862310ce20cc31f4d398c2215842af8061075e0f52419c1bb095a12d443984fb0ec3117c24746cb879615920ddcd3d1a7206ec43b810b0266049443987c3097235f20ddc08f011206ec6c7888f0b56344c2d685af110e1d8443687f50d9636120ddc1bb10fe20cc279864906c620446c9c61f0ca9363e44a808f011a22342de85a71b171d6c6c4c76d0bc1361620d837306de0f0c3f08811026621ca6c0c88d0b4f16f42d341bb821606ec43984b1011e02346c0877f04c21d6c23d8d798be235e26c0c895037621cc25891ee9aa71a9c38f46bf8e8a148a0ddc1bb1b021f840f98d528377042c44a86230116022435f81bb0fc2049c3e184bf0a52474431f46bf8d7e1d3429484bb10cd36060998d389aff150401b4d5386e2354a271c50909c5357e045808f08b211846af4d7d8116023c681845b23d61cda6bcc5a9111935de3bf863e850b186c1424d7383fa14a26b6c131092535a62a0853f006d3596258847b0216072a6b0c46109d9357e27288769a3b347432a4d5b82660c6a6abc127091d354e3e1812d1021353e045808f09e613ec6a44d4b8116023c28184f91a9321dc6a0cd0310e534f63f08367106534e640883631065106639c86b7083134762d78d1c9a6b0b6410982929a63023c04484189a5b16cc68e4d29911a3496047808d1a1d34862da8d1d8fea346e1b288329a2f1cac3ae4d13811e02342d58887111a343e29b85a89a1704cc2474d0785fa0e041af4d0388b61392677c2d725751c260348709254a48dc956800d04ad33ae27b84f08d8707fc361809c99bb016c0574cdb87ca0b36166807c99af06d404e4cd389fe072a03dc2cd00f5333e635916107e6455a635c3ef07e245625f4c04f015d2f860f180ff033d13a62da843a820f13a40834b83813a1b0c1004b7b820a067a5acc17302ad2a2e1ce81d303252a1e0ee831f02912a1623384f30a3213b253fc52f0ca929f62a3861694f31404504c61d0ca927c628186548cdb0234165866c937f48b412b49ad801219524adc75307a924de22f848c920708241bc922d04a921e60f5815690b7036442bc03b00f121362198654907f16b432a48398b5a46f2144c1ed051120de0f4806f051120d6100809f0d8729ec361482d8ea60f62415c6a50d1d208e3fb84568cc3198410047f78bd219523b1c7630cfd1e4e01a83d68f1f186432a478d8dd6497a3bdc477022d1a863bd86a085670acc32a478b8a0219523c1c215049d1dee931814a8ef3187c30c835280a7014c1c2477583d21dce07b815687270b7c1c9455d8aba0f62348c0f1039e1a3c34892870d3205240ff831d0ed30e5c1c547678ad601e23b1d2630e011d7e073843101611d66943814a8eab48d403c475387620ebc30b474f827a140c0e3474b81ba0114154873c8e931b5410b814e8cdf0584337411586c604523a0c76504a91cfe078814e8e7b022494640818112020239dc06924611cc603493208e4f01a44ad472581b64afa390c051070919c603586708e3b07449024713811a4b52388c2c526091c3e21f921e8e0b18648e541f983a207e2380c1d11d191bfe0e8931a8dfb022475b46fb8012471a03ec06500f901e6032807880ff019403f407b80ca01ea12ac06904a9028604480a0851702341454199811606621f3c06b07cd0f9603583e4813b022404e4403811e100a1f1c06b07c50fae03583ea87d301ac1f4425b80d2096a12cc06904b1053e033814e8297019c0a5414d80ce05320a4c067029110060478400813f022404f4405811e1012359c7830d651be63c187528de31e3c39046678ef6199a366c77b0d991a963bd86a48dd71e2c907465f8f16197a372c78b0ec51b763c587128db71bfc37846bf8dfe1afa35ac6ff0d691b5e3a587488da71d2c39d46cf8e961cc2365c74b0e4d1b1e3a587108d731dcc3af46b78ee61c92356c7730e1d1aae3b987548cd71e4c33546a78f261d6234ec6fd0e811a6e39f87688d331d9c36346638f1a198a34bc78d0d9517de3bc85f68cd71dd42fb40178cd6005a333c667002d198e33180168cbf197c00b419381be01940c9469580ca073c0708167007a06ac0c9468d85ae0a62341c0691d5119be078806724a103be0e780ee8c8f49d493645fb812a476a148c095052103ee02e80fa8b9b03a422b40b1812202c22b0c61b0ac10c6e30f831a8817025c205426780e2099a14cc09505310a4e04a82928afb02548dc456d8c32191a247c61d091d13be32484ee89e3192427844ed8c9213b20abc06f02ad02be04880ae815b024405640b3812202ca2afc61b0abd159e30d85668ac7186c2b145658c36159224ac61d0929124630e8490891b187424644938c3a124a083c093020d068604981a0833f024c0cf41a58126069228bc17325c9144e31791de8a1f01c48d044dd80123502208c0091a71103e0048d3487ff002469843fd801234b21cdc0091a510e1e0048d2086ff002468e43578012346a198c0091a2d0bbe0048d1285d7002468542e58012341a14bc0091a050a560048d0e851f0024692428d801234f2144c2df01a90a162d8865483274b7403c40ef811603bc0d5819284ff10c422a426b81c21372103c5b5056d069e16280e3073a0bb20cbd2890db9063e027806d2411030637e871c80931e2c35b40238046)) (q (ReplayFast.packedGroup 6 0x201a6cdc02b01960d1c0ab4d99a04e06d47ef4d81835606b47e34d7182a2088622f84a6843f087c1108616880b10f41d483eb0b96101232fc0690412197a6afc441075215cc1f54d53881648fc27b83449a9f023c21f86ea9a9703740718ef49a7b08241144d2d83ca067a694c6290cb51e463c8877c9a43154c68ed1b50c79346e1b58c3c9a1701bc254486b89fe130c432c45f1a15154629b855090bf219442f83bf10d521961e183bb10c9340e68b85a4912b178c449c6770f09223e550836916c122361b488c880f701ec1f1488785860b1c824487f80ba04f243bc7670d1d21ce96c809c8ef7012c3bd486d812a0b5c06a486781c201e2082c105235d2156033925a9023018401b479b8a8618d430b419785820bb40cb92d28e73079416b838a8da71b4c3cd87390d7216f42d185ed0cb11fd626183d48fc30a0c2de91428f870e048fc475d8a0a366239bd1ab0cb11cb61b48abe8e3f2afc1b78a4e8b4f26541b68ba089c714d42a7442b8a4a109e36b879a883713ec32a441989f612321a2c46709dd050607c819e8277050400e813a856316f432d41bb9a7a0ac41a28877037621fc44a8509095a023c04584e30e6a1afa0ddc1bb0992224a20bc46109190d1627c86490376224c30c83451a3a223a1a2c4f90c9206ec44986190caa0d146988d2110d90d1644a808f011a1c7c3538d808563219c44a808b011e02241a2887f0562352c439850109ea21b420c887685630ac40dd8893082e21cc215834d10a9105e1a28d1b0fea219c0dd88930c32106c43b86490caa16d41eec5af08a10d160dd889307ba1fd41b5836f10aa0d1440843dd90ce169c1ee81bb1126186420b88870b661954213860d091a21ca20bc8670b4e06ec4498619011e022439686550b6a21b444683bd082d1cb61ee88670c1a1cb424683bf10e5169e27d8d4b10e50f761ee85a710e60f2c44383b70e5b223429b8d250a9a1c8e37c875c8b4f0f7468d87f50b6a219c213cd4b0376224c30c841b10ee192432a441b8116023c39b8d0287bb21b421383b7011e022420d871f0d4e0f741e48d29110d0f761db8089011e21b4158842708361c7c353848b00be0f5c1ee81bb1126186444a808f011a1954301888d0ada169c6af442b86da0da43f081331021109e43682b100be0edc0858867011e022443983d5075a106c045808f0e461c7c39687330902340c2578877150a21fa1eec08f011236946a9841a8563366c21382b1085634b42da83d387a600841ee442b8562219c6cd88730f8621fc2578d4b0376224c30c8089085636b46b8442b90ce366c43987c310fe12bc6a58db68563219c6cd88730f8621fc21384af1a9606ec449808f011a0ac41df83bb110e21b4696842b229e13a4156859b0acd10ae4338d9b10e6352c3e1887f095e0ac41df88871a5a0eec43681bb1126186404484251ae10ac64338d9b10e61f0c43f8427095e352c0dd88930c3202240468eaf2012451c1588654884f219c6cd88730f8621fc2578d4b0376224c30c808f0112353c44383bf084e3abc8c290090caa023c044842b10da223420bc4171aa63492213cd4f10ce366c43987c310fe12bc04780891b5e36d403083dd084e10e48094daf9a9e221c4338d9b10e61f0c43f87f5095e06ec4498daf044e0d244084daf811e02247fb911900b636a621483dc9a9f219c6cd88730f8621fc2578d4b1a5a353c6dd8da91b5e36d42af4dbb8376224c30c860b0ca936d64338d9b10e61f0c43f84af1a9606ec4498619011201846da8db7085235c66b886549b6f06ec4498619011e3b4c32a4db590ce366c43987c310fe12bc047808907aa0eb48098db181ce02c26d7c08f01123fdc88c85671b5b016c21483ad07a9353e0dd8893044a353c6d4c1bb0b36224a6a7c56d0c0a15823e1c8671b3621cc6a5808f01161f0c68188771a27146429847c39b3621cc6a5873710ee192439c86b91a261f0c4474d138376224c30c8d130ca91cde39c86b90376224c39b83b7077e221c6d28da90f871ce435c8895011e02346c0473788b61cdc39681bb112611e425b83510f85352e6a5887f1a9e13f427984ff0e6e21b443b87e10e5a0eec22d8daf08fd352e045808f011212bc6d68d031a9621dc3f084f710da0eec20b87230e5a12046d7c36d0226043c42a881106861f0a6d6c08f01121ce435b8dad10ee13dc43683bb082d36b639a8745095e481c44a4da9911e165c2af86050ad9366e44a808b011e022441988770ec2140427d886d10fe106620c84e29abf165c447483389ea118424741bb83761dfc41941bb8376221c3ad8d289a8309843a8854d0be211e20ddc1bb10661dfc39a8d5f10fe353c6cd886d1a821d6c6d28d498c3619526a0c08b011e19246a48877079635026d3c4610925366e419877f0eb6366c6d2c895011e02342d58d81111d366e419877f0e6a357c43f8d4f0de2186c0dd808f0112106c1db8d490ca935e6124831a9a93022c047860d0c92124c6a44d5f90661dfc39a86f10376357c4398d791b3621b41dd88669b37023c419877f0e6a022c0dd86f11abe21cc681887709ee346c3fa8d3d1b3302ac0e54d79811e20cc3bf873503761bc46af887309621d6c130808d1af211e26afc8950116023c0448d5f09c621dc27a8493076e0f2c20b886c9b1f0f2c249483390ce2254311883310fe) (q (ReplayFast.packedGroup 6 0x135430e8823890e1fda3fdc2a9010103d606284571072114c72a80f50d8e187428087f68d8f009400c813d027215be30f91bc81eb031411084571c321eb407a8483890612ec2578874890701c40368fb31ee215cc2c98e9881eb031422987ad024e14041a58937076e03d425d81458c820fdc363878681eb1f940fb885881e70b0c03192e30b9e385433192370aea15bc07980f504aa19ac0a2877d0c761f12110c7fb04421eb40c084d5090e120c30e8e55018a208a110cebb07e2390c1104889859e3aca110c0c508ae3aec1f883ef09061eb401480190b26224475f8ec30b3222241ec85350442226c31086591bea1e52761ce1923153afe1f883ef1caa031403885731c9e38b48944ebb8ff61eb475d8817897612bc25e88750f8a04b4093881706e21f9275dc4830f5a38648cb91611c8643dc038913101c20b4403790a901a2033c0b081d10dfe1f14759831d06960e2e1c5916c9d6f164c22b4eaf8c6608822e5c0c507de0fc48c4919f08a6104c20f85cb23393aa63d6818109aa121c3d684d51cdb187472a8e3a89071fec73684829c5b114c41c8e2c99d70d1c09f44838f5a033c06280252332114c75484bb095e12f41f988750f8a46042418127083e147c0cf8cea9d5320e47648e550f5a46540c08e3909a939b63fd8e550f5a03141f783f11cda462475a818108a620e4752c78b09a939b61f887ad0ff639a40628453085a20e47708e6c9d33390c44847fb818a1fec74c83ef0ae241842298839085a39b22e5c3a9087a033c2b4851f09ae172c1f54e99a0d61fee72a87ad018a3a6422b845310721fec25684bb095e21d474ac5010ec11fee8288e95044a390c75284331f960af415487fa9d4b365c3fb4ea3884a3f2a74cce5507de15c42014e43a3a619022b8c0290032187430d83d91b29100e062845308ae386474c9063209e03842018e9f20b5100e03890430ae60b44222806f20360314229841308ae177c41c80d1019e018c0128027011e0ea420185a120960a4c14d85710caa390c0eb8505034240a274fc4210fed3a767de81d11f713a6e01d86bc9d3310b43fb455d805200642ae4e9584ea40fa748c03b10ee027a415c1b510553a3674690bd03623fb2746c1b503563f82744c06f20fe057481b4e8381da39fe3aa87009cf713dc7304d8f88be14046c74e778b1618cc7124e738c461962339c67307d539c61048e149cdb395432a4e6b805200642d685ab07ad39a60c0848909a9172e2e584009ccf0ea42004e6383ae485a730c0cf004a46f40d0411588b611e4394873309c206ac08a80ee9cbf00a400c859907b1396e27a86549cab033c03686490a3e1042728ce511dea06c479c4e51836a06ac779482b813e20ac08b4cdb802a001466d4e4d8a6a1532405c4f71b250a064058363104d05160a381450501392e01480190ab60f62723c111090138760368fb30ae63e8a3d6c6310f5a38742b6422180de08823d6ce470f591d263a4825a9c8f033c28f86191c87192406284531072478271dc8390ca91eb626287ac9c73121c32a4839818a115c2d684528f5b1eb40ac806d0822186406280250032191471c8e3b08ae114c41c81389c73056401280191c8638e471f4e4380de42d271fc15d02c240ea71dc06f00da3cd47a8815b1e3938e61a4813c8f5b13341a4834d0f591ec600c80270b6216d412747ad8f620da43d64e338b5a1e2a716c42d0ca938a627c86549c3b031470e4e2580e2388629e85869c3b167422b4de59bca1afa70cc0c50fdd139e014842109ce102270ac2c30e7519c633882568e37082434dc2d104ad1746281848c8807100c2e8869b0e351cfe0eb873e9c27019c0ef85ce9c2311a41d98616829f07740a74e0d8c3e181a705c1c719a6381e07c91ae9c070ecc2054dff9bfe380c457811113bd380e0868113125137fe46a8971021e2bfa6fdc029003211241eb4df98efe37d63a8854c9be7117c31b86168be717cc1894def877e37a629b854c905f0ef42a646d38a121b4c2f885ef0b4648cc32c46d38a121b4c4174de5895e373e1df8d409b6b194c6d7c1c7038a015c0584da58c6e12824dfc30502460c6a417c50909bd207e2dd85390b451dbe2da80ab05711be637c876e901f024404a85b304920aea403c23b0569200e4df807c8fdf179c22b45f78bee1f4e36784788f1316ac32a46db869a36bc6f286db0f120d041b187ea8f13024404a82b9056a16cc11283410f1218f43bf875106c620546cd880e8f13189c40146db9bca1fbc1a68daf103e1b6c3c487d28f5f024404a8db48f130d046d246db9b6e373c41782251bd2042c18c880705f60c4c36d8789237e0d2c3d74de98122025404981c91bcf194c15c4de586ca0d041b788069bb713ec26187609bb30e041c740cb819a032c04b83950045375e22d847a9b5f36bc41e474f812200ac00d80930e9e070a6d7c3411b5d373e04880950569373632981c68faf032c015815706961f5a6e3c5770c2d36d62d782b89b3714dc2a74d9984760aea6c0cd991b0240cc0d88fe89b33366485d467b864619ec3c447d79b6a366c1b383610fad370e28484e09b7f025c0498dbb88ce13c26dac02b019636d40ab480386c6200a6dbc091012613fc0e34db58122024c0b981c29b5f0d8c40d4d9b8056032c0ab81731b361f4c04880930385366e6cd8da586e2) (ReplayFast.packedGroup 6 0x31422a8e6b239139b62958e2d1cda1fdc725c06d1c7f3e9c1f68f9c9707031422a8e2d0a5601b469987f71f611f2600c8db10f6316bc32a47ab8442084413f88851c5a01bc0368e3f0f6239b43d58f331e9e3d8c7cc81d1009a3ec47c380e30f924722504c2c304120aa404080a107c21a3c3b282568f9301c40368f7105863e8c20980d100c6009c40b85b5086a3ea41498f01087a392a3d5c0f50422088413f88851c7e39b43d8852b1c5a0344037806d004e3a647978f4b1ebe3e540b181d1009a3e0c07186550b6a10d41498efd14121eac5c1834703521f2274cc06f00da0fb47968f491f3a07447c080e3239201b40388f6b05863d7420980d100c6009c40b85b5086a3e5c1498efb087a282402280809cdb01b46998e559a560fb46934e4b941202023d8c06d04ea34ec18c87b11c5a472271fc221042209fc4428e2d085e226c8e44e2d80de183430184a69c3b01b41c34ceb82c6074410247e780e201b416182c11ecd1f263f383710f91282615082a91eb1226e01480190c3a186c1ec488580da3ebc7d283ed1f362214443c029003210b424583d4910b01b47d28faf07da3e6c7da84111a6e031439bc7f70caa10bc22a427f8442084403687370a5a14bc7a88fb500da3e24037806d1e6a0744071806d082234dc062827f030201b42088d3710e23e6c32a841300da01c47b982c31f4a03440318027102e16d421a8fab05263c0c21e8f7f008e2206150808090e3122443886c685ef0bdc1bf487189121fd242fc0250032187c42f48699b26009400c8a090279217e30e813c901b217c43483bd10e11cde11082110e6e130c406487b8caa205e06285e908461152406c3ef00120314037852d0a5e466485590f91d8a06040b087b70caa1fdc1df84550b621efa39bc221042214b439b47f5805200641ec85b107a91f6e2d886c68e6f1cdc29784c30012034406280250032009c3ed918d1d62060409e87f70caa0c6422a84350b6a444480587ab05260aa4152913e8fb70024142c02900320f6414283d48e6f002401480250032056439b848907b20f5409c861b0b6246f239bc06f0a5a428c0b090f08443088475482108a4f031475b42218a4e03d411087db07e21cdc038857522723864442913b0b9222023edc2210a4e03d4038806d0fb63dc42ba87379d5e21f22bac7ad110615d42b9863b0efa1cdc442422181ea1eb444180c500e201b443784b504423dc43fa8f99077e3ec443d880d08ad1fd607a87ad110621bc25a8221005200641ec807100da3dc406284570fea203670c858b1c3a21f23fac06d1f61088607a87ad110621bc25a852707de21bc11086408e8f0fbc0628071231244a4761874708ad149e07a87ad1106084406287f50a4e21bc25a880d22fa0efc8ca881710f520363d6818109a9149e10885271019205e2cc8456901b1fd406284530a0224da3fac0f50f5a220c108802900321fd443783d9096a39a406284570b3246523fac2110f1610b406284571caa187424487db0fee46523edc0f50f5a220c10884c10f76049c09687db06e220323c5c0c508a508863bf82610901084603682111e2e41a4835878b0a5a419c1f9822120b109fe3fb8454844301b478b806f203a14b48338165030a40dc2958d9705ca00a400c8ddb0a320f5413f84312056070c1108fca8f1703d4108906b00da3c5c06287ad1106115c22985990b2621ec43e878b095a0fcc25a905910de10b43b0478b8f5a220c312863b0f0a1ab41fa83b7077e21bc2aec50108be124a108c06d05ca031410883ef07e215c42ae907520c241dc2968e2c8abb08441f7855d0ae201b417284028e8f15cc2c9887c8abb08441f783f10ab909fe06780c5004a068466987f704fd1ace2c783d88abb15c403682e500e201bc03180290032376c3599073208e408482f84cb0fea1574725903b1c7e107c82080df06f21e74542906f007e08243408e61075240bc07886628d67376c28c86b28e0f1d8c1bc46b38ae201b4172806f00520064296905d203e40e40c28e4b07aa05842188e611f9e070c8168221835a1ea2108c06d1e3a08843d6863109923c6c2b683ed04221acc78a422180da3c7c07a806d1e3a0884383806f00da132c0c2470782b201b40098f0c844301b411083ed1e3e3c5410886b30f76130444146b380da341417280630052006428c8ddb2382157472583d51e1a3c64787841308623984047843d1dde226c785422180da3c6c296806d1e360b943a3421180da01c478882c31e25083e108820f0cd503d6036852104421eb472a86b301ea3c6c3a38f0d02b201b42908f1f002701bc0368f0903a201c47888f1700c638647898f21110e038c22285730e0e0fac007801310a91c1e38392a5042e4ab4005814a8e8f0314229883900da341475240f58d66148472a87ad044201b407a883919d63e8a359c5210f5a033c03784ad097612bc43a84a90a3e205c4194527890e39b2241c6410f8903d611087ad01ea205c29387470d6605bc3958891090619040c087c4890708843d688171caa03140368d3308ae114c41c8e190f16120a448c06d1ea503d611080f5112137d629e8560912320e406284531caa2242675c18109aa187471c489b808a1c92448c06d112234ec32a4891804a0064280850519d61b1a42cc6110c0a129a07ac0c508ae39543d680f50302)))) (q (q (ReplayFast.packedGroup 6 0x1dc22e81d50fce110c256806d00c60e9402387a504ea3e2c78f82c303021a7c079870b04a51e96038806d04f6036c04481d508860344062806d004e1f6c7898d1f1c3a3d6c0c087a504121fdc32a84550fe216d42b482930e761fee1648f788fb70e9406d80890886075428380d100da018c161869f0e160fac2b485730fe20af43ed82a91eca1fce2f385da8fe30314325864f0ca61fdc22a85b10b3d1f9e062806f00da018c1758d091e5a3bc402380db1e6e14bc3fb845504ea104c7938a091e551f6e75484c30aca1fc41df87f288bb01dc1728b8301ea01c4037806d1eda3ca47b5844303be3dd42978f43055f01b40388d1906ae03440628063004e19543fb845504ea104c2da84351eae3da41498ef7009a038c3f387fa80ef2e0c062807100de002403b82af208a42347249133030219143d290d502c219543fb845504ea104c21a8887223d0abe03b8b83055e117429780090fb6365c32a47db80120604434445d80ee00245c1845d21f640dc23ec18108f91176157845d008201dc5c180f503aa037c062845300de018c3ed901d20d605847598e1920da111c03c867f1a9e1bac83280891d451f6e06284530012060442f85708f4f0c7c37f466182c2198403c47a5804a0064243813909fe1352157c07701ea1e9c3d2820d04121f6c0688027229a445c15782928fb7034406280270bd2115413a85b5052644123d3c06f203a41ac40b8eb320ca40dc047843f04ea3aea3d2c45d008201dc5c180f500de009400c81810f4a42b40ef88390a4243ec06f816100f21a1434c82010352130c09c47a59706191422e804100ee12b407a80d1018a01bc01382750bd2205c22a84130b6a16c421a82930b3e1b1c2b487a52126438489e915f03be037c164843f0e751e9603780e10586095c368926f246e29ec33f80790f4a421c3d18fd88f4b384c0b0843f21e91e8e15480a08d8f1e9c3d186410efe1d6c69287a48ae338e4363445d85ca01dc037909d170643ac0b09059030212b48c083f50c8a1ab43e284038f0a190203bc45d07de0b9403780772036058481a40778806342c27e845d00ee01d40ac83ef00120b9407a885f0ae219545c183ef05ca11740b090f30c8a01c486980f503be110c256881721da023c1d48ebf21bd15c6209807100de018c84590a520fa075443484351fae09d48428a092121149e1618724880711740ac83ef00120b945c1806f0806149c0b0847d2149149e879847d818a11f422b445d97060b941f7845d0302132c201445d81ea2e0c17283ef1a16149c0ef844308ba1124201879d001201c4031847d10e244b223ec85f0c8a208c26a4403801215c4201906088bb03d45c182e507de342c2938443018a115c0ef84ad0a42132426187c50f6e19043bf826108fa117422d814b0a221a743584527801212b428380c500de36e480d90a50c8a06043e2852708ae19043bf82610fb6130c0c084ad004a006409e87b7062a3aa4319847d08b2185a3edc59f09861f6a293c18100de01c484584490bce429c2b985270f81342e68583ef05ca2e0c07a80c51d9e3b2c26584529d9f110c00480c500e201bc03185712036410c201845503be14bc3e49035209e3f240b0808900053b2e6858009170637ee42f80c508a6115429787f69a170fbc07a844305ca2e0c038806f00c64184852912d0302077c87981610f3a21c6001915c85cb2e0c438806d005200641ea848905ca1214685487181ea141c03792fb170621c46fd4ec780de01b40ea81df1e493afe16180e100c6000c956815900ea4a94079825387d6004412982769bf701b41728dfa9d771c7481f4eb784120952759c071208a0b0c8284ea980de184430284aa9d4b170c1be8d289bf710b46854871830221c2685cccf1136195233cc67908f12e0e07a88818a0e342a001c0e105861bac42a867f000601e23d5c06d07170ff432a427f91261e02110d18107e64652108c3ef07e2462207ac211044209fc3d580f507de0fc41c58b830a56461a1c5c7ab01ea09fc1c54857841a1cea1c5c3ef07e20e2c39bc89b1d590e2e1f883ef00120344062807100de018c0138655199e42848c4912918d61fdc40b80e1058643bc22a918503a2104c2da8435087a0a4c8048881228d07be16481ee81eb1eac13f806f10ae42a487b816101be03d439b917d008201e403790a921ee07440b080df00e244c406880cf0d0a1a64102839722c21bfc1ce831d07151cde13f8857044208443d587371d8214ac0048dfa90af1eac1f98221042209fc39b852b0012215c8c08ec91bf71954667c0c5085e39ac22a48578f560fcc110821104fe1cdc42b8ccf1bf535c631b8d709bf714ac0048ea70fed333e2cc8dfa90af1eac1f98221042209fc39b852b01ea3a948758ccf00de42740e8816101be3a9c0389127018a115400486ff063a0c7c8b38ea9072e081432a86c5086a15ac42b90069d5301c489382c31d4e031422a8413001203440678063004e0e4c8c18655102e16d421a917b0526401c2209145110300ec4404ea5818a1154110821104fe1eac39b852b0012226c2178654910f038403891031ff600fc43bc2a910ee1bf239bc009018a464c76283f322fe466444387369d3307747594e6d8f221e025c1c0290032122c442c4fd07a91eae110821104fe22143d58b83018a11547368e2d1136) (q (ReplayFast.packedGroup 6 0x1e1f6810b01a201c40368e4b1afa3dac3db84b50f8a001c3e085730fe63e7a003c0c500da15a42c883eb08aa001c1d4841307163e5c2128efa820f01bc25483ed019e01c40368029003202dc1f087c11d5e18cc3db84a7095e12d430882010f8a161c0d481ab0b1a041c1ec8f3a84a3004c0768047021601bc03682511e9e06140e8886907c210f43e0814b1f523abc35483b90f6e29ec7cc83bb00961ed41c584251e0121a6128806d0026042c03781850f3a3d3c0e8807100da3dc40768f8710bf0b0c333c0e310a90946036801302b63d3a0a4c043011203b40e8838b01b61a3c34592870cce1bac1288148909b07441c587598eb21a3a41fcccf018a10c4229883585ca1952357c029003210dc35747f183a21f26076814a8f57077c0a543b98052006420f91c110660f521d3c2a904120b0c3a583a7072e1a3c36687651a7a0954186831d06a50e9e154809c822f0b0c0708e98808f0e9c8708013074e011c0678025022e06a41dc819f1d190ee60098047074e045c0d4810b1d1201c486a826b0d0e49fc16180e1018a0064056829b06da0bb208bc06f20fe03b40858e8900e24354135867f0d021a8c53d80e1007a045c23887ab21d60eec1dc90fb013e3fb413a90cf0cbe023c3cf842521e91eae014801907aa104c218809f1fd91b1e07686c68ecf07440c9476381be00f473f470f81be01e2363c76304d51abe24283d48d230744330c0df0cc10e9e34881d100de075485581cf20f636f4023801302ce01b41fe810b0d5e4724296852b074e06143d281cb0f511abe0378dbd00da0ff406284531072115c85686a19cf61fda348c0470026059c06f803d019e031401286a108a620e422b84130d5e1b1c38787ab0a02141427b842d03423a343ec8691077e1f743b3868f07161664808476782ce037c01e87668d230344067806f200e4274861838b01da1a443479167250e2a1a387c10b00de186c328889b1b7a3a9c6b381cb01da06d441583bf0fb91b1e06284571072114c0b3806f00c6109421987ab1b7a3af40478ec90bce39f4766844100051abe062845708a6011c03683fd002601c472486af1ff610cc3fb91328d5f01bc038908d01da03142298413007a0e2c34792870e011a86023801302ce037c01e86af0d41108e29784228d5f1d9c36246a18a42011c009816701be08041d3c0cf0352009400980470d423a340d084f3036a01bc7ec80ed00e23fec0b380df007a1abc667900707e6403c80886450fe2205c13a858f201a01e47fa86c7074e197c33f46af9ace1eaa350c1ab035201b41fe80cf018a009400c80af09fa10c435081a10d5e3a9c21146af818a0064057842509fa01b41fe83f30d5e17fc760852d09d91abe0628019015e13f421146a180da0ff46ee8422808f01b41fe801300de34ac79780ed008e3e8c7a5815b03a2052c94386c50d4214bc35780db0f911abe297852100da01bc79781d102b634ac1fe8201036a1f22350c06d00de3cbc0098f4b03a203b40ad814b0d5e49fc354806d1e96031422984570bbe1a84387804300963bf42188f948e1f104c53d806d07163bf40628019015a0a6c038806d1eda3e0c16180e305e10e2e0da838a8d43104c53d806d00de3cbc7a580ed00e23db408580d100c6009c0d4875d08fa3bf421884251f2a3e8402583a70ae20a4c7bd4571811a0834331447d80860e2e06d809e808f0e2c257804700da01bc797815f095a042c0678025030a1a843dd8f3d095214640d04047871611c4014801900da11dc7ca83d50fea14140368046871701b40378f2f02be042c23e838b1dfa34ac1fe80c5003215c405780ad0b6a2132350c06d00de3cbc0af84ad02163d2c0c281ab0f5115c6036806f1e5e057c256810b030a1edc2818760871701b40378f2f01da15c479e81d70d420e2a2b8c0cf004a46ba23ec4ad00de20cc25485070a321eb422ec86f097621d21c5c0430362045a172c029003213ec442425389fa20fa07ac1b5106901de3088492808f34ac1c5401381ea2e0c1728077008e004c2678253018a114c41c806d1e3e06042b84013899e0314229806d0c8a11f4786801302b2157426a404780ee2e0c07a806d08ba011c7a5806d1e8a01b47a98645099e14bc12982c98caa03ce161806d1d8e133c22180630f4a1fc440b8d4b0ad23d34384870e808f117403b82e5170603d403682530a5e03cc7d3806d1f2a217c77e804701b60ff40ea87f70592195242fc06d07fa108a3e4cefd08471e9432a42c981a203140368063004e115420985b508460a4c7d08f7b087e0b2404082a11f0503ce5c184c301e51e9606284350f921152079cb8305ca01dc29787a500da217c78a87db086a03cc777485f9706060407a82e500ee14bc3d284cf00da217c7ce8dfb086a03cc77d485f970606040128019027214bc3d280cf0fb610d421181c7150a46ba411c06d00c61fec34f8d4b01b63be23fdc2c30ff5176e22180d100da1c2c1f585690ae61fc42ed8fb68fb7031422a85ab10191e9607a84cf170601dc1298654899f141c03792fa84a701b401280190c3e18746828181027903ce03b8b8300da009400c80f30c8a134c2678349027a3c7a079c0db01122e0c172807708ba03d40ea87e7088612b403682531e2a3e740c082751eba3e0410480451c2a0f7c079425381b6022407a8b8305ca) (ReplayFast.packedGroup 6 0x3c1470c8f0681770314229842500da02ec680845d1e0902ee062845308260744038806d00c6036c0a480bb1eea3da41638e191eed139e2ff85f9095502de0ac829709a600a492580ed0a4214b4268853b074a012c05b880d0c361f6c53f40b783a201b4209842509ce02dc22180f51e05139e038806d00c6139c7b481491df1139e0e880ed00e201b407180f51dee139c781453b83a201c40368f6b1f023e6c16180e308862152269c06d1a223d4c22ec8170052492c0628a7f08a63a7c22b43b984ea3d02079c047000e027414b8159002603b4068807100da018c01380f31e9a3dbc7cb8f8503a20e9402580e304d629ec331857104123df47b0829305360ab466b8efe855f074433340f3808e0ea421e82f1000e027414b81590026031403683b901e6114c41c8457082610ec2c686510a0a13dc280804b1cc239443ec8475077e1f7415784cd03a202740ac8007095a004c076807100da018c3f28e770c82052c3ef877d0d52189453d86630716083c77b42af80da01c47a18f451e72352c16181d7017503ce178829702b201b4297852d09a2134c07981d103be3d42079c45d0caa0ea421e80d100e201b4013853b082613a422482930b1a0abc7a18f451ea603cc7a842af887a01c40368591055e3dd22c8c3a9087a01b403181491046176c781458d80e201b40318f6b1e92052477d453b818a01b422a87db0fee3e7222ec06d0c9e186c693843b10190ee621e80ed00e201b41dc845d0a5a108c69b8d111a32347c273c1df10bd1176062806d08a620e422b843309ce074429d845d01c6347c3508f8a8a7701c4036853b0fee34641618d1e8a7701c40368f8b05863dd2273c06d1a221a847a9445d887a21521dcc45d00e201b429684231a6e344468c8d1f1a1a077c1dc445d818a01c40368453107210cc32a8d111a32347c68681d10773038c161921685e303440678dcb00450a5e0368029011e0a5c92583fe852f0a5c047806d05e210cc21284351a5e1952178c0c500da114c3cf84d108461e841dd8d26852f022c047808900da340414b8ef31dfe139c43d8f0484d71aa40a54115863a1ce205dc0ed10a9028606d86c2813b001c0ac8047002600241f7809d0142137c87990df00e2002426f90d31bfa03b4062826b0cfe498c3d590f10a5a114c22b84330fed028604e804707de004c01e800702b201c405090d921a63f9413a829101b2431c209887721a1028604e8007008e004c08a80a101b203847f340a18522107c209815901da031405d826b0cfe498c3d580a105e23fc42ef852d08ad0a4606280290032114c26883d4814309ac3408a7b007a0a4405040bb807a03b47f390e3017609d486442f1807a03b413582c30cfe1a1c93f82f105223fcc7f78275011e0ea432f8fe285230a6c076826b0cfe498c543868114f600f401280270176027c15081a903620ee413a90e9052243721dcd0cb1a5a42da08ac09d008e0fbc009803d02b203b48798feb017609d4866409d808e0fbc009803d02b2001c06280df03a202742978453082610b4219845d0d8e16347ff409d808e0fbc009800902b2001c08a86c70772027406284df08ae457473c87f6813b1b1c1f7853b013a3ffa2c6c1b51d2114ee44d883913590ee60e880df007a056407680290032148429684d10aea08041ea841301ea0ee43d5900084030744076853b250e1b1410081b51ffd15d606f800909be1d5429dc7ab22b5137e44d883e822b011c1f7801302b2001c26581148773037c3aa411583a2037c01e84ad01da0314038845308260ee422e841f09be3ff489a8049871620ac21e83a90d1e1a2c352928700921b743d581150801137e062889b08ae00243fb445d818a114c209807100c644b47fc8e1901120e2c897911d0d16111416386ea8773031422b8453001201c4218912d1c8a1fda04ec0df007a01e40da81d101be00f4340868514f61a6404e836b03fd02ee104808901b20de433f926324de197c0a583df0176095a17fc01301da1d8a128c64101df116c33c400784a2004c003815d008e0fbc01e83f101da042c038806f00da018c0c2879d11020ee46ed85190f6e1f1c3dc845b08f21ca439984df09c210f41d481d702961aa435892690cc61c2c1f586290a76083c33590d705fe03ba1dcc04707e20fbc39b80090026042c8c383b9107e011c009803d07e201c48cf9137202e466c8b28089075209ac33f865f04ea446a128c88104a2001c009815d021601bc03687ad030a1f12128c047000e0fc41f7873700120314229845704a21d1c21687f7008e0944440800707e201c489c85cb0aea21f2128c0c508a6104c023800707e20fbc39b801302ba0024085807100c619043c386d704a2084489c83b9107e467480c843d075205242944251818a115c2ef8013000e057402383ef07e203b4038825118d644a4761826b058611142b9867f24c61b943d58a871cda174a128c0c508a6115c009810b085a1d8472f415f8dae14a2083c0cf00de00a400c84a9020e0f54419851e800f004c1288007008d041e03784a91d2a141c3d6845d095e12d4441400782be0fb4076810b00de01b40c284a90a0e38b42c68ddb0a3216447a481d102961aa4358928714f61c2c3628107000d16460148019113620fc66781c31cc20f522c6c7bb0f5a12ec3e241c3821601b472881c30f51))) (q (ReplayFast.packedGroup 6 0x10ce206840b08c20eb424944238ae60a5a0ddc5730b1206ea210c36906c620921f0c365100901ee5448001001e01ea1efce9507ad0ee668b863e85ff038414b42f1874a0f9a172c29d034d0b2616c85d6852f336c338429183da147a142c36306c22332135c5a706c20d9c4d5425187861542107c113119e12d446e4201915622a425a88b6838713ec247415f95be31f408989c281eb00ec07a414b81ca2fa20a3c46109dd05060f38140828b185c3a981078a8a00da07ac0d910e601e2079c0ff19ed036e27f87b0813b00f4433406381ee0c9c5ac40498c66160a023c6970da1006602a8384802f189429a8df90c79004e2b9869a800f0314038806f00da004c023800705d6005c00c83f1007a0fbc84790a12162137c7ed909501b201242298e19082642cc2b9827521121e8c349871a8093005c0038047002601bc00c83f107de428403682eb09be3f6c0858185210206d40b38cd30f510066037806d05d6042c6848f3307da3cb46678835020d005e037806d000e011c00c80171e4a031422983ef009201bc03682eb018a018c037842d20f9018e22b87f72105005e00c8007008e004c00b803d07de01243c5809d00c601bc03682eb1c75018e209804900de01b4175807100c6194c27b8e61085a10848458fd720f2427c044843d0a4e424204ec78b08660fbc024806f00da0bac062845709be1fdc8524017803203142298013000e01bc036809d1de2010c04480711e52342400c82eb008e03440318027082620e400b84f7084239847988f23087a1c9414c87fa802f01b40378d09002d02ee28281ca813b001c00c806d00de342417580c508ae114c21987f71e6d00660038047002600641f78049007a14bc296852100de01b417580c50caa108c667907d214642947eb80df02ce07542f4866901e90126037889b1b710066037806d000e0bac0238d0914fe14b4037806d1e6a3b1c79280711e52342429782eb199e1e943f3401785d61952003c0490026005c0ae804707de0274003810b018a01c400c84530aba135432290f3225a1b1c8ae40b78a02124a00cc0490026005c0ae879d008e0fbc01e809d000e03b403885210a5a00640e880df016e44ac3638575040102de2908013002e057402383ef0092001c25680ed0216110c3d58ddb0d6213243db869d0f8a0944288401980e2018c87890d303be110c00190de802f027402480070026011c038806d002e056c06d8019016e14b42978f511a223d0c7a282c9112102de08580c50032135422f84930a02114a00cc6451121005e04e8049000e004c00b801909aa1eb405b85071d51006608580cf018a01b4012801908be124c281850109ea1ea40d080af1ca102de0368645098a1edc41c855f0f7e0efc7ce40178092001c00b84c90f89005e00384ad009219043c286ad0efa004c0858ddb0f6e1e74076804700e201b403183f7074a012c1dd8475077e1ed43df861b0b621f1c311801706ae29fa00bd1ab041e005c10b87ab150e197204ec049000e12b400983b7016e191404e815b0f8a051404e80df002600f40ad8e82813b02dc014801901e61acc009810b1bb6004c0238007009202dc04e8645095a02ec8e8848281e7036c00380b70c8a226c02480f309aa121432a8e6b0ab6167a079c0130216376c172828481df116c23c40bb895a14a43dd409d81b6226c062807100da018c0ae8f43199e137c77a8f450086352c05d84530826027205dc0db14fd02de00980bb016e057444840db80da0bba05bc007016e131400380b70c8602ec1db8049095a01bc3db84c90f761eb428384ab08b211e413087450a5102de024879d01760edc00384ad002603b4023802900321f1405b83d907aa135406d863f0f0a1df435687c701de38943e083df07c20fdc01e80f303be077473640f38a4201c4031814b0d521ac434e8663083e14b486c910121fa083c26c851081df012405b8007113613543fa82e50c06195205bc0490176001c25680b70f76120c0af878681770edc0248007095a004c076815b03a202ec241878502961ab410b868507ee00f438740bb81761484009815b11360124003806f0052006432187ad0a0e133c26284ab07aa1fd42338e610caa1abc17f81c28177004c0ad8049000e1eec264801302b601243dd81d1076e001c25680ed008e00a400c87c5016e0f643db814b0d621a7406d80bb0c7e110c077851081b718843128e250f8102ee02480070026056c3e2879d03a20edc25680ed008e18fc3c2877d0d5a46ac3e3865d0cb21114169885501be0fda05bc0130216376a04ec3b904120b0c3d18a090d1e051c3a04049808e004c003809d016e02ec07983b702b20a442098043095a03b4038806d04d63d0c7b780db009109ae021809900da0a5c7a28f4d1a960b0c21e826b03be075c0ee8f511e723d1c29682f10e06357c7aa8e191ea50bc60128a7b013e06a4696426b80c60a5c0218099011203b40368025250209ac18f8a7b1e8e027c0d48d2d1ca10a5e02180ed109903ce178815901da01c403684df1dfe3bd477b808f087a03cc77c414981da03ca05dc007017602da079c2c3055d02ee20f8290816f02740038159002603b402380c500da0a5c07984d303a202dc2298413084a02ec77d81b50eb211f205dc0c508a6109420981d101da01b41d2804b017611141358a7b0716) (q (ReplayFast.packedGroup 6 0x185c083c543020d34f62a28e248e270edc69e46dd878a124a0a2c63302890a8e2de82a28807188c38942418806153a118c231048200da128c3c310e20942345c6dd0d15100e3558402854f090418d42a3854e1db43a8875b1b360a8c74a4e9f9d3e19025d1c62717453a8e31d8e9fa36a366a51ac36b1469029e05380ba9d1b061c0e24de5895e379232ec4c50ec110ae215865c8f1f00c474646a58a0a1e3a2f1c22506350a9e29b85e3053e0a9c3528e949ae30da46b8474d8e9a2b4274cc36916491bf637e8e958a6e16923a6c36f14b91ad635a874c91730fec20a489b91720da444d48b991722b2a561c10b0901294e529836f15853a360e281c71d13015c09e4e83897a321240fc3f9103d39fe25b8adc9cf7224c8f74e7788d2185a68ec5bd1a3939c61b58a689cd704bc126831a9cc30eec2578e5fa3ce03ba728c5bd0f8d392e1fd881e9c7716f431586589c5b342c44991f69c4b097c2c345638a7a158a70ec5ab10cd38662d585669c2b0eec0774e138b7a1782705c01f006a0f526fdc05504f5370e22d8dc29bf3166412285669be70f1c2b24c99993237526f5c4b1096a12e448a4d039a0618f26f1c62b0cb5377e29c85c90b49326625984b7193137766ee8c328ae315c45738b1b095e2c1a2b8cddf0ae212ec56c4ddf95ba12d457e4ddd8976304a6eac93b1ba7247425789309ba3188c31386251725372e25d88ce9b4b14e42dd85a49aff16f431591d69a1b140c6864d7194520dac5684d6d812602440e447898c361e226b2c3ad081511f61fd847c9a9f47c432c4d4b8cea47ba69ec4590919347644a87809a1b117c262848c9a17170c2f04cdb8cea1e02272c18709c9335e1d9855e999f0eb42044cc982ae12aa3c7c5ad0f1d331e2dc85ea8c6b18d42a28616926f12b449b4cc3a36a18ea2c5c5ab0a7a162c2af4c978c66185a638c0e31ce121a62d58868910b172444292331a5122468e991ee910f34746f447d38fa61d5a440c88106d20dc444848819102221a635c3c3077e31c2358c6b108112fa62e486290cb12e8e17d87771aed2e0e1e18d4095932b245acc36906de2982564ca2d06d62b52544c44908192a1e08788de94af17e42fe858294130444438c8710ead26b629a8625236d0f3e2b38561079e35fa382c4cd0e09263e2338da490f714f431a887a92db0da44b848b986de295a44dc36b144522461b78952910f25341b58964910b14e42e485a28d9b1b34114488186da2202441c373144d22061b98a1690fb0164057487b84ca161a43bc36912dd21d61b88ac890e7039c05748718d9e1202357cd410d5d21be1d9854690d30ecc1d685990abd219e29e858b0ac1217e4b4836d15851ac61d986b0909b08fc15b46b1875a1ac2423d24d0e6d20fe0fb81f1127120e613d834b07091ede1b389668f6b1edc3da469b8d3626c2419c8331922130449c4833897612fc48b453b906614ea41ac501079a35b2419c36906c62e72415c363177d208e0038846902f00cc91f480d81a6374226ec41109ba195c147474186c61d023fdc033004204f23fac36115611fce1b08ab68e572acc1b08ac88e4b1c941b1872a8fcf0da43f2c36317451f7e17d83128fbb11a401b47db86d230d23ecc1110ff11f1e315837d0cb51f16282877f04c235923e1c36712d91e5e31984a0877318941dc881e8da71b4c3cb47c1896212d464a47bf896212d464b47bb8c22181425047b98b8619f20d0c1e301fe06822facb190a121bd4571447b8bea11ea3dbc37106d226da3dac97906da2b4a3d6c37113c51eae3bf863c8f431dfc32046e58f421b923d4c6290b8619623d1c7a319911e961df8ae28f47170c66147a186e20da44dc479f8b7a1724662479d8226044445c47998b7a1724594479188d6185a3c5cd410efd1d8e0898111114d1d6603083d88eab0dc44bf4747a3f612023a0c369175d1cf625884808e6f4b34567473380ba0af2395c36917411c96557836115891c8e29491d10c811c6e2dd8cc68e271e4431f455b8b96156a388c58f0ac11c3e2de867c8e0725dc1b68ad08dfb1ae43cc865a8dcb25ec1b68ad484970f3c12585648da71cac3c046c78c460c448db46c38b8634a2359c5990ac11ac611f85648d5f1dfc8f746a58e46153a350c4af096232822d3c23f057915462d385508d3707cc483469395960db44b846798cf20dc41b489aa8cf325ac1b68ac48ce32aec1b389768cdb0d8c4524669847a0af2321c64306e2199e1b189988cbf16f46ec464395660d9c4b7462186c60dc44ca45db92d60d9c55745d39652172459b45cb86e20d8c4cf45a786d20dc41b1898e8b230b642ec458d8c46189c55345518aa215d61b6836112c515c625784b115cd156e55c836712e915464b28367155114ee56083611555149e4b383671555144627f8e0a89bf18ac3e144d983b219b2269c0dd0e79133e2638d70890703a43904221808a1e8a108c211044111f62de86d288bb18746f94393807e34f2165c2cb0e250e2e07187108707010c1c541f986fa47a20ddc1ed0725034603381f8819f036437e40718116023c6f18ddf011a375496f8dd325d237ac3058603037500a632481a50066489c91f81e50045009e01380d105320094067920324f201bc03682eb052a03c41fe80290c9248fc1ff843d1c3a01c41ab82c303ae008c90d83830729) (ReplayFast.packedGroup 6 0x1bc2534fa585b20ada681c5390b76340a7d1c5bb0bc127c630e89f0828305042764fa19a8235da3c9c01f0f253e7e07083789f3b16cc15e4f698a020f2c24647918f2200da357c3bb0d5d1d2e1ce82c50e9539ce7b483789cb718743248e5a81cb1424739404f809e03927cdc623110d3e5e6f784b519853e566ed84fb09863e2e02f848c9f1316f42d246e78da21d9434b86e724b13e1e2d885669f0b140c24943598b860d627c0c65103893dfe0da81ab1fb93df616782589a7b18cc69e8f27006d3dee6308ba907022d7a211c44508453de616c82989eef3f0481281ad2061224e44985e49eeb0b7c2ec4f7384063dc634c86e89edf187420d4f6d843e0a4a7b5c03b0d213da699182ec9ecf031c22a409b8136231a7b0c01d1ec13d965148f6386c6292a0cbc20b053a065a7b0c03307ad3d7e0f5851e827b014409e4f5d801e1cee00a873a8e23111c29146598a7a1c42192c06700d20c922e2c5af056d142e2e2850b0cb1286e1b88a1a9ea3043c2404f278a86161a781c6250b921962462cf03118a12c44614a8194ee2a0425988c69e0712fc25c8a7492df170c6ec46f98bc21be42a64667935e0d04333896e803338742cc85eb0ace177478182dd04f60d2c00c46b98a6e1aac35c8f510a9d362e2de8f270741202e324880a8b47362c2d14f5b86d215c217fc2c305fd11fe3a882610aa60c4423f4f5980ca494a7abc0e900da07b406a43e3887a0ea41f1414789ea051a6abc5031aad224e449863c9eab05740ad8f5289c71d443ad84e31ea33a54112827d056d3d3e2d785ea9e9b02bc15e4f498b6601dc2b24f35843e0a623f8c15b0fe132e63188cb889d302ac274424b8b6a092a365c5b10d9515d61b48574844303741104f2b89e63cd2773c4f91dcd08de2d98236882f13d420b43a781b20e9a107c10f041d3ca636a868500f2001412b4e638116398a787c1751e4532e6264856c95432d2c1b18aa093130db44c446b38b561aca3e0c7c1190212ec65c4df98a1247a260dc0a3057921ee06485d890d3034c2ec41458c3616ac2cc8145238a090c2b08347066e184430586130c0a3b5418d8e69023e21e2433c091012e10ea431c2111f611ef60a984a68f233c043c84145823214142cc85ab0c36476432a855f0862009a08cc5ab0b32186c08c823f10ce05142b040e581ca02c22c5c5670ac214fc1ea42339836172460e41198b56186c08c85030f7a218c2c582331e1e009c76a42338232186c2d585030465218e2cc88630b56186c77f8ed510d2492a431c5ab10f51ef62d583d11bf11ece3de84bb097e1eca3dec7bd0982218a08cc5ab0232162c2cc861b0abe05163058ed51e5104660a2875f062e04647a08cd29a73160430b4119828a16ac3af84ff0c360462470c37b11c121ee2cc8f28848b07b41c841458b56051430d823388a6031c0738f2a828b16ac2cc814510f63ca20a2c5ab0b32193418b8d390c36114c79480c3018a219c1228233061605127a3c369187926fe1e889be9e8b140c6b681270e9d08de2a082370ac13d0e0e581c701f221fa7a0c05f02792e6e5cd8c6c9e7b0a6479dc0c908a5046676a8cd3038e192408c8f131e650ed623483b49cef18dc73b4f3986c2285279ac51906893cce20680229e43025c7904f3186fa0dec5174f2f870e008c17b83309e5b0ddc5534ee7833a3b9a795c65524e2071a794c4531e0617aa793c375071d3c96030855e9e47078c07f81569e2707948d74027804e071c0e580931e2603e472c805f00463c861d680369e1b3c345dc84b517a53c362588f0c9e3b102429f83ad0ac9290e1b7836314853c6e1b2836314593c6678c90391e36058480f4f199e323ccc0b390809e33056c0ae8f4e8d2b43bc7cc915920ba1a548624f17856e3c5634683a085ef485417b4f13806a00c492a8f11a496008a787c4491b612e6e60783771735375620584f08337066c2774b7596d62dbc2588b748cf7188c33d91ee969f2d3c6ea4bb186f62cf2141cbb10506319a786c4bb17691e4631b87909e171584309853f0a820c6c08f803694cb29a42588a649e130c0c1828036937f0f244df4f01860e3c023afc05b0ebd3c1e193861694e329c454084af14ed3c1624d84970c2d3c0e06485dc9de3119c7784f01861200da77fced50bd63bf690080229d073a0c48884bf18f53a0e25c84b11229000e0348002937f04cc4df4dd5975e0e045b24c99993237547418cbc9df72ec41b18ad4937f26fc18d8303006d2fa63c08e6d0efa0dec1be91ab16962fa45a44ef98c6e11ac18486169def12c45a04c3d9bba308461e84af189d37766ee84b50962305a47dc37711f501ee035807a9deb2e841c08b56969f0df41bd8b4e9b0b05546c24ef38a06072a274c50509d13bc627c84ec9dd70dec3614e618a123982774c0a3038d3b9e23784ee9dbb146c0aa84aa9db32a441c08aa88da71b4c7394ed589fe1952769c5bd23ad3b3e468892d89822b62460c92d096a12e4460492d94ca13044614919925a12d425c8918925b3204260892c9d9718cc2c24879894e21e42504ec78a6e20ba5ccc6230c4e2e62761c27d07f216a275fc5370b453aee6e8863a9ae3189c443474d9ae21d3263ac3c318e93ace0858eb29b131d446c44c75877e31d2637c3c3077e31ba759c09903953abe2e092289d5312fc4674e258c66)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x36d62b983a5088a0faa6d4c39d03a63dca2bdc57b1b8d366605181ca9a9316b46da4c999932249e7418deb098212ec49348ab915622b425888b68e5b3bec1b0872c99d70d8c5d04cdf88be12aa52fca5f06c22932661c5af041d300e5c0836506d62aa25c9cf7b18060ddc5c94cbd971e31641bb8bfa98fb31f45ae8381174d31f61be837b168d2ec67bd837d06f62d225cdcf31146e0ddc52748fb91c223ec48648eb919a0dc445348e191c223aa5a7cb4f17350a1e06f828695030d8451f48c5918a2a024acc79d126505560aa86370949230e4618bb112b204444a64bb1821a043c50e48c39186227c08988ba833713e40cd4b8186d20dbc1b18a38850b0a14476836911952a1e22386ea93c33bb476485731cad25ce02d861b0c3a36a209fc05f027d22c645889e1022225ca470c8e111c51e763ce8a8712f525561ca83a0928b0df45d8492d97022f741bb8c3e8edb18c43b648c986da0d844c847f186d60db44aa47eb806a0f623e6c1330a0635b23d5c7cd06e21eaa3e6c7eb0f991dee2d8877a8fd70dcc3f547d7812202546cc47cb848638723d5c36f0f951dee28083cb10cd169e2d985a68edb13142b646db8b6a46f20d8c1b11fc91b1e22f84c3094d1b1619c86da879f16c41e746a38b62157a350c2650b5e164c13d833d09bb063c15e40778a020f2c03b86ca89b7330c6f44195815616d43b791bd032a499c06982d90a3e3d3c13c84dc88ef02ac2da819d006e4c9c3b744738b663522107c23b056d05ae1e18de882d34b64067415f9192239c08988a28293186c30c82650b3d02fe2c4859e8107136c589406d8ea2154a025c61b009601b423b84730106044405f84b5122e01b4025847708e6020c08880bf096a247c036804b08ee11cc0418111017e188c23f87aa817f186430e8dd30c3224ec05f81490c36187422483d31d6a179c75c41498c32252c2dc86190c9e17ac2c989450b92251a05fc6191296186c4a08083129211fc3b685e10b7a251a042c42501ce1152041cfab0c3e01be25a84b9119d01b602586190c3a187c03688d1125a2c1a036c06d0096186430e806f126212ec488406f8c3201b430e84bd097e3212036c06d0c3a012c30c8cbd124e1304741406d80da012c085861d00de020c495861d06de230c0428cd2815b0da448040858c3a244430d8929014602ac49083d3077a3ad42c98454810701b4025810b02d205ac7d98651039501be036804b0216186430e806f126205a40b58fb480df01b4025861b0c3a020c2608c7d00de321a041c61d0c4a186c3278929122224cc29a878106de1dfc46191b70ea2089441782bd01562482037c5350d8d01b6025861d0c3201b4037808302260802041c06f0c3e186410788a080df186430f84b90222043c4bc406d8096187430f8fa900da0dc4767406d9f52187445584c11379012e1a5804b010601b430e861b07b20eb40ac827904de05dc7648ed71d16383c72b8dc9011e10f40a4406d8096020c042806f02b212b413c827302ee3ad47458e0f1c6a372407180ed0fe21aa494385cd08aa29ec35186c50a42104c110877b19d635d40d480ad010a01b42fc864f0bfe09e40bb8e8b056e383c252839d1d4207b4436407f85a20b0c747404b8fae057c037804b02b2186c30c838300fe19fc38c926f0d42167c13882750ad202fc7248e271cfa337610483e98586095a05fc2f107d20f9c72280bf17d3005412b46a18c3a187c75a847717d10e0e2568fb70421057e025861d0c360f4c2188413076e05640af83f10d4238046b3868114f60e0a0afc61d0c360f4c218841f0826056403f867f0d021c6453d8cdd0706057a66ecd6707c635aa350c61b0c3a01fc03c83f101b23a9c3508d6697d32b641b48c128faf2fa43eb8d1500de186c30c8d3b0b3e15a41388d191a3e0b0c10482570db21c2c6938d2b1f6e0bc23ebcbe91a2a01bc30d86191a76167c2b4861d07a6104c1388d191a3e0b0c10482570da21b6453d870b0442340402d87d71a552fa613a8d3a8faf186c30e87d707da1a8469347d78c36187417883e71a4e0e8c1ec404b8c36187401e80430096349c68086a188620f4a119c43119b9057e70083e31c0902760ee87c880df0d2c7a386a1095a1944037815f0466035404e85308467194428d853082bf12b43eb409d9e8e141c35084ad0216186430f80cd013a16e4119815f0f6908ce28c851b1f02489422485e71f4a06120afc61d0c3e08cc33c861b0c3a187c23b84b50226057c5748f9b15c508ce30f8233096a14ea119c61d0da6279a04ec64f1e8e1464544810b0ca2146c25685eb19be48940e2861d0c3611241e98593067a141c04e8fb71fae1b4c5f482329faf186430e861f190a2b9c08989ca9d5719440f685308d1317e42ff84a4813b3d1c0ac861d1fae3edc64384771d563a9c1f182790e16349c73c868901393f5e30d861d08920f4a7dbcfb71d4e0fc413c8d269f6f0fb41f982791a55337e13c81848faf17e42ff84a702a21f5a350c44f1e8d089e30f86190c3a15c430d8a71044e32fc3508cde9e8f187c30c861d0ae20d2c7a34fb599a63ece0c78d109f5f17e42ff8177094d3e9603786510c9e14c46698faf009e17ac1398fa49f5f03540f38f809f57186430f88dd096e2b9a7d4c6190c3a187c5838931021a27927d3c9e5022225e2037c5f90bfe) (ReplayFast.packedGroup 6 0x2fa47e98fc51f7a3dec2f381af058609e413a8eef1f7e00fc10480691f9e05b44818379063a19fc343926f24fe095c0ed81a70ad23f1c3b482c91f8501a601f82c31f7a3dec2f3801308ae14842968fd11f0207540348fb90f4e1c743308fc7011606a46968fba80d3179c0348013035e35146a1817b02ae03ac19384971f8615ec16441ef85da0dcc0ff41a782da069c1b98a8a83b70b7c16c8fc71f860a7c0d341d787e23f2a0cbc5691aca0bc2075c08d002606bc24c81571fa20c747c081d50ffd023e22a84fd08ad01ee10c82db053100ae1ce8204804b3ef47778fc500563f0403d8eef004a0b2a03dcfbd1dde00ac7e081af004a4882015c025035e1bfc3d3831d072a3f1a012c2dd05be3f043d38fc6802700cc7e580131f760094221843d1fa23f34275923e804b065c7dc820301d6009401581af00f6095406a80e91f7a3f147778161055d01ee03d8fc11f96065c7dc8203011e0d740eb8fd50ae6096c7e382d71f8607bc36c870b1abe36d47e691c11f91075e03d8fc1032e3ee410180eb05be0b647e38fc303ba0c7c38a408f80f63f040eb8fd100263eec0cb8fb9040603ac2758fcd011e0d7413b8fd505be3f1c0ee81da84ef0d740098fbb03ae3f442758fcd09ae01ec7e08fcb032e3ee4101857304b610147e385a105ae3f0a03dc07b05aa3f0c04682031f8a3dec0cb8fb900ce0b6c7e381dd255a4a1c0758fbd0e023d1a03dc6e3032e3ee4012802b035e3ef406a81d101d23bbc0b081d71fa2004c7dd8fcb032e3ee410180eb10aa01ec04783ef1f9a3f2427591c083af075c3a48fc083af075c7e242558062023416941d783ae0bd2106c5730331075e7bd81971f72077c7e58203006206642b98fd503ae02347bc8fc283af065c7dc820303be03ac798885483331c247ae83ea8027065c7dc87491f82066418f8fc7063a3f1400982c083333f1400987491f823f2c0cb8fb903323f1c0eb8dd31dde1bfc7de41d79f8a3dec13b419980261d247e081971f72009401581af01aa03a477787a71f79004e7bd80131faa1d247e081971f72075c7e5820301d600cc16f82d91f8e3f0c18f835b041a066413b40138e923f040cb8fb903ae3f2c1018573088a004c7e28f7b07ca0c7c12a8fc680271b8c7e584450e923f042b981971f72075c04580670406173c34f92370e16004a1f2cfcb088a065c7dc81d70406022c3a48fc10ae61c9a1aecf7b1f8909de0cb8fb90116075c075820304ed0b2e0b0857c858306bc1ca425d83a23ef212ac2d71f8a3f0c7bd8856841b1aec3b2820d03b30c7c12a41979f96076412e8fd505ba3f0416082d91f863f147e982df1f8e1a0c18e80ff1f760d6c7bd82751f7e0ad414e8b9b032d0b060ec825d1faa0b747e0806901fe3eec16f8fc705b23f0c1ad8fc51ef60b2c045820301d600cc368876524d20664956425d9f8a09747e080ff1f76076416d8fc705aa3f0c1ad82c1073a3ef2160cf7b032e09b212ecf7b05823f4422382cb00d203fc7dd808b04060d72009c25d00250b067ab8f7b05820bd67028eee85830b2c03480ff1f76022c10192ad1f960b041f242cb81fe3eec0e78fbc85830fc4724425d802a0faa0ecc1af03b23f1c0a9839483b30bd412e86e301fe3eec1608fc100620b2c2b48fcb05a6076410180eb00660d6c42b8199833210f426b923f1f990b2e019857f0dc603fc7dd808b040607641608fc100d20404081802b004a06bc06a849f0b9e1b84075803105323f0c10684d906e60b2a24fc49f1fa210fc6a98fcc893f35146a18fcb093e10f47e6449f8bae1134701849f0c2d0bd62bf820305823f0437186e90daa00c47de8fc5073a0bd42ef85d70ad207bc16946e3804a00ac0d792b28aff009401581af25663f5407f8fbb03b20b047e080690116080c7ab835da55a4a947e585730e760faa160c32d05810b4e14c8fc28583040c08080310582099a136cfd304da3efa160cd431a8a18cc30b85791fa5080e15f803105323f0c1608fc483d315fc69c41af9fa606bc13c8eee835f3f2c0d78fc703ca3eec04581ed1fa207a47dc8f730e923f040e6844300063f120d7cfc5035e22247dc8fbd01be078c7dd808b03d63f447e981cd018e0e7410182050a42115c3a48fc1059e01a40e685df0bce0e2c7ea8a870dc5080e4448fb91f7a037c0f18fbb011607ac7e887491f820b3c03481cd0d823e0437541af91123ee47de80df03c63eec04581eb1fa21d247e082cf1fa601a40e680c705a63f542f384570a423f2c221835d0d323f141ce81af0405222679887491f82073473988889ee707a47b94f8188863f2a7bdc0e31f790bc61788fc885a73ef47e982d317d309c47e042d39eae05847dc8fcb01be073403281e91f8e0b4c0f18fbb01164ab43b292a51ef62fa41f54f7b8ae63f2a7b9cf311f713d5e2228fca9e8f09bc7774f3182c23ef2739c0e11f891d261388fd28afb3bbc7e3839d058a037c1348fbf1ce60a6c14e857d1f85096e0ee8067063e1d2495682770eca004412d4749801600343a44efb82b205840ab8fb88ed30b0414e87691ce53a3e1f8852d1f9d3a0e0d4819e90231d4c4084e4989323f3a702c2791fa5374e2218dd31fa1215e04688569bd712647dc43e58ae61114952876507ca00540094d65883e35926e9c43d1f9a025c7ab4dc782ee05ec77783f11f9d)) (q (ReplayFast.packedGroup 6 0xd84567821909470d345984219843213fc2ad42198ab62ccc10c8531095a47bc3c286ad094618e45718145163e112457a83bd0d5e0fdc58180091edd128e2d7843a83471304571418d92ea19240d18ab9031a2c3a24fc4c30a61086610c8519161d08662248af515c6086458183bb093e127459880ef0d9e1e1c8f78b328433187424f852d089e086422f8f950ab6355c1c2840f0835127e571849d1662130425a88d91606478c2ad449d8b3a32e218fc0e3063d086659985ab163e16bc51385ad15ea194c28c851b15c61274598849f089e0dcc4ba821909462c0c25a86ae8947381c3b0449f895a130c3578b02893b17a465c443b944e0d9455c44238b6621321f3c0610fd6093a1f2c3e519ea172467d43e58b7a170c67843e399f233fc2dd8cfc878f13dc2d88407078e10ea044c08900ca036474d43cf84120aa406e80450dcd0f360ea81d30805066e28e819a8763151414c438b8b7a36246f4414d8b8605321bcc50109190bc624482f086bb118426185191e562f84251435b8a7a325a197c3631431099e25380f710f107ae16d826680c7117c3b0848d00be0f5c01983b1075a128425381eb02e633dc0ab806300461172185c3631499087617e877683d309942c081e9043a0c2a18fcda90715091616f81ed247a091217fcb3506c6302a122c2df04890bd60b0876685c7043408889aa83cf079c4a9836112a1079e1b582e2834b0dcc1b38a4c833f067c0d281e709d90bc602f87fb07b10b5e01880351c160f3c1ec42d595be0b4e56b83c315b10b36097811f020d0b2e02f882c858322c4160810f0226235a160c92b021a2c02143c5bd1d2909de1bb8381184509b61f782cd07c503f607e87dc84bb16bc72d4141828236ea12dcd690492031212cc05710e5095602b80ae843705fc24142198b5e3522106c7510dde17cc2a742038b5e19a20ffcf09063507be1e1854c816f0f3405b41db8a86160a0ecc5b50579075e5db8361182906be0198021026d069e0d3810f022225da0d3c9e3021a2c120cbc1e7235d053e2d785b508a9053629a86f8822b117c7b440eb860a047c6bc40d1a4ea0e42062c5b30ac902e601f880280d30edc1fc84e8804b0d9455940158b6608fc32c40138852333a008c0e303ad003e47088fb06fa0e04476400d836a1d2a005c31f01a249147be4003884a36c4010840a800300047e282c700d100060008fcb001e3ee47028445004900060078fb91c0a3bbc798801100023f0400181ef01ae3814777806500261af2001c08d25be3f0a000c00f1f7238147778f31001e3ee40f780d71c0a3bbc7e2800b072e000434286870d3249fc7de82ed03a20dcc143400183de035c7028eef00f2004400080028017002c0078fb9001a09740014011801e3a72001cfc5001e3ee470280031ddd00360078fb903de035c7028eef011a022c05c8fc31f760454921400b83de035c7028eef00ca003c7dc8fc703ba002c9568765250e00347e0831f03b200440a7400d9c0a3bbc0068013807e09b2006c015001e3ee47e381dd1c0a3bbc03281ef01ae002c00981af03b61af2005c0151f8e003c7dc8001001a002c7df80c50cfe49bc0ec82691f8103160f780d71c0a3bbc00981af03b601e2005cfbd1c0a3bbc005800f1f7207bc06b81610e0d00567e38fc5002a022c7dd800b063a003c7dc8e051dde004c0d78fbd073a3a0c42e4015863a003c7dc81dd03de035c7028eef00ca1bac95686c1250e003c7dc81dd1c0a3bbc00981af1f7a3f14337839d1f763a0c143400f9f963f140a68fc10586031433f871924de003c1068257002a0f9a007c0c50cfe3f140a68fc10586381477783f11f9e083424c800f1fa103167028eef03de035c00981af018a055c0ac8dc7263903167028eef1f8a05347e081ef01ae031406180131a8a350c31b81971fa2127424c8fcf07e203ac03e931d1f7e0104101821510223f220cbc2c30886069c0f780d703fd053600981af029a0cb40ab414d9f9605640f780d71c0a3bbc0a6867f06f209b20a6c1591f8a07bc06b8e051dde1c646e3826907c63efc7e68379032e0532007c4430e3207bc06b8e051dde01941f5800f034e1baa101c013035e0564193815683df3f2c0f787491f8208347e282c31c0a3bbc7bd829707e23f3c10182191f7212640d38fd084330974101420d8ae601a2101c20303df10f42218fcd03de3f42101cfc50e923f041618f7b03ff083403441ef9c0a3bbc0ff83ef1d1e07ba0ffcfc50e923f041618e051dde3dec211806980d23f52012c0251fa907be7e4841f08a5023e22a808f0c0d076e77d8fbc83af0b1c95641a783aa3ef20a6c2691f7e1a1c93f81a71f8e05347dc832d03ad053633f81a71f8e09a47df868724fe498c0ee81d7063a05320ebc50f1f860b947de41a7819209a47df80d7035e0ca428787691f8503ae01f80d700f902f610d832f04cd01a67e985e71f8a01a406482711f8209d40758fcf017a175a075c0e91dde3efc0648fbd0bce03ac7e581a70ad2175a0ddc17b02ae125c24d8f06834f08241618f7b002606bc12b926f0cfe0de40b08efb1f720cac7e381d3033103ae7c08fd1004a37aa05ecfd31f9615a403480e91dde3f141388fc105863ef47bd816d03ae4c7479482ff0cfe1a1c34c80bd1f0249bc93f81ef1fa209641cb839d063a06ec7e340699fa6) (q (ReplayFast.packedGroup 6 0x13945e14b31831e09ea3c5c1e50389001e003878a88df001c237446d800e11b208ec0070239128e00384a28463001c11842ed800e0bb221dc007087507fe00381fe84b7001c12d42d7800e0b5a07ec00701f9041e0038106965f001c71242cd800e0b32593c0071ad12c7e0038d3c9633001c7854b13800e3c82587c0071e1126fe00389be9607001c7804289800e0a2206ac00701a900de003803695cf001c8d249cb93960dc45734af59b362b8e11281d8959f0f0c48749a786da271a3f8c7f1134e0dcc5284ac192ce269c1b88ac092cf0da41b68966957330841b689ca93770f0c4dd48b5901622d2545c36106ce269a543c361184129a613e876e83df17b431381ef16d129361a08ae6947f04943ae4a278be207ba3e9c3c306b217b42f787d30a9928665c18d76937312e446b495992b226424d5cf0d178526361a588ee92eb0d9c4e544e586c62b9a0e4c0ab09d207241fc84e492bf0da456f432f86ca0cba4aec36f1555041608281c48f6f0d8c3db495986e22aaa4a9ca330db62602495c34311dd240e2da80ab057519a62d7866891f70d8c56c48e18696326246cc3fb0b7614e42d148d797061e8245ac36315bd22c6458836506c22942458ca3b06d62e7244ac895176922464488bba912b0d84609489186c23062444c36315b5220e6428c75194121b61e18c1286f30f141bc48118cea18ea17ac03f05e90a0612482bc800f204400383410501217e28385449047208c18d485d8266356c30a8f8490af04cc6ad8615091d215602180a0909b0c6c30a81c2905f04cc7c2482789ea369a411c615092520562d989f0902708ec6ad457b8c4a16ec2bd41d981560762408c823000e0d84413480b8b5e364a401c95d06e228a23ffc3e322f11fae16c8f6c8b7f16fc2f047dd8a0612522d0d17922e616848a047b9a5be0ada3d3c2d515fe0eec57847a586c628fa3cecce30f7e32ea3c8c5b11be906b68719003035a4302237c637094e2164306861508dd1e2e8d2849288df39dc3c8411d823a1242236c6490c2e11bc23680368b4b18f43bf875b0af60a742d247698c4a340a36cc85f06d21b623b3c36706c625e23a4c371164105760ae80888dc7031c22b407380e61b8c4d2473ba35246b43e34737a3ee345c6d24727896a12c45344113834e22d408988da834b06944d1836512bd0f9601e80df02ce01e21f1c3e507c508c630a846308ca08c46ad4719878621c40f747158c12184c2c2470b847e0312384c535105d1c1e38487071cfe2bf2384c8cf11a612bc4684707897a12cc56c470184424a2c95e46ff928a2f1228dc23f1c3208cc15e41558a360552375c79d12b2279c0868b088213054c08440738dc601ca176c22f047a00da102c0e305da3dc410246e38dc61bac4dc46f9862e04fa375c38112fd106622f84188dd31ba47d3810f021a2c1a374c931116e044c46e437b86fa0dec54746e79e5a2afa371c37b06ee2632370d03d1eaa420a36ec1fd03e2266236cc37113511b0663e8cbc8d7b2e9c1b6899a8d771824300860f0c2a3cd2338c67106c60dc44d046af89762a4a341c6130c12183c30a821f25be3de42c2419f833e13c2337c363162504ae30e8e32823b047409580368cd316742f546618766354a00cc5ab003119663e68f448c6b10f473346078b6a202a0edc63303b505fe0bf87208beb0a6c60145f38a021b722f4c6331e4d178e27a8d608baf117c7ca41e383c64892119c0e70465173e2d78f168427084c79e45838b5e0af22bfc6371db915f61838634894701748f6447782fa120a214c05b075a10a41eb443b83ca21b21cfc5e30aa50d661e184b11f4108661cf87228373192471441b38f161902024c0490e6d06562628062823316bc4f8404988760d345988359032a25d408c8b3300922c3c2338ef1080e14142778813102a16d4055866908ed012631180490be9068e1c087b88233012408c8450832b06a42ad4119809210ec2d78ae302322c0c12e8195081a156c4f8802324ce063605184528233128c10c8119163e373c3d04119843210ec08c877f23ee068a08cc6390432098439a8119031a2bd208cc2610de2104c1dd841d090206e408c8974831b2ccc30d8049163205144ba818d09ee2c3c6e181b31bad0656024843b0c3a140412e818d032a2cca10cc049163212ec25e821916610d66283835889c33d3c2dc8d4e86b32b8c0248b19166612ec448434f8a7a38842c182dd0bb108661a788d88093138459880490a0e08645978cb90b2a2ccc1ac8b2689c31384599457b912a18f2270c0490a0e39b41ba8ab906f60e8456744d988b6375c270810b1d1913260ac82f08347005459340498346130c5818049163e2ccc0d184ad09922cc48f784d90efd01265998219165e132459881a3095a38b4593853d23de1e1433b85e10b72163c02444d98f4a3502264c4c903474b3456784a309b2236410c8b2f166615ec59381a31c5915ee26c854512ea2ccc2bd88d912ea188c2be8b1f0afe18740c6845f091a070c02f8581835e0f5a2bfc62312ea2364581813b0972043c8f78d9d23fa06343bf85f115ea1d440f7457d89f613cc5818b0f0972116c08791fc8af70054441454589fe14c22a1c5c32415136626c84cb0a61136626c834b159d13ae25a8e1489b313fc1b68974831b06344ba83730caa16d451342199572) (ReplayFast.packedGroup 6 0x7ee15191ef0efa46ac16882d5070207ec1928df905ce222412e832e85cf0e048f7877d235637e426f85070efe1bc4281813305ce1924230825d06ca178c095849314c60fe41db841485cf188c646853705ce0872192d1ef0c461dfc64a8537043a0b9c190c36315b90b9e22c85030266124c1db84da85ab0a8c8f7877d23562ee45df83410c46257412e8bb70a123c0c270859317790b4659e82d104ba0d9451942d196de188c5b681df8a1247520c3c1d70322238401c819103ae061c15182d50696077a0fdc38123de1df48d58c911bf2322c32484f906ca22d453541df870219f417e867b0286137c28391ef0f0e1b5c3be91ab0efe098426a834303be13e428283451bf214a463c891318de056c24041df89aa137c1c0867d088e47bc3be86f30c4e0bf419082d10cf6077c283832523560e5c2ef835f05ce0ddc6fc891310c20d941b181fb14ce2b6c17985af1d0e364a1bbcc7b122a32240ad87f886bf13541c0867d05fa19ec0a184df0a0e47bc3c386d70efe14a41a2c627192a14dc2e4821d1926116431984a486870e046488df90686322a16ac19103ae061c15183a106ea0d2c5dc91ef0efa46ac2018df90a0e0d0c5db418783ae06440c382d4868713e4173c2e706890b565bb8b7516de100c283850916da13e41a2834b05cd075e0c881d70546061c1af84030a0e130c2a241d7832200e40eb82a306860e0416a835f895a07ba16ac449068223ec8f7877f04c21bc41b182d515ae03bc56d841507f22a121a1cbbb176a0d0c25c898c868713fc8f7877f0de209842248bb307861074759848085472f141a0836315d1075e0c88b3d06c6075a106c7cd0461064601c820d0321070e09987cd0462070a106c8b10a762564307881283230834151819106860d8429d8c3d182e137c2838509182a13e41a2834705cd0d0e01c838d09fe22c429d880b0c920c8e5448022832300e41c68277054606444d58bb90806141c2848bb709f20d1417383470a750b9e26a8f230951064629d84ff11622efc2d78d930c06182c011828f07f222145de91b125be0642151cbc506c2308a145c0ab0a0a071a106cb5306c22cf201cc03901732f0c1b08363149a308201cc039017211920a3c1f30a5102e601c8341151500e610680b900720cbc0a3836315d22b941c082a3095a07bc1458add024e3aa2151c3810545051e01c853b041a2f045e28187028d0a2e24a80ab1de5061e1ba83a0828f1e043be91ab0c4e0ac45df40398172140c106862702660c8c1a1837706c20d9401c84ad05cd00e601c8341183d00e61c082fd0f9a04cc18691ef0cfa100c387877f0efa171c28387510dee46ac26c854b08c2051c2f18f85030e0eb41db835f0aa60e7c105828b161e1b7c01c86cc8a970d0460a44d99bf221ac1a08c1686ef02e410683230686189c5e08377095a208c1a0827686ef04cc28182e790ae1f7411282e6868704cc2818c9f17760e043b084ad11290c8e5e283610682308a106cb3d06c20d8c5a981d786822a4a05cc0b9166602e40eb87b706c62ba45728a9307020834151c70f0091083625681ef0ae1075e05c832f17762ed45e08b3d15562f14315837105f61e044c8877f0efa075c5db820d095a0a8c786420d8eb628646a08bb3076e13a41fc8bbf0b7a3afa0ebc73508b619ac23f854b076e0f0c1068323176502e60eb897503ae1bfc26c80b906860d9c4de89c906ee12b425889c109e6344a1bbc3810e1e271a1a1ca8b17762ed44c8877711ae0dcc5d9860714750be62de86b883af075c5e1836106823082151c5190a89075e05c82a306c20ddc256834303ae0be41c081ef068e32620ebcc3d10be075a1a1cc87184612e41a1891e86ef0d94448890f06ee2dac64183810e1e32021bbc62306ca192430f8a1906ee247453786db18e524761c091ef0efe35041b286490c3e1c3c63586db14d90dde0d4864912a60dda487cc9f16e20e0444ac70f193922466518c8714e6235c3038c7685472eec5da82a309723c34477885f824a2a140428cd285472cf43138bc5178247bc50c877f17661d445df82a315ea28ea411c70f177d1dde5da84b9125513f627e8e0c8dff2f141b389cc89b3300c59e447596d612e447243238216072217ccb6b09720d0c47241ef90be39b205cc3410171072628281c881732a2c05c834703af22540eb84b9150d075e41188fc817322c413b838d017245d41a384d509fe08ec8858891112a2a1c32081d70efe042c3a88d410636152c23a82f90eee072c05581ee817309dc1c683230171075e320877f04c2375c0eb43238b3e0d1c138827509aa09dc458889103b21bfc44a8a870c821dfc3be82610e6a1bcc1bb86270646042c3fc8c6f1a810c8e31384ff0c660c6c30a82f90c260c8c0a184ab2362141c64384d9191d0dde5b588d716d109de1bb827716a502e62cf827104f209d42b4915322463e4488482c30412038405c427786ee09dc5ce46ff9222243c48b43778dfe0ddc4a28b76921f247446b890e92eb25d45e14c0386ce2602197c32f12b92fa622680d492b322c408c8a8a90470d8447744658f6e2562173c3b71a41091e22f8b2e846b124c411846508c6091c11a8036835b0b9c0d64a8b91922a2c5ce48cf86c6233a24ac503091e125423183d717c3016c0e54b9b9e260e824aec95d14752a1e5438bc29667)))) (q (q (ReplayFast.packedGroup 6 0x1b7401c88f51bd2005431c818715ea24b2405c6dd007208ec32c8813026a298c22847d586c223d46f4872397d635cc47946dd914a267c00a86bd00720cdc11d8a8b098211a456b8adb237e189c3bf87850f0e136c3ad86d7077a349453985b50cbe298c8d3465f8cee130414d85bf0dea1ae42f2852903aa170407181f30faa4872234c8a509820db41b086dd0e46266201cc3370476005431c8a6315c223b4234880b00720d845498a8916ae197c61f480b8c72202c01cc4b50071202e31c88f1098200e2234c8ed15c208ec5318337002a202c5238b5d18aa189c8d4877d235611a2523c337148e1dfc31d91ef0c4e2d9a405c8ed15c208ec5318337002a0d84320877f0efa46ac56f8bf5168e2fdc313880a95bf0cdc523c015148e2b7631c8ade948f2a4c5238a8891db2b841358add09722296476836d06c2229256ec26b002a1af419b86390c822b743bf4ae1866e28c63198ddb08be130c13348a7914e0dcc45f497f92fe0dcc5184adf9b9e00e247ac36117da35cc47a4add9b9e061a56dcb3b06ce25fa476c8a706ce23b256bc9af06ce2e924dfc7cd137d296e56b8a5b06ca2eaa56bc36b06c229223c8c58f0f212ade2d8856095272f5c1b08c3894e729cc5cf83671351267e4cf8bab06ce26ca544cbd906c230ea523ca89187e291c5ab4a8986c22f7439d8b40950f18ec3bf875109b6373c763892d06c23092405c6c108d20ac44054a638b26298a4cfc36d06c2267a539c36d06c2264a537c5af1edd29b68b78f9307de45aa535c6330c26162230ac0a9057904d630a831502690506205814094cf017c1ed4047808e095a490c3bf077a2482531c5af14c313743dc434f9c3a18cc1a74a59896a1304499492d877e0ef45e3482d8c3e117c6ed85d702462cba165c92d1dea0df41b08b40854f187c16582a710591e7631c879c94ab12d4260892e949b19246df8467165d04d62f98303026a02dc5874a478c4e291631d8a3b8f0a19dc70944698d8211a250ecb0506c62f623d2c7a5143a0d9455747a586de1e920e4c3b70391215e28181c48d7b215c35e426384c6176242bc36110ad1cee2de873a946f01245668e511659093604c841c825b04b46ed4239826621747c2824d047128ce6748ce519da28be2e4873a833714640cd4a29833a3caa2e9c5d30091289658b84b115fd288e3f98acc8b0b161455a4a1586c60da45d4449f8c4e18945c54203814a080a24ac495093d1ee63dc827a93ff007c1178f4c90cb2ec45c941b19eee3dfc0d890b88ff31fe443249dd86e22cb24e6cb5f06da261a38fcf1b0e3d26064c0836506c6284a141c28314c1066e0cd84671dce332207ec347139a0c6c09780fd04cd273630a830510f127264a284a892ab03240638954938f271c1b58361145d271e59d8365146117d65c085f51e72285a4e2ca5506ca2e824e0c4b913b926ae1e18c30934316bc661823b0a1e0af413d8347031d266e28c81d69123224415b451b8b5e146a4c6c98d08a508e611c8ae6932316d453c498f95460d8c5a6498d81ce0ae2123c61d048d258e1b78a368f6f117c27a84ed09e21edc28e8b7a921f2d741b08b4691af235c1b0836b1495235e52e836517590e5643483948f23090c3c8474786fa0ac2188c3110e8d200e401890f11ad13ce279819e92a325441b2836706c625324a8c963142a0dc44a8496386e60dbc4b14981951e0dbc5174975a5be09ea4b6ca9d06c62d1a4aec67d0741256661a84b51831208e8f9836b1045254e31c8186928b0d8c1b78a44842f085c3e4458586c22b2a083c1070b0924ae19e84d486530ca413d491d88d61ef248ac32d04f5244e19c8b80921f0c341b7880291f728941b28ab691df0dbc1b18a4688f711ec470ca2906ca2aea46bc37312ed11ee1b78f62862718fc3bf82610dde11ec18942818b660a02467c53f0a8204d23cec4bb0f3922d622f84c302a91ef631b87bc912b0af4440489190fa0ae233ec375198e19f208ac4c70229222606d85af0c922a2477f445989b21162442cacd06c62ea2432ca5906ca2ea2430d1dd1df1217e1b688ae90af0d9c4d8482386ca2e9a405c36117f51fe61b0836b148d1f76279865481630074058419b88ce066a0a0c46109ea05023edc61d0c2e193424747b78c3a192423086168bc71ddc01b449186c22aba0f3c1e706da0dcc1b38a38826b04d42f143df87be12423bbcf8b091d077e31181de8833175c26183d708311d260308dfa8dff0dc44da46f386c62682366c6cd0dbf0da41b08aba8d9b2eb41b18ad08cf72b7c1b18bba8c0f14644c745e3824600da201c40312e20d8c4cd454b86c62fea272c495136113861b4869289bf1f6c57f44d986d20d8455a40078242001a254cab506ca288a22cc459174d127e4b689b0892b0db41b88aca88d3314c1588c5888b30d8c565440386ce0dc455a439f86c62fda1bbc74913fd0d7e5a9836915250b9e1738b52868b03f464b434388d22cba192c9c506e22b82190c3c3110d0b9e1b6898085ab061c5e18191068213920c8ca87030f0b540c3836703210b5601c818713220d043db42d1876e07ee261841883af13ec24f419186e20d045554187951600e60c8803903ae061c0fd84ad05a212fc16a82e7024e355c24a860d02550b9e28184bf095a1d8409988ce85ab478c47742d197720c84151c50310c9) (q (ReplayFast.packedGroup 6 0x231456d864105061dfc3a8836d130622c44c2428381d603f411c8adb007223141b68469130908e607580fd105e1d5454840fd81fa23b401c80eb1ba23aec3c2867704720d845a48b4d0b76204211ccb631c262d9a07ec0eb11da03f44e381a78c3e08ec06d864903b20e3479940fd81d6271c14181a701d623b401c8639047603f411c8361168e2d045a28b49169a1a0c3c88b3e84732d8c5af86250e6e08e413e8902850703ac4e381a701d623b401c823b118a16bc0ec8dd11d761dfc4878a8709c508e65ad8b5716ba0d645aa41a781d623b410683b7047219043bf87870ea21b5c6f48b5d11d235cc5c241a395220d8c59d40eb834603ac0d386270c761df48d5828300720d846048c051d4a2ff20d1c1a701d6318c141803918b6319c0d18baa850703ac02480eb2499069e0758a5b034e03ac4cf41a7834e189c07586390cbe0a0c01c823b03b20d842388bd717ea28645e54471841a0edc5fa801717f90a0e0d380eb25a1069e075899f01d6069c01c8846834f03ac31c865f18a6189c31d877f0ea2316c29a88ed047607646168b830a9a202c61c40eb834e03ac0f341a7834e23b4141836101d60db401c88530e762692141c47111da189c0d3863b0efe1d6c07585b30072469c4678da50db9069e07588ed08e200e446281e68227044c0d3892e81d711c42b1828311da00e407580390b0903ae313863b0efe1d6c13086f10c720d8407e80eb048616cc2bd873b050207641078099014a09f412d8da5076e107465a457b81d608e42bd8281014a096c1db8dad01de2a145f2457b999a28bc662429f8ba61f1c59b42838ac611c447680390e1e235c3fc87370af60a0c14f896f14711c3e11c86270c761e1433b877f0eb6098431c80fd0e1e03ac2d982390502083c052827d04b60edc6d680ef150a31146d28c4281fb08e426a8243113e09e414080fd081e182423981c11af103f607585b30fae08e4121828103b2029412d8e0b01f91c3e61d8fa3186d1b7663088650e1d158e23885990b56158c8d4877f04c21f5412191c50d660edc3098ac30635158e23886390cbe1b743ea82390ac51b7623885ab0b321f5412182390d66212c36e47d58c7211c42fa865f8b3208fc44f835288e311c4478882285fb0bf4554458586c20dac3fc8a2f149d11c652391a90f0a19dc4788585007211c4519873b1f46339a238c585047600e44788a470cbe11c41b689fb145e2802238ca650b5e0af40c7861f23521e1c36b877f0ea211c40ec83d314c60eec1cd8ed50fa929966518a2f1935298e6598a2f195d16164788a4706d21612523c8f108b200e462886270c761df48d58c590b921b0469449f38c4e26fe7cb895293432864496cf97182123c632f86270c761dfc3a888b19bde254a32fc65f0b7e197c13588ed0cbe00e447889a111620d845ea48b1a3521dfc3ad862709b622c41b0892c934331fc5178c8691e308ec3138c350a6e18ec3bf87510eb637a41db89be8cbf23b432f81e70c4e197c31d877f0ea208341db8de91045197e47886bd0cbe189c31d87870dae1dfc3a8820d10d60edc3ea48f18cbe189c31d84698efe1d446f483b703f60834234895290a728445178a048cbf189c31d87850cee00e432f8c5110a61a6c7d18c5490a7189c31d88530f0e1b5c624834f0a51214e429823b0c3e140c6ad8c190c1e04d461588f10fee268232fc63b0efe1d446f483b703f608343ad8d250f0e1b5c3c280390c3e2b5c54588a51d8e29cc28085b50cbe469c66189a10d7209f42dc8d0f07f21fdc4e2c189004526fe32c894f984a3b1c60948f59d8e1b62478c7850cee1dfc3a88ec718aa17842de8c5891db18e41a946ff8dfe2b42467c27d041d23162cc89a089c72dcc5b884e30b922dda44fc80f0b66158436ec613113d137e26f83690dba2b62458cea30a6e136c457c225076e196244fce6b1631214630f8ed4909f166470c483f86da0dac4a7482f86d20db44b0480b876e0836106882e8fa70db41b5889e8473090c11c479194d21da2393c6cb0ef6233c03b469b8b5e08ec15e8f6f071a48ec011434f869e20fc34d8c488a37166428d468389621f4a16bc6010d0500b601682d6847326fc3e68238804f193401345f388c617ca1e7c2c3079d0e9e01d83a6832b18c40ca426d808209b216bc01f05ad08c61188a7084b7203c12d46dd8a6e37a46cd8ec71f2e0edc1128aeb0cb3240c76184e8869f26c445781fd13e508c65328727097629d201cc3470c7200e41a78231095a079c15188c50b7e0dac1b284b1174908c619b8039138e189c01c834f0dba296c11885bf11623e5c41182430f2238742284231866e19640998231138e3e1431383b709b6208c12189be869f00e41a786dd10d61e86460836b0e471c8c25c84b511f91c8e48084c118251b7601c81e6869f00e452d834f044a090c74f8822869f00e40f3886b0b7e0cdc4e386270c761dfc36e88230b1e0d3a36ec3370a922b722dfc9c50ac70dac54041878b1e158a01cc6390072202c64c8039066e08ec00a87230dba312400a8b5d120e46fc3c386d70f0a19dc3138c53109e214414d8639030e298c62a85bf0dea17842f2852903aa3aba36ec72310161b7419b80150c72061c3d087511b9e2a4c7638af518491c8e01c801506c219043c386d70e460cdc1b086410f0e1b5c3bf87511016) (ReplayFast.packedGroup 6 0x189c31e877f0ea2366c22c404f8072028409681f903ce132c27f812519a60714027818503c6000c54241f9825a07e43138ac90e9a28ec31e41f9825a2204050812d0072132c31384ff0a62141c13b863d0efa46ac0fc8ac884ef18e40a291e30c4e294c13b889a825b00e41a3812c82d70da43818e510dc904b6096816b0c4e18f43be91ab0e5a3944366416b82d60aae31c8283828a146a0b5c039068e05aa126c4b51bad05ae01c80a1025a189c31e877f05c6093415583690c4e18f43be91ab02d62bec7288af682d7189c31e877d23561dfc3a8816b0506394459042e38ea2478c171424d825a028401c824d05fa19e436c86270c7a1dfc3a8816b09c10c4604a809105710bf6313863d0efa46ac3bf875b0ea2132c27f85310a0e07e426f8283196637bc63b42838c4e18f43bf875102d63a62126c5af025a028401c91e303f60a0c667824c825b096417e812d0c4e19e436c831109ca2b0425a863b0f0a19dc28d86ff1c261b92188c6790c4e0c8217ec039068e02840968627007218e417e81450c7a132c3bf82610eb60c441ae8a3b186230fc62384eb18450d7661d8c1f185e13ac62243118a32119c3cb8a850d9a207c44242fd825a189c17e8c2b125a309217ec0a1007204b4265862707a609dc61a8acb12b230641dd9189062209d48874277910e0ef4436412d814207ec1db803923c604b46b884e50b660f241ae8409049b3dbc1c680228143096412680a105fa09dc25d896685fb0934050823909762b02126c039068e028401c91e3049a18e47ad42ab86c20da4557424d814200e48f18ddc814300e41a385f504b20934050862705560da413b82190a361c0a155c24d08d10a0e2638627082e0edc1b488870d25093601c8347049a02841b4862709210936126803923c6138a126c0a106d200e48f191a90efe1d6c3a88627049a0a0c3138a1909b10a0e23a8af0849b478c26f40a180720d1c05041a78556224a050c5f501420d7c28d845081430d7c313803902b206a48f182830492049418d86130c7603143bf87850f0e0edc35686770dae0bf413086f1053602840778c271882069c126858285fb0924092831b0c1e16cc30d8e28814330cc6128c130a4614a41fb841d03aa00ec05042838c4e18ec3be835f00720bf414185850b82116c3358539002a22122e0c7e5158d16162d9861b0371069e2c281a68af72c9c38542fda3c60bf21afc2590bea189c01c857b06be139433c8a190db10d7e0ac86270c761e1c36b877f04c21bc43a881a905360d7c4d08c49183230ac2c2c5290a460eec20e81d510aa1cf22bdc03923c611a63138468853f189c31e877d23560a7c3c88a368ac718e40a244e3847e16ac2cc82030b1512461b086df04322aca23ac62712a63e5c24842198432224a238c5370a9a1c4c335425b876e096a234c63b0efe1d4456088f509290d7e4a78c3485cf163c3514259868e00e20e1c4611ba9069e4228849183e14a42f085230bca075438885c1249d00e60d380391232069c12c8909007212b40e1836d1165096617380390982069c4d3825885cf069c01c84b905ce130464042e7807213040d384ad054601241b48259834e30720e1c2a325a1069e0e181a70072096447384b511c909660d381c311c609641b688a284b3070c0d3803911c612b4151888c8387070c01c84c1034e0b9a0e1c0390982069c23a8039095a069c26082a306bd069e0d381c30f4200e20e1c1c3034e00e412c87d3095a0a8c140c36b06d222ea12cc1a7038622fc01c84ad06de233415188a68387069c01c84ad098212fc12c83611ce20da43f881c31555096601c84c1034e29441b28b9c834f00e431c81a709c60964140836d04010d6652a891a850300e4391825988e2069c01c84ad06b211a41248727109a0964140446986b2138c0d3862708d218f43bf875103f60edc6f4885e88d30d64271862708d10d6627181a700720d641b688ad097622a2271c0390982069c545447188e2069c475836d06d22282238c0390982069c56042e383f60edc6f484e084ef0db443b423990ea26ba0d3c627007212b431c8239054609dc31e877d23560b8c0d3814509c612d448d8747123d069e23882e304ee189c31e877d235600e425682390546069c4a984b509c724cc3a3892e88e300e4256847104710b8e13b86270c7a1df48d58639007212b411c82a3098212e4171814519061d1c64344718546249a13bc039095a08e41518722847300e413b84710472138c03788d089c70da413b42398c4e18f43be91ab0c72138c1b4823911aa051446d874711bd138e1b48dcb11a511c601c84c10a7509de13b828488d308e44834359920a12ec47e42fd99d62b1213bc039098218e431382e3028a18f4313877d2356307c13b82b118450b8e01c84c112a50a0e17d82fc84730b44443421d8ec60b8c48040fd8262048459340eb8a72087201cc0eb01fa0a0c320877d235608e401c8b91172a2d845cb8eeb16950a0e07580fd16c218e41418a35002a23141a9428381d603f45b08b8d146a03ac07e8b61131203ac07e8239007208ec0d38b9103b22e1c3128b7906b2005c4058b7e847303ac44780fd81d608e407e8470847303ac1418239007203f42348b5f16c647dc3c286771f4511c641f897e88d319043c2867706da27347d1898a850708e401c80eb01fa))) (q (ReplayFast.packedGroup 6 0xe3404a8b4f051e0b341a2825f044616447654047801e0d040f3803904760a6c106856906920c3413881d9071a06445a783e91f1a441c890915107260824161804683cf003c1068135068e0d241a0861f0072079c15d838d03222d3c14782a3053e08cc8ba42bb801e04d40f3834100720d2430f827506360e340c88b4f0c1e0b2c119ca7f19a610d42db41e7868200e41a481e7071a06445a78a6c83cf003c08f812f062a0d0401c8349026a13fc30f827105aa0e342048b4f051e0b341658a7f0c6629342db84351b9a162443491ae82730b5c18d400f8272079c119800f100e08ec4ba400f826a003c15d8ddb06920d0418a838d169e1024147882c83cf04d40fd800f8682003c1e98233085e079c11d82bc801f0d041c68349068e0aec55c800f027229b214fc29f096e346a114c22922d506b645b8949121606b446342bb868200e209cc2bb0272376c09a42bb86820d2409c8191071a04d41a3800f051e00e415182bb07d20f4c103d0531f1a059c8724139840e04d41a08349068e130c09c838d0322003c147803905460aec7b383e90ee63e348728161212d0aee27e81e6840f09c413a813506820d241a382bb109a06441c6800f040e0f4c165420786360c0c0f382071ef229aa15dc135068e0d241a08a3102720e340c8800f05950a8e4a389491282252c1c5822992820efc4984135869204d41a0841683ef07dc45b41358b9a0d241a0861f026a08a41c682a3041a1f342818039169e0a3c32a82bb1ec21e4c2db881305ae201c11d8347014a2cc40ed80368577140c30f828f0caa08340998439017509de15d82771e3d0a8e228822906920d042404229826a0d241a08347071a00e45a7847e826b15a41a48341068e09d41388451026a326426a840f061a0e340c88229035215bc01c8b4f2246454c8848f91074e10d48024229871a003c891915321ce44247c882c3041200fc12b86d124de0f3c34b867f200a08a41f28f9f053641540b08e370ee6426209ac48110ba0a8c0ec8134890314041c681e71c1a0f1c1474135881204d223ac47514bd014e2278052886f26f44dd89c2872b24445678916827304e412c42cb886e0b2c1ca44178baa00e41c68416886f459c7c683f122d1102601c80cd086d0b2e1f983ed1f1d003e03982cb001e102223fc4d5193245d220bcb4f082d003e087800e88eb0d941b58bae812b033401c85d9012910de2ec843684c700bc1314095812e02541c68897169e168221bc095071a225c3fe883d113a22645a787e0845b030c229422b886e1e7c3d1400584560014116446998d20d846054437999a1c6c665442d886e0af220bc59f0ffd10263608b4f0596105c1df84810e5e1b3c35587870c7617b42a643e987d2102465f4417969e12d4165440987760efc65843e9877a0efc65441f183e607c462741f7927607dc48541a5807206921e3c039169d0eae32487dc872b3e441f7916c86bf1dd414884aa84c72c7c0edc26303b50d766eb89ec8643374431e426d81c209b217eccb7077632b2174c3bd077e3292171c3a1007b00f40c441cf839e074414a8a8d05d50b7e40b8878826b39a426a813506350aee370816702c2408a108c21110c5080610084b70982279211cc62b04710aae460829f94ee12dc46342779eaa3cda12dd0ff1f620584858425980be0f62126c42d07a504e601980210271092e3b8845484931b8c3b88456807b0b7c1ca4001807a00ec0004211842238fa11cc5bd0ed5086610483cf07d107e62d88a7883c716ec174416f8d6a05ba0e1c8711c99068e3df879d190505ae5938b0308b904a623081c3075a13c2092c06b075619ca08dc3630091013e1e18a948073096401c81a306c20da45474039809e296c0278039133d02862588528807300e41a380a1009e4b42050c04f0072028451f88468143013c63380a118c6189c08d863d0f0a19dc00a8d0b18b5046e027803923c630e46168c53068e0f0c0278627009218f43bf8751022b289c23f40a1809e189c01c863923c630e40508449028a30b46298c1d096a2862050c04f0072478c61c86270c723134258863b0efe1d440508c2d015605143e28c530be20764112854e8143189c02786390072478c61c8c4d096228640a28c52809f00e41a385f500720d1c027811b0c4e028431e877d235605aa027c1e3009e00e408a812502510456050804f06d202ac282803903c6045430d85b5023607e432484671b7e0f1c10c8a290eba0a7c31984a305790866313836906c22abc55d8ab3096208620fcc6270c7a1dfc1b4877d235609843ae810b03f22c247288b0483f307e47288ae9049a2c520fccb11049a2b920e4cdd701de042c0e4411b8236079c2b181f8823700e402780a10c4e18f43bf826103f208e431c81450aea04a446484b5023508e608a8639028a09aa0ffc09501220aea0fcc1e303ce078c0fc89f3104507e601c91e30b7e078e02780a10072078c1a3857483c7189c0f1834708b104a612485b5063607e43098df28237042c094811b04b612020fcc249101e0c6c0ff86130495028601c83470141078e31e877f0eb61d4409640a18142189c31e86cd14761cb2096c537110e22bc6cd40a18bea0aac096804f0142189c27286791f2e2b02096c039009e0284263845f0a0212341db84490c4e08e42728ac10976136a050c1d9044a) (q (ReplayFast.packedGroup 6 0x16cc30d8151099636dc15e80a508dd0b360628b27014a0af215dcfa316590a7e01e82d4823b117c263811c84ff0dc44c9420d807a083207ec61101fa3e12137c45f0f7a097e1e883c902d509662818131039502c678980b10a21090e166804883e300140f8423b89fe36ba0f8c71f1cf603aa0d1c2590091052e0a08826820b117c3b087770f7a04da075c2bb08f5039630d83aa807b0ce400cc14b000a18e400c803d028a03940828aa1131e03ac1b18b51032309fc70940eb81d6090a082c145047503ae3578a9a807b00640a58005007a09bc0728585131e00540f88363020a2d2201ec14b0c3613fc13780eb01ca16cc01e40eb8296006400285851301039600c8099800a260200cc14b000a18e4313829f04be16cc01c82d70032051431e877f0de2005421182bd0d8a09f404c826b076e03940758769083a2bcc1b18bc881d7012420e836317950396313863d0efa46ac07580e506c62cdc3cc8dd881cb2ffc5f28bef181a172407240eb80920d8c602401985ae00e412f85b3053e189c00280150846006415e827d013218f43bf875b01d60644062853303461da47c485a9062a0fec66a41a380921f041b18ba317ae116c5f14191802a0edc3bf82610de20c8c0c840eb8c4e18f43bf8015000a068c182836301d60122191c769083a0c563c286771c2632d20c8c7c1083a06446534305981a2f940ef8bee86070514228425f853e0b5c01c8627000a18f43c2867700320c0c23d836306de290c12f8a41147a11f438f43038072006400288e104521c7a16bc29f0296192427c878908a10aee15d836306de23bc7d18a4885ab00142fa429f829609bc14f85b31836115214fc14b053e0014256803907420dd40f7871e853f09bc0a584ff0c360a7c2d982d5007b3c7432a803d00450b5614f858502950b361b7825e85970d9455842bb80923e8c47d42a7800a11ea14fc0390c4e18ec3c2867704de001423d829f06c60dbc151c71f1c26292214fc0490533362c38f426f8ac6052a135c503018a03f47a4426386c6290212fc363149103ae5828b1115762ca422d80ea84b32c146c58b0884a70e046fc4025804a2882121c58d148a2a9a100c37106c625f2092c443024907c65518a95153e012446c8a98828306bc0a0414b846616cc15e8423002a052c287827b0b321144121820d046616cc15e814b002a108c287827b0b320d2c002861b0756080408981f1173218ec3bf826104a60dc41ae89e284a72c146eb8b1084030014106823308460054121834b04fa18e412989190ed209641b88201064909660378b0084a700141198015041a108c13e85b30696090c30d83ab0c821dfc130825300921da41608b011bae2c3212ac0050ce1094e1b183710b961da44ce4243846616cc00a82bd0296108c287827b0b32114411dc0150b66186c20d83ab1e3a17544e24223844625a2119c00512a108a6709804884470dcc50d420f86e2276a0b4c16910b50816162839d040908360028550840f05ec25540c9856e0954064829883e30d6452a84b91905079e52c8c870972247a0edc4b501dd066e3a9819a835b24d41fd89248337085453e410596862cfc082819b1695069645584bf1381066e1fd83b8832303bc6554005866e00120adc05b0579055e2198f6109e504e61f48882826b1e4c3a98546825f135464c8f18823f03440114107805e0f6443341059dee2d1204ac70912a501463138a18800b0d041a4803908ea014400287cb118901461a48341078e00140288341071a0d1c1a4861f020a08ec2d782bd0d3602540c7826b03221af4452828f077e12dc12983d314fe45a2082c341069204e204ac61f10a206e41914051800a0d241a0803908ea08ec2d782bd00a20d841b689a301560632028c00506820d2401c847519864b7c13e87af047604d45a78c5716ca31b45d7862b06ce1bf44db85b90b92080c62f8a6b0b2618cc18d811f020d003e0f8800f03fa27e2007c90b03e226da002c349068200e42348341069204141a0838d001e090c1a48039169e02541f185d5221a01442a4830d02720a6c44f800504e21b248aa912524de0b0c75b862b0ed502560078341069200e400a847480a30d041a48039012a003c1a0834900722d3c0ad81390b6601440ab86c30f2a1d6c107827d1b4a04ba028c03900a1056e0078349068200540d2415780720db45034139807211d2028c051175d04d6632812f86c2301a082c039012b303c1b08c6c808f011c1b0805186ce26da023c9a306da2eba007c3490682105c09a8347001e09e40c7826f008e13fc0e58051070a030c43d82cd1d95011e0078273068e063c13c8047012a04e4403409586820d241a3800f04f209cc1378039008e2d3c1c6818f06360c1438a886916f6055c0d690572136056c874404788ee003e09a8347001e011c04a823b03b228c41e94095826a003c435804706920d0401c8b4f071a0a3c04a8633054d025609a800f008e041427f8d6d012a04bc58781db0bd104be27f8be0820b0254023800f026604bc08f826304b102560238135001e0d1c13a8271012a0c6c309860909fe1624434819b0209025630f8315026604bc08f8259005e0eb47978342808f003c1a38349068208340f3823b012a0e340c88047007207645a783e9040e08a204ac1e70476003c1a483410c3e0c540978039008e) (ReplayFast.packedGroup 6 0x47c121829908f5047e0ab80b10346083c2d685050c720d2c2c9811f09aa3b8c77086548447366c024836f05d1083e05885ad0346055c2828397035218e41a5811f09aa0e8407992010bd6062413a82790fee37146998e2f05ea3822101c2cb143d08061828ec08347055c0588505034602ac0edc5b506963d0c15e41a383b6068c1b783631492080452741a38a92076c2c68049137e068a0edc449016103ce28b80f3038902c605883a11ece092a058c20f02ae0d2c0ed83a1016204641018189241a0e1490081e58b260a32058c1db02ae0e844aa823b03ca266c05841db841e15240ed83d302ae0e842908203069615243d781a912a625541c2822304ea3d3c146883701b637247078eb51a760f043484223874213fc2e2868d08761e3a0edc1db041f255422941db82ae0e841a58955047607940588a850816000c3fd8cd2834b2e2425d8b7682af00140d2412782ae049a0d2c1db034a055a0edc127034b001410782330f021e140d285b505f219c40ed87810efe1d441078d9b044a08cc0d285b50eb61e142a485c50d7209f42dc8d0f07f2254c6f78223138a04aa111c3710bb5076e10782330f021e140d285b505f21df48d582230462076c379897683b716d412e86b90b7217247a7859303b508c63c0820f0efe1d442a489531bde18844b54223841e08cc3c08785034a16d417c84490ce1083e002855a84031e043c286771c26292a0f8c7810efe1d441b780490a6e366c47086230b7a16920d2c5490349076e4fa898713d6094c4ce41a5800a06920d9c3bf03b506960f881b3034907c60f881b383660dc410781b306ce005c11282010c7a1dfc3a88553077a2ba2100c627151d06ce00b82250446080431381b2844725843138017044a06ce0d9863c841f005c112878103671dfc3a88553077a254a064c0c90579005e00280170aa106961b1827e812b00142014017802e00140618402802f025400b84bb0186069419d8952834b025400b84bf05ae069200bc1a5002e0e5c1b88666834b025400281a50976149a0d2c005002e190a04ac09502ae0254002812792f60d9c55f4095802e0e5c0d2836306e2199c04a899306e20dbc1b191ef0f0e1b5c3be91ab0f0a19dc3bf86f10c460e5c12a8d310a1614a42f285e10f9e0f341639228812b005c1cb81a506e2199c1b78095024e255c12e81df13a1069600281f1034a47bc3c286770efe001413741a5812a001400b8127044606945774127a3de1e1c36b87850d5a1dfc3788751000a005c06183390c86049c4a941a584ba0a7a04ac34b0672025400b839706e2199c31c81a5000a030c320877f04c206cc6ff89df13a61cf41dd8436836718e400b8371034a19043bf83970cce06cc107811513cd06ce06183710c821e1c36b87850d5a1dfc37887510366273c09389bc836719043bf81b31b9e10da04ac0050b1a001400b80c30c7a1e1c36b8095162e289446a814712e10256002809480df01bc7674141924624a41dd891680a324841ca401786720d2c0288a31002d01461a58050812b0c5c2ed8a1903e1014600280c3080602541b1837104020d1431080511325025600281f1041a26e42ed401785760d2c00280c3012a0d1c0a08dd10c7a1dfc3ad823106e2005c4fe89fb13a6392c4f4401786e2374431e877f0ea21df427d84ad002e0c3c6cd401794060b4400b4231800a012404a83371ba218f43c2867704610d1e15d834b000a0c5c1a2c62109720b5a18bc20d0972176a04ac005066e030c5cc863d0efe02541bb42bb800a0cdc06182bb093e18ec3c2867706ee0c5c1b889fb1f4627f218bc63b0f0a19dc58e8fa300910aee19b80c3000a19043bf80950c821e1433b877f0ea2001415d8371062e254a187c30f08e10c5e18b8fa31d8e275218bca0f1a16280a15dc6410f0a19dc3bf87510092384c18b423184620aea04ac751068a0dc4502809513ad0d16594809515ed0cde11983370b890d0e4ff8f78866f16bc22789ff1e290c9e24787770b021232012ca43004904a627a8128864b118c1bc41e9800a07a2191c0050f050c5e57d8b2d0e122ba218acde91c9a33ca182c3ef1d590bf60e381cb01f23c4a174c9ad1505055e1b883631349052e1b18bd2828313ec230814102ae052a08ac75102290b5e1b8866c859b33bc6e6429f83be2bb2137c75100923b1c7098ae48463384c338420d91420d9c46541f192d20d9c55641278e1212ec29183bd1d8e142420a840507e904561e18114823f18e42b8836f0461033617482fc816302c411d40c38032005414f4019841a18e40a280cd0baa00642d988150b0a3c744e24019823e18e400c820d018603340a285d50a06049c25689370f660f24137840b1389049e31c820d028a07c208fc03d041a033400281270bea140c2d988150b0a3c7401192750f160e42066c03d0c72030c1068145003200140668c9909aa19043bf878504c219dc2fa85b30b0a1d3c366872d023e0edc2b282cd0c221ef208fc5e10456170c2de80ef19a1033619e80188187006410682d723c600f431b81fb116a376c2eb84c30c0e333c090811f018603341c883850d8e008c193845d0aaa245208fc3c9023e05aa166c5b305990b5e00c820d09fe00f400285f505ae0314305847285af16cc2c28f1d09fe382c18b82d71e82072c05283d5075e15fc08f847285af))))) (q (q (q (ReplayFast.packedGroup 6 0x8400d845f0eee194c281815b023a35f407d80c883ef0c240cb8d85235d05b619c8550801f003c0fb4105867a001409d8489091604120b1c25b02c605b21a4c53f076905b679b816d2105083e1dd820e859b117c43c82cd094d057e0af8349130604444b042cd820211ac019801d1afa1f6c2aa83de856b0af416682b484cf117c13343539b360122099c7cd026502be00280af01690b5e0028352816b23e400282d7016a23ca16bc8f9000a02b41b782d704aa22f21bbc36311e50dce056836311ed0c661c08de280bb0c6402e42358c9208d21b6c0a71669081e10384d4825f0564097435d807e4c421adc9371931011e11f804701850c2e1858c19068219ea185c00512bd08de2cc82370cd23de4211429f8b3208dc2d980471e2a2632142c36304ed00f63958025053e2c6c18580b1162e0a1411f803c850b0a7c3958b1b061602c41428b1686170ce4395429f869a1caa0e4c2610e6a0722142c047004909de1428bf104ee00145598371133209540124277800a2acc13b828517e200145f58339053d0aee0888718853f2acc0588276850b0d345d2800506d22aca13bc3691749084669d820d9d920fbc75a41d78dd2055c6ff41ad843a25920d5c6cb018505161b1814483430dc40564145800a02b2059c345009102b605788dd016602b446d40b38166083446e8145016a23520c8c5091cbd04360c8804881cb0ce405840b5816a02c414240b586720a12059c8cb06c20d3446640af869a0a12056c0af0f0a19dc05640af8f02237a056c0491c26237a017c5ab01ca00ba04dc09b1e96038c7c1409b81c2037c870402f8b3200ba041d0fd1f5a40547b590ae80a702b4468402f997216ac22482bb010643f40298fad028a113c0578005005e146c05990150136059c0b69071053e4672041c14500a6020c224802f015e061414680050b56186c0d680b51e3e106c09d40b59ea6042c0d5827703423cfa041c449005e02bc0c2800500a60c2c05a810b02ce09dc8808145034206b485f810d010502d60a281d7207a0014017830b0169075e224802f015e0614029828d000a05b40a2878909f614bc09d9074835b28344f783fb13b106160d68946816b075c09d40af8892030c11f80530c3616ac1468ed504650156002814512a100be26585ab005e015418587ba80ab3c942b0402f8b5601542af8449061614c427d83d5005e113c27f80af0576014c002835106961be40c281a1067a17ac01c883716662d3c6c0835d141a27bc4ec83fb22e10156185853109fe112427d85ab0b16014c30285590ada0844002834b067a00e44e54053861611242d5861b00a6166413985611c32182c309860500aa256c27d84d10a61014e2cc8053016a3862185c5ab0b32112430d85eb089e14ac1ad828906150d6e1ad81450a3600143d5405d80ba04da1aecf9307e245ba04dc925013622da1adc597197109be30d835a82eb05d41374325864a178a034c5bd00d10d66213865a8693043c0868a96829f039c0a7413d831e04f2053c349014e030c11f88e0869319c4053830f11c10d1e4438048814f2c8405383390d99029e05386cc868b16f46a540f980ae03e40de81368393116c0e4424f806a0084127414b800a052c57e433786de0aaa18bc68b0801053e21a814f1b610b460028136853f130c09d426f81ee0b42062cda31b421952034c53700d1011e30d85b3002608fc02383171f0d011e0628337061e09bc2cd804684df03142cd823f002616cc14f81f903fe09bc19b80391256247219bc5411e2a108a062c23f002616cc30d80c5062f10b432a4315853e004e18785b30c1a180c305860f0c92005428d823f0baa0ba40c4802300260af20e7c1cf05dd0c3e11f81d8846b203490141338a0604cc11a430b9e661952182c62b0a123b4a17bcc0106c60bda17cd20103110bde0028b2a85eb037c3c642ed91d224fc49e8d7f12850ba630d85650c96185a04fc68b013d0b462448f4084ab08fc12a42cb8a7a163c55b80c285832ba41b18bc48577102c6b28cd682cb0b0c75b413d8396071c07c813c82b701840ad416382c605947a9429f8c3616c48d9401980320a661e58f8680ef01dc00c427f802e07c2089c1130dd6170c160426f8b662c9c2ab861484b314248f38dd684ab0764061423184621d0455e42538baa0622084c3090211092e314842a8487148c21387a881fb155407e4069871601a42d1423b94123932118c36106c62b4a117c2c309a506be0d785f284470efc575420f896e391a0f8c767157a0dc44d141e583ca28ac1b28abc83cb0dbc185410988d604220edc0a504b1041e00d810681a7034c2ee41a3842a00da098ca151445001e117823d000e0bb208fc03901630014053c1570162068c08f861d02ae02c40538131034b10bc21880271da904c608f81fb014d04ae79184a4814f047c0588157026206948f180a712aa04ac1c281e4834b0e841ba871f03e20e3c12185bd1ec904c60ab811f0162478c0538131076e06942d689550256396c1c28027051a09d40098f2e834b076c8da81a4826337440ab811f0162478c0538505126e18ec3bf8751044604c44aa812b070a0e8417b8386826309241d040a78262029a0edce4d1bd20c540f88a82834b1e04320863d0c4e069208fc1570162047c055850503b5068e0558505038e0e84677876e823f) (ReplayFast.packedGroup 6 0x24a021c1670085024e14d918f22c2024c80782a90542445469a914a81270a6c001408f853617ec86d90f521c20a8470184251fd9010e0da804303aa03d41b58192811b0cb4045c17b1e45020e0558cd280ef051405a4071828a02ba031c1c90d7d017611f895080af0174002806300ad01761b4805780ae017431e80570c4601c4002881c80e30d8c02b86231081019e017829e80bb0174038877f00ae02c437b80671042222c418808b011a341a033c0770efe1bdc033800501160234400881d1a0e2012033c77f0de20d8c03383710fa101de03b80050fd20d8c3f6407786de00141f0407186720172033c30f1a6220a202bc057000a1084404806386c2201202ec82506c60014404405b821e02b202bc34d10760d341b18005103100de0028724804f0a1401e401b8036140c0e280370a06006c013861d1dd2023a01bc119004f006c8f1800708be009c26186490c060d7c011828b0819009e06586490c060b7c011920d0eea129414481888037140c00d81bd006e34340138056806f00dc00d81bd23c6001c79181a90c3a0b5c2d3805b0a42130c0fd899b0a8a0e840138d650db6120c28382b504ea020c0b182ed0162061202dc03700b61dbc228405ba3c6001c16b8cef074100de00d812100ba16bc0de800705721ce44f882350045006e02d801b006600dc02ec25d173500de00d85f300c5006e22f8f850a0619746ed801b03b60c0c1eb401b88be20d405585b50126001c3b7801b19de00dc0ce8991102e008a02dc0070a0619748f182d680af2644239819480374b9c15e40138162100a003c05b00ae004c00d863708be187413a800700be066a003c05704ea017c007861d0a0618dc00d8057067a00143a780071c2213a40fd811908a1003e19c833d0c3a117c31b801b0026015c02d833f00ce066c0fd845d042a21bc299886100ba35f42568273044a09d4038800f04820d3a038d0fd1ea643cc87d826d21c5019e13a805f84e60a3202dc057047a016c4c8845f0036187402d879b0c6e015c19e8013067e10641eb805f09260d6c033822d0945019e009801b00b611742998057044a0cfc091812106721ed4120849480bf0cf4281805f05a2048c0b6405f88be006c30e805b0f3618dc27a850300ae085402f809110fa00dc06392270211017e02b865308be006c30e805b0f36099431b82150622379c033803680b7015c305863704d209d42c34057899e016c02f80130036015c22f861d00e2192c32985b50f36124c1eb82650e9101c6530805b80be015c009845f00b6192c3268493057a0c740388429004603440c486a110d101c6325829b072e0adc15e92df031e0d5c198838702ca0b0c90d927680b701c432985b50672015c22f84930036017c30e879b00260f5c02d831b067e072c03b4071856e07fc02f801b08ba15e422f861d0afa019c123805f00ae376c15e80a91e760ec2033c63702a61a34199405f8036015c009833f08be017c2cf85af056e0af4033864d092610a40118efd0311019e31b845f0c3a117410f854700421d4c2f98f8510e5017e033805f1321019e02b8ddb0c6e117c30e80670b5e01c4249864d025101c6009801b00be18dc30e813508b9019e02b80639bb6114202fc64b09ba0a3202bc01300ae18dc2da85af0ca6018c261845080af015c31b805f08be187471c84a680bf015c26e805f063a0cc41cd82eb009a019c05183a3057a4a0c03882950e7e03c435486630412082c1ab92df06fd028e32480a3247e008c0f68646814718dc66f405f8c6e117c24484a680af07fc009801b0c6e117c30e815300ae017c051875307ae00dc10f89030209028e32491c119ee008a02bc15300ae117c2e8849909ba33dc196813305360af407c89f100e20ff420883572542008c147838705de073c22182cf0cca07d202bc2e100ae0af203bc0170f69004e00d85b30026117429f823f03fe01dc0a9816b0146015c7ce40a38036004c22e823f0b6607fc03b815304be14fc0b585d71b1e213c2284077803616cc009845d014608fc03b84dd0aaa1ee203bc01b08be004c137823f016e01dc6bc85b303fe0cfc13583390f6902de00d801308ba21642438472814705442638858802700543058013004608fc35982528027004c32485b30d61006e19f833d003607ec05180c91e75028e05b801b03f61aec3b780fb01460f7415c40fb816e006c0fd86bb0ede114a05bc15506020c2409b80fb016e09fa0aac01b0602117c7c2816c8253056c15b40c9899e006c18483070602184c22f85010b6a219c05b855d006e04dc1da828b080e07da00dc33902aa006c18383090192024401b84cf078a183c12f83010c6e117c0c680f905e204a42508f5f094d063618480c90122055400d8307006e0f1458986130c6e084c0c687b68427117c0fb8857060215420aac01b060e0c240648091006e133c1e2860f04be0c0422f861d098613ec19380db023b028c22a40c980360c24180845f0192130c0aa8ddb1336144419e8136819303241838309042604742284213860e160c2d783090192047410982b882b73cec79a411d88be14042da8311064903262448485039612b426283010192089411f830103e20c042018e9f0ab5032615e85b504fd006e1838301016e017c030805b02b6006c32984c5039609fa05bc45f0b6a02a439980b68037)) (q (ReplayFast.packedGroup 6 0x1ac68f80030c36187422483d31a22349c0ea8d3b074a179c69f8011254a0fac13880b8803b347c30c861d0c9e187c0258d0501ee3a2443f8d01057a345415482ab012d00360bd81731a66012c682400b804235746a8829d1ab1000e00180610c36186404b800b003a167c2b4800d1a66395468a8d331a3e194430d861d0c9e0f4c2188413020e0af4680807d0442112c3478eab0eca035466e82db1a31007669d8e3501b23b82005c00b001b025c00180610c36186430e800d0b3e0ca413d81eb005a0832006c01d001a295a00ecf75000500362fc861904e202fa005c0611a763444005852d1a6e09c40ea861b0c3234ec2cf856900c2345468f8d1904320344680843f010a34ba005cd110c3618642cf85691a2a347c30e84d502b205ec68481d104e234640c08cdd1a0a085c36a4003808a000c0308d151a46347c00685691a22074c0058d190432034468080e7010a115c697852d087e34da005c2711a75000e0018081008a0034030827b04ca3a2c750803f0ca2193c707801d03a60e740ac8181032606dc06240038102011400685690006026c03c85210a5a0e842fc860104e20ccc3bc8159022e002c0708f9f0cfe1a14937869919ba394c6f88e4103c200aa005ce751bee38f40058db280f3186430e845109aa04bc2098271022e115c01f80d701ce01e433f868124c649bc53d80bb1cea02746d940bb99ba08846aa409b8302022630c861d09aa14b427340038c36025c0408045001a15a4328861d0c3e022400182f101ee04ec74481a9038e3c3c0a4809b07de032473c409b9cfa3a5c700874b1acd000e02286190c3a022426a852d0a42025c04084ad0bf202ec1f78e7d1d2e026c7008d971d8a0b1413881d302ce081405f800301e102ee02286190c3a022426a852d001a15a4030827101763a9c7498e791bfa3ac472282c501c2074c221819881770e8430d861d0c9e187c1e9843101762252044c17b0089020602280610c36187430f8e1f012e389c1f78e2307a6107c2188e2b1aa210f40408dab02ea360c24c8e31008637b2040ce1b058a186c30f81dd02ba02242648d82808b00342b480610c36187404b80cf008a3b846998e851d820fbc75683d3086235bc10c82711c9d011604b80610c36187406c8d1f1a4634ac162806b07da349c1e9841f0862104c6978d01087a011406e82a90102074c68840d9812e186c30c861d0c9e0fcc1f88ea71cfa0f4c2188413057a359c154816902b20aaa067cd151c4e0fc471740c99c8a08646b1407d812e187407c8226809b012c062404181c203646ae400d809a34ec0308e351d4200340208e0f03a63a2c16280e11d92083403e80c90d0e111493f8eed05ca0b24737404d8c3618642cf40418082349c0268d14801b186c30c859f00c238d47508ec91a7600fc74582c50ca2186c30e864f1c1e074c067843d1dae25cc1d6841f1aea299c00680c4819f34ec74580e10192032c1f8812c80c309a42fc82750bfa161c30c806105ee17544f04061826a09a42fc82750bfa01842c38133076e186c30e861f0baa3b2476b8d3b1d16395c776807f087a0ea4070857304560a5c25a810107a61d643bf84130862093c1308d75053603bc18b80ce822f05640c0817b1a0a36346c38d91022e35ea09ac09704ea0842099c61b0c3a0eb420f83da8083010401f8e22825b1944327861f1a76383c770816702c203140ba8dc88173346469585731a7d018e2848062812f02e41a680968173001429d4097800a02e404b8464817300141604097812e04cc05c811f01ea1dfc3a881351bd2188c3ad8005065e04b400d8090812f04cc05c811f01ea1dfc3a881350c461d6c0028363065e04b400d8096826b001441580488267001423280b9000a0cbc12a830a8253063c3908cd2824b001422c40f9896a03e2091c0ed018d02560588094824307e4061410989f23d0a082c34d046e0b52081c50904ed040607a832081ff0d0c44840fb8b5e4bac22940f581ea1e0400280070e3d03e625d814a81eb19043c0833d03cd02fe2fe861b017d015e02b82f481e3015c1ae40d380ae0492068c05718e1004602b80108197015c98840c980ae3d62063c057055d02f602b869e816f015c17940a980ae1c72051c0572439025e5d981151769024e62c89ab187d024616983bd0445023e00287f4811b2f9c002866e806300c4101405996160d8c5ef4035800a1702019c111062500c61b782628043008415282a91cb9008670b82a11c35000e0018092803b0e843bc40038936110c283843f00420a6c0c58003006a002400e82dd011a198424b8f05020207a405e401d8012110c21f80210536062c0018035003a00c42c38f050202034c0dd4031888610fc010829b0316000c0048035003a40448b18507088610fc010866101fe0ecc30880090536062c0018035012e0aa4150910509464134021808e803b179c00e85770ba9007604b805900620074019810108da48fa02cc5e710d206ea01acd671cca0a8473e4021a2be008400e81010206126c75e80090536185c2fd9149053a444c1918557232100868af80210012457c75e829b092e126c01a914905420a748069113012201640d140358936125c0048ebd0fd5008601a80090536125c24d802122920b64149402180423af414d82a1053a4034889875f06920c8a049c443087e) (q (ReplayFast.packedGroup 6 0x1eb41b640118026025c00c80050596374425a863b0efe1d6c31c801106da200c1b8842314162814508827d1bbd00461658dd1096a18ec3c2867700720e5c061895105360c54211827d003e01241b88a0f0fc600444fb401f896a1cdc2f085bd13ba078a00cc013005e006404b80f90072001431c82830b5616644ae871e8033004c2cc801f002a08fc00c401f802618e402a4013823e04941a080b113920d04009802b003e02c4010834b03b220cc016836304ee02ac1a081df0016006c0844021812e00ac00f80b100422e3c6708627097618fc3bf8261069632cc04b8943041e006c6604021800200ac00f80b10c4600c42d7834b037220cc005802112721f6400d814a8063114400fc095006200d427f802b0162007c0858cd31b3202941d0837503de0e3c1b184ad17ea17240a7845517e6164c33e401f8002025401887810efe1bbc01580b106c62d1c5fa87df1b1608945fb85c50b9e036c1d0895525be007c41c859305f100d600080830db60a2c72c83a0806300ac016c0b10a9500ae0588341012e2a74592862700562c84016863b0f0a19dc114402b868202c42548097068202c4015803d005a2c9401084028057025c1a080b1153a004c015844915e100b6260834b015900ae00085af069606e4056800b098246a43bf8261003613ac57f4021800216bc0ef81b90017002c010803480170d34005402186d2023a00ec4bd012d002e00e800b000a1fd4563401d8fce002e002800b00b2039404640118c461e043be91ab0a161e1c36b84bb19b61bd444985290b8e143407180a2801702340058255000a00c2006c3bf012d002e002800b06c61f0a005c99706e22ac2001c00516490006005800108ee000c328864f0099000e00180010c9e00440008279001a000c00086510c3a193c30f8ee102f2063c52b8eed043603140e58112801b00340058ee0802309e42f5400d802214b40064011802202243444011800600040ac818300223b947428dc51dbe382407682c7088e031a008c00103060042005c2790001000e000800303063eba001c0030002194430c861d0c3e04f4374800b04f2193c32880c48007007402580030a0e16e400086d30042060c13c8ee080430004328861d0c3e04f4375401d80021944327802102fa0072010c0010ca21874327861f027a002c00ec279018900460be8d9c8017000430e861f02fa04ea001c00b0005003600086190c3a060c26a40038c3a025c07c80010bf217fc001800d030605dc252400d8c32187426a8ee08017187400086510c9e187c29880e9030605fc1398279031e04a415e80170892164400588c30189000e07487ee800300440008097001a0fcc0018449004100462fc8001095a17fc04b800d07e2129c025861d0c3232640b98d96801b00040068d09003a012c0b98d04801b050c00084ad0bf217fc2534001800234cc006861d0c3234ac29684991a12000c69d85e71a7e111468f82c709aa05640c08d1102463412000c097001a141c30d86190c3a00041e9801100420fa42968e430199008604b861b0c3a0f4c008820d001a000c30c8e791d4e14b42f38dfd09aa3ae424c8159058e11146dc80c701da06046ca4001812e003400185df08260004106801100420fbc73e85e71d9a12641638dbd0056389c3808d67084a3af422080a91c0100ae13a820c8043025c008820d001a000c75385e71d7212642228db91cf2000c2f38eb9058e09d471180a91bf90006209800d0c36186430e861f00023b0473e852d086213546b3815902d20a6c15483e71c4d000600184490c32187430d864f0ca2041c0b8802109aa056400684990006113420f8431008200042f58e8b1aea372476b8289007610f475082c503ba032a000c61d0c3605c401080030bce10c4020841f001a186430e84d502b2126430d81710ca2187c015851f0522065c0e681c7074204fc000802d007e01fc138833d036201cc720403f887a032a016ce811db637046f082c7088a398a015c4310082107c30c861d09aa056400684990c3605c43278651020e104c00185ff09ae14740cf8be903520afc0158e911ad500ae020815900ca10f431a8717018215ac05e885b1a8e07446a640218826003400186510bf217fc7428449083e10c40708ed11ade00ec2538f5f09ae067c31a81a9013d00362fc85ff001a1282008c3830401003630e861b001a17fc2fc8619000600ac1e9400d8042025c006800300220fbc0168e01012e0fbc764809707de186c30c861d08920fa473e85210bbe179c01f804302b209d400b81a9063e19446de80f31d2d010e0ea80970a420fbc032861f1d9a36f4163844702f6068402b403f8bce025c1f784491cfa075406f844f0a4201940a181611d9a02241638447030203c402b8d971c4e06a40da887d1acd00b62fc86190c3a17fc10340118bf2186430e85ff002200ae2248206802337f430c861d00221354229818101ce36540218d62802314846fe81d51cf2038404b8065041a3a9c2f384431d7200441639287017a1a740158db9011205840c087c91b2900ae6fe81d50ca2186c30c861d0c3e05ec28a86571d26145c19580f303ae3652010c097001a000c30d85f90c3218742ff802b1dbe081c0108ec48057025c00683f11d8900861f7844907a63ac2006c4e71a6e186430e800d003a34cc26a8d2b0886) (ReplayFast.packedGroup 6 0x148c1fc850700ad005e001805f06c601340078069002d017e186806c80ab0154397401b806a00ec0774019800a0062003c005000e01b400d806b000f0d4402f8631098a001c1a8826680bf13143b68631059a001e002833f000e01b202ec509006a397a02cc4970015007e00f814080af00c402140558d6e22e2028c0051599003e002800e80830fdc04b403f896e025a01dc4af012d002e277800a807313e4005403188ce002a014c6490015003e0078078803f152402840198032003c1b6401980820064005806b00de004c01e8031002d006600f805d0c9213dc2da8018803f007c0018029012d00ae0a391e51ea1007e020801f001e01ac037836d00260054039801b0ae2004c01e801b00be090c2838ef11dce169c05280219b5a15ea00fc00b0b660104015803d00d601bc00f8020805700ac187805d0076006c02a403188fa0174018830f005700ac1b38058806300c402a85090072000a018c007060a015a014c041077a0e2c00b40258b3a0014007c06f001e01b2011c00500dd003e00784490742003c00985af089e22444ff868c801f003c03383970b5e0d2c03b84d51932008c0d4801f005a006403283d3004a07040df818f0d2900968ac8097072e0a6c2c1900904e609a47cc912900ea08ba011c3410696003c64c84d500ce16bc030813b1b3e0064011824d20b9008e1a0809700060efc02a83710049003e018800f006209741a085af005229bc1a58023241a062422480fe8047008c20681af1e2100a61a583a1005200fc2c1818f00f6179c07381891322114a03dc07b04f500fe1d0926500530e8412e800b006216bc2e282b904e626342128291132200a437d4003800600fa03cc00305fd01ce00182f680df000c118406d80060792035c00303e10196001813880c3000c374405f8006206a02ec00315f101660018abc80af000c552405580062c1a026c003181d012e0018bce808f000c5ed4045800620f2020c003167100ae0018978804b000c4f240178006301c002811a80233b9c00540038006011c00880408007005c18e80250005005e00189130131000e001802b000a005c201402b808e08cc001c0050056000c12a871e805700ac002810d014d010600b8124800700ac00b8003000a029c00b80490b7a34741c7837507420e64565402b805600461a58339002100ae00280170056158c55a402b800a005c1b08acb04aa0d9450b4017802e010400d802a8063007c08c402b82ae005c0038040802f047c0158031002e26e419e80ae802f00c400b804501ea1e1433b8bcb179a384c5e840318056005c07a877d23561dfc3ad80450062012c311804d00aa0d8461782b106aa0a1a02ac3611859013607a877f078604540028346809700c4025836118cd012e018804501ea1dfc3a885491bd20d84049403180620cd408d4031805603d43bf87511bde025a015c005002e03d43c28677143a00ac07a87850cee005c0028a1d06c62f747098bd6802f001407a877f0ea2005c1128d9b0672211a00bc33901ea1dfc1308097002e002c0d98036802f01040228031002d011604b8045023e03d43bf8041009601341b1801b15c62f5c1df806c809b012c2e58044809701141b8811f01ea1dfc3ad853700821d446cd82251bd20edc32c80971bde012c003899480970d8c022c0e5000a047c07a877f0ea20d4c112875b0092010429b8de9076e19642a8404389da002a020c0e505a900d61dd8096803f004c32586490c9a002c00f81d9056e00d419d83a119de0a4420681c502fa1bea01ac01f0c96137400f864b056e4b7c1cb838706620d5c10483a1243606243988842803f0d2c13983a10c9a192414d839705fa09a407981cf01560ab41c3808719b2062490d824508223dd42ef840d016e10fc1ff401389fe004c033847307420b8c0c483890bb1004e00d834b09fe0e841a68339000a00d400983d3027a04e41cd8001003e047415a403f97f20d8c01f40318b5e00c201fc0051645007e00f8f428077398404b40399bca025a019c4b302220962000c0010f6100c600081b8805f0004444402d80021b6a010c0011da9007e00082b28033000432a4011803e004400280130c72025c00c806f047e0cda00cc01f002208940028013003208fc3d280210c46189c4b1402186c618e401980b48033004400c8005002618e404b836d0c821dfc378823f004200b40178a2d15f62a9c1dd841d0c4e069a017c005003218e4059836c805b18e400c800506da19043c28677003e00ae1148b088043004c0028011003e08fc3d28013002208fc00080130b6218e400c800506da19043bf8261003e02b40088097009200ac2de85bb165a14f42c782e700be0edc7a8897b1daa0082015c63906da19d4320401f8026007c008800500b9007e009825523c6025c002801f004a012405684c1068a1c7a012c01f000a026431383630c7a0dbc3c286770545007e00c82a68023004c0618011003e06ac14c877b01f9007e00980c300220c3c00c8005012e007c07c86410f0a19dc01083b7030e03aa010c0f90c821dfc3d287870dae1e1433b86ad04c211e42f7871f004a11ec37a80a10bc217941fa8e2d0a1a171c07180d2803f000406185b11daa1834301860b0c1e06941744011802600440d5860b0241004600982cb0032004408087850cee08ac00285e10c72)))) (q (q (ReplayFast.packedGroup 5 0x29c0208007007a042c0ac8aa700d6057c54b81fd09660dac509800b0856149412585ef0e8a0314130801508f21d740278a9c801700f4284800e8013029c0058009000a00c60208056803b001c01b4009808209240058005011a00c40048007000a00f400e815900b207f401b807904b2003e01c800e8013002401684508063001c01e8159027640cc0fe81f30115009e3f9807e802f001c00b400b86d2002c020836300bd002e0058159014e0c34051812708a21414007c00701561142005c007006e003c37687290e8600fc0038369006e029c3ef822506e20564186831d1bae391c1db800d0062002c2838523004d00c632980390ace0222005c0310136002c02584aa801f029c18680b506d20d8c18680bb016e030c35391ab001e16f471d8029006200e4283804307f211cc75f805c8017026c095800a819719b40564075800a01d42e480488193001c064407586d217242e185b900ea0c3405880b480cf02b4140836f00cd004e00680128193003401b40c7822200da000c039000103165be8111153d01b61b4806c813f027c05640bd80f60d8c02e408186d20202055c0ab1e86076202dc6eb02be0df405e802300b600da02bc0570dce01e2046c005016900d601b800d006a0232011c0230359014601180508187008c4234003820a000a060c023026102fe24e800280a7008c02940bd8046087205dc0230aa102e60118458816f008c36640b5804617d2059c705000502c63348002815f008c36040a980461cb2053ccb90005029635280028147008c5ac40a18a26000a04fc4cd000502762b68002813718c400140998c5e000a04bc023186102560118c4a8127008c6144091804626a2047c023185d02360118c2a8117008c4b24089804626c2043c02313690216011838c8107008c47f40818046243203fc023159901f60118ad080f7008c565407980462b5203bc023189901d60118c6280e7008c4d9406f80463172036c02311c501ae0118a9080d319140014067804622fa032c02314b901860118c6680bf008c59d405d80462e9a02cc16f0a51015e011837b1db10136006814c8097000c19f808b09320162023c3510005011601f801d0295010619f8002806f00dc011c34d0005008600681c28033166c001401781221e9a009c0411a821c32008c5950007001c002806d00060062007c5bd0632040c71d4003861a01ac007802300be004c1b18277008a01340238003061e00542d3804b00e6029401d805d048600e401885070086004401040038046000c1a580768007000c02f8363008e005c02583c30046004c0268277006612cc72380390e5e098435b8745082a) (q (ReplayFast.packedGroup 4 0x11c029401d803a003c00980030222008405c4019800625140168402802b004c0018015001e02e200bc369000500560038037001a39343ab86cf1c8e011c0404013804a011c001801d007e002c040801d007e003c023804d06ed002e02383728007000c0088027000e002c0548003008e010401280ad00ae00fc2a18b04801702d4054804100ae000c1388069010a448c13a91090412454c16182791f220044012829b07261b24937825700ea17548bb4003815202d4003801d0016011c0538707001200f4001800100c6142400b8e5e8017001c0058047015a029c01e81fd027640f400380370016011c05680a7007a1c1c00480410dd6057c087805b06d618ac4a680b10b720d646b9400b816a001c01b8047015a003c03d800b007a12cc00a80090022003403f80131a8200843a281670a5100560038037008e02b4005803d0966003c03d8079019200ac04581910001002e007807b0192002a007c00300320022005c00f00a20264008809d0012002c39780490d5637a2007c0070a9201e402380ad006e15a40a6807d004a00bc224808b02760f4c08790608017001c01b84ad01de00040458f51013d000601480008013011c0388005000e002c0638008801700c4053803d00160c7400781fd010a43a2007c07d00f208e4024400b8012) (ReplayFast.packedGroup 3 0x40654017800e002c00c8017014e011200cc003001e011c1bb4017800e00dc001800f0a96001c0018111001600240078369002e09847238dd7080600d401480a4802f003c03a80410f2a02bc69440138082003c4b68007006e004c0058015895a026c04e40138006004c020804700d9004e006823a8017005403482790026103c012800300160da41b7837100ca00b4043400b80060054012800f073e001c0058015002600940018535002e00dc15d808e80170054012800a802b004c01280690ad2005403a801d0032001c007804707a6007c2ea918a8033008400a806904f2004c207800f009a0062010c007003a))) (q (ReplayFast.packedGroup 2 0x1c01b8003012e0dc40598091010600cc00080b4802702f401280b500060dc40038037001a004c000803b00e602cc0118251044a03ea009c007006e00ec00d872f0d6e22e40c880608017001c01b801700060034005803f0475002e00b8013001a14d4316800b0012011c00a806700060bec1b885f708b6) (q (ReplayFast.packedGroup 1 0x2c06040018016000405f8009002201ba000c451000e02f401b800d0016000c0098095012602842568077016a0dc4333800100aa03ba009c0250026) (ReplayFast.packedGroup 0 0x14007800306d202ec00080b5000e011c28280aa800300042ef80090022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36035 : (runProg 6 (evenMask 217) (s36035,get4 s36035 0) p36035).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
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
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1034 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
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
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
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
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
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
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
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
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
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
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6504 := (m.poolC false [23, 33] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h80 h84 h88 h92 h93 h99 h100 h103 h104 h107 h117 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u94 := (R u30 Z1500 30)
  have u40 := (R u104 Z2030 104)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s36035 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4255,(R Z6989 u88 88),(R u1 Z4 1)⟩,⟨Z780,(R Z5046 u127 127),Z780,Z780⟩,⟨Z1893,(R Z5579 u93 93),Z1893,Z1893⟩,⟨(R u121 Z2953 121),(R (R Z6322 u80 80) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R Z166 u20 20),(R Z4658 u117 117),(R Z7198 u80 80),(R Z166 u20 20)⟩,⟨Z1027,Z5296,Z1027,Z1027⟩,⟨(R (R Z2162 u46 46) u58 58),(R (R Z5668 u100 100) u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3352,(R Z6510 u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z427 65),Z4828,(R (R Z7486 u52 52) u80 80),(R u65 Z427 65)⟩,⟨(R u121 Z1265 121),Z5377,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u126 Z2391 126),Z5954,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3642,Z6727,Z3642,Z3642⟩⟩,⟨⟨(R u92 Z588 92),(R Z4954 u100 100),(R (R Z7801 u52 52) u99 99),(R u92 Z588 92)⟩,⟨Z1566,(R Z5472 u127 127),Z1566,Z1566⟩,⟨Z2657,(R Z6112 u80 80),Z2657,Z2657⟩,⟨Z3860,(R Z6831 u88 88),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z4347,Z7050,(R u65 Z23 65)⟩,⟨(R u65 Z856 65),Z5201,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u104 Z1952 104),(R Z5596 u100 100),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨Z3018,Z6368,Z3018,Z3018⟩⟩,⟨⟨Z270,Z4735,Z7268,Z270⟩,⟨Z1079,(R Z5323 u117 117),Z1079,Z1079⟩,⟨(R u107 (R Z2236 u99 99) 107),(R Z5696 u100 100),(R u107 (R Z2236 u99 99) 107),(R u107 (R Z2236 u99 99) 107)⟩,⟨Z3412,(R Z6594 u52 52),Z3412,Z3412⟩⟩,⟨⟨Z473,Z4849,Z7597,Z473⟩,⟨(R Z1363 u28 28),Z5405,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2454,(R Z5988 u88 88),Z2454,Z2454⟩,⟨Z3672,Z6747,Z3672,Z3672⟩⟩,⟨⟨Z647,(R Z4976 u93 93),Z647,Z647⟩,⟨(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R Z5511 u93 93),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128),(R (R (R (R Z1656 u80 80) u88 88) u94 94) u128 128)⟩,⟨Z2735,(R Z6162 u52 52),Z2735,Z2735⟩,⟨Z3935,(R Z6863 u99 99),Z3935,Z3935⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4419 u93 93) u127 127),Z7092,(R u1 Z39 1)⟩,⟨(R u84 Z904 84),(R Z5227 u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u7 Z1993 7),Z5625,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),Z6414,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z317 7),(R Z4772 u100 100),(R (R Z7351 u52 52) u88 88),(R u7 Z317 7)⟩,⟨(R u7 Z1132 7),(R Z5340 u100 100),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2262,(R Z5778 u127 127),Z2262,Z2262⟩,⟨Z3469,(R Z6638 u99 99),Z3469,Z3469⟩⟩,⟨⟨Z492,Z4892,(R Z7658 u52 52),Z492⟩,⟨(R u92 (R u84 Z1431 84) 92),(R Z5421 u93 93),(R u92 (R u84 Z1431 84) 92),(R u92 (R u84 Z1431 84) 92)⟩,⟨(R u121 Z2542 121),Z6028,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3757,(R Z6779 u80 80),Z3757,Z3757⟩⟩,⟨⟨Z696,(R Z4995 u100 100),Z696,Z696⟩,⟨Z1728,(R (R Z5529 u93 93) u100 100),Z1728,Z1728⟩,⟨Z2829,Z6210,Z2829,Z2829⟩,⟨Z4030,Z6888,Z4030,Z4030⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4483 u100 100),(R Z7150 u52 52),(R u65 Z71 65)⟩,⟨(R u84 Z948 84),(R Z5246 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u121 Z2115 121),(R Z5646 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3318,Z6460,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z340 7),(R Z4799 u93 93),(R (R (R Z7437 u80 80) u88 88) u99 99),(R u7 Z340 7)⟩,⟨(R Z1177 u88 88),(R Z5358 u100 100),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z5842 u127 127),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3524,(R Z6694 u52 52),Z3524,Z3524⟩⟩,⟨⟨Z551,Z4937,(R (R Z7714 u88 88) u99 99),Z551⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5439 u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2608,Z6068,Z2608,Z2608⟩,⟨Z3808,Z6800,Z3808,Z3808⟩⟩,⟨⟨(R u7 Z725 7),Z5016,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1771,(R Z5561 u93 93),Z1771,Z1771⟩,⟨(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),Z6270,(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2899 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z4103,(R Z6925 u99 99),Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4263,Z7012,(R u1 Z11 1)⟩,⟨(R u1 Z814 1),(R Z5050 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1919 u103 103),(R (R (R Z5583 u93 93) u117 117) u127 127),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u121 Z2957 121),(R Z6334 u80 80),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4686,Z7211,(R u7 (R u1 Z195 1) 7)⟩,⟨Z1044,(R Z5307 u117 117),Z1044,Z1044⟩,⟨Z2177,(R Z5680 u100 100),Z2177,Z2177⟩,⟨Z3359,(R Z6524 u88 88),Z3359,Z3359⟩⟩,⟨⟨Z436,(R Z4834 u117 117),Z7535,Z436⟩,⟨(R u121 Z1277 121),(R Z5381 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2404,Z5962,Z2404,Z2404⟩,⟨Z3649,Z6731,Z3649,Z3649⟩⟩,⟨⟨Z602,(R Z4962 u117 117),(R Z7813 u52 52),Z602⟩,⟨Z1584,(R Z5493 u127 127),Z1584,Z1584⟩,⟨(R Z2665 u99 99),Z6120,(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3864,(R Z6836 u88 88),Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4379 u93 93),Z7060,(R u65 Z27 65)⟩,⟨(R Z885 u20 20),Z5205,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1957,Z5601,Z1957,Z1957⟩,⟨(R u57 Z3029 57),(R Z6376 u99 99),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z292,(R Z4739 u100 100),(R Z7274 u99 99),Z292⟩,⟨Z1088,(R Z5327 u93 93),Z1088,Z1088⟩,⟨(R u107 (R Z2240 u99 99) 107),Z5715,(R u107 (R Z2240 u99 99) 107),(R u107 (R Z2240 u99 99) 107)⟩,⟨Z3424,(R Z6604 u99 99),Z3424,Z3424⟩⟩,⟨⟨Z480,Z4862,Z7608,Z480⟩,⟨(R u92 Z1372 92),Z5409,(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨(R (R (R Z2480 u40 40) u46 46) u64 64),Z6000,(R (R (R Z2480 u40 40) u46 46) u64 64),(R (R (R Z2480 u40 40) u46 46) u64 64)⟩,⟨Z3707,Z6751,Z3707,Z3707⟩⟩,⟨⟨Z652,Z4980,Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z5516 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z6176 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3974,Z6870,Z3974,Z3974⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4423 u100 100),Z7106,(R u1 Z43 1)⟩,⟨Z908,(R (R Z5231 u93 93) u117 117),Z908,Z908⟩,⟨(R u104 Z2070 104),Z5632,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6422 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u71 Z321 71),Z4784,(R (R Z7400 u80 80) u88 88),(R u71 Z321 71)⟩,⟨(R u7 Z1141 7),Z5345,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 Z2274 107),(R Z5783 u117 117),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3488,(R (R Z6646 u52 52) u99 99),Z3488,Z3488⟩⟩,⟨⟨Z514,Z4901,(R Z7667 u99 99),Z514⟩,⟨(R u92 (R u84 Z1435 84) 92),(R Z5426 u93 93),(R u92 (R u84 Z1435 84) 92),(R u92 (R u84 Z1435 84) 92)⟩,⟨Z2560,Z6036,Z2560,Z2560⟩,⟨Z3762,(R Z6785 u80 80),Z3762,Z3762⟩⟩,⟨⟨(R Z703 u94 94),(R Z4999 u100 100),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨Z1746,(R Z5537 u93 93),Z1746,Z1746⟩,⟨Z2836,(R Z6226 u52 52),Z2836,Z2836⟩,⟨Z4054,Z6893,Z4054,Z4054⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4514,(R Z7155 u99 99),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u92 (R u84 Z998 84) 92),(R Z5251 u100 100),(R u92 (R u84 Z998 84) 92),(R u92 (R u84 Z998 84) 92)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z5650,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨Z3322,Z6472,Z3322,Z3322⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4807,(R (R Z7459 u52 52) u80 80),(R u104 (R u71 Z367 71) 104)⟩,⟨Z1198,(R (R Z5362 u100 100) u127 127),Z1198,Z1198⟩,⟨Z2334,(R Z5857 u117 117),Z2334,Z2334⟩,⟨Z3548,(R Z6704 u52 52),Z3548,Z3548⟩⟩,⟨⟨Z559,Z4941,Z7772,Z559⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5443 u100 100),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2613,(R Z6076 u99 99),Z2613,Z2613⟩,⟨Z3824,(R Z6807 u88 88),Z3824,Z3824⟩⟩,⟨⟨(R u71 Z748 71),Z5030,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1790 u43 43),(R (R Z5565 u93 93) u127 127),(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨(R u104 Z2916 104),(R Z6288 u52 52),(R u104 Z2916 104),(R u104 Z2916 104)⟩,⟨Z4191,(R Z6937 u80 80),Z4191,Z4191⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4295,(R (R Z7020 u52 52) u99 99),(R u1 Z15 1)⟩,⟨(R u1 Z827 1),(R Z5055 u127 127),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R (R Z1923 u103 103) u117 117),(R Z5587 u100 100),(R (R Z1923 u103 103) u117 117),(R (R Z1923 u103 103) u117 117)⟩,⟨(R u121 Z2961 121),(R (R Z6344 u52 52) u80 80),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4702,(R Z7240 u88 88),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1070 u93 93),Z5314,(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2186,(R Z5687 u100 100),Z2186,Z2186⟩,⟨Z3376,(R Z6532 u88 88),Z3376,Z3376⟩⟩,⟨⟨Z456,(R Z4839 u100 100),Z7543,Z456⟩,⟨(R u30 Z1305 30),Z5394,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R Z2423 u43 43),(R Z5970 u80 80),(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3658,Z6735,Z3658,Z3658⟩⟩,⟨⟨Z618,(R (R Z4967 u93 93) u100 100),(R (R Z7821 u52 52) u99 99),Z618⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5499 u117 117),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2697,Z6134,Z2697,Z2697⟩,⟨Z3880,Z6852,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4399 u93 93),(R Z7069 u80 80),(R u65 Z31 65)⟩,⟨(R u84 Z892 84),Z5209,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u104 Z1963 104),(R Z5607 u127 127),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z6390,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z296,Z4746,(R Z7288 u52 52),Z296⟩,⟨Z1112,(R Z5332 u93 93),Z1112,Z1112⟩,⟨Z2254,Z5741,Z2254,Z2254⟩,⟨Z3430,Z6618,Z3430,Z3430⟩⟩,⟨⟨Z484,Z4866,(R Z7614 u99 99),Z484⟩,⟨Z1384,(R Z5413 u117 117),Z1384,Z1384⟩,⟨(R (R Z2503 u80 80) u128 128),Z6008,(R (R Z2503 u80 80) u128 128),(R (R Z2503 u80 80) u128 128)⟩,⟨Z3713,Z6758,Z3713,Z3713⟩⟩,⟨⟨Z657,Z4985,Z657,Z657⟩,⟨(R u65 Z1695 65),(R (R Z5520 u93 93) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u126 Z2815 126),Z6188,(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨Z3998,(R Z6879 u52 52),Z3998,Z3998⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4447,(R (R Z7121 u88 88) u99 99),(R u65 Z63 65)⟩,⟨Z928,(R Z5235 u100 100),Z928,Z928⟩,⟨(R u104 (R (R Z2077 u100 100) u103 103) 104),Z5638,(R u104 (R (R Z2077 u100 100) u103 103) 104),(R u104 (R (R Z2077 u100 100) u103 103) 104)⟩,⟨(R u126 Z3205 126),Z6436,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4789,(R (R Z7412 u80 80) u88 88),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),Z5349,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2281,(R Z5828 u117 117),Z2281,Z2281⟩,⟨Z3500,Z6658,Z3500,Z3500⟩⟩,⟨⟨(R u107 Z529 107),(R Z4923 u93 93),(R Z7697 u88 88),(R u107 Z529 107)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5430 u93 93) u127 127),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6046,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3776,(R Z6790 u80 80),Z3776,Z3776⟩⟩,⟨⟨(R u7 Z710 7),Z5004,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1758,(R (R Z5541 u93 93) u127 127),Z1758,Z1758⟩,⟨Z2848,Z6240,Z2848,Z2848⟩,⟨(R Z4067 u93 93),Z6898,(R Z4067 u93 93),(R Z4067 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4566,(R Z7161 u52 52),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u92 (R u84 Z1005 84) 92),(R Z5256 u100 100),(R u92 (R u84 Z1005 84) 92),(R u92 (R u84 Z1005 84) 92)⟩,⟨Z2136,(R (R Z5659 u100 100) u117 117),Z2136,Z2136⟩,⟨Z3326,(R Z6488 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z398 1),(R Z4816 u93 93),(R Z7465 u80 80),(R u1 Z398 1)⟩,⟨(R Z1205 u20 20),Z5367,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2346,(R Z5864 u117 117),Z2346,Z2346⟩,⟨Z3570,Z6714,Z3570,Z3570⟩⟩,⟨⟨Z574,Z4946,Z7783,Z574⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5448 u100 100),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2631,Z6088,Z2631,Z2631⟩,⟨Z3829,Z6814,Z3829,Z3829⟩⟩,⟨⟨Z770,(R Z5035 u127 127),Z770,Z770⟩,⟨Z1827,(R Z5570 u93 93),Z1827,Z1827⟩,⟨(R u57 Z2945 57),(R Z6298 u80 80),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4214,(R Z6943 u80 80),Z4214,Z4214⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4307,(R Z7032 u52 52),(R u65 Z19 65)⟩,⟨(R u65 Z849 65),(R Z5196 u100 100),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1948 u40 40) u46 46) u54 54),(R Z5592 u100 100),(R (R (R Z1948 u40 40) u46 46) u54 54),(R (R (R Z1948 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6356,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z247,Z4724,Z7261,Z247⟩,⟨(R (R Z1075 u93 93) u117 117),Z5319,(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨(R u107 Z2222 107),(R Z5691 u100 100),(R u107 Z2222 107),(R u107 Z2222 107)⟩,⟨Z3385,(R Z6576 u99 99),Z3385,Z3385⟩⟩,⟨⟨Z467,(R (R Z4845 u100 100) u117 117),Z7553,Z467⟩,⟨(R u92 Z1328 92),(R Z5399 u117 117),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨(R u107 Z2428 107),Z5978,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3666,Z6742,Z3666,Z3666⟩⟩,⟨⟨Z625,(R Z4972 u93 93),(R (R Z7830 u52 52) u99 99),Z625⟩,⟨(R u30 Z1608 30),(R Z5507 u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u84 Z2705 84),(R Z6144 u99 99),(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3884,Z6859,Z3884,Z3884⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4408 u93 93) u117 117),(R Z7078 u80 80),Z35⟩,⟨Z899,(R Z5222 u93 93),Z899,Z899⟩,⟨Z1969,(R Z5613 u117 117),Z1969,Z1969⟩,⟨Z3071,Z6400,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z308 7),(R Z4750 u127 127),(R Z7294 u80 80),(R u7 Z308 7)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z5336 u93 93) u117 117),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2258,(R Z5770 u117 117),Z2258,Z2258⟩,⟨Z3443,Z6626,Z3443,Z3443⟩⟩,⟨⟨Z488,Z4883,(R Z7628 u52 52),Z488⟩,⟨(R u92 (R u84 Z1425 84) 92),(R Z5417 u127 127),(R u92 (R u84 Z1425 84) 92),(R u92 (R u84 Z1425 84) 92)⟩,⟨(R u57 Z2518 57),Z6020,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3738,(R Z6764 u80 80),Z3738,Z3738⟩⟩,⟨⟨(R u30 Z669 30),(R Z4990 u127 127),(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1714,(R (R Z5525 u93 93) u100 100),Z1714,Z1714⟩,⟨Z2825,Z6202,Z2825,Z2825⟩,⟨Z4018,Z6884,Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4462,(R Z7145 u99 99),(R u65 Z67 65)⟩,⟨(R Z942 u20 20),Z5242,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z2083,(R Z5642 u127 127),Z2083,Z2083⟩,⟨(R (R Z3232 u61 61) u64 64),(R Z6444 u52 52),(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4795 u117 117),(R (R Z7421 u52 52) u80 80),(R u7 Z335 7)⟩,⟨(R u71 Z1171 71),(R Z5353 u100 100),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2306,(R Z5833 u117 117),Z2306,Z2306⟩,⟨Z3506,(R Z6668 u52 52),Z3506,Z3506⟩⟩,⟨⟨Z546,Z4927,(R Z7708 u88 88),Z546⟩,⟨(R u30 Z1455 30),Z5435,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2596,Z6054,Z2596,Z2596⟩,⟨Z3801,Z6794,Z3801,Z3801⟩⟩,⟨⟨(R u7 Z719 7),Z5010,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1762 u100 100),(R Z5548 u93 93),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R (R Z2875 u103 103) u117 117) u127 127),Z6260,(R (R (R Z2875 u103 103) u117 117) u127 127),(R (R (R Z2875 u103 103) u117 117) u127 127)⟩,⟨Z4082,(R Z6910 u99 99),Z4082,Z4082⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4633 u117 117),Z7180,(R Z162 u20 20)⟩,⟨(R u92 (R u84 Z1016 84) 92),Z5287,(R u92 (R u84 Z1016 84) 92),(R u92 (R u84 Z1016 84) 92)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5664 u100 100),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3337,(R Z6502 u88 88),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z418 65),(R Z4824 u93 93),(R (R Z7471 u80 80) u99 99),(R u65 Z418 65)⟩,⟨Z1235,Z5371,Z1235,Z1235⟩,⟨(R u126 Z2384 126),(R Z5868 u127 127),(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3609,(R Z6720 u88 88),Z3609,Z3609⟩⟩,⟨⟨Z581,Z4950,(R Z7796 u52 52),Z581⟩,⟨Z1555,(R Z5460 u117 117),Z1555,Z1555⟩,⟨Z2643,Z6100,Z2643,Z2643⟩,⟨Z3840,(R Z6818 u88 88),Z3840,Z3840⟩⟩,⟨⟨Z775,Z5040,Z775,Z775⟩,⟨Z1871,(R Z5575 u93 93),Z1871,Z1871⟩,⟨(R u121 Z2949 121),(R (R Z6308 u80 80) u88 88),(R u121 Z2949 121),(R u121 Z2949 121)⟩,⟨(R Z4240 u117 117),Z6963,(R Z4240 u117 117),(R Z4240 u117 117)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4256,(R (R Z6990 u52 52) u88 88),(R u1 Z5 1)⟩,⟨Z782,(R Z5047 u117 117),Z782,Z782⟩,⟨Z1894,(R (R Z5580 u93 93) u127 127),Z1894,Z1894⟩,⟨(R u121 Z2954 121),(R (R Z6324 u80 80) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u84 Z181 84),Z4666,(R (R Z7200 u52 52) u80 80),(R u84 Z181 84)⟩,⟨Z1032,(R Z5303 u117 117),Z1032,Z1032⟩,⟨Z2171,(R Z5669 u100 100),Z2171,Z2171⟩,⟨Z3353,(R Z6512 u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u65 Z428 65),Z4830,(R Z7494 u99 99),(R u65 Z428 65)⟩,⟨(R u121 Z1270 121),(R Z5378 u117 117),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u126 Z2393 126),Z5956,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3644,Z6728,Z3644,Z3644⟩⟩,⟨⟨(R u92 Z592 92),Z4956,(R Z7802 u99 99),(R u92 Z592 92)⟩,⟨Z1574,(R Z5487 u127 127),Z1574,Z1574⟩,⟨(R Z2660 u99 99),Z6114,(R Z2660 u99 99),(R Z2660 u99 99)⟩,⟨Z3861,(R (R Z6832 u88 88) u99 99),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R Z4369 u93 93),(R Z7051 u52 52),(R u65 Z24 65)⟩,⟨Z859,Z5202,Z859,Z859⟩,⟨(R u104 Z1953 104),(R (R Z5597 u100 100) u127 127),(R u104 Z1953 104),(R u104 Z1953 104)⟩,⟨(R u57 Z3019 57),Z6370,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z287,Z4736,Z7269,Z287⟩,⟨(R u30 Z1081 30),Z5324,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u107 (R Z2237 u99 99) 107),(R (R Z5697 u100 100) u127 127),(R u107 (R Z2237 u99 99) 107),(R u107 (R Z2237 u99 99) 107)⟩,⟨Z3413,(R Z6596 u52 52),Z3413,Z3413⟩⟩,⟨⟨Z476,Z4853,Z7601,Z476⟩,⟨(R Z1364 u28 28),Z5406,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2475 u40 40) u46 46) u64 64),Z5994,(R (R (R Z2475 u40 40) u46 46) u64 64),(R (R (R Z2475 u40 40) u46 46) u64 64)⟩,⟨Z3674,Z6748,Z3674,Z3674⟩⟩,⟨⟨(R Z649 u93 93),(R Z4977 u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1659,(R Z5513 u93 93),Z1659,Z1659⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6164 u52 52),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3951,(R Z6865 u99 99),Z3951,Z3951⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4420 u93 93) u127 127),Z7099,(R u1 Z40 1)⟩,⟨(R u84 Z905 84),(R Z5228 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u7 Z1995 7),Z5627,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u92 Z3107 92),Z6416,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u71 Z318 71),Z4774,(R Z7370 u99 99),(R u71 Z318 71)⟩,⟨(R u7 Z1135 7),Z5341,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 Z2269 107),(R Z5779 u117 117),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3470,(R Z6640 u99 99),Z3470,Z3470⟩⟩,⟨⟨Z493,(R Z4893 u127 127),Z7659,Z493⟩,⟨(R u92 Z1432 92),(R Z5423 u93 93),(R u92 Z1432 92),(R u92 Z1432 92)⟩,⟨(R u121 Z2547 121),Z6030,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3758,(R Z6780 u80 80),Z3758,Z3758⟩⟩,⟨⟨(R (R Z699 u80 80) u94 94),(R Z4996 u100 100),(R (R Z699 u80 80) u94 94),(R (R Z699 u80 80) u94 94)⟩,⟨Z1729,(R (R Z5530 u93 93) u100 100),Z1729,Z1729⟩,⟨Z2830,Z6212,Z2830,Z2830⟩,⟨Z4031,Z6889,Z4031,Z4031⟩⟩⟩,⟨⟨⟨Z88,(R Z4488 u100 100),Z7151,Z88⟩,⟨(R u84 Z950 84),(R Z5247 u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u121 Z2117 121),(R Z5647 u117 117),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3319,Z6464,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z342 7),Z4800,(R (R (R Z7442 u52 52) u80 80) u88 88),(R u7 Z342 7)⟩,⟨Z1184,(R (R Z5359 u100 100) u117 117),Z1184,Z1184⟩,⟨(R (R Z2319 u46 46) u61 61),Z5850,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3545,(R Z6696 u52 52),Z3545,Z3545⟩⟩,⟨⟨Z553,(R Z4938 u93 93),(R (R (R Z7716 u52 52) u88 88) u99 99),Z553⟩,⟨(R u62 (R u30 Z1507 30) 62),Z5440,(R u62 (R u30 Z1507 30) 62),(R u62 (R u30 Z1507 30) 62)⟩,⟨Z2610,Z6070,Z2610,Z2610⟩,⟨Z3818,Z6802,Z3818,Z3818⟩⟩,⟨⟨(R u71 Z742 71),Z5018,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1787 u43 43),(R (R Z5562 u93 93) u117 117),(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6272,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨(R Z4105 u117 117),(R Z6932 u80 80),(R Z4105 u117 117),(R Z4105 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4266 u100 100),Z7013,(R u1 Z12 1)⟩,⟨(R u1 Z817 1),(R Z5051 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R Z1920 u103 103) u117 117),(R Z5584 u93 93),(R (R Z1920 u103 103) u117 117),(R (R Z1920 u103 103) u117 117)⟩,⟨(R u121 Z2958 121),(R Z6336 u80 80),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4691 u127 127),Z7219,(R u7 (R u1 Z205 1) 7)⟩,⟨Z1046,(R (R Z5309 u117 117) u127 127),Z1046,Z1046⟩,⟨Z2180,(R Z5681 u100 100),Z2180,Z2180⟩,⟨Z3372,(R (R Z6526 u52 52) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z440,Z4836,(R Z7537 u52 52),Z440⟩,⟨(R Z1282 u93 93),Z5391,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2409,Z5964,Z2409,Z2409⟩,⟨Z3651,Z6732,Z3651,Z3651⟩⟩,⟨⟨Z605,Z4963,Z7814,Z605⟩,⟨(R Z1600 u93 93),Z5494,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨Z2693,Z6124,Z2693,Z2693⟩,⟨Z3866,(R (R Z6837 u52 52) u88 88),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4390 u93 93),(R Z7061 u99 99),(R u65 Z28 65)⟩,⟨(R Z886 u20 20),Z5206,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1960,Z5602,Z1960,Z1960⟩,⟨(R u57 Z3031 57),Z6378,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z293,Z4741,(R Z7275 u99 99),Z293⟩,⟨(R u30 Z1090 30),(R (R Z5328 u93 93) u100 100),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u107 (R Z2241 u99 99) 107),(R Z5728 u117 117),(R u107 (R Z2241 u99 99) 107),(R u107 (R Z2241 u99 99) 107)⟩,⟨Z3425,Z6606,Z3425,Z3425⟩⟩,⟨⟨Z481,Z4863,Z7609,Z481⟩,⟨(R u92 Z1373 92),Z5410,(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨(R u104 Z2482 104),(R Z6002 u99 99),(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3708,(R Z6753 u88 88),Z3708,Z3708⟩⟩,⟨⟨Z653,Z4981,Z653,Z653⟩,⟨(R u1 Z1674 1),(R (R Z5517 u93 93) u117 117),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u126 Z2809 126),Z6178,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3982,Z6871,Z3982,Z3982⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4432,Z7110,(R u1 Z44 1)⟩,⟨Z909,(R Z5232 u93 93),Z909,Z909⟩,⟨(R u104 Z2071 104),Z5633,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u126 Z3197 126),(R Z6424 u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z324 71),(R Z4785 u93 93),(R Z7402 u80 80),(R u71 Z324 71)⟩,⟨(R u7 Z1143 7),Z5346,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 Z2275 107),(R (R Z5785 u117 117) u127 127),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3489,(R (R Z6648 u52 52) u99 99),Z3489,Z3489⟩⟩,⟨⟨(R Z515 u43 43),(R Z4903 u127 127),(R Z7669 u99 99),(R Z515 u43 43)⟩,⟨(R u92 (R u84 Z1437 84) 92),(R (R Z5427 u93 93) u117 117),(R u92 (R u84 Z1437 84) 92),(R u92 (R u84 Z1437 84) 92)⟩,⟨Z2570,Z6040,Z2570,Z2570⟩,⟨Z3763,(R (R Z6786 u80 80) u99 99),Z3763,Z3763⟩⟩,⟨⟨(R (R Z704 u80 80) u94 94),(R Z5000 u100 100),(R (R Z704 u80 80) u94 94),(R (R Z704 u80 80) u94 94)⟩,⟨Z1755,(R (R Z5538 u93 93) u117 117),Z1755,Z1755⟩,⟨Z2837,(R Z6228 u52 52),Z2837,Z2837⟩,⟨Z4056,(R Z6894 u99 99),Z4056,Z4056⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4530,(R (R Z7156 u52 52) u99 99),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z999 84),(R Z5252 u100 100),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5651 u127 127),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨Z3323,Z6480,Z3323,Z3323⟩⟩,⟨⟨Z387,(R Z4812 u127 127),(R (R Z7461 u80 80) u99 99),Z387⟩,⟨Z1202,Z5363,Z1202,Z1202⟩,⟨Z2336,(R (R Z5859 u117 117) u127 127),Z2336,Z2336⟩,⟨Z3550,Z6708,Z3550,Z3550⟩⟩,⟨⟨Z561,Z4942,(R Z7774 u52 52),Z561⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5444 u100 100),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2625,Z6078,Z2625,Z2625⟩,⟨Z3826,Z6810,Z3826,Z3826⟩⟩,⟨⟨(R u71 Z749 71),Z5031,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1791 u43 43),(R Z5566 u93 93),(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨(R (R Z2926 u88 88) u128 128),Z6292,(R (R Z2926 u88 88) u128 128),(R (R Z2926 u88 88) u128 128)⟩,⟨Z4192,(R Z6938 u80 80),Z4192,Z4192⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4298 u117 117),Z7023,(R u1 Z16 1)⟩,⟨(R u65 Z843 65),Z5193,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1924,(R Z5588 u100 100),Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z6348 u80 80),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4703,(R (R Z7241 u88 88) u99 99),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1072 u117 117),(R Z5315 u100 100),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨Z2187,(R Z5688 u100 100),Z2187,Z2187⟩,⟨Z3378,Z6570,Z3378,Z3378⟩⟩,⟨⟨Z459,(R Z4841 u100 100),(R Z7546 u99 99),Z459⟩,⟨(R (R Z1312 u28 28) u58 58),Z5395,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2425,(R Z5972 u80 80),Z2425,Z2425⟩,⟨Z3661,(R Z6737 u88 88),Z3661,Z3661⟩⟩,⟨⟨Z620,(R Z4968 u93 93),(R Z7827 u99 99),Z620⟩,⟨(R Z1604 u127 127),(R Z5502 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u84 Z2699 84),Z6136,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3881,(R Z6854 u52 52),Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4403 u93 93),(R Z7073 u80 80),(R u65 Z32 65)⟩,⟨(R u84 Z894 84),(R Z5210 u100 100),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u104 Z1965 104),Z5610,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z6392,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨Z297,(R Z4747 u117 117),Z7289,Z297⟩,⟨Z1121,(R Z5333 u93 93),Z1121,Z1121⟩,⟨Z2255,(R Z5742 u127 127),Z2255,Z2255⟩,⟨Z3434,Z6620,Z3434,Z3434⟩⟩,⟨⟨Z485,(R Z4867 u127 127),(R (R Z7616 u52 52) u99 99),Z485⟩,⟨Z1393,(R (R Z5414 u117 117) u127 127),Z1393,Z1393⟩,⟨Z2507,Z6014,Z2507,Z2507⟩,⟨Z3733,Z6760,Z3733,Z3733⟩⟩,⟨⟨(R u30 Z658 30),(R Z4987 u117 117),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u65 Z1704 65),(R (R Z5521 u93 93) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2816 126),(R Z6190 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z4004 u100 100),Z6880,(R Z4004 u100 100),(R Z4004 u100 100)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4448,Z7137,(R u65 Z64 65)⟩,⟨Z932,Z5236,Z932,Z932⟩,⟨(R u104 (R (R Z2078 u100 100) u103 103) 104),(R Z5639 u117 117),(R u104 (R (R Z2078 u100 100) u103 103) 104),(R u104 (R (R Z2078 u100 100) u103 103) 104)⟩,⟨(R u126 Z3207 126),Z6438,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u71 Z330 71),Z4792,(R Z7415 u80 80),(R u71 Z330 71)⟩,⟨(R u7 Z1149 7),Z5350,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2287,Z5829,Z2287,Z2287⟩,⟨Z3501,Z6660,Z3501,Z3501⟩⟩,⟨⟨(R u107 Z535 107),Z4924,(R Z7701 u88 88),(R u107 Z535 107)⟩,⟨(R u92 Z1443 92),(R Z5431 u100 100),(R u92 Z1443 92),(R u92 Z1443 92)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6048,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3778,(R (R Z6791 u52 52) u80 80),Z3778,Z3778⟩⟩,⟨⟨(R u7 Z713 7),Z5006,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1759 u100 100),(R Z5544 u93 93),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨Z2850,Z6244,Z2850,Z2850⟩,⟨(R Z4068 u93 93),(R Z6899 u52 52),(R Z4068 u93 93),(R Z4068 u93 93)⟩⟩⟩,⟨⟨⟨Z141,Z4571,Z7167,Z141⟩,⟨(R u92 (R u84 Z1010 84) 92),(R (R Z5257 u100 100) u127 127),(R u92 (R u84 Z1010 84) 92),(R u92 (R u84 Z1010 84) 92)⟩,⟨Z2140,(R Z5660 u100 100),Z2140,Z2140⟩,⟨Z3328,Z6492,Z3328,Z3328⟩⟩,⟨⟨(R u1 Z401 1),(R Z4820 u93 93),(R (R Z7466 u52 52) u80 80),(R u1 Z401 1)⟩,⟨Z1206,Z5368,Z1206,Z1206⟩,⟨(R u126 Z2377 126),(R (R Z5865 u117 117) u127 127),(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3572,Z6715,Z3572,Z3572⟩⟩,⟨⟨(R u92 Z575 92),Z4947,(R Z7785 u52 52),(R u92 Z575 92)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5449 u100 100),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2632,Z6092,Z2632,Z2632⟩,⟨Z3830,Z6815,Z3830,Z3830⟩⟩,⟨⟨Z771,Z5036,Z771,Z771⟩,⟨Z1833,(R Z5572 u93 93),Z1833,Z1833⟩,⟨(R u57 Z2946 57),(R Z6300 u80 80),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4230,(R (R Z6944 u52 52) u80 80),Z4230,Z4230⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4308,Z7045,(R u65 Z20 65)⟩,⟨(R u65 Z851 65),Z5197,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5593 u100 100),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z6358 u88 88),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z267,(R Z4730 u127 127),(R Z7263 u52 52),Z267⟩,⟨Z1076,Z5320,Z1076,Z1076⟩,⟨(R u107 Z2225 107),(R Z5693 u100 100),(R u107 Z2225 107),(R u107 Z2225 107)⟩,⟨Z3386,Z6580,Z3386,Z3386⟩⟩,⟨⟨Z469,(R Z4846 u100 100),Z7561,Z469⟩,⟨(R Z1339 u94 94),Z5401,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u107 Z2434 107),Z5980,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3668,Z6744,Z3668,Z3668⟩⟩,⟨⟨Z629,(R Z4973 u93 93),Z7837,Z629⟩,⟨(R u30 Z1609 30),(R Z5508 u127 127),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u84 Z2707 84),Z6148,(R u84 Z2707 84),(R u84 Z2707 84)⟩,⟨Z3885,Z6860,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4415 u93 93),(R Z7079 u80 80),(R u1 Z36 1)⟩,⟨(R u84 Z901 84),(R (R Z5223 u93 93) u100 100),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1975,Z5614,Z1975,Z1975⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z6404,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z314 7),Z4768,(R Z7298 u80 80),(R u7 Z314 7)⟩,⟨(R Z1127 u94 94),(R Z5337 u93 93),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2259,Z5771,Z2259,Z2259⟩,⟨Z3445,Z6628,Z3445,Z3445⟩⟩,⟨⟨Z489,Z4887,Z7629,Z489⟩,⟨(R u92 Z1426 92),(R Z5418 u93 93),(R u92 Z1426 92),(R u92 Z1426 92)⟩,⟨(R u57 Z2522 57),(R Z6022 u52 52),(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3739,Z6771,Z3739,Z3739⟩⟩,⟨⟨(R Z674 u46 46),(R Z4991 u100 100),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1723,(R (R Z5526 u93 93) u100 100),Z1723,Z1723⟩,⟨Z2826,Z6204,Z2826,Z2826⟩,⟨Z4022,Z6885,Z4022,Z4022⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4465 u127 127),Z7146,(R u65 Z68 65)⟩,⟨Z943,(R Z5243 u117 117),Z943,Z943⟩,⟨(R u57 Z2089 57),(R Z5643 u117 117),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6448,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z336 7),Z4796,(R (R Z7427 u80 80) u99 99),(R u7 Z336 7)⟩,⟨(R u71 Z1172 71),(R Z5355 u100 100),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2310,(R (R Z5834 u117 117) u127 127),Z2310,Z2310⟩,⟨Z3517,Z6670,Z3517,Z3517⟩⟩,⟨⟨Z547,Z4932,(R Z7709 u88 88),Z547⟩,⟨Z1461,Z5436,Z1461,Z1461⟩,⟨Z2598,Z6056,Z2598,Z2598⟩,⟨Z3803,(R Z6795 u88 88),Z3803,Z3803⟩⟩,⟨⟨(R u7 Z720 7),(R Z5011 u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1763,(R Z5549 u93 93),Z1763,Z1763⟩,⟨(R (R Z2876 u103 103) u127 127),Z6264,(R (R Z2876 u103 103) u127 127),(R (R Z2876 u103 103) u127 127)⟩,⟨Z4094,Z6913,Z4094,Z4094⟩⟩⟩,⟨⟨⟨Z163,Z4650,(R Z7181 u99 99),Z163⟩,⟨(R (R u84 Z1019 84) u88 88),(R Z5288 u117 117),(R (R u84 Z1019 84) u88 88),(R (R u84 Z1019 84) u88 88)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z5665 u100 100),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3339,(R Z6504 u88 88),Z3339,Z3339⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4825 u93 93) u127 127),(R (R (R Z7472 u52 52) u80 80) u99 99),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z5372 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u126 Z2386 126),(R Z5869 u117 117),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3610,Z6723,Z3610,Z3610⟩⟩,⟨⟨(R u92 Z582 92),(R Z4951 u127 127),(R Z7797 u99 99),(R u92 Z582 92)⟩,⟨Z1557,(R Z5463 u127 127),Z1557,Z1557⟩,⟨Z2644,Z6102,Z2644,Z2644⟩,⟨Z3854,(R Z6822 u99 99),Z3854,Z3854⟩⟩,⟨⟨Z776,Z5042,Z776,Z776⟩,⟨Z1879,(R (R Z5576 u93 93) u127 127),Z1879,Z1879⟩,⟨(R u121 Z2950 121),(R Z6316 u80 80),(R u121 Z2950 121),(R u121 Z2950 121)⟩,⟨Z4246,(R Z6964 u99 99),Z4246,Z4246⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4259 u93 93),Z7005,(R u1 Z6 1)⟩,⟨Z783,Z5048,Z783,Z783⟩,⟨Z1897,(R (R Z5581 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u121 Z2955 121),(R Z6326 u80 80),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u84 Z184 84),(R Z4670 u127 127),Z7207,(R u84 Z184 84)⟩,⟨Z1034,Z5304,Z1034,Z1034⟩,⟨Z2173,(R Z5670 u100 100),Z2173,Z2173⟩,⟨Z3355,(R Z6518 u88 88),Z3355,Z3355⟩⟩,⟨⟨(R u65 Z430 65),Z4831,(R Z7505 u99 99),(R u65 Z430 65)⟩,⟨(R u121 Z1271 121),Z5379,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u126 Z2394 126),Z5958,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3645,(R Z6729 u52 52),Z3645,Z3645⟩⟩,⟨⟨(R Z594 u80 80),Z4960,Z7804,(R Z594 u80 80)⟩,⟨Z1577,Z5488,Z1577,Z1577⟩,⟨Z2661,Z6116,Z2661,Z2661⟩,⟨Z3862,(R Z6833 u88 88),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4371 u93 93),Z7055,(R u65 Z25 65)⟩,⟨Z864,Z5203,Z864,Z864⟩,⟨(R u104 Z1954 104),Z5598,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u57 Z3020 57),Z6372,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z290,(R Z4737 u93 93),(R Z7270 u52 52),Z290⟩,⟨Z1082,Z5325,Z1082,Z1082⟩,⟨(R u107 Z2238 107),Z5710,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3415,Z6600,Z3415,Z3415⟩⟩,⟨⟨Z478,Z4857,Z7604,Z478⟩,⟨(R Z1365 u28 28),(R Z5407 u127 127),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5996,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3675,(R Z6749 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z4978 u93 93) u127 127),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u1 Z1663 1),(R Z5514 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6168,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨(R Z3959 u117 117),(R Z6866 u99 99),(R Z3959 u117 117),(R Z3959 u117 117)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4421 u100 100),(R Z7100 u99 99),(R u1 Z41 1)⟩,⟨(R u84 Z906 84),(R Z5229 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u7 Z1996 7),Z5629,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u92 Z3117 92),Z6418,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨(R u71 Z319 71),Z4777,Z7373,(R u71 Z319 71)⟩,⟨(R u7 Z1137 7),Z5342,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 Z2271 107),Z5780,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3471,(R Z6642 u99 99),Z3471,Z3471⟩⟩,⟨⟨Z496,Z4896,(R Z7660 u99 99),Z496⟩,⟨(R u92 Z1433 92),(R Z5424 u93 93),(R u92 Z1433 92),(R u92 Z1433 92)⟩,⟨(R u121 Z2548 121),Z6032,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3759,(R (R Z6782 u80 80) u88 88),Z3759,Z3759⟩⟩,⟨⟨(R (R Z701 u80 80) u94 94),(R Z4997 u100 100),(R (R Z701 u80 80) u94 94),(R (R Z701 u80 80) u94 94)⟩,⟨Z1743,(R (R (R Z5531 u93 93) u100 100) u127 127),Z1743,Z1743⟩,⟨Z2833,Z6218,Z2833,Z2833⟩,⟨Z4042,(R Z6890 u88 88),Z4042,Z4042⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4490 u100 100),(R Z7152 u99 99),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z952 84),(R Z5248 u100 100),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u121 Z2119 121),(R Z5648 u117 117),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3320,(R Z6466 u99 99),Z3320,Z3320⟩⟩,⟨⟨(R u71 Z361 71),(R Z4801 u100 100),(R Z7453 u80 80),(R u71 Z361 71)⟩,⟨Z1196,(R Z5360 u100 100),Z1196,Z1196⟩,⟨(R (R Z2320 u46 46) u61 61),Z5854,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3546,Z6698,Z3546,Z3546⟩⟩,⟨⟨Z555,Z4939,(R Z7727 u88 88),Z555⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5441,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨Z2611,Z6072,Z2611,Z2611⟩,⟨Z3821,Z6805,Z3821,Z3821⟩⟩,⟨⟨(R u71 Z745 71),Z5019,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1788,(R Z5563 u93 93),Z1788,Z1788⟩,⟨(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),Z6280,(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64),(R (R (R (R Z2904 u40 40) u52 52) u54 54) u64 64)⟩,⟨Z4114,(R Z6933 u80 80),Z4114,Z4114⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4286,(R Z7016 u99 99),(R u1 Z13 1)⟩,⟨(R u1 Z823 1),(R Z5052 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R (R Z1921 u103 103) u117 117),(R (R Z5585 u93 93) u127 127),(R (R Z1921 u103 103) u117 117),(R (R Z1921 u103 103) u117 117)⟩,⟨(R u121 Z2959 121),(R Z6340 u80 80),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4695 u117 117),(R Z7220 u99 99),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1047,(R Z5311 u127 127),Z1047,Z1047⟩,⟨Z2183,(R (R Z5683 u100 100) u117 117),Z2183,Z2183⟩,⟨Z3373,(R (R Z6528 u52 52) u88 88),Z3373,Z3373⟩⟩,⟨⟨Z452,(R Z4837 u127 127),Z7538,Z452⟩,⟨Z1288,Z5392,Z1288,Z1288⟩,⟨Z2411,Z5966,Z2411,Z2411⟩,⟨Z3653,(R Z6733 u80 80),Z3653,Z3653⟩⟩,⟨⟨Z609,(R Z4965 u127 127),(R Z7815 u52 52),Z609⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5495 u117 117),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2694,(R Z6126 u88 88),Z2694,Z2694⟩,⟨Z3868,Z6848,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4392 u93 93),Z7064,(R u65 Z29 65)⟩,⟨(R Z890 u20 20),(R Z5207 u127 127),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R u104 Z1961 104),(R Z5604 u117 117),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u57 Z3033 57),Z6380,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z294,Z4744,(R (R Z7276 u52 52) u99 99),Z294⟩,⟨Z1108,(R Z5329 u93 93),Z1108,Z1108⟩,⟨Z2242,Z5732,Z2242,Z2242⟩,⟨Z3427,Z6614,Z3427,Z3427⟩⟩,⟨⟨Z482,(R Z4864 u117 117),(R Z7610 u52 52),Z482⟩,⟨(R u92 Z1375 92),(R Z5411 u127 127),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u104 Z2485 104),(R Z6004 u99 99),(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3710,Z6756,Z3710,Z3710⟩⟩,⟨⟨Z654,Z4983,Z654,Z654⟩,⟨(R u65 Z1692 65),(R Z5518 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2812 126),Z6180,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨Z3986,(R Z6872 u52 52),Z3986,Z3986⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4437,(R Z7111 u99 99),(R u1 Z45 1)⟩,⟨Z910,(R Z5233 u93 93),Z910,Z910⟩,⟨(R u104 Z2072 104),(R Z5634 u117 117),(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u126 Z3198 126),Z6428,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4786,(R Z7403 u80 80),(R u71 Z325 71)⟩,⟨(R u7 Z1145 7),Z5347,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 Z2278 107),(R Z5787 u127 127),(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3491,(R Z6650 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R Z518 u43 43),Z4921,(R (R Z7671 u52 52) u99 99),(R Z518 u43 43)⟩,⟨(R u92 (R u84 Z1438 84) 92),(R Z5428 u93 93),(R u92 (R u84 Z1438 84) 92),(R u92 (R u84 Z1438 84) 92)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6042 u80 80),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3764,(R Z6787 u80 80),Z3764,Z3764⟩⟩,⟨⟨Z705,(R (R Z5001 u100 100) u127 127),Z705,Z705⟩,⟨Z1756,(R Z5539 u93 93),Z1756,Z1756⟩,⟨Z2839,Z6232,Z2839,Z2839⟩,⟨Z4060,Z6895,Z4060,Z4060⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4535,(R Z7157 u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1000 84),(R (R Z5254 u100 100) u117 117),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u121 Z2126 121),(R Z5652 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3324,Z6484,Z3324,Z3324⟩⟩,⟨⟨(R u1 Z389 1),(R Z4813 u93 93),(R Z7462 u80 80),(R u1 Z389 1)⟩,⟨(R Z1203 u20 20),Z5365,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2342,(R Z5861 u127 127),Z2342,Z2342⟩,⟨Z3563,(R Z6710 u52 52),Z3563,Z3563⟩⟩,⟨⟨Z564,Z4944,(R Z7778 u99 99),Z564⟩,⟨(R u62 (R u30 Z1516 30) 62),(R Z5446 u100 100),(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2626,Z6080,Z2626,Z2626⟩,⟨Z3827,(R Z6811 u99 99),Z3827,Z3827⟩⟩,⟨⟨(R u71 Z751 71),Z5033,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1820,(R (R Z5568 u93 93) u117 117),Z1820,Z1820⟩,⟨(R u57 Z2939 57),(R Z6294 u80 80),(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨(R Z4199 u93 93),(R (R Z6939 u80 80) u99 99),(R Z4199 u93 93),(R Z4199 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4300 u117 117),(R Z7025 u52 52),(R u1 Z17 1)⟩,⟨(R u65 Z845 65),(R Z5194 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R (R Z1945 u40 40) u46 46) u54 54),(R Z5590 u100 100),(R (R (R Z1945 u40 40) u46 46) u54 54),(R (R (R Z1945 u40 40) u46 46) u54 54)⟩,⟨(R u121 Z2963 121),Z6352,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z4707 u127 127),(R Z7244 u88 88),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1073 u93 93) u117 117),Z5316,(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨Z2188,(R (R Z5689 u100 100) u117 117),Z2188,Z2188⟩,⟨Z3382,Z6572,Z3382,Z3382⟩⟩,⟨⟨Z461,(R Z4842 u100 100),(R Z7548 u99 99),Z461⟩,⟨(R u92 Z1317 92),(R Z5396 u127 127),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R Z2426 u43 43),Z5974,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3663,Z6740,Z3663,Z3663⟩⟩,⟨⟨Z621,(R Z4969 u93 93),(R (R Z7828 u52 52) u99 99),Z621⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5503 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u84 Z2701 84),Z6138,(R u84 Z2701 84),(R u84 Z2701 84)⟩,⟨Z3882,(R Z6856 u99 99),Z3882,Z3882⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4405 u93 93) u117 117),(R Z7074 u80 80),(R u65 Z33 65)⟩,⟨Z895,(R Z5218 u117 117),Z895,Z895⟩,⟨(R u104 Z1966 104),Z5611,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u121 Z3059 121),(R Z6394 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z304 7),Z4748,(R Z7290 u52 52),(R u7 Z304 7)⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z5334 u93 93),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2256,(R Z5746 u127 127),Z2256,Z2256⟩,⟨Z3439,(R Z6622 u52 52),Z3439,Z3439⟩⟩,⟨⟨Z486,Z4881,(R Z7621 u52 52),Z486⟩,⟨(R u92 Z1421 92),Z5415,(R u92 Z1421 92),(R u92 Z1421 92)⟩,⟨(R u57 Z2509 57),Z6016,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3735,Z6761,Z3735,Z3735⟩⟩,⟨⟨Z663,Z4988,Z663,Z663⟩,⟨(R Z1706 u99 99),(R (R Z5522 u93 93) u100 100),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u126 Z2818 126),(R Z6192 u88 88),(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨Z4006,(R Z6881 u52 52),Z4006,Z4006⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4451,Z7141,(R u65 Z65 65)⟩,⟨(R Z938 u20 20),Z5237,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 (R (R Z2079 u100 100) u103 103) 104),Z5640,(R u104 (R (R Z2079 u100 100) u103 103) 104),(R u104 (R (R Z2079 u100 100) u103 103) 104)⟩,⟨(R (R u126 (R Z3210 u94 94) 126) u128 128),Z6440,(R (R u126 (R Z3210 u94 94) 126) u128 128),(R (R u126 (R Z3210 u94 94) 126) u128 128)⟩⟩,⟨⟨(R (R u71 Z333 71) u103 103),Z4793,(R (R Z7416 u80 80) u99 99),(R (R u71 Z333 71) u103 103)⟩,⟨(R u71 Z1167 71),(R Z5351 u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2294 u100 100),(R Z5831 u127 127),(R Z2294 u100 100),(R Z2294 u100 100)⟩,⟨Z3503,Z6664,Z3503,Z3503⟩⟩,⟨⟨(R u107 Z538 107),(R Z4925 u100 100),(R Z7704 u88 88),(R u107 Z538 107)⟩,⟨(R u30 Z1449 30),Z5432,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨Z2589,Z6050,Z2589,Z2589⟩,⟨Z3780,(R Z6792 u80 80),Z3780,Z3780⟩⟩,⟨⟨(R u7 Z714 7),Z5007,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1760 u100 100),(R Z5545 u93 93),(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6248,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z4069,Z6900,Z4069,Z4069⟩⟩⟩,⟨⟨⟨Z156,Z4582,(R Z7168 u52 52),Z156⟩,⟨(R u92 (R u84 Z1011 84) 92),Z5270,(R u92 (R u84 Z1011 84) 92),(R u92 (R u84 Z1011 84) 92)⟩,⟨Z2145,(R Z5661 u100 100),Z2145,Z2145⟩,⟨Z3333,(R Z6498 u88 88),Z3333,Z3333⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4822 u93 93) u117 117),(R (R Z7468 u80 80) u99 99),(R u1 Z402 1)⟩,⟨(R Z1207 u20 20),(R Z5369 u117 117),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u126 Z2380 126),Z5866,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3579,(R Z6716 u80 80),Z3579,Z3579⟩⟩,⟨⟨Z576,(R Z4948 u117 117),(R Z7792 u52 52),Z576⟩,⟨Z1553,(R Z5452 u100 100),Z1553,Z1553⟩,⟨Z2633,(R Z6094 u52 52),Z2633,Z2633⟩,⟨Z3833,(R Z6816 u52 52),Z3833,Z3833⟩⟩,⟨⟨Z772,Z5037,Z772,Z772⟩,⟨(R (R Z1839 u40 40) u52 52),(R (R Z5573 u93 93) u117 117),(R (R Z1839 u40 40) u52 52),(R (R Z1839 u40 40) u52 52)⟩,⟨(R u57 Z2947 57),(R Z6304 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨Z4235,(R Z6952 u99 99),Z4235,Z4235⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4311 u127 127),(R Z7046 u99 99),(R u65 Z21 65)⟩,⟨(R u65 Z853 65),Z5198,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R Z5594 u100 100) u117 117),(R (R (R Z1950 u40 40) u46 46) u54 54),(R (R (R Z1950 u40 40) u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R Z6360 u88 88),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z268,(R Z4732 u127 127),(R Z7265 u99 99),Z268⟩,⟨Z1077,Z5321,Z1077,Z1077⟩,⟨(R u107 Z2228 107),(R (R Z5694 u100 100) u117 117),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3388,Z6588,Z3388,Z3388⟩⟩,⟨⟨Z470,(R Z4847 u100 100),(R Z7580 u88 88),Z470⟩,⟨Z1341,Z5403,Z1341,Z1341⟩,⟨(R u107 Z2440 107),Z5984,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3670,Z6745,Z3670,Z3670⟩⟩,⟨⟨Z632,(R Z4974 u93 93),(R Z7838 u52 52),Z632⟩,⟨Z1614,(R (R Z5509 u93 93) u100 100),Z1614,Z1614⟩,⟨(R u84 Z2710 84),Z6154,(R u84 Z2710 84),(R u84 Z2710 84)⟩,⟨Z3895,(R Z6861 u52 52),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4416 u93 93),(R (R Z7080 u52 52) u80 80),(R u1 Z37 1)⟩,⟨(R u84 Z902 84),(R Z5224 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u7 Z1990 7),Z5615,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z6406 u88 88),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z315 7),(R Z4770 u93 93),(R (R Z7300 u80 80) u99 99),(R u7 Z315 7)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z5338 u93 93),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2260,Z5772,Z2260,Z2260⟩,⟨Z3446,(R Z6630 u99 99),Z3446,Z3446⟩⟩,⟨⟨Z490,(R Z4890 u117 117),(R (R Z7636 u88 88) u99 99),Z490⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5419 u93 93) u100 100),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨(R u121 Z2535 121),(R Z6024 u52 52),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3754,(R Z6772 u99 99),Z3754,Z3754⟩⟩,⟨⟨Z683,(R Z4992 u100 100),Z683,Z683⟩,⟨Z1724,(R (R Z5527 u93 93) u100 100),Z1724,Z1724⟩,⟨Z2827,(R Z6206 u99 99),Z2827,Z2827⟩,⟨Z4024,(R Z6886 u80 80),Z4024,Z4024⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4467 u127 127),Z7148,(R u65 Z69 65)⟩,⟨(R u84 Z945 84),Z5244,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u57 Z2093 57),Z5644,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z6450 u88 88),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u7 Z337 7),Z4797,(R (R Z7432 u52 52) u80 80),(R u7 Z337 7)⟩,⟨(R u71 Z1174 71),(R Z5356 u100 100),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2313,(R Z5836 u127 127),Z2313,Z2313⟩,⟨Z3519,Z6672,Z3519,Z3519⟩⟩,⟨⟨Z548,Z4934,(R (R Z7710 u52 52) u88 88),Z548⟩,⟨Z1464,Z5437,Z1464,Z1464⟩,⟨Z2602,(R Z6058 u88 88),Z2602,Z2602⟩,⟨Z3805,Z6798,Z3805,Z3805⟩⟩,⟨⟨(R u7 Z722 7),Z5014,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1764 u100 100),(R (R Z5550 u93 93) u127 127),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R (R Z2877 u103 103) u117 117) u127 127),(R Z6266 u99 99),(R (R (R Z2877 u103 103) u117 117) u127 127),(R (R (R Z2877 u103 103) u117 117) u127 127)⟩,⟨Z4098,Z6919,Z4098,Z4098⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4654,(R Z7194 u80 80),(R Z164 u20 20)⟩,⟨Z1023,(R Z5291 u127 127),Z1023,Z1023⟩,⟨(R Z2160 u58 58),(R Z5666 u100 100),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3341,(R (R Z6506 u88 88) u99 99),Z3341,Z3341⟩⟩,⟨⟨(R u65 Z422 65),(R Z4826 u100 100),(R (R Z7477 u52 52) u80 80),(R u65 Z422 65)⟩,⟨(R u57 Z1248 57),Z5375,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u126 Z2388 126),(R (R Z5871 u117 117) u127 127),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3613,(R Z6724 u99 99),Z3613,Z3613⟩⟩,⟨⟨(R u92 Z586 92),(R Z4952 u93 93),(R Z7799 u99 99),(R u92 Z586 92)⟩,⟨Z1560,Z5468,Z1560,Z1560⟩,⟨Z2646,Z6104,Z2646,Z2646⟩,⟨Z3858,Z6823,Z3858,Z3858⟩⟩,⟨⟨Z777,(R Z5043 u117 117),Z777,Z777⟩,⟨Z1885,(R (R Z5577 u93 93) u117 117),Z1885,Z1885⟩,⟨(R u121 Z2951 121),(R Z6318 u80 80),(R u121 Z2951 121),(R u121 Z2951 121)⟩,⟨Z4248,(R Z6969 u52 52),Z4248,Z4248⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4260 u93 93),(R Z7009 u99 99),(R u1 Z7 1)⟩,⟨Z811,Z5049,Z811,Z811⟩,⟨Z1902,(R (R Z5582 u93 93) u117 117),Z1902,Z1902⟩,⟨(R u121 Z2956 121),(R Z6328 u80 80),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z189 u100 100),Z4675,(R Z7208 u99 99),(R Z189 u100 100)⟩,⟨Z1041,(R Z5306 u127 127),Z1041,Z1041⟩,⟨Z2175,(R (R Z5671 u100 100) u127 127),Z2175,Z2175⟩,⟨Z3357,(R Z6520 u88 88),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z431 65),Z4832,Z7531,(R u65 Z431 65)⟩,⟨(R u121 Z1276 121),Z5380,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2401,Z5960,Z2401,Z2401⟩,⟨Z3647,Z6730,Z3647,Z3647⟩⟩,⟨⟨Z599,Z4961,Z7812,Z599⟩,⟨Z1579,(R Z5490 u117 117),Z1579,Z1579⟩,⟨(R Z2663 u99 99),Z6118,(R Z2663 u99 99),(R Z2663 u99 99)⟩,⟨Z3863,(R Z6835 u88 88),Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4374 u93 93) u100 100),Z7059,(R u65 Z26 65)⟩,⟨Z882,(R Z5204 u117 117),Z882,Z882⟩,⟨Z1956,Z5600,Z1956,Z1956⟩,⟨(R u57 Z3022 57),(R Z6374 u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z291,Z4738,Z7271,Z291⟩,⟨(R u30 Z1087 30),(R Z5326 u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u107 (R Z2239 u99 99) 107),(R Z5713 u117 117),(R u107 (R Z2239 u99 99) 107),(R u107 (R Z2239 u99 99) 107)⟩,⟨Z3422,(R Z6602 u99 99),Z3422,Z3422⟩⟩,⟨⟨Z479,Z4861,(R Z7605 u99 99),Z479⟩,⟨(R u92 Z1370 92),(R Z5408 u117 117),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R (R Z2479 u40 40) u64 64),Z5998,(R (R Z2479 u40 40) u64 64),(R (R Z2479 u40 40) u64 64)⟩,⟨Z3677,Z6750,Z3677,Z3677⟩⟩,⟨⟨(R Z651 u93 93),(R Z4979 u100 100),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨(R u1 Z1666 1),(R Z5515 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6172,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3967,(R (R Z6867 u52 52) u99 99),Z3967,Z3967⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4422 u100 100),Z7104,(R u1 Z42 1)⟩,⟨Z907,(R Z5230 u93 93),Z907,Z907⟩,⟨(R u7 Z1997 7),(R Z5631 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R Z3118 u128 128),Z6420,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R u71 Z320 71),Z4782,(R Z7398 u80 80),(R u71 Z320 71)⟩,⟨(R u7 Z1139 7),Z5344,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2272 107),(R Z5782 u127 127),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3472,(R Z6644 u99 99),Z3472,Z3472⟩⟩,⟨⟨Z499,(R Z4899 u117 117),Z7663,Z499⟩,⟨(R u92 (R u84 Z1434 84) 92),(R Z5425 u93 93),(R u92 (R u84 Z1434 84) 92),(R u92 (R u84 Z1434 84) 92)⟩,⟨(R Z2556 u117 117),Z6034,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3760,(R Z6784 u80 80),Z3760,Z3760⟩⟩,⟨⟨(R (R Z702 u80 80) u94 94),(R (R Z4998 u100 100) u117 117),(R (R Z702 u80 80) u94 94),(R (R Z702 u80 80) u94 94)⟩,⟨Z1744,(R Z5532 u93 93),Z1744,Z1744⟩,⟨Z2834,Z6224,Z2834,Z2834⟩,⟨(R Z4046 u127 127),Z6892,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4495 u100 100),(R Z7154 u99 99),(R u7 (R u1 Z99 1) 7)⟩,⟨Z969,(R Z5250 u100 100),Z969,Z969⟩,⟨(R u121 (R u107 Z2121 107) 121),(R (R Z5649 u117 117) u127 127),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨Z3321,(R Z6468 u99 99),Z3321,Z3321⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),Z4803,(R Z7457 u80 80),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1197,(R Z5361 u100 100),Z1197,Z1197⟩,⟨Z2330,(R Z5856 u127 127),Z2330,Z2330⟩,⟨Z3547,Z6700,Z3547,Z3547⟩⟩,⟨⟨Z557,(R Z4940 u100 100),(R Z7769 u99 99),Z557⟩,⟨(R u62 (R u30 Z1510 30) 62),(R Z5442 u127 127),(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨Z2612,(R Z6074 u99 99),Z2612,Z2612⟩,⟨Z3823,Z6806,Z3823,Z3823⟩⟩,⟨⟨(R u71 Z746 71),(R Z5020 u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1789 u43 43),(R Z5564 u93 93),(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨(R u104 Z2910 104),Z6284,(R u104 Z2910 104),(R u104 Z2910 104)⟩,⟨Z4190,(R (R Z6935 u80 80) u88 88),Z4190,Z4190⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4292,(R Z7018 u99 99),(R u1 Z14 1)⟩,⟨(R u1 Z825 1),(R (R Z5053 u117 117) u127 127),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1922 u117 117),(R (R Z5586 u93 93) u127 127),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2960 121),(R (R Z6342 u52 52) u80 80),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4699,Z7223,(R u7 (R u1 Z207 1) 7)⟩,⟨Z1049,(R Z5313 u93 93),Z1049,Z1049⟩,⟨Z2185,(R (R Z5686 u100 100) u127 127),Z2185,Z2185⟩,⟨Z3375,(R Z6530 u88 88),Z3375,Z3375⟩⟩,⟨⟨Z453,(R Z4838 u100 100),Z7542,Z453⟩,⟨(R u30 Z1293 30),(R Z5393 u117 117),(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨Z2415,Z5968,Z2415,Z2415⟩,⟨Z3656,Z6734,Z3656,Z3656⟩⟩,⟨⟨Z615,(R Z4966 u93 93),(R Z7819 u99 99),Z615⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5498 u127 127),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨(R u84 Z2696 84),(R Z6128 u88 88),(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3875,(R Z6849 u99 99),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4396 u93 93),Z7065,(R u65 Z30 65)⟩,⟨(R u84 Z891 84),(R Z5208 u93 93),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u104 Z1962 104),Z5605,(R u104 Z1962 104),(R u104 Z1962 104)⟩,⟨(R u121 Z3046 121),Z6386,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z295,Z4745,(R Z7281 u52 52),Z295⟩,⟨Z1109,(R Z5330 u93 93),Z1109,Z1109⟩,⟨Z2253,Z5738,Z2253,Z2253⟩,⟨Z3428,Z6616,Z3428,Z3428⟩⟩,⟨⟨Z483,Z4865,Z7611,Z483⟩,⟨Z1381,(R Z5412 u117 117),Z1381,Z1381⟩,⟨(R u104 Z2491 104),Z6006,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3712,(R Z6757 u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u30 Z655 30),Z4984,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u65 Z1694 65),(R Z5519 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u126 Z2813 126),Z6184,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z3996 u93 93),Z6878,(R Z3996 u93 93),(R Z3996 u93 93)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4445,(R Z7120 u88 88),(R u65 Z62 65)⟩,⟨Z915,(R (R Z5234 u93 93) u127 127),Z915,Z915⟩,⟨(R u104 Z2076 104),Z5636,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u126 Z3204 126),Z6434,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4787 u100 100),(R (R Z7404 u80 80) u99 99),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R Z5348 u117 117),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2280,(R Z5824 u117 117),Z2280,Z2280⟩,⟨Z3498,(R Z6652 u99 99),Z3498,Z3498⟩⟩,⟨⟨(R Z519 u43 43),Z4922,Z7674,(R Z519 u43 43)⟩,⟨(R u92 Z1439 92),(R Z5429 u93 93),(R u92 Z1439 92),(R u92 Z1439 92)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6044 u80 80),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3775,(R Z6789 u80 80),Z3775,Z3775⟩⟩,⟨⟨(R u7 Z707 7),Z5002,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1757,(R Z5540 u93 93),Z1757,Z1757⟩,⟨Z2842,(R Z6236 u80 80),Z2842,Z2842⟩,⟨(R Z4065 u93 93),Z6897,(R Z4065 u93 93),(R Z4065 u93 93)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4562,Z7160,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u92 (R u84 Z1004 84) 92),(R Z5255 u100 100),(R u92 (R u84 Z1004 84) 92),(R u92 (R u84 Z1004 84) 92)⟩,⟨(R u121 Z2128 121),(R Z5655 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3325,(R Z6486 u52 52),Z3325,Z3325⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4814 u93 93) u100 100),(R Z7464 u80 80),(R u1 Z392 1)⟩,⟨(R Z1204 u20 20),Z5366,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨Z2344,(R Z5863 u117 117),Z2344,Z2344⟩,⟨Z3564,Z6713,Z3564,Z3564⟩⟩,⟨⟨(R Z572 u28 28),Z4945,(R (R Z7780 u52 52) u99 99),(R Z572 u28 28)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5447 u100 100),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2629,Z6086,Z2629,Z2629⟩,⟨Z3828,Z6812,Z3828,Z3828⟩⟩,⟨⟨Z762,Z5034,Z762,Z762⟩,⟨Z1822,(R Z5569 u93 93),Z1822,Z1822⟩,⟨(R u57 Z2940 57),(R Z6296 u80 80),(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨(R Z4200 u93 93),(R Z6940 u80 80),(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4306,Z7031,(R u1 Z18 1)⟩,⟨(R u65 Z847 65),Z5195,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5591 u100 100),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u121 Z2964 121),Z6354,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4716 u117 117),Z7257,(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1074 u93 93) u117 117),Z5317,(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u107 Z2219 107),(R Z5690 u100 100),(R u107 Z2219 107),(R u107 Z2219 107)⟩,⟨Z3384,(R Z6574 u99 99),Z3384,Z3384⟩⟩,⟨⟨Z462,(R Z4843 u100 100),(R (R Z7550 u52 52) u99 99),Z462⟩,⟨Z1322,Z5397,Z1322,Z1322⟩,⟨(R Z2427 u43 43),Z5976,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3665,(R Z6741 u99 99),Z3665,Z3665⟩⟩,⟨⟨Z623,(R Z4971 u93 93),(R Z7829 u99 99),Z623⟩,⟨Z1606,(R (R Z5505 u117 117) u127 127),Z1606,Z1606⟩,⟨Z2703,(R Z6142 u99 99),Z2703,Z2703⟩,⟨Z3883,Z6857,Z3883,Z3883⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4407 u93 93) u117 117),(R (R Z7075 u80 80) u99 99),(R u65 Z34 65)⟩,⟨Z897,(R Z5221 u127 127),Z897,Z897⟩,⟨Z1968,Z5612,Z1968,Z1968⟩,⟨(R u121 (R u107 Z3060 107) 121),(R Z6396 u52 52),(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨(R u7 Z306 7),Z4749,(R Z7293 u80 80),(R u7 Z306 7)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z5335 u93 93),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2257,Z5768,Z2257,Z2257⟩,⟨Z3441,(R Z6624 u52 52),Z3441,Z3441⟩⟩,⟨⟨Z487,(R Z4882 u127 127),Z7627,Z487⟩,⟨(R u92 (R u84 Z1422 84) 92),(R Z5416 u127 127),(R u92 (R u84 Z1422 84) 92),(R u92 (R u84 Z1422 84) 92)⟩,⟨(R u57 Z2512 57),Z6018,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3737,(R Z6762 u52 52),Z3737,Z3737⟩⟩,⟨⟨(R u30 Z664 30),Z4989,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨Z1712,(R (R Z5524 u93 93) u100 100),Z1712,Z1712⟩,⟨(R Z2821 u117 117),Z6200,(R Z2821 u117 117),(R Z2821 u117 117)⟩,⟨Z4010,(R Z6883 u52 52),Z4010,Z4010⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4455 u117 117),(R Z7143 u52 52),(R u65 Z66 65)⟩,⟨(R Z940 u20 20),Z5241,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u104 (R (R Z2081 u100 100) u103 103) 104),Z5641,(R u104 (R (R Z2081 u100 100) u103 103) 104),(R u104 (R (R Z2081 u100 100) u103 103) 104)⟩,⟨Z3231,(R Z6442 u52 52),Z3231,Z3231⟩⟩,⟨⟨Z334,Z4794,(R Z7419 u80 80),Z334⟩,⟨(R u71 Z1169 71),(R Z5352 u100 100),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2295,(R Z5832 u117 117),Z2295,Z2295⟩,⟨Z3505,(R Z6666 u52 52),Z3505,Z3505⟩⟩,⟨⟨Z540,Z4926,(R (R Z7705 u88 88) u99 99),Z540⟩,⟨(R u30 Z1450 30),Z5433,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2590,Z6052,Z2590,Z2590⟩,⟨Z3782,Z6793,Z3782,Z3782⟩⟩,⟨⟨(R u7 Z716 7),Z5009,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1761 u100 100),(R (R Z5547 u93 93) u117 117),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2874 u103 103) u117 117),(R Z6252 u88 88),(R (R Z2874 u103 103) u117 117),(R (R Z2874 u103 103) u117 117)⟩,⟨Z4072,Z6909,Z4072,Z4072⟩⟩⟩,⟨⟨⟨Z159,Z4631,(R Z7170 u52 52),Z159⟩,⟨(R u84 Z1012 84),Z5275,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨Z2151,(R (R Z5662 u100 100) u127 127),Z2151,Z2151⟩,⟨Z3335,(R Z6500 u88 88),Z3335,Z3335⟩⟩,⟨⟨(R u65 Z415 65),(R Z4823 u93 93),(R (R Z7470 u80 80) u99 99),(R u65 Z415 65)⟩,⟨(R Z1208 u20 20),Z5370,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u126 Z2382 126),(R Z5867 u127 127),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3591,Z6718,Z3591,Z3591⟩⟩,⟨⟨(R u92 Z580 92),Z4949,Z7793,(R u92 Z580 92)⟩,⟨Z1554,(R (R Z5453 u100 100) u127 127),Z1554,Z1554⟩,⟨Z2640,(R Z6096 u52 52),Z2640,Z2640⟩,⟨Z3835,Z6817,Z3835,Z3835⟩⟩,⟨⟨Z774,(R Z5038 u117 117),Z774,Z774⟩,⟨(R (R Z1844 u40 40) u52 52),(R Z5574 u93 93),(R (R Z1844 u40 40) u52 52),(R (R Z1844 u40 40) u52 52)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6306 u80 80) u88 88),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨Z4236,Z6955,Z4236,Z4236⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4316 u93 93),Z7049,(R u65 Z22 65)⟩,⟨(R u65 Z854 65),Z5200,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1951 104),(R Z5595 u100 100),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6366,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z269,Z4734,Z7266,Z269⟩,⟨(R u30 Z1078 30),Z5322,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u107 Z2234 107),(R Z5695 u100 100),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3390,Z6592,Z3390,Z3390⟩⟩,⟨⟨Z472,(R (R Z4848 u100 100) u127 127),(R (R Z7581 u88 88) u99 99),Z472⟩,⟨Z1358,(R Z5404 u117 117),Z1358,Z1358⟩,⟨(R (R Z2451 u103 103) u127 127),(R Z5986 u88 88),(R (R Z2451 u103 103) u127 127),(R (R Z2451 u103 103) u127 127)⟩,⟨Z3671,(R Z6746 u52 52),Z3671,Z3671⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4975 u93 93) u117 117),(R Z7849 u52 52),(R Z646 u93 93)⟩,⟨(R u30 Z1620 30),(R Z5510 u93 93),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R Z2713 u100 100),Z6156,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3931,Z6862,Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4418 u93 93) u127 127),(R Z7088 u99 99),(R u1 Z38 1)⟩,⟨(R u84 Z903 84),(R Z5225 u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u7 Z1992 7),(R Z5616 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z6408 u88 88),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u7 Z316 7),Z4771,(R (R Z7305 u52 52) u80 80),(R u7 Z316 7)⟩,⟨Z1129,(R (R Z5339 u93 93) u127 127),Z1129,Z1129⟩,⟨Z2261,Z5777,Z2261,Z2261⟩,⟨Z3458,(R Z6632 u99 99),Z3458,Z3458⟩⟩,⟨⟨Z491,Z4891,(R Z7640 u88 88),Z491⟩,⟨(R u92 (R u84 Z1429 84) 92),(R Z5420 u93 93),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u121 Z2541 121),Z6026,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3756,(R Z6777 u52 52),Z3756,Z3756⟩⟩,⟨⟨Z687,(R Z4994 u100 100),Z687,Z687⟩,⟨Z1726,(R (R (R Z5528 u93 93) u100 100) u117 117),Z1726,Z1726⟩,⟨Z2828,(R Z6208 u99 99),Z2828,Z2828⟩,⟨Z4026,Z6887,Z4026,Z4026⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4470 u100 100),Z7149,(R u65 Z70 65)⟩,⟨(R u84 Z947 84),Z5245,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u121 (R u107 Z2112 107) 121),Z5645,(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨Z3317,(R Z6452 u88 88),Z3317,Z3317⟩⟩,⟨⟨(R u7 Z339 7),(R Z4798 u127 127),(R (R Z7436 u80 80) u88 88),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R Z5357 u100 100),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5841,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3521,Z6690,Z3521,Z3521⟩⟩,⟨⟨Z550,Z4935,(R (R Z7712 u88 88) u99 99),Z550⟩,⟨(R Z1473 u61 61),Z5438,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2607,(R Z6060 u88 88),Z2607,Z2607⟩,⟨Z3806,(R Z6799 u99 99),Z3806,Z3806⟩⟩,⟨⟨(R u7 Z723 7),Z5015,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1768,(R Z5560 u93 93),Z1768,Z1768⟩,⟨Z2878,(R Z6268 u99 99),Z2878,Z2878⟩,⟨Z4102,Z6923,Z4102,Z4102⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4655,(R (R Z7195 u80 80) u99 99),(R Z165 u20 20)⟩,⟨Z1025,Z5293,Z1025,Z1025⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5667 u100 100),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3351,(R (R Z6508 u88 88) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z424 65),Z4827,(R (R Z7484 u52 52) u80 80),(R u65 Z424 65)⟩,⟨(R u57 Z1253 57),Z5376,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u126 Z2390 126),(R Z5872 u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3620,Z6725,Z3620,Z3620⟩⟩,⟨⟨Z587,Z4953,(R Z7800 u99 99),Z587⟩,⟨Z1564,(R Z5469 u117 117),Z1564,Z1564⟩,⟨Z2652,Z6108,Z2652,Z2652⟩,⟨Z3859,Z6826,Z3859,Z3859⟩⟩,⟨⟨Z779,Z5044,Z779,Z779⟩,⟨Z1888,(R Z5578 u93 93),Z1888,Z1888⟩,⟨(R u121 Z2952 121),(R Z6320 u80 80),(R u121 Z2952 121),(R u121 Z2952 121)⟩,⟨(R Z4252 u127 127),(R Z6984 u88 88),(R Z4252 u127 127),(R Z4252 u127 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36035 ok36035)
